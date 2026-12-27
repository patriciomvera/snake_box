import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s18880 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6641602569237720039448) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 954863184614424630) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 7231970444888118886438) (lf 5436416017) (lf 5436416017)) (lf 3162419)) (node (node (lf 7379454317793297612932) (lf 100059182383132) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810471) (lf 738678309214519308) (lf 61026049810471) (lf 61026049810471)) (lf 15101272265) (lf 3539321)) (node (node (lf 114909770817679) (lf 7822257243650597011486) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638576050203) (lf 9002857862773317533710) (lf 34638576050203) (lf 34638576050203)) (lf 15638241477) (lf 878304193461829676)) (node (node (lf 12550660251) (lf 7822257251347178405932) (lf 12550660251) (lf 12550660251)) (node (lf 1646665) (lf 936845490254381104) (lf 1646665) (lf 1646665)) (lf 2023667) (lf 810727101253779472))) (node (node (node (lf 1335443) (lf 7527082313574408159256) (lf 1335443) (lf 1335443)) (node (lf 11342749833) (lf 8265069198701746569292) (lf 11342749833) (lf 11342749833)) (node (lf 1008921229187940496) (lf 7010609518202224869418) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3350935)) (node (node (lf 15944059559947) (lf 954863182198259740) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879653521) (lf 8560027917512914272268) (lf 11879653521) (lf 11879653521)) (lf 6510321749) (lf 878301993096364056)) (node (node (lf 12013707411) (lf 6862963506918730334248) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 8560027921910960783380) (lf 12685107373) (lf 12685107373)) (lf 7047028777) (lf 13087211566)) (node (node (lf 105014032031887) (lf 1008905279020367918) (lf 105014032031887) (lf 105014032031887)) (node (lf 7969930299079227113608) (lf 1071961175657136190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3162371) (lf 927820693310390288))) (node (node (node (lf 10000375941) (lf 7822347312344609701912) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 1071972722408276028) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9003002018649834406036) (lf 9002857881465015205936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3359055)) (node (node (lf 25840603766799) (lf 116556286296092) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 6936768482219049484300) (lf 64324987412517) (lf 64324987412517)) (lf 12986944728738600517712) (lf 123158389325852)) (node (node (lf 954862087049461892) (lf 819747499211669544) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819341473) (lf 9002812830075578630164) (lf 12819341473) (lf 12819341473)) (lf 1876173) (lf 98966986227764)) (node (node (lf 303139) (lf 7527091336166825705524) (lf 303139) (lf 303139)) (node (lf 14027432133) (lf 6936768495413189017636) (lf 14027432133) (lf 14027432133)) (lf 3408153) (lf 8264979093723850162192))) (node (node (node (lf 1122313) (lf 837761893560287260) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 6936723444023752441864) (lf 11611234445) (lf 11611234445)) (node (lf 2023575) (lf 8781695117560772362300) (lf 2023575) (lf 2023575)) (lf 3375457)) (node (node (lf 927828394254614662) (lf 954849988058660894) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638307680295) (lf 6936642382528994508814) (lf 34638307680295) (lf 34638307680295)) (lf 1990887) (lf 819747502097350696)) (node (node (lf 1261056275853262868) (lf 810742494416715820) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 97926681115941660810297348) (lf 765703206855852070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990771) (lf 112163273244748)) (node (node (lf 99517413499013) (lf 8265069185507607035956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1071971074416656526) (lf 8560226089090658467876) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3522847) (lf 6346391613663047041048)))) (node (node (node (node (lf 1106053) (lf 7600833261072361553944) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 8265060181606887161914) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858316945) (lf 8560145025396877279270) (lf 114912858316945) (lf 114912858316945)) (lf 3522869)) (node (node (lf 1006739467) (lf 8053440540) (lf 1006739467) (lf 1006739467)) (node (lf 61027123585063) (lf 855771899526365196) (lf 61027123585063) (lf 61027123585063)) (lf 761931) (lf 3383707)) (node (node (lf 114909770817677) (lf 900806794946347038) (lf 114909770817677) (lf 114909770817677)) (node (lf 103916399583387) (lf 765699907515662356) (lf 103916399583387) (lf 103916399583387)) (lf 16443547845) (lf 1008900880973791267)) (node (node (lf 10478164980977407000588) (lf 900814491527741484) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120453641) (lf 846774597218435122) (lf 44535120453641) (lf 44535120453641)) (lf 8121131113) (lf 6198817656675055681552))) (node (node (node (lf 872488965) (lf 810731503863889944) (lf 872488965) (lf 872488965)) (node (lf 15637749897) (lf 8265096221399022469198) (lf 15637749897) (lf 15637749897)) (node (lf 1728707) (lf 8781496949281563050026) (lf 1728707) (lf 1728707)) (lf 3293509)) (node (node (lf 42334217805837) (lf 918836583665713180) (lf 42334217805837) (lf 42334217805837)) (node (lf 92484965266054652776169490) (lf 7010510422517748121612) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241820701) (lf 107213658325020)) (node (node (lf 15944596496389) (lf 819747494782418984) (lf 15944596496389) (lf 15944596496389)) (node (lf 1564735) (lf 6494019607249497178132) (lf 1564735) (lf 1564735)) (lf 128108541542600) (lf 878304193998700596)) (node (node (lf 855771900802187406) (lf 1008906378532012078) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8560262142083443753096) (lf 6494001601647080685604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3318163) (lf 6715425569931664982032))) (node (node (node (lf 13221666949) (lf 756691601501437980) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 7010429355525432049672) (lf 26941055131661) (lf 26941055131661)) (node (lf 729111) (lf 9002866888664269963312) (lf 729111) (lf 729111)) (lf 3375445)) (node (node (lf 43432789794827) (lf 6862945487022662680606) (lf 43432789794827) (lf 43432789794827)) (node (lf 11363464594523139899412) (lf 8560081960708442816524) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 123709823778976) (lf 878300893987373086)) (node (node (lf 3691192343) (lf 8264979106917989695528) (lf 3691192343) (lf 3691192343)) (node (lf 1548465) (lf 9002857866071852417044) (lf 1548465) (lf 1548465)) (lf 1957999) (lf 918841538581725238)) (node (node (lf 1368227) (lf 819754096281436212) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 9002803831672416895012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3522841) (lf 954842293893496848))) (node (node (node (lf 40133852274697) (lf 1008898681950502940) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611185293) (lf 7010555456314998652936) (lf 11611185293) (lf 11611185293)) (lf 5973385289) (lf 3539297)) (node (node (lf 44533509398543) (lf 6862999530218191224862) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499317) (lf 855771899660582926) (lf 1499317) (lf 1499317)) (lf 1925283) (lf 954855490918711336)) (node (node (lf 10268893333) (lf 954857684640055340) (lf 10268893333) (lf 10268893333)) (node (lf 117111478853765) (lf 855775199403425830) (lf 117111478853765) (lf 117111478853765)) (lf 1108019665060905138) (lf 123153356161059)) (node (node (lf 8412490009117514285188) (lf 1008905280631341108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523156041) (lf 7231889380094826070054) (lf 44535523156041) (lf 44535523156041)) (lf 3309861) (lf 7379409281792660979736)))) (node (node (node (node (lf 1597573) (lf 810731499300438040) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 954865383637680186) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085556937) (lf 7010555475006696325162) (lf 123709085556937) (lf 123709085556937)) (lf 3506487)) (node (node (lf 10403029131) (lf 918833285130780700) (lf 10403029131) (lf 10403029131)) (node (lf 3288719401) (lf 6125057699778824273932) (lf 3288719401) (lf 3288719401)) (lf 1007691) (lf 878300893047848976)) (node (node (lf 6493974569610265067656) (lf 7822347315643144585246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 846779546229620890) (lf 882793497827508244) (lf 846779546229620890) (lf 846779546229620890)) (lf 16040927463) (lf 107213927415852)) (node (node (lf 10478164998020038557708) (lf 7822347323339725979692) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 57729796874249) (lf 882808891795603516) (lf 57729796874249) (lf 57729796874249)) (lf 1810621) (lf 6715371526736136437776))) (node (node (node (lf 4630618117) (lf 8264961083723387158552) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 950362884998135822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327135043605) (lf 9002866885365735079978) (lf 64327135043605) (lf 64327135043605)) (lf 3408201)) (node (node (lf 112711552868493) (lf 954873077803057180) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061901273753084066) (lf 6567806579146423091212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1843421) (lf 98966985670684)) (node (node (lf 46732801187861) (lf 6715425583125804515368) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307647519) (lf 6567833605142233874452) (lf 34638307647519) (lf 34638307647519)) (lf 1958123) (lf 927840490224205876)) (node (node (lf 10805829785) (lf 102262634922030) (lf 10805829785) (lf 10805829785)) (node (lf 8634004080183119200394) (lf 8560036937906308562980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3375377) (lf 8264952072126085890064))) (node (node (node (lf 2617368583) (lf 900806791724777500) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350181) (lf 855771899257929736) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511432038938879508502) (lf 8560145031993947045938) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3490133)) (node (node (lf 87420906365067) (lf 8264898036627138740254) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170901) (lf 9002812825677532119052) (lf 12148170901) (lf 12148170901)) (lf 876647) (lf 954852741804097566)) (node (node (lf 10268893319) (lf 7822338313941447966760) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 747687708834709540) (lf 565315) (lf 565315)) (lf 131407344877774) (lf 100066497855542)) (node (node (lf 29140078370853) (lf 837768494790950964) (lf 29140078370853) (lf 29140078370853)) (node (lf 100948774286038799349235726) (lf 9002812838871671652388) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3473693) (lf 774702701744455704))) (node (node (node (lf 110511187370119) (lf 837764092583575580) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189349391) (lf 8560172030501967134728) (lf 26941189349391) (lf 26941189349391)) (lf 8120967257) (lf 3277173)) (node (node (lf 10035389090457605750796) (lf 7822230222052832739358) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1482905) (lf 6936723447322287325198) (lf 1482905) (lf 1482905)) (lf 1876069) (lf 92369916461096)) (node (node (lf 10805780617) (lf 8264952087519248678956) (lf 10805780617) (lf 10805780617)) (node (lf 8412670172895966150788) (lf 801734202898137130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443662549) (lf 6346364587667236257808)) (node (node (lf 30239724216359) (lf 837769594302578742) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523123217) (lf 6936768496512700645414) (lf 44535523123217) (lf 44535523123217)) (lf 3227943) (lf 6346436649659320827928)))) (node (node (node (node (lf 1597575) (lf 83570937151512) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 7822347338732888768584) (lf 11879653543) (lf 11879653543)) (node (lf 1008921229322191048) (lf 9002803834970951778346) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3178813)) (node (node (lf 11476787339) (lf 98964099989532) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 6936714439023520940044) (lf 3288702993) (lf 3288702993)) (lf 1810587) (lf 878294296514854936)) (node (node (lf 7674638256168252833928) (lf 1008893186003435550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064438813) (lf 6272631656766815633428) (lf 33539064438813) (lf 33539064438813)) (lf 16040911015) (lf 102265520603182)) (node (node (lf 10551960982613777399822) (lf 1008900882584829996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668971721) (lf 1098981673909780540) (lf 128107668971721) (lf 128107668971721)) (lf 2015422) (lf 7379472327789397770256))) (node (node (node (lf 9463472261) (lf 837753101628162072) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 104464342835262) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974708232082422267924) (lf 7231970450385677025328) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3375437)) (node (node (lf 918828891648401546) (lf 112158239719452) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538661834789) (lf 7674611223571009454092) (lf 33538661834789) (lf 33538661834789)) (lf 794719) (lf 109964249595932)) (node (node (lf 117110136316053) (lf 6863008542915004121128) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564855) (lf 8560081965106489327636) (lf 1564855) (lf 1564855)) (lf 16040943787) (lf 1008905279020367907)) (node (node (lf 15100813465) (lf 1008922871206674478) (lf 15100813465) (lf 15100813465)) (node (lf 100344237589254090412032012) (lf 7010528450110397169700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3391763) (lf 7822239221555506102288))) (node (node (node (lf 10134560903) (lf 774711497837576220) (lf 10134560903) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 6936714436824497684488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777815) (lf 8781505966376422457404) (lf 1777815) (lf 1777815)) (lf 3473751)) (node (node (lf 711647915559436422) (lf 6715389548831227346974) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443154581) (lf 8560136003903971360780) (lf 16443154581) (lf 16443154581)) (lf 1990885) (lf 92369915854888)) (node (node (lf 6715326495144419672198) (lf 927833890268758056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1613893) (lf 846766900637040676) (lf 1613893) (lf 1613893)) (lf 860241) (lf 102265521111098)) (node (node (lf 88255274414891845003001860) (lf 7822338320538517733428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405666967695) (lf 9002857874867945439268) (lf 131405666967695) (lf 131405666967695)) (lf 3408159) (lf 900803493189877784))) (node (node (node (lf 110512261111941) (lf 954857684640038940) (lf 110512261111941) (lf 110512261111941)) (node (lf 34637904994319) (lf 6272559594774731063308) (lf 34637904994319) (lf 34637904994319)) (lf 8120901657) (lf 3408249)) (node (node (lf 88520417992845) (lf 7379517371482252951582) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638710399027) (lf 7010555459613533536270) (lf 34638710399027) (lf 34638710399027)) (lf 7852564549) (lf 810742501865848876)) (node (node (lf 3959660571) (lf 7600878308063751618604) (lf 3959660571) (lf 3959660571)) (node (lf 13893181639) (lf 1098971778305130538) (lf 13893181639) (lf 13893181639)) (lf 16443416757) (lf 711647907975233552)) (node (node (lf 819747502366670982) (lf 918834387595395126) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6510223437) (lf 6936777503711955402790) (lf 6510223437) (lf 6510223437)) (lf 3260715) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 155653) (lf 6715389545532692463640) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 1008906380142968886) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 7674692302657953431590) (lf 6510223377) (lf 6510223377)) (lf 3227955)) (node (node (lf 7379454317793767399558) (lf 102258474074140) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637770743823) (lf 747685508469276684) (lf 34637770743823) (lf 34637770743823)) (lf 15101272217) (lf 3187075)) (node (node (lf 88520417976457) (lf 8264979101420431556638) (lf 88520417976457) (lf 88520417976457)) (node (lf 94902964506261946789871642) (lf 7674701296663068655630) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 2007269) (lf 900814494413422636)) (node (node (lf 12550627467) (lf 8264979109117012951084) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 1044931881311469616) (lf 57729259987013) (lf 57729259987013)) (lf 2023655) (lf 819734300642738192))) (node (node (node (lf 1597587) (lf 7600869289869380583448) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 8265096220299510841420) (lf 15637749925) (lf 15637749925)) (node (lf 696403) (lf 7231970447087142141994) (lf 696403) (lf 696403)) (lf 3547567)) (node (node (lf 24740957921293) (lf 1008906378532012060) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318323159184) (lf 9002749775282748817420) (lf 97318323159184) (lf 97318323159184)) (lf 6510321741) (lf 1008913529116033048)) (node (node (lf 7748434236364146507923) (lf 7822194198753371848744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548475) (lf 6567788569145960087572) (lf 1548475) (lf 1548475)) (lf 66527500509225) (lf 819754099167117364)) (node (node (lf 105014031999119) (lf 98964099989550) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560226109437932765320) (lf 1044942876427747396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3227907) (lf 954842291477266448))) (node (node (node (lf 11074117765) (lf 8265096191712208519192) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 6051162634893771505672) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 7231979457584931782704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440975)) (node (node (lf 43432789811215) (lf 123153356161052) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 7010555458514021908492) (lf 64324987412501) (lf 64324987412501)) (lf 123709823844560) (lf 13087211548)) (node (node (lf 954862087250813060) (lf 7379535391378320605224) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564849) (lf 7010609506107596963860) (lf 1564849) (lf 1564849)) (lf 1876141) (lf 107214464286772)) (node (node (lf 352291) (lf 7600878312461798129716) (lf 352291) (lf 352291)) (node (lf 14027432077) (lf 7010555471708161441828) (lf 14027432077) (lf 14027432077)) (lf 3424537) (lf 837748703581650960))) (node (node (node (lf 13745036271623) (lf 900812289282998300) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879686309) (lf 8560036922513145774088) (lf 11879686309) (lf 11879686309)) (node (lf 1108004269683425430) (lf 8560172060188781084734) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3408225)) (node (node (lf 1187857) (lf 1008893184392413214) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 738678309348737038) (lf 30239992635415) (lf 30239992635415)) (lf 1892547) (lf 878301994170105896)) (node (node (lf 10330573011789929414664) (lf 819749693805674540) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 792724804620124198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852679219) (lf 1008919579315667022)) (node (node (lf 125906229502117) (lf 927840487338524724) (lf 125906229502117) (lf 125906229502117)) (node (lf 1071971074416623758) (lf 6567806593440074252326) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3178789) (lf 6641539518842936737816)))) (node (node (node (node (lf 1138821) (lf 7822194189957278826520) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 918836586618650682) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573321) (lf 8560172046994641551398) (lf 123709085573321) (lf 123709085573321)) (lf 3359031)) (node (node (lf 2885787659) (lf 819754091852234780) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 882793497290637324) (lf 1450033) (lf 1450033)) (lf 1007709) (lf 3277185)) (node (node (lf 114910844559501) (lf 7822338308443889827870) (lf 114910844559501) (lf 114910844559501)) (node (lf 855787295844221098) (lf 792721505279934484) (lf 855787295844221098) (lf 855787295844221098)) (lf 16443547813) (lf 1008900885470511148)) (node (node (lf 10478164998020038606868) (lf 7822338316140471222316) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729259986953) (lf 855781796473192498) (lf 57729259986953) (lf 57729259986953)) (lf 13872496543863466164312) (lf 6641539514444890226704))) (node (node (node (lf 2483101701) (lf 7379517368183718068248) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 954876378753957966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1990867) (lf 9002857878166480322602) (lf 1990867) (lf 1990867)) (lf 3342661)) (node (node (lf 95117487743115) (lf 954865381221548060) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031319406406334308386) (lf 7674593209172499939340) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 6241755165) (lf 94568939094044)) (node (node (lf 29139004497941) (lf 837761893560336424) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576148527) (lf 6567806583544469602324) (lf 34638576148527) (lf 34638576148527)) (lf 128108541542568) (lf 900818892459933748)) (node (node (lf 855771900802154638) (lf 100063611633710) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5302231115) (lf 6567788577942053109796) (lf 5302231115) (lf 5302231115)) (lf 3326211) (lf 6862999522521609830416))) (node (node (node (lf 13221798021) (lf 774706000279355420) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 738678308946083848) (lf 33538124898341) (lf 33538124898341)) (node (lf 974919) (lf 8560172052492199690288) (lf 974919) (lf 974919)) (lf 3391829)) (node (node (lf 25840603750407) (lf 7379454321087469649950) (lf 25840603750407) (lf 25840603750407)) (node (lf 11363716799950764785684) (lf 9002803818478277361676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 123709555343520) (lf 819744752982736926)) (node (node (lf 3691241495) (lf 837761897721184296) (lf 3691241495) (lf 3691241495)) (node (lf 1548449) (lf 7674701299961603538964) (lf 1548449) (lf 1548449)) (lf 7449731119) (lf 954870335600754742)) (node (node (lf 1400995) (lf 7600896326860307644468) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 6936777502612443775012) (lf 1695823) (lf 1695823)) (lf 3375389) (lf 1008885489422041104))) (node (node (node (lf 40134926016521) (lf 92367030124572) (lf 40134926016521) (lf 40134926016521)) (node (lf 6936768500368374268044) (lf 8560081958509419560968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8120901717) (lf 3285391)) (node (node (lf 26939175837705) (lf 7379508364282998194206) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499305) (lf 6125057700878335901710) (lf 1499305) (lf 1499305)) (lf 1990851) (lf 954870334661230632)) (node (node (lf 10268893321) (lf 1008900880973807660) (lf 10268893321) (lf 10268893321)) (node (lf 8412670172896167502018) (lf 936839992696242214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007157) (lf 123156242038880)) (node (node (lf 8412526037914533249156) (lf 7527109351664846848054) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465229) (lf 8560054953404329705510) (lf 5436465229) (lf 5436465229)) (lf 3326245) (lf 7822131139562495524888)))) (node (node (node (node (lf 1138823) (lf 819738698689396760) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 1008908579166224442) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724066449) (lf 7231916403891613597738) (lf 114912724066449) (lf 114912724066449)) (lf 3522871)) (node (node (lf 11476770955) (lf 927840484519739420) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 6272631652368769122316) (lf 3288719377) (lf 3288719377)) (lf 614427) (lf 1008913528579162128)) (node (node (lf 7674638247921714299016) (lf 927828392710619166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1548349) (lf 1044923084413141012) (lf 1548349) (lf 1548349)) (lf 16577798375) (lf 98966985670702)) (node (node (lf 1302559) (lf 927836089292013612) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877828) (lf 936852087324147772) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16376365244) (lf 6862945479326081286160))) (node (node (node (lf 2483200005) (lf 819738703118647320) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 96767761342512) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102762974726248130400632900) (lf 7010564485504485965872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3424585)) (node (node (lf 774698310208405636) (lf 109959216431132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 6936741460621285212172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14832804045) (lf 107214463729692)) (node (node (lf 83418980840616371454885892) (lf 6862999535715749363752) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1432179320012849198) (lf 6936768486617095995412) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1925323) (lf 927848737702264884)) (node (node (lf 10805829777) (lf 954873077803057198) (lf 10805829777) (lf 10805829777)) (node (lf 1679437) (lf 6494019616045590200356) (lf 1679437) (lf 1679437)) (lf 3440913) (lf 810727105817378832))) (node (node (node (lf 4764852231) (lf 954849988058529820) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 1044923083607834632) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777875) (lf 7231979464182001549372) (lf 1777875) (lf 1777875)) (lf 3539285)) (node (node (lf 87420906365063) (lf 756691606870229022) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443154611) (lf 7010609501709550452748) (lf 16443154611) (lf 16443154611)) (lf 942187) (lf 954870333990141982)) (node (node (lf 12282175639) (lf 8265060171711282511912) (lf 12282175639) (lf 12282175639)) (node (lf 1614019) (lf 765702107344224292) (lf 1614019) (lf 1614019)) (lf 909417) (lf 107214598504502)) (node (node (lf 29139809902597) (lf 7822320306140008218676) (lf 29139809902597) (lf 29139809902597)) (node (lf 100949364644900102929465358) (lf 7010609514903689986084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3490077) (lf 810731499300290584))) (node (node (node (lf 110512261111943) (lf 900814488306286620) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637904994343) (lf 720654015100207116) (lf 34637904994343) (lf 34637904994343)) (lf 6510288921) (lf 3309941)) (node (node (lf 10035389090457605750792) (lf 8264952079822667284510) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1384601) (lf 6936741461720796839950) (lf 1384601) (lf 1384601)) (lf 7852597349) (lf 107213658980392)) (node (node (lf 7969714099905612644488) (lf 810742498980167724) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 846770199171924010) (lf 1630279) (lf 1630279)) (lf 16443662517) (lf 6641512492847125954576)) (node (node (lf 30239724199943) (lf 900819989085880374) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510223439) (lf 7231916401692590342182) (lf 6510223439) (lf 6510223439)) (lf 3162411) (lf 6862945483724127797272)))) (node (node (node (node (lf 1204363) (lf 6715425574329711493144) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 8265069196502723313736) (lf 11342766217) (lf 11342766217)) (node (lf 941365585509941392) (lf 6936777505910978658346) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244349)) (node (node (lf 11476885643) (lf 837769590141796380) (lf 11476885643) (lf 11476885643)) (node (lf 3288670225) (lf 7010501415318493364236) (lf 3288670225) (lf 3288670225)) (lf 1663131) (lf 774708756306296856)) (node (node (lf 1204243) (lf 774711497971826728) (lf 1204243) (lf 1204243)) (node (lf 33538661785629) (lf 6493992585651732906004) (lf 33538661785629) (lf 33538661785629)) (lf 1908841) (lf 123156241842222)) (node (node (lf 10551960982613777367054) (lf 819754091852234798) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 882809991307231294) (lf 128107132035209) (lf 128107132035209)) (lf 1949886) (lf 7822194185559232315408))) (node (node (node (lf 10000343173) (lf 7822320290746845429784) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204834) (lf 950362887279837232) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 134704470204565) (lf 7674692308155511570480) (lf 134704470204565) (lf 134704470204565)) (lf 3391821)) (node (node (lf 918828891447050372) (lf 954876376337989660) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661834773) (lf 8560054939110678544396) (lf 33538661834773) (lf 33538661834773)) (lf 778319) (lf 116559171977244)) (node (node (lf 810731505810817156) (lf 7527091329569755938856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564831) (lf 9002803822876323872788) (lf 1564831) (lf 1564831)) (lf 15772246187) (lf 1008905283517022260)) (node (node (lf 15100813457) (lf 116556286296110) (lf 15100813457) (lf 15100813457)) (node (lf 12249052440094493458444) (lf 7674611236765148987428) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3178773) (lf 819734305072136208))) (node (node (node (lf 11208351879) (lf 92362064068636) (lf 11208351879) (lf 11208351879)) (node (lf 11068316686594672508940) (lf 8560027915313891016712) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 2023635) (lf 9002866895261339729980) (lf 2023635) (lf 2023635)) (lf 3490135)) (node (node (lf 927820697673220230) (lf 7822194193255813709854) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702322458773) (lf 9002857861673805905932) (lf 134702322458773) (lf 134702322458773)) (lf 1876163) (lf 107213658374184)) (node (node (lf 1253401) (lf 8265096200508301541416) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 855774099891798052) (lf 46734412161093) (lf 46734412161093)) (lf 860209) (lf 107214866939962)) (node (node (lf 88255274414894044026257412) (lf 8265060178308352278580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405532717199) (lf 7674701308757696561188) (lf 131405532717199) (lf 131405532717199)) (lf 3440927) (lf 954846689523630104))) (node (node (node (lf 110511187435657) (lf 1008900880973791260) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060943) (lf 6493920523659648335884) (lf 61026184060943) (lf 61026184060943)) (lf 15101272277) (lf 3424633)) (node (node (lf 97316511015053) (lf 7822239229252087496734) (lf 97316511015053) (lf 97316511015053)) (node (lf 34638710399019) (lf 6936777490517815869454) (lf 34638710399019) (lf 34638710399019)) (lf 6778560549) (lf 878300894926897196)) (node (node (lf 3959676955) (lf 7822239236948668891180) (lf 3959676955) (lf 3959676955)) (node (lf 15503794375) (lf 846773497706807344) (lf 15503794375) (lf 15503794375)) (lf 1103514964915290292) (lf 756683904920027152)) (node (node (lf 1035927981128999074) (lf 7822347328837284118582) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 53331750395921) (lf 7010564480006927826982) (lf 53331750395921) (lf 53331750395921)) (lf 3375405) (lf 8264898033328603856920))))) (node (node (node (node (node (lf 155659) (lf 7379472332187444281368) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 7822320309438543102010) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858317001) (lf 8560136018197622521894) (lf 114912858317001) (lf 114912858317001)) (lf 3424565)) (node (node (lf 7379454317793767399556) (lf 116553870065692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61027123585067) (lf 765699906978791436) (lf 61027123585067) (lf 61027123585067)) (lf 14564270233) (lf 3219847)) (node (node (lf 114908697043081) (lf 837756400163045406) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558541550665754) (lf 8781505941087655018510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1876165) (lf 954857689941966892)) (node (node (lf 837756402512576650) (lf 837764096744439852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 40136939708425) (lf 1071953479075741744) (lf 40136939708425) (lf 40136939708425)) (lf 2023607) (lf 837748699420655632))) (node (node (node (lf 7158066364012550996100) (lf 7822230218754297856024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653513) (lf 954875279242330188) (lf 11879653513) (lf 11879653513)) (node (lf 942163) (lf 7674692304856976687146) (lf 942163) (lf 942163)) (lf 3178821)) (node (node (lf 42333143965709) (lf 100063611633692) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 6494001588452941152268) (lf 1466419) (lf 1466419)) (lf 6510321693) (lf 89620399194136)) (node (node (lf 1220629) (lf 8264916056523206393896) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 7010510426915794632724) (lf 1548469) (lf 1548469)) (lf 128108608430249) (lf 878301994975412276)) (node (node (lf 720663361889681550) (lf 918834384642424878) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8560262138234951729288) (lf 1044949473497514064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3252619) (lf 1008885487811018768))) (node (node (node (lf 13221601413) (lf 954846691940007960) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 6272523563778688778248) (lf 26941055131685) (lf 26941055131685)) (node (lf 778329) (lf 7674701315354766327856) (lf 778329) (lf 778329)) (lf 3457359)) (node (node (lf 43433863553039) (lf 6346436652957855711262) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538661720085) (lf 7231916387398939181068) (lf 33538661720085) (lf 33538661720085)) (lf 1013430876934635680) (lf 878294296917508126)) (node (node (lf 1237015) (lf 7527109343968265453608) (lf 1237015) (lf 1237015)) (node (lf 1564833) (lf 7674692292762348781588) (lf 1564833) (lf 1564833)) (lf 1679533) (lf 837769597188259894)) (node (node (lf 417827) (lf 7822239241346715402292) (lf 417827) (lf 417827)) (node (lf 13758931085) (lf 7674638258362913259556) (lf 13758931085) (lf 13758931085)) (lf 3473689) (lf 918813496874467344))) (node (node (node (lf 13745036271621) (lf 918826688060915740) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879686285) (lf 6936741458422261956616) (lf 11879686285) (lf 11879686285)) (node (lf 1777753) (lf 8560226106682844512324) (lf 1777753) (lf 1777753)) (lf 3440993)) (node (node (lf 9346855575561) (lf 86869472034846) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503578646) (lf 792721504877281294) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1892515) (lf 837761900606865448)) (node (node (lf 1261056275853262856) (lf 837764092583591980) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111747322053) (lf 801732003874881574) (lf 117111747322053) (lf 117111747322053)) (lf 16443662515) (lf 1008922877850550356)) (node (node (lf 6641602578041397330052) (lf 8265096207105371308084) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1071970524325265550) (lf 6936741474914936373286) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3227941) (lf 6715326495137909162008)))) (node (node (node (node (lf 1204357) (lf 8264916047727113371672) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 7822347331036307374138) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858284177) (lf 6567833617236861780010) (lf 114912858284177) (lf 114912858284177)) (lf 3408183)) (node (node (lf 2885804043) (lf 837768490630152220) (lf 2885804043) (lf 2885804043)) (node (lf 3288719405) (lf 1044923083876270092) (lf 3288719405) (lf 3288719405)) (lf 761883) (lf 878294295977984016)) (node (node (lf 114910844559497) (lf 8265060166213724373022) (lf 114910844559497) (lf 114910844559497)) (node (lf 855787295844221082) (lf 801728704534691860) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369543845) (lf 1008913530458210348)) (node (node (lf 10478164998020038606860) (lf 8265060173910305767468) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120437257) (lf 1044932980823097394) (lf 44535120437257) (lf 44535120437257)) (lf 2007261) (lf 7822131135164449013776))) (node (node (node (lf 1409392645) (lf 7527091320773662916632) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1008919574282502222) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 7231979454286396899370) (lf 1728659) (lf 1728659)) (lf 3162439)) (node (node (lf 95117487743109) (lf 1008908577555300380) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031319405306755432466) (lf 8560036924712169029644) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 15101305045) (lf 107213926793244)) (node (node (lf 46731190542357) (lf 1008898681950552104) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576148511) (lf 6936741465019331723284) (lf 34638576148511) (lf 34638576148511)) (lf 128108541313192) (lf 918833290969448500)) (node (node (lf 855771350710796430) (lf 954865381221548078) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13893214411) (lf 6936723459416915230756) (lf 13893214411) (lf 13893214411)) (lf 3547567) (lf 7527082309176361648144))) (node (node (node (lf 7231862348606289805445) (lf 810734797835190300) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 792721504474628104) (lf 24741897609229) (lf 24741897609229)) (node (lf 581655) (lf 8560136024794692288562) (lf 581655) (lf 581655)) (lf 3424597)) (node (node (lf 43432789794823) (lf 7527028273677414498334) (lf 43432789794823) (lf 43432789794823)) (node (lf 11363716799950764670996) (lf 6936777489418304241676) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 843877) (lf 878301993499017246)) (node (node (lf 10268893331) (lf 8265042157312772997160) (lf 10268893331) (lf 10268893331)) (node (lf 1450145) (lf 8560145015501272629268) (lf 1450145) (lf 1450145)) (lf 16040943823) (lf 1008906383028650038)) (node (node (lf 1466531) (lf 7822257255745224917044) (lf 1466531) (lf 1466531)) (node (lf 61028331806735) (lf 7010564478907416199204) (lf 61028331806735) (lf 61028331806735)) (lf 3391773) (lf 711652306021744664))) (node (node (node (lf 40134926082057) (lf 94561087356956) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349415) (lf 8560090965708674318344) (lf 26941189349415) (lf 26941189349415)) (lf 5973385241) (lf 3375473)) (node (node (lf 44533509398541) (lf 7527082316872943042590) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499289) (lf 6936714440123032567822) (lf 1499289) (lf 1499289)) (lf 1597603) (lf 1008898686447255592)) (node (node (lf 10805780629) (lf 94566053429292) (lf 10805780629) (lf 10805780629)) (node (lf 7822338331541218279556) (lf 1044926383753330726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528305913909) (lf 123153356161091)) (node (node (lf 8412526040113556504708) (lf 7822257256844736544822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535523155985) (lf 9002776811174164250662) (lf 44535523155985) (lf 44535523155985)) (lf 3162407) (lf 8264852997332330070040)))) (node (node (node (node (lf 1204359) (lf 954846689523777560) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 7600977402648716738632) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085556881) (lf 7674638261661448142890) (lf 123709085556881) (lf 123709085556881)) (lf 3359035)) (node (node (lf 13624254603) (lf 954862082686615580) (lf 13624254603) (lf 13624254603)) (node (lf 26941055115281) (lf 6493992581253686394892) (lf 26941055115281) (lf 26941055115281)) (lf 1007643) (lf 107212048367632)) (node (node (lf 7674638256168252850316) (lf 8265096195010743402526) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33539064504365) (lf 1071944682177413140) (lf 33539064504365) (lf 33539064504365)) (lf 15638257863) (lf 107214463729710)) (node (node (lf 10551960965571011592206) (lf 8265096202707324796972) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877768) (lf 1044938478381236284) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577847487) (lf 7822176171160722800656))) (node (node (node (lf 4630683653) (lf 7822257240352062128152) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 96767761440816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762089264516544363790356) (lf 9002812845468741419056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3457353)) (node (node (lf 918813498284261508) (lf 954875276826345500) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 7010528436916257636364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1810645) (lf 107214597963804)) (node (node (lf 117108257235091) (lf 8264952085320225423400) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325087) (lf 7010555462912068419604) (lf 12819325087) (lf 12819325087)) (lf 1925291) (lf 954862087988478004)) (node (node (lf 15100813471) (lf 954875276826345518) (lf 15100813471) (lf 15100813471)) (node (lf 44535388872717) (lf 6567806592340562624548) (lf 44535388872717) (lf 44535388872717)) (lf 3457297) (lf 6863008529720864587792))) (node (node (node (lf 4765048839) (lf 1008893184392282140) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350157) (lf 6125057697579801018376) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777863) (lf 7674701321951836094524) (lf 1777863) (lf 1777863)) (lf 3359063)) (node (node (lf 113810124972175) (lf 774706000413687838) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148056213) (lf 7231970430594467725324) (lf 12148056213) (lf 12148056213)) (lf 1892581) (lf 1008913529518686238)) (node (node (lf 10671546515) (lf 918826691014000680) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 792723705108496420) (lf 1630403) (lf 1630403)) (lf 909393) (lf 1008908582051905594)) (node (node (lf 88255274414894044227608610) (lf 8265042163909842763828) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100949364644900102929432590) (lf 7674692301558441803812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3522845) (lf 819738698689249304))) (node (node (node (lf 84122371432581) (lf 918828887084204060) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189316623) (lf 7010402336126691033100) (lf 26941189316623) (lf 26941189316623)) (lf 8120901705) (lf 3252619)) (node (node (lf 10035389090457605734408) (lf 810734802398773278) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 100067639099544) (lf 7010528438015769264142) (lf 100067639099544) (lf 100067639099544)) (lf 7047258181) (lf 94568939110444)) (node (node (lf 1269787) (lf 7379517379178834346028) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 855777398426681386) (lf 5302198343) (lf 5302198343)) (lf 16443547861) (lf 7822104113566684741648)) (node (node (lf 56628540203047) (lf 7822338321638029361206) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465169) (lf 7674638259462424887334) (lf 5436465169) (lf 5436465169)) (lf 3195179) (lf 7379454317788934766616)))) (node (node (node (node (lf 1335435) (lf 6862999526919656341528) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 8265096218100487585864) (lf 15637749927) (lf 15637749927)) (node (lf 1008921229322190992) (lf 7010564482205951082538) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3277117)) (node (node (lf 13624500363) (lf 900819985864507420) (lf 13624500363) (lf 13624500363)) (node (lf 11879686313) (lf 7231862344203410636812) (lf 11879686313) (lf 11879686313)) (lf 120960373571738) (lf 878296495538143256)) (node (node (lf 3422724115) (lf 6641602578033813061672) (lf 3422724115) (lf 3422724115)) (node (lf 1423171021246464044) (lf 7010501419716539875348) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 8121032777) (lf 123158389325870)) (node (node (lf 86441664369572064459407374) (lf 918833285130780718) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668906121) (lf 936853186835775550) (lf 128107668906121) (lf 128107668906121)) (lf 991329) (lf 8264916043329066860560))) (node (node (node (lf 11074084997) (lf 8265042148516679974936) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 855780691794182192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9003002018649834406084) (lf 8560136023695180660784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3457357)) (node (node (lf 918828891648401540) (lf 113257751363612) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325524299827) (lf 9002776796880513089548) (lf 64325524299827) (lf 64325524299827)) (lf 778271) (lf 116561319460892)) (node (node (lf 954846693886673028) (lf 7822239234749645635624) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564861) (lf 6936777493816350752788) (lf 1564861) (lf 1564861)) (lf 1925325) (lf 1008905279020490804)) (node (node (lf 1008894837821472912) (lf 123153356161070) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249052440094493409292) (lf 8560054952304818077732) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3293461) (lf 7527109330774125920272))) (node (node (node (lf 13355835527) (lf 810740295393411100) (lf 13355835527) (lf 13355835527)) (node (lf 11879686315) (lf 6494001586253917896712) (lf 11879686315) (lf 11879686315)) (node (lf 2023623) (lf 7674728343549600366652) (lf 2023623) (lf 2023623)) (lf 3539287)) (node (node (lf 927828394321764490) (lf 8264916051025648255006) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002857884217955877012) (lf 7674701295563557027852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876131) (lf 810740302842593320)) (node (node (lf 1261021641035644936) (lf 954855488033030184) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926090784102505085681668) (lf 1044925284241702948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 663601) (lf 1008916280780783688)) (node (node (lf 99517413531813) (lf 918833288083767348) (lf 99517413531813) (lf 99517413531813)) (node (lf 1071971074416656582) (lf 8560145024297365651492) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3473695) (lf 1008889885857382424))) (node (node (node (lf 110512261177481) (lf 94566053412892) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743847) (lf 6567707499954620760076) (lf 34637770743847) (lf 34637770743847)) (lf 14564368585) (lf 3449251)) (node (node (lf 114908697059469) (lf 8264961087021922041886) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064487979) (lf 7010609502809062080526) (lf 33539064487979) (lf 33539064487979)) (lf 1908965) (lf 819749701120606252)) (node (node (lf 10671579283) (lf 8264961094718503436332) (lf 10671579283) (lf 10671579283)) (node (lf 13490512007) (lf 855780696961564720) (lf 13490512007) (lf 13490512007)) (lf 2023543) (lf 774698303697944592)) (node (node (lf 8486322021408760414342) (lf 8265069186607118663734) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436448785) (lf 8560090982201348735014) (lf 5436448785) (lf 5436448785)) (lf 3457325) (lf 756688308335345688))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527046284777389129752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 7822338323837052616762) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085573325) (lf 8781496947082539794470) (lf 123709085573325) (lf 123709085573325)) (lf 3506485)) (node (node (lf 1138699) (lf 123151745138716) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 846764700271607820) (lf 34637770711055) (lf 34637770711055)) (lf 778333) (lf 3416479)) (node (node (lf 97317584773261) (lf 7822320294045380313118) (lf 97317584773261) (lf 97317584773261)) (node (lf 94905178124558541550600218) (lf 738678309751390228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1876133) (lf 954870334929666092)) (node (node (lf 33537050976269) (lf 7822320301741961707564) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874311) (lf 1098975076840013872) (lf 57729796874311) (lf 57729796874311)) (lf 8121147509) (lf 79172890492944))) (node (node (node (lf 1089541) (lf 8264952076524132401176) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 1008918474770874444) (lf 15637815465) (lf 15637815465)) (node (lf 1745107) (lf 8560136020396645777450) (lf 1745107) (lf 1745107)) (lf 3260741)) (node (node (lf 42334217707533) (lf 900822184887795740) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 6936723446222775697420) (lf 32439284441139) (lf 32439284441139)) (lf 6241820749) (lf 107212585238552)) (node (node (lf 15944596496403) (lf 774711502937882664) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548461) (lf 8560036929110215540756) (lf 1548461) (lf 1548461)) (lf 128108474212521) (lf 837768497676632116)) (node (node (lf 855771900802187414) (lf 954863182198259758) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8560262142083443769480) (lf 6272640672762163413028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3260675) (lf 79172890640400))) (node (node (node (lf 11074183301) (lf 1008889887468552216) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 720657313366704136) (lf 33538393350187) (lf 33538393350187)) (node (lf 729159) (lf 8560145030894435418160) (lf 729159) (lf 729159)) (lf 3539279)) (node (node (lf 25840603750411) (lf 6715371534432717832222) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 7674638245168773726220) (lf 64324987297813) (lf 64324987297813)) (lf 123709823844512) (lf 810737553727979550)) (node (node (lf 2080579607) (lf 7822257249148155150376) (lf 2080579607) (lf 2080579607)) (node (lf 12819243169) (lf 8560136008302017871892) (lf 12819243169) (lf 12819243169)) (lf 128658162942124) (lf 878304194132918326)) (node (node (lf 1351843) (lf 8264961099116549947444) (lf 1351843) (lf 1351843)) (node (lf 14832738445) (lf 8560081973902582349860) (lf 14832738445) (lf 14832738445)) (lf 3490073) (lf 8265096187314162008080))) (node (node (node (lf 22541666230281) (lf 927833887449874460) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 6936768480020026228744) (lf 103915460010125) (lf 103915460010125)) (lf 6510288981) (lf 3514795)) (node (node (lf 26939175854089) (lf 6715425577628246376478) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503480342) (lf 846764700405825550) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1925315) (lf 900827139132686376)) (node (node (lf 1261056275853246472) (lf 918828887084220460) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125908377215173) (lf 846768000148668454) (lf 125908377215173) (lf 125908377215173)) (lf 16577880243) (lf 116561319755860)) (node (node (lf 8412526040113757855906) (lf 954862085102796852) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1712209) (lf 7010528451209908797478) (lf 1712209) (lf 1712209)) (lf 3260709) (lf 6862900447727854010392)))) (node (node (node (node (lf 1335429) (lf 774702706844860440) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 8265096210403906191418) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573265) (lf 6936768498711723900970) (lf 123709085573265) (lf 123709085573265)) (lf 3424567)) (node (node (lf 9597722763) (lf 900818886352863260) (lf 9597722763) (lf 9597722763)) (node (lf 26941189333009) (lf 1098966279404814348) (lf 26941189333009) (lf 26941189333009)) (lf 680011) (lf 810737552788455440)) (node (node (lf 114910844690577) (lf 918821193455861790) (lf 114910844690577) (lf 114910844690577)) (node (lf 855787295844155546) (lf 846764700808478740) (lf 855787295844155546) (lf 855787295844155546)) (lf 7047274567) (lf 94568939716652)) (node (node (lf 85837127663780156267462668) (lf 918828890037256236) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259970569) (lf 855787294031331388) (lf 57729259970569) (lf 57729259970569)) (lf 2007229) (lf 6641584550441164013584))) (node (node (node (lf 2483134469) (lf 7822239225953552613400) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 1008922872817385556) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 8560145027595900534826) (lf 1744981) (lf 1744981)) (lf 3342663)) (node (node (lf 112709673787525) (lf 102262634922012) (lf 112709673787525) (lf 112709673787525)) (node (lf 6863008549520194945170) (lf 6494019602851450667020) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101305037) (lf 10939121692)) (node (node (lf 46732801155093) (lf 92367030173736) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576082975) (lf 7010528441314304147476) (lf 34638576082975) (lf 34638576082975)) (lf 128108407095464) (lf 918841538447507508)) (node (node (lf 88521357598865) (lf 1008908577555300398) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893197963) (lf 7010510435711887654948) (lf 13893197963) (lf 13893197963)) (lf 3178761) (lf 7822230214356251344912))) (node (node (node (lf 4764803079) (lf 819741997224149020) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898317) (lf 846764700003172360) (lf 33538124898317) (lf 33538124898317)) (node (lf 974871) (lf 7231979458684443410482) (lf 974871) (lf 974871)) (lf 3473749)) (node (node (lf 43433863667727) (lf 7600815249972386922526) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170917) (lf 8560090967907697573900) (lf 12148170917) (lf 12148170917)) (lf 876645) (lf 878304192522305566)) (node (node (lf 10671562903) (lf 900812292504485928) (lf 10671562903) (lf 10671562903)) (node (lf 104466222547104) (lf 7674728321559367811092) (lf 104466222547104) (lf 104466222547104)) (lf 16040911055) (lf 1008913531129298998)) (node (node (lf 1351717) (lf 8264979113515059462196) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465414) (lf 8560090981101837107236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3440925) (lf 756688302966538264))) (node (node (node (lf 79791760605864921497911300) (lf 819749693805658140) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637904994347) (lf 7674701293364533772296) (lf 34637904994347) (lf 34637904994347)) (lf 6510288969) (lf 3482023)) (node (node (lf 44533509398537) (lf 7600869293167915466782) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482921) (lf 7010501416418004992014) (lf 1482921) (lf 1482921)) (lf 8929278100447367282850) (lf 1008913530189774888)) (node (node (lf 10268876937) (lf 6862999537914772619308) (lf 10268876937) (lf 10268876937)) (node (lf 8412634141899923931268) (lf 792727003643379754) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13724904574675183108148) (lf 123158389522528)) (node (node (lf 1368103) (lf 8264979114614571089974) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 6567833615037838524454) (lf 5436465225) (lf 5436465225)) (lf 3211559) (lf 711652312061558808)))) (node (node (node (node (lf 1335431) (lf 1008889885857529880) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 8265060189303468556360) (lf 11342766245) (lf 11342766245)) (node (lf 123709085524113) (lf 8560081977201117233194) (lf 123709085524113) (lf 123709085524113)) (lf 3391803)) (node (node (lf 10403045515) (lf 1008905279020367900) (lf 10403045515) (lf 10403045515)) (node (lf 3288703017) (lf 6567779557548658819084) (lf 3288703017) (lf 3288703017)) (lf 1810635) (lf 756694357796782104)) (node (node (lf 7674638256168252850312) (lf 954849990474891294) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064504349) (lf 1098966279941685268) (lf 33539064504349) (lf 33539064504349)) (lf 15638257831) (lf 100066497314862)) (node (node (lf 10551960982613777399830) (lf 954857687056285740) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485861384) (lf 1071960076145508412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2015470) (lf 6715389541134645952528))) (node (node (node (lf 4630814725) (lf 8264979098121896673304) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 104464342736958) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102762974726248130400632852) (lf 7010609521500759752752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3539273)) (node (node (lf 7527046280383705464964) (lf 1008918473160097820) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 7231889365801174908940) (lf 1482805) (lf 1482805)) (lf 1810637) (lf 109962102112284)) (node (node (lf 117108257235077) (lf 810740299956912168) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564859) (lf 7674638249566820237332) (lf 1564859) (lf 1564859)) (lf 16040943819) (lf 954870335466537012)) (node (node (lf 10805780625) (lf 954876376337989678) (lf 10805780625) (lf 10805780625)) (node (lf 12249052440094493458500) (lf 6936741473815424745508) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3522833) (lf 7527091316375616405520))) (node (node (node (lf 9597689991) (lf 86869471903772) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 6493992579054663139336) (lf 33538124849165) (lf 33538124849165)) (node (lf 2023641) (lf 8560145037491505184828) (lf 2023641) (lf 2023641)) (lf 3424599)) (node (node (lf 113810124955787) (lf 6641602572536254922782) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443154597) (lf 7674692288364302270476) (lf 16443154597) (lf 16443154597)) (lf 1925349) (lf 107212987891742)) (node (node (lf 10671546503) (lf 7822347321140702724136) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 801730904363253796) (lf 1663171) (lf 1663171)) (lf 909361) (lf 1008913531397734458)) (node (node (lf 88255274378863047984037892) (lf 900818889574252596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405666967755) (lf 8560136017098110894116) (lf 131405666967755) (lf 131405666967755)) (lf 3359007) (lf 837753097467166744))) (node (node (node (lf 92918464454789) (lf 927836086473162780) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 720657313635139596) (lf 61026184060967) (lf 61026184060967)) (lf 5973286937) (lf 3375481)) (node (node (lf 79724190736521) (lf 6863008537417445982238) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 6936768483318561112078) (lf 1531963) (lf 1531963)) (lf 7047258149) (lf 107213926809644)) (node (node (lf 2080612379) (lf 7527091331768779194412) (lf 2080612379) (lf 2080612379)) (node (lf 98531217785703672605851654) (lf 882798996190953514) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443547829) (lf 684626316250775568)) (node (node (lf 88859811084653856798556166) (lf 8265060179407863906358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448841) (lf 8560081975002093977638) (lf 5436448841) (lf 5436448841)) (lf 3244331) (lf 7527028270378879615000)))) (node (node (node (node (lf 1597579) (lf 7379508360984463310872) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 954873080219074632) (lf 11879653541) (lf 11879653541)) (node (lf 1008921229322158224) (lf 8560090984400371990570) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244351)) (node (node (lf 1155085) (lf 918834384642424860) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 7674584201973245181964) (lf 11879686289) (lf 11879686289)) (lf 1810525) (lf 89620398587928)) (node (node (lf 82814444134824463330082835) (lf 6715389554328785485864) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1423171020843745308) (lf 7674584206371291693076) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 8121032745) (lf 10939727918)) (node (node (lf 88521357615247) (lf 954862082686615598) (lf 88521357615247) (lf 88521357615247)) (node (lf 8560262142083443769540) (lf 1044939577892864062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 25770786912) (lf 774698308798349328))) (node (node (node (lf 13221568645) (lf 918817894920978456) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 855780692599488560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8117540287063797563540) (lf 8781496952580097933360) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3490125)) (node (node (lf 1171471) (lf 1008922871206674460) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 6567833600744187363340) (lf 29140480991253) (lf 29140480991253)) (lf 1843297) (lf 123156241842204)) (node (node (lf 954862087250813074) (lf 8264961092519480180776) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819341489) (lf 7010564470111323176980) (lf 12819341489) (lf 12819341489)) (lf 1925293) (lf 1008913530995081268)) (node (node (lf 1335331) (lf 7379517383576880857140) (lf 1335331) (lf 1335331)) (node (lf 13758980237) (lf 6567833613938326896676) (lf 13758980237) (lf 13758980237)) (lf 3375385) (lf 7822257235954015617040))) (node (node (node (lf 7305658333200028598407) (lf 819747494782369820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 6567788562548890320904) (lf 11611234469) (lf 11611234469)) (node (lf 1630359) (lf 8560226102284798001212) (lf 1630359) (lf 1630359)) (lf 3318163)) (node (node (lf 927828394321764486) (lf 774706005379743774) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1499191) (lf 8560145011103226118156) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 878300894658461736)) (node (node (lf 10330573011789929414664) (lf 1008898683561574440) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 1098968479770247204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1657385142991847472) (lf 1008918479804039244)) (node (node (lf 95119098552453) (lf 7822347327737772490804) (lf 95119098552453) (lf 95119098552453)) (node (lf 936862535504150670) (lf 9002866882067200196644) (lf 936862535504150670) (lf 936862535504150670)) (lf 3490079) (lf 83570937004056))) (node (node (node (lf 6198790635083801870468) (lf 98959536537628) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841409253391) (lf 6936642381429482881036) (lf 25841409253391) (lf 25841409253391)) (lf 14564368537) (lf 3506553)) (node (node (lf 114908697059465) (lf 819742001653530654) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576115755) (lf 7231970431693979353102) (lf 34638576115755) (lf 34638576115755)) (lf 16443580645) (lf 837764099630121004)) (node (node (lf 10671579275) (lf 819749698234925100) (lf 10671579275) (lf 10671579275)) (node (lf 13893165191) (lf 882802294725836848) (lf 13893165191) (lf 13893165191)) (lf 8121147447) (lf 79167924437008)) (node (node (lf 1035927981061849222) (lf 8265096208204882935862) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223433) (lf 7010609516003201613862) (lf 6510223433) (lf 6510223433)) (lf 3506477) (lf 774702701878804504))))))
set_option maxRecDepth 524288 in
private def p18880 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71c0f641eb838e07aa1b5c35306d50c260e58308824710b409141e7838e079a0f4c1c703d107960e381e483fb07240fe41ff839207fa11cc1cb047107ee0e481fa83f307240fc4443884e110a21fc427087d0ec61ab83b086db0d4c1b6436f86a60dba120c1cb048108ee0e5823a847f072c11f423d839608f215ac1cd05690ace0e682b2855f073415742b1839a0ac2266c1cb099932560e58c94882312042084d13829a05ca688c4a1197d343e0ca849307a117be23984b902ca335c2f74367884e15d41b34ca98b0632a2686c149197d18fe333863e8c6318c41c94d0b923e162a684c0d101a6009204bc09703093326664815c9a0f12f40a381968c6719f431945d58c461752682c3130b251e660368798835f053c0d7807b02e5180e33a8602851f0a3c681c1f116c504e623f8138886b108c21a4d01895233fe0968cbe99fb16642cd8cfb8a62216267cc4570b3133de189818a99eb0dd41ca4cb9895632e2679c5db19e3183c17341398af204e2677c14702c133b63cb80a512ed319e25e833118cd33ae242807b0232045c04780bb008a01041d08caf88be05ca328c6350b89190633386508b6f188c2db45b38b8616ca224c6890c81059e0e58cae82bb059c224815c892b1254245818a8bcb108c23581310ada12a421b443d884e17921b3c367087933a62368ce88273109c25a81388baf24742eb4cc7998e0582670c56b0b2533760bc83170256062a65cc0a50311249e09884a90ada32e2492c4a9025a051c65f492189320c3248fcc830cf124762c283390b31185e34386168c171a24305491b8906131a462c157011e009232ac6890caa114242cc5810b0613ba3f8c5930a62140c2a346458cde19122ebc91f10b2248466e88c519c224940dc87f1124e11e40a58177097a24740b085bf0d12175c63383311235248e0348164923b04ac096891d1246337e1928cb38af232ca66ec927036a1674492492190b2247c66e88c5097a05dc0a58cdf08ca3384492848308f61fc4491812d0952058465f85bf0ad61a242eb84b118ce336c196892099d304b40b04cdf99c2337a673c57f18d5339619b8323069d337666e8ce388ae335266ec33b19ba33862ce892699b333642cc4cdf8d0a249266ec925098e1264220c59908c2069a182c2a7060904e609c844099b70c8c2c94cd988c231b619a8c6c8bc3188c2f0460f8cfa183a66bc6650b8719f42e14cd586761662669c149065a334a660c4b902f613043308689028e0cbc6604cc39986175a669c473097205ec04281968ad30cf4587442b885615a2668c4270881333e213843c999b04841574ccb82c233260c58cc78b9a170232fc177028e197c0cb408598ee0582041c08300120212662c4b10b2532e62118cb899871a243304cc18bae065a0d2c17f01a2069265fc46d084632fa309c6230c25039607281888c970e5c318c64b0d0e18c2326c67d0c9932fe21b8161197b192c34385c09977192c34385d8997310dc326867d0b9e062a654c5110b2d177e33385de8b9b1a1c2e646858962131a32fc18b0beb175c34485ca8bdf11cc26045ed82fe069a0ebc03703ad17962598365087d0b4e1698565004613ba2e4c0410175171e33385c6899b14d4654409b8136127211ac535047502f62818592817302e400580bc83ef17242f2405180a209fc0e085ed03ee133426881d50cbe08d22f6c1c10bda17bc34186850bc617d40ea84cf046932de22b85968c3b19ac30e4235811a09fc11a4cb5813208f2659c4b50b2532c625a80908cbf17cc2f142d3839a0b4c2b282b28acf159c2cc46298cbe18a2657c5350479189e27e8626995b02ec1e3c3bf078e1272655c21903f90df61be80249953024c130823e994f179433a861b0639329623e84628ce713f4295443b809210ea300c4b70b2516862d080068b9319d430d437186a60f141b845ad8d0618022d4c5ad0b9115be2b781330b5219ca338c35306e1189e288852a86c70d441b1856f0c4e19ac3384267838e010c13381e49947142c0e382d703cd327e0e38c9e9943011c64e44d9838e136264fc50703cd17c60e3804b0a1a07aa2d2c5a50be132760e3850703d9326e08e82a88b7b0d4c025850d06dd16a62d485bc8be71a0c2f94c99838e012c28681e8992f19d42f24c958a76027411f44d9855e0ac400684d903d91316256847b0989324e0e1805104fe07da2d8c5b109ff1a242eb40df8a2213fa06ec0dd0026037a648c7b3105201a44eb4c8f924e14844c44c899912151a646c53106ae0efc277854f0761322e04c8535048114b629688cb0a3e242231ac66f0c69234e240841709891fa63f4851d0fdd14be475851d11e914b6290851d11a5135629784d50a59296e105820314b5322620383ad07bd321e29c855097e72fcc13f827518252fce5f9827117d1321663a81ad075305fc01243a3875211541d1443b86a610ec28483708a6f14dc24e4c838d0e192a640c4a50312130463fc5cd0d0e198a63ec3ab077131ee1bc83ad080a0f7a208c411095e130a63cc539048131de2eb86890b7d0c160bc831706090c26184809b047d31d60aa817d035913fe27f852898e714f4638c54109dd31be29f854309dd31b60c081a698d70a9c1724c698e861d0427747238af215d4392872309dd11162118445090e10da633c14b032d024604880950939) (ReplayFast.packedGroup 6 0xe140b185bf0b5219543408382870b0e141c786550cee162a34ec14b02921fba34dc46b08f2210a289c4a7086d118e28a851308c51a0e1fb864a8cff1a0c33f847108f211d441e468388ce11b4234883c8cff21142398a2e83ef07040fb831e8cbf141c32f466d8c26194a32fc26903d919761ad84348c7b051c47f460184c2059a2e3c6410c0d168e30885c702c10636095816082bf17340c6414399861df209fc143001a04fa033c0670f3100c633f803102be202c2d1891d12f5168e25881b511b6051c0dd879b0b46261c23b8069096206d446d87050e0e157c4c08c8118ee347a2d1c17709021044261898b081612ac0528d371321157e19b8d4719b514f61a2834b0fe216642c9853d0a0621620afc0310cfe24740af40e5828e05dc236812d09521a0c21b86490ca613fc2ea80e50329057e0da815f0fc205dc401814b03761dc425884a9101e11ac2bf85a3100a14742af88010bca15b448f8d3c8abf100434e869b0962108c19285930ad615cc2bb86010c9219b4219835b100e31cc2c185970a921ffc149855e8c0312f40a584ff0892195468b81950cbe0dcc19480bf101219742cd45a382ee120420884c3100e102c0528d371011057e09684b1095206d40af88d90292237c65f856b0ada164c19288d682bf11b409684b1095206ec0bb81470c02168c0af897500d21a0c2b58593062633222d1c14702ee04b425485a30cd5180609684a90f2e168e65f85a30b81161e2b58cbe82bf051c0bb84810986057c20581890b0e25e22d1c56b0b9a32aa2c3c0c30c790d460cb8cbb086d057e67684af0822130c4ba83e7080e01a44bc837502bd00c60188d51132900c648e8d3f0cfe00c408fc80d0b3a203a018c031036604b42548345069602244be89990f3a05243358cbf0b8a15ac2b685990b6a164c4b88461093212dc17781ad131a175c05f83fd0536019c07940898b3a25fc3cf81490806335a018c1bd01c6350409684a908460d141a58161197e16fc2e085c30ad613fc2e68c830cca10d41a8860111ba266425e8177032a161c2b6818b03121954044803100a6047c68f897c823f1c244c1831d19b6248430d82a5023e168a300c4c10b3a0fe4300898e8f2f19ac3cb4d59852603ca6abc2f90639354e65e83d499af058466b877c8acb140c2b2857a9a97024c11e487186ae1272425c0cf03290e0e1c1858a8efb1284260467f9a9606ec0da877d10961f4443c846d096221f46a9887300d2147433f891d10dd19fe2bf8c810b7e171c27f867f1a3e162c4388d558ad6336a6a9c4b108221fc61a2834b0fe2166a6a8c59d132d353e19880c10335353619781989a9721ec2ce887c8a4b149429384ee9a9316ac0034d478a0633f26a2c5030af5350e06181949a8305240a387970366236269fcd3f101611cc4ca4d3f88da119c406462b8c5617aa2a7c54f0a9a13ba69ec57f0b1534ee23085989a730c4c6704d3787fa0eac0618d35832a1764699c621077534be2cb85990a920ca469783d49a6305dc0cb4d2f8c8e17840cc4d219a420652696c08f0165124624883ba9a5705dc0c5436d808a0db21e7c375079d34a602d81fe8cbf0dd432f4d2781f20f7a692ccc30981348e21b8c830cc61302690c44d07a1347e196817b1a2d34762588d0e9a3717340c44d1980d20572325c35b094e192c21a415f828e030c0af8c898b86322268ac3750186345464446838d0610da68ac6330729343e24084c69a0b051c23c83ab018606542ed85dd0c76170c322816107a60f44092844b19a215ac2a9858a8cbf030c32f4cc18b32165c194854903360f4c65ec6450bb932ae682818a9937114431a8394991b14e411e4c898bb6190c32f453790b2165a1d8c53707b60ec2640c14902c92c460a381770329296e27f81948c7b17d40ca43b786b610d41db863d0c9d1c8e0f7822a8c63129c1ad863108691a2e23d86848d130d6c58845098a120dba343c4b1099119d6255812d0ce91a0e65e815e8cfb12b423d84c28a1b012c28681ec879f0eac1e7467b894a345233ac35b0cdf10d432985a919d119ae0a48ce88ccf12a468a86650b8633a201fc03b007e10fa32fc4bb1a1d19762a68c888cb714c42a344f9897a197a1b1c4f906c5025604a8c8c897312e464046598ae21c8a311c47319810b4e0e682d283af13ec0eb4235839608d221cc1c919550ab61048a5a838b071464d4199897a0662155c1c505550aa60e282ac8463071415441c3838608c211bc1c3046d08ce0e1823286bf0d441af436186a20d821aec35106b907562118438838307040ea41db8382076a1e8c4bb07a110de21184368867108c219419d897a06720cac4bd0329066e25e819a87ab12ec1ea43cf89760f3a1e9c4bb07a507660e081d88c13188c30445b98cce16e22e9c6670ba5168e33a85a28c7b19bc31e45fd8cde17f22dac66f0b6918b633e862c8c7719f433d46058cfa181208fc687023d1886343863a8c2b1a2430a45ab8c4216aa315c6210c55195e335868a86ef1a0c1bb45a18d061682228c65908a118be32e84508c5b195c22845b98cb611421bbc62d06ed16ae3178376823f16e408f40078b56001a2d3c5a7000d168e2d180069a2f052c0cbc4bd032d345623984c1897213021b3c4b506cd06be24281ae999b07346664cb5839632d2645c1cb191531e60e58c7883db)) (q (ReplayFast.packedGroup 6 0x1664191858105621224095859d0fc22c320aeccc719b90226044815d05e6037c244415d85d60bbc179880d01be0224227834d0256057418b859d122a283c0d981d50b32166c0c0830f0f8e12dc2308583190e26e451181ad07b20a4c1fe8b3689c30f6420e415d888a167427040ed87560f4a075c4a501da057407780eb098231fc0c840ed894a17042e185cd0cca0644076867a89c304ac48a89ff036605243e381610b8217340ea849f096e06440528a2289131674421444f8112037c40682f305de0d3c14e848902562c3c18d859d1329022617980df088a2034175857b089e0d3c14e82a10111113e177880d0ada12a4098834d081e113c55784e103a915ee17980df101a0bbc244834d0ada12a409881d50b3215f455784e18b1a156c59d44898b3a1fb422081d48113179432985a90cd604c4587831b011225f2243c979123e347a228c14b1a9e2042225c149028e239a06fc2ef01be0d2c1a284b103a9103e2548cbe86db052431e41d58b3216046a2859282eb05d4460812f0fbd05d609581311089037e17582ef05e605d40ea80df114a2a4c4608899025e11b41b68787082a18dc45c88b3094e1a1c207838311790db60a488c1113204bc236844b116601a40b185bf0b82112464184370a26127c24488b909920f9c20388bd06ea0f44061836c8897230444c812f0da10db6449885681bf0bac17782f302ea075454980df06da3474236812d095210dc32985a91a1a27cc68c87ba86db0bac17782f3101a05d40ea80df15260a84236812d095210dc32985a919de0db444988fe86db18dc20a846d025a12a421b86530b5233bc0a4816300c2224c487890906b60fdc1b6838387ee0e0a1b6c913081e04641b68b4e81bf2a4c17582ef05e620340ba81d513ce04ac22587c905422c5c58584b11a1e156c2ab8b1301be2c52225c9e7025612c46878a1f00d21cd4523855b044a2c2a20ac4af13210f5e096846d02ee02120eac8450fbe075435286a7131507564148833152620e41538317026212a416586070c8210dc232868482eb203417982ef05d611440ea844b082a121c235856d026217943248c8309fe19e444984b10d0a1324687845308ae26342cc85970652140c298857b09c2154420383d706d612740ba86891a7a345c3f4468990561a244164487906a05e425886850992343c22b83e7107616644498597067a0d0c3f585490b262054243840f0f361dd428e8bb2891b103c2644487905e20ec420881502960dd419888da8897075417982eb0faa112c0a588930f99112e17981d505d61f5422887db0ada11ac225851d1a3a1f62225c8930f9a15fc2c586770c1620243eb8415866e2c1a0eaca930d960bac0ea88a1029215fc22884790962131c6878457116214742c586770c161aec35e85990abe0ca467388aa83ab0bac177880d08a21b2c23c812f03aa15f4225857f096216642648d0f067a0d0c1f3889d0b261e6c440851d16720a4c3188783082a227a0eac2eb0d9611442b6812f1126213c23c84b1098e343c22b86b7090e12340ea86d2909f05240a3884e8da7214444e85990d730ca404246b7825e15b423c8437155e192428e860b10a2227435c86b70abe16640a388a70652339a368cd0f093e32fa365c8930d961144095880d05de23e41c08b490da21b4c28e84b10d0a115c2af859912020cf418b8a950b252d260bb847908a204ac5a448f98d961144095847911f205dc5a4ccef0b7e13fc6838329160f33e434248f99a3a241a365c451025611e440682ef05d615b42f286530b52224c677866b02561b3436584b10d0a157c687845711ee23e42cc83170a3a0cf45a48a958f362d1a449c4b119c6131a220c49906761102447c46b02ba291c2e0822919062c1c58947738c6616241c94735962608a452346378902132e20b84ca88a31cd4235842305e60bbc17584b10992343c1f3877311161f4c447857f02921474228878100d22734449840711220d6c1cb86370b5232024e6c4bb06ea326a228c3e708461054207889111260d6c25d8375072618d422847738962132434284571a1e1cd440682f305de0bac4e68a95103e14742cb8599067a0d0c2c9879b102214c42818bb30af61dcc270840f0aa12ece1498b82952b1a1422b84b102922a52583c589086d2abe2358d0b086d2a5609684a90b320cf42c38592939b206c4df812d0a3a166419e85930f362c4a412c4a9029233fa39ac2ef104a273439a8737131712c42af489582ee341a412c2ef05e6209417589c51316225423c857f0c76162c549c56b09621a1422b898d8b260cf42cc489585de0bcc41288950bb605e44c64991882a13224c6c68508ae166466a83291a0e23c24c5c2ef0a3a34744e9498188f201a464049798296202248fc5df0c21236e06788d99aa6067241ecb0f05722c1a406c2f305de04fa404c32d19cd02160a580851a2d171e2e382ca8fc3283c15389fe8f3b1e7440487e1181e095c5574809848a094c1288ab28fc3092c1268ac08f3b1e745e08a95049e2eca3cec79d152609545db479d8492091c54c479b89fa14a4270857a8f333104565824f18311c26023850b03d91a6e1968b8a8d0327fc2b689c6888b11c434d41d5884607543248653190619542d4867902c60e2c2c543b7828e02146834385809219c21c1c3ab076d0756211844503aa) (ReplayFast.packedGroup 6 0xea21e4c32b19b2273a0d2c0430cbd037e04480df05e60bbc0d288290b3a209a19ac32303660cd41a741a58112037c17783c9112e037c04482ef0792279409684a905d6271c0a482f313d211140d283590cdd10d666a859b0a62141442c41a585de0f2406f808913ca04b425482eb138e05244f482f3088a10d44ed866b197e19d42df85c113aa1734310848911e6069424987b0891313fc0bb8c67134106960d9848900fa0a8417780df01120bac4e3880d134212e411181a508c233520d2cc6d139e0cac0d2811701aa27841f5833b169506960d2873f0e760cec0aa81ab01a603f402680248973268422c8c6d139e0cac19d8b4c89130bbc06f80890b1227a222cc45908be0e9221ac2ef0792037c04489e5025a12a417589c70292161c39f873b096e26342c1858118e50f26044880d05de0bac239859d1392279c0a484a1113204b467485c10b86320c33284350efa0d641f3855d07f2100c1f983ff13ba1ecc4f189d7096e0a8463d83ad161603e41e4417d86ee16bc03741758292170c307816505ce01843914115822a20f415f82bb16b104565868b89058a2d5a044c1150b3a022446081150112203417982ef05d605d445287df029212244578cd310ae12e445288af19a6215c153833b02aa0abc59f832b111105560be8155034d12e62508467036605843c385c30cca100c260448985e61f7c17588a5029212842338cbf02c215ac2e18cdb0cca12dc260840f87f222e21dac2a71209045604480df022a230a0c4c32d029625e40bd86110bbe0672097c15518d9045604480df05e61f7404480df101a0bcc17782eb022a062445f856d025e0c8c451885502920cd40c08cbf061a127c2b28cda831322fc222856d025e0624194833b11fa240c0a485a319cd06260978599114622b42c08149054e0ac465f8b0d093e0d2c0ea411581be022417581151146121c456411581be022445f812f028e15b465f849f0d821afc2af40d18bca19b44bc4089822a034404480df05e60bbc175844502ee06241da88430bca192427f8c67102d0ed60a581770256058404285c10662320c2f289b8831320c44ff8681028e04ac20741158b3a0346044817705e60bac0ba80d1094a04544198a01028e11cc0ae81611a2227c42e085c30ad6336c2e68c830cca12dc0c484350cf60ed44fc411585e602240c9869d01a212940ba8177101a04542448473010a058419485c10972173467b448985e6022406884a502ea05dc4228467091217640c885cd190620fc0c58437096e34e2244c2f309110456179808901a205d40bb82ef06960d1408a884503aa12dc41f81910913319c40c419188ce12942ec84ff0b9a320c3308189086a0ed4260411581be02240c982f3037a0d141a5834d0d3a0344252817502ee11cc0428161066216fc2e085c309fe173433281950316062433d80bf0636027c1f3803102260884135853f0a86072c2cc872110b10346179808901be0bac5018847145e0f5c19889bc8113037c40682f305de0bac044817509120c4c1a58349067a034448c8a03145e12a419383231332284c153811505920c8c19385990b3611842c08531034e0ac41848b31048a2caa08ac1790ed61dbc30385d3031e02a42cc859b144e160c2c080eb8a6231c2068c489067a0d241a580d105e602240ba880d05d611cc1898b0b01d60c9c19181150f7615ec3e14115822a05140a4836d0bda25fc4f889ab047208bc5844115961611cc252815d02c226142e085c30b9a19940c8867b013e09241f3811519162c22244c0d105e602240ba80df05d6122448c891706da11cc0ae8ce9081e24142e1856b0cca336c33d84b707f2243a244c0d105e602240ba80df101a12240a485c7069a06cc31e8473031a170c332867b0c821574599464181a2037c04482f302ea12242e381b30c7a0524239818d0b86199433d831b00620fe420185450f8918f60a48a2f0f9612a4674840f0b8215ac2e6862119ba284c66d84b7144e124e052818909260ff41dd45c78912203406f808905e605d4068833b09720d3c14e899906362c3a25cc14908e6063458785c3063619941a7867b053a0a84201879e89130bac40680df01120bcc0ba80d10676280c500846709120c6c4bf829d069e06cc3dd844f0a8a27e2244cb0f069a06cc59980eb0f75034617980890fde0cec0688489069634ec0d5448985de0bcc06f8847108a05d4244883f089e1ddc0d982a1069d122625b81d4889f119c25483fb014a130425c8663092634ca068c2f3101a0bac41980df02ea113c0d982a101a20d3c40c83270646203c41c8239045e0cac597444f817e2114423846709521ddc20184c10cd216dc40c829301e20294051883f0a8a203a044c2f301be11141758089089e0cec19b8489122a240447d857b82920572244c4a90bca194c2d485d519ba19ac47b444f86760cdc3f587e50fce0b2e2b685e502620c5c15385c681130bcc06f880d05de0bac044831306960d24227856d0bca04c4329860905961224672859d10620a9c41b448981120bac17782f3101a037c1a5844f0bca194c2d4866b01120c4c17582ef05e6203406f834b0692113c098856d0bca194c30482cd1906198c2ea85a909521114244877d111e2c2c0c883e700c203bc129809f02320c9c3cb448991fa336466e89ee82bb04ac252815c889f))) (q (q (ReplayFast.packedGroup 6 0xa4c5be400788fa0e0451c8a370f62052439e8739085e23cc0608d4f15d2176c06e85c30c1e18b41e5816102ca0b9c1728055024a047403281f5087a0ddc2d585bb000e04cc04380a101b22a2400480b4809f009c17981bd05de009c3d8829305de0bcc06f802700520d341a5804f13d2209c3d880af13aa01e41b4847d0e7e1cec0298379074a149c66a859b0a9a2162029c00b00121ec44f080db018a2be2027c7b1104e27a4027805300fa2754057c069052614745348229188d01f644b87b1084e10144ed8293014a2b0c05a817f075e0112029c9e100a602bc06d801500f902be00d807d8276107c03b841c80a71ec4062829315f1013e3d8873f0e76013c63a813b00a6278406280af1605014e63a8053035a321424d837f07bd014e22f815707be0ebc012404f833e014c027859a80a7225c3d889e100a6006c047813b015e31545a5818715b9014e4f088970f62209c06d801500ae04ec02980af18aa29bc0c38add00d201f405a40af87da0fc44ed807d93aa01de23e843c80a72d2c59a80ef1491013e21383db008b12d424e402985de009c3d882eb138e037c2138331065623cc4e7818100520d341a5830d061e166c66a889708c216040d682b30132005400680db07b20f6c24e84b30526276c05a83fd014a2b1a014c2ef05d6271c19883c911e5009e17582ef138e1cfc39d8027009e00a419888f303661112014c04f008a009c15082ef05e6209c17589c7029227a42bf84790e7a1cfc39d80df085e080403b844516fa28dc51c88f300520b9c5b48611042e087410d85df0b722d6c5cf8a510336014c01584f703b2143c1c580cf0b5617aa014c27704ea2e84574819b01fa03fc1ec85dd151229444f0864500520d8c1d583d280ef05241a581b30212040444b88f302ee021468b807d0bb6183c17382750225013e01382a105de0bcc41382eb138e05244f4857f08f2037c194833d068a0cec4798337139e347c2ed863b0b86183c0b282e705ca01840f784b50b26140c2b5858b0a36156c1158b7b03da0bf412f8b6e808b0bbc027804500df0cec4794045809e0ca403b804505420bbc4f482eb138e15fc179882708f2037c0378117044208a40ba85db112a225a037c329138e052423c80bf0336176c31d85c302c204944e3857f096a156c2c5856b0849013e03b802705d60bbc4e3873f0e7611144798331008a0bbc179882705d6271c0a489e90afe11e402781610b7e13fc305819b04ea0b9a027c2ef05e6209c17589c713d211e42bf82a1008a01dc06f8897147228dc5ce80e302921cfc39d820102ee049c0948d170bb6170c307862d02ca0b9c1728373009e0e24030827704da2754037811702322e845ba847d074e16bc0478c790a7214942d682f70ac20aa203bc04505de0bcc41382eb138e05244f4857f08f20d2c1a281b3112e23cc1988177010a345c2ed860f05ce09d4057818700ee03e42ae8b02815f157462a40778aba2b72022c2a105de0bcc41389e908f20bac4e3804500ee0d2c0d9889711e60cc40bb8085068a01f65618187186d01de08c80771701011601382eb05de271c39f873b008a0ca4198832b11e6273c0d9812f18da23140d44045804e0a8407182ef05e6209c17589c713d215fc23c873d01be08040228345146a28cc5c08077022e2934047807d13aa11f40578373009e0e9c1d0821d04460d945b18b5513b607d401583eb02f902be05f81490e7e1cec316862f0bb616a4309819b02c20b944798125054a034c0d181a10246009203ec381071a0e445bf8b830a020f141b74077946628d40a4857f08f20184114807d19022e0c4ea85bf070e1952022c0e302921cf439c8a3d188a2df451f81b3020603e444b88f314d22be40bb80cb018e021468b8129024e176c2d0862d0b5e0e24037402785420bbc179882705d6271c0a489e90afe11e439e8739004e02bc1a583450366225c47984bd066205dc0428d17024e176c2e1860f02ca0b9c0f981f500ee28f461b862d030e2b0c07c804502122be46218c45019e031c1c68d4880ef0bbc179882705d6271c0a489e90afe02bc0d988f30662225c0bb8d170bb6183c1738479010a0d141a5827704da09d41b080770202044e53a818715f901de057834b068a0bbc44b82eb138e06cc479833105e6209c4f4847902ee02140a4857f1a2e176c30782e704da09dc13a836107260b94152863b00ee0a8408983a903be05d428d8c8b0b1624846aa43a9851a25c21c9cab5030e30821b0c00b01f202b45828c8d15e902be03b802705420bbc179882705d6271c4f480df085e08041c98043015a01144b880af051a29345c08b5516fe0e3427d83610c560762057c0ad015e011402084b9083211f41d444b992e227a420689d50a3a0a345c184fd0a8e137c2944393801600240a4857f08f2044408c80bf072623cc0708331081a066c4ea85db0a3a18ec2e1858b02c215ac0928493896a10964c6845719a10e4e08880bf0232009c0a4857f08f210bc06a89e106c60eac1e986430b860584092839308fa0da4220843e872712ec0a4857f08f227542498375067a18b41e48a3686c712ec1f389db082627542a5851d06ea0f54321863b0c6618b42c58393084a0d8a249c33b069d12260208045087d0f4e1f3854b07a511160aa8d0903510ea625a843e835305540d581a902ae) (ReplayFast.packedGroup 6 0x34a07fc24d04922efa077c70b0b3a1c3a06ac3490b22163c193832508ae0d4c667814101de03fc04380d481ff1bec35980a30d2103be54b8abf15a22b3c53e82450b120b1c4b940e38a620f1c059818501b7031c0d540758042008c42c406b88c2115c2e480b9017601d40b94041869e0c9419380df193e166c2988ce50b3211842f6823f035605540358041156230341298bb481a71cfc39d885880d705541a7858f064e0c9406a806b001e1c1438780d30d55035600887070e221ab4069c1410ada04c45a0406b81be0d3c19385d70b3211840d584570d0a166c29885830afa117421a885909fa031c270839f00d621ec4cc89950ada12a409880cb8a3e2aba035c06b0b3a265c098887c818f03542a8406b8b3a265c4c789890f3e119c290806b0d0502262b68aae810f0d2411685910b1e0c9c19284570082021c2498ccf078a1722020c349064e0c940448041049a092464f8bbe808302241a48325018e2afc1338bbf0b1e30d41638b3100820502063c325123a0bd4193824508c2115c29880cb0a0e150454b85c9018e02e2065c46108ae079c54b80af028234b4063c0f702e502be007801110b1021e0578ab1157e09140438a96815f02bc1268249010e2efa057cc0d04a62ed4043c507009607b203bc60d0c2e0c0a037c4ab0152063a030c5191a51015609d802506a610fa027c04f000e0bbc17980550b3a20a202ac055009e001c17780610b3a23d2030c2eb05de037c027800700ee052423982f300c20cec03787b308062264252867b0bde198c3328c910c42170c23e8161024a10f44ee80a508fa10f44ee84b5087e0d641de406f85d60bbc027800700ee0a840d9806f069e002c19a8327010b25cc4d189d104720cac03c407d8aea14146674079845e2dd203bc59d139101ce19d844480df1d0c3a084448097011c025843e80c7138c273855080ab0154030c04f0b3a001a02ac2ef009e001c179882905d6272402a8063024a018468384ff0cc2226417782f31052013c00380df0cf60ffc1fc89d700ee2772032c30b061a060c11e406185de0bac03089c880c711cc04280618662268a02ac2ef02ee2262027c0df05e60bbc17584ad08f601840da81bb0cfa013c41489c9113223d41b687b302ee018c208840b00aa27744f18359018610fc0ca812500c9018e3d988f51052275c648847702ca16fc27f8d4f134501560bb83e70822102c4ee89e3014a12ac1d583b90186296c31c404f81be01840da8345095a11ec1778063024a10fc1a9804f0d8e014a027c0df095a11ec0318125087e0d4c030834500aa0bbc027817b02ee0284039888c809f037c256847b00c60494668856b087e0d641a980610cfa06ec0da82f305de0bac03c857f010e013c3e984510bb2176c310863b00de207c23a851d0b1501be1f384110816208403e8822809f19f41f384ad08f6049421f8359037633441a981b500f2021c0a5806f068a02bc063840b0e62013a063c3450e56013a057c67d07ce12b423d8125087e0d4c68283c1068a1cb402940a1839a072c1858726810f1a3c1a2804f8b3214f42b8804e80fb02942558c7c80f3206c3d4844b0cfa0f9c23d84ad00de26fc208840b138234144e1406f88f2147403481650ca20e5a031c0df00c219f40dd81b505e60bbc175806f1036222c47387a90896018c0bb85bf0b8213fc2e681951972030c4e08407138501be33e83e7037606d4037878b109a1f8c0a4847900c617042e285cd0c6a01e465c88ed0822101c475852f11de01a467a40798d8e1b24426817911d201ce256855e80df12b4037817b02ee1ac4359855f111901be33e81bb068a12b403786910d1e014a037c14b0afe01bc0ca80c31a9e347c43f845100c617042e68cb9133a101c4e587310e66157a037c5db0b86018c2ee86450bb217342ed84bd07ce1f4c65c88210822101c40f882308ea030c1ba862d091e0f42032c5d9014a12ac68d406388f20582030c68b01bd00a6667802919a101561a584c6800f0bbc00389a080a7166429e8581009f160c63740498ace0ac2014c0490275009e24c830e800f0bbc01387b10526001c1a1834501be0bbc02789d508fa009c179882705d6271c0a489e90afe11e401486770b7e05840b2812500c2014c28d858b0ad612d466840538f62014c5c2833b11e6030457280dd06f20f641d340538aa62e0a014c00705de009c3d882f3104e0bac4e381490051013e00382ef004e1ec4179882705d6271c0a489e908f201a464085bf005313fc6a7806e800f0bbc01387b105e6209c17589c7029227a42bf84790052013c51b8a39000e27540348c8114a216fc112821b045219545be8b69173e0dd413b8275070e27845d08ae907b22e72003c04f00520bbc01387b105e6209c17589c713d215fc23c873f0e76037c003805303522ba40d5836900f21164528822701ce2df2029c04f05de037c179882705d6271c4f484790afe009c014800702aa1cfc39d805314a2089410d807900e62df45b4802504da02645ba40538052013c17780270f6201545b4821900a5015617782f3104e009c3d8806300ca013c06f82eb138e27a423c857f0052001c0aa847d070228e451b81490e7a10bc0fa8055076610f41b2812502762e6c0b0800900160d742df80db0c4a19541e5837680ab225c3d889db014a2a2405c829d00a7)) (q (ReplayFast.packedGroup 6 0x90c0c180410b3215f448e812f03560a840ab831b057a0aec45580cb10c104be48e859b00820a94121818300de12d42588061022612dc0c581d10b32037c12181a304860bd41a6812f03eb2a141258a8083a30d3c06f82f502da07420c5c18b0636029e3c280a7115107460e881f30636067a0f9c7ab052a24ca0e8ca7b0576055a030c4b5054a090c0c180410b32247403081ab0226090c2cd81a3048605fc3ce4061896e0a9412181830082166c48e81a300c2044c0e841ef84860bfc569824d02fe2f4a0e8c1d103de0a9c0f98ab303ea1e0c053889e83eb02a405187b683e70bfc1178ad3110202a44d241ef83a207bc17f822f15a621fc054899c83df308455981ef0152028c3d641ef90fe0cac44541d1862a0be418c82fd0f0222440538ab480c3166c12182a50306068c258806f008216642c1857d123a0a840fd8061054e0744195822f02be2f9c18c81f110b907462ce89a082bf0cac1178c2080c312dc030888b1336270418c80a902bd018625884b5093e0c540e8822f00c2077e2c68c2a83a324a44d3851f0ada2abc098888082bf08bc6108ab317ca03ec1438af280df0a941218183008224740af89c90ea227c43a98315035205f424f84b5096212dc0bc8a01140627e409884670152113c03787bb0b9e17440d5864d0bfa0a2c21b89ab058208bc12c415f854a090c0c180410b32160c48e815f054e1d643ad88af063606a425a84b1096e28440ae8a0b026202a422787c303560a844a581fb136207440f88bad154e010c0f241ab869e06dc06f82f4835301042cc84570b36075403e8cfa830701042cd830d0616060c646415f854a01043a1874102be24842af415f9132090c02085990b06166c48e89d10632057c0d181a90f66028c0898ab305fe2b4a089c0410b32116c22b80b9096e044c0ea41a9854224dc4d181fb03e20cac1178be682bf274418c834f02be013c17a415f93a205e40d881b7037205843d9815d1a3e028c252815f0bb1067e2ce88ac8317223405187aa82ff14c428380af03d900a622b84b500fa00a2020c34b0081049e25287530ea2119c098818b0b9a198c26083f901d627e203ec4b500f900a6014801f024d05d62ce893e80d71674451806b0fc102162ce874e80f316743a6406b8bca04c43298609059901862ce8680808301040bf80850b32115c3428323064e166c48e8061034616744f780791351018648e859908ae1a14042804102fe0c8c19384610b3616740d189ef13520cbc47e81ab00c205d2020c19f009e067c0bf80850082166422b868506460c9c19285830b3624740fd81a300d60b840d4858f17da16243398bea80d7166c1938323034624742cc858303f6067c0bf83250b02116c5b481df06920bd4608812f1772080c12986df0dba2ad42c880eb012201aa0efc325064602142cc84570d0a05fc0d4c59d134208bc4e741a38a7208ea0d0c32d188d067e02082a702fe166422b868506460c9c192891d033e06844a4834905ea0744097829716a906860cf8041054e16642cd832308ae1a143ab8755064a0bcc06f8531005312d442c85750051067e2ce808482ff02142cc84570d0a0c8c193817f0245066e1068ba882ff0214193891d0b32115c342859b064a01040438349054e15f4230804f05ea04bc2eb817f11ae0cb468f814b16fa2d6c2ed820319e105fe15381ab00c225840b2c32b03e22da2042c04106460c9c192891d010a26144bf82a712e502161a4891d0b3616642308325064e0c8c0208165010a05fc4d881ab00c20a340cd408582fe17b4153808483372df41708b6282ff27c42f681ab047201844d58175845e2dd45b0827306922dba0b2c91d064a0c8c020859908ae1a140ae832702c205940ba417d913222bc15388a482eb058418982f502ea013c0a582a7115e20e42528177025611cc66541759066272445289f106da04ca0b2c34905e604bc0be816513a205d44a5417d939225040bac29703a22d520b2c2a7065a24dc14b8b7c82c323d41da88fe82bb27a450982a7140501062cc8323064e116c2cd8041192a14e418485910939055e2ce89ce80ef05ec4bc832d00ed05560a4813388e60572097c46108ae079401e804702e504a6094826f04fa2fba094cc3304da2fea093c457015e01d442c801900a9045e38b86af0e321c6c34f84710af5044e0488489016504062ce89a881ff16744f740878b3a25f2020c91d064a0c8c020804916e100a622b8028808316442c7859b0a620c942cc845700820bcc06f80298052333c282807480830d242c8891d064a0c8c02483270b32160c2c0845b0b36327c043801d003e02440758040810f0c941938c9f123a0bd41a4832300921664043806b0083010407f8a97048a2afa020c3270b3614c42a384fd064a327c1a4859908ae1a1448e83230092175c080804112e616744b840418b1e16442cc8457064e166c29885470a0a333c1a48685123a0c9419180490626010406a8113022e048e2ce8982822f0c04196897b10de11ac49341138b3a2372080cc33179a084462840d5930a25fc34d88de81a70ec424e4087864a0c9c64f85910b3614c419185990b06116c2a0852b00ea021c0c2849d075a1542043c59b0b32118422d8583064e0c8c2988541015e01d407184570d0a247419280490b0206ac06380d501d603bc0438c690b3a) (q (ReplayFast.packedGroup 6 0x8dc1198005011a08c42a883d9012e2bba0b6cbd3175a059617f815f85c2055e3a2874718dd04ee0e481fd003231ba08ec4d309a20bf418e861b0c32180c2d285f305520aac00281c30aa207ec1ec8097175e2bbc0f88c92812f0b841418aea806b0bbc16b8243056e025c01a84d302762f5417e831d0c36180c154811d05b22c7a09dc4d3099e090c0018c5d18aa00dc17f81db0bc616b40fd82ab05c2300a001c4d3099e0bf418e861b192e180c0ed80030551025e6328c5f17c200dc27d81db024e329a045c2f9063a13dc01b80758c36325c0ed403585ae090c15b808b053a09940fd82b705b20d345ce82ff00ea17dc2fc8c970c3a0c745a28c5d17aa00d427a81da8117037c045855b1889022e17f808b063a18642f9823304de09f40fd8bf48117156c61d402d80c20a9402085990b06160404b802d18dd01d611b8233011609f4555402d80c201d416b806100ea077448e85990b0600640fe81e3096e12d40f0867100820a9449084b1056e098c12f82690ce60b5409d812702ae00b417f82f9181e2f94170820b0dc500b6279802d17fe30dc5a18c53041610c4375402d8ac60bf455a8c2d165e061c016811d086215ba0abc15718620bf462d415785fe0be4615413b8eb601e62ce875680eb12d403082a50082166c2cc85310b1a150c057807500f1045e00f885881a7119c6914097896a16340e38021001e01e616e82f1027901861528041123a025c258892100c201e43a0859d0e7501e603c82a70eb201ae2ce875480c3025c25a80df00d601041528097124216642c1891d0ce6034c0938117054e018418b817d0a3e217a030c13b01a6010403585990b0619cc0938117054e025c0308581123a055c2c4858d18b504ee069804100d616642c18673024e045c15380610b02247417f82f90276055e3a98c6f12fd04ee02080970b12077a093c12705fe0be4613412798ae0bf461741178b32160c0308581022e25cc3a18c6e822f025c258818281a701041528097124212c408b818b01a5045e02082a5012e248425b84b1096a018448e815d02fa27444c2817f053e06aa069c5990b0601041528097124212c425a849f00c216042be8117024e2abc0cf813101a504be0d881a6824f15b44b7872918dd045e2ce8a0e80d701041528097124212dc25884b50b32160c2c0859b123a05941a781ab01be0bd40d8816d0ce6057c09381a100d60a9c0fd812f05762d341708b2680d70a9449084b7096212d408b81570276073c15d82c300d50686093818b0a3e0a9c49e893b10be1e4410b893e824f05740b0817d02ee05fc1538317024e28020bfca0b0f86085c508415f82fe057c06981830f6627740ae816113ce0ff468f814388ce050a0c1c51f034105fe33981830f6605844e489d102fe24da0c1c1830343167449a41838b3a273c3d888f3138e05fe14d81a082cb010415280971242166c12e81a282bf272428f893082af04ec15d82bf17ad04ee5a682f9168d045e3da889b13da27ac10b89ee81a7055c4e84097854a01042cc84570b3607542988097039606a41a9843f019609740c181a2819701042cc834f02da00a204bc2a500820c2c2cc859b0a62115c0ea807d00ea164c2c1845b123a025c0d480290032007c1ab81d1093a06140d8834f05e610e406580d3054e02143a940d383ce1d6a065c5830cb21ca438a81650dbd025e04b85990b360104298845703aa01f4057859300c2160c48e801d038e032c32c86f90e820284358868f0a8a02d4396826b014a0a7433986dd0e26147c1958ade81970a94020830b0b32115c030891d0196151408b81d101a5045e02081d50b32115c2cd853100fa01d4057813b087e247403082a50616032c0e3801d002e025c2c1845d016a0dbc135829d0ce601fc2a883a70816034e069807980f21d42069c2a703ce1d62065c6fd054e1bfa04bc2a500820c2c2cc859b0a62115c0ea807d00ea02bc22d891d00de0a7c2a2834f036e06ec0d9802902760bd40e4801d038e013c0c280d3012e031e08b871e812f025c15d82b916362c641378b1c812f025c15f8bd3175a09cc5e0409795c22d0c13c8b3280df16642cd80410a62115c0ea807d00ea160c22e845b012d018615280410b32160c22e845b08ae166c121818300c2075403e853100ea01bc04bc5470aa210241d6849d07be031c04b40a784860d3c3ce81b301220614656406f8b32166c02080a704860184152818308ae05fc08980cb03de0884610879d00de24740af81a903922f94170822500f1057e2cc859b0082029c1218061054a060c22b817f0226032c110879d00de24740af8085044b0d34342415f854e057c38a42218b3614c40e5823f003e06a2065c24305f20bf4065825703462ad2065c24303462ee2053c06f054a090c0c180610b361664020845703aa01f429880a70b0615442ce80cb03e7101c26141e78b3a032a0e8c1b90d09032e3aa87570351029e29882430a8d018615282430306010448e84b5096e018406581d1022608841a780df05ea05b40538ac114fe07cc15f82c315322b6c28581e6814f029c05480a30f7908860e884b50437037c12182a2842f04c422741d18196018425884b500de0a941218183008216642c1891d03560a840fd8673025e062e28f859d129104be6028c5705c203fa065c061096212d424f806f054a) (ReplayFast.packedGroup 6 0x25c5cc40fb81f6095c5a88b5d16b62b8c5258287041a24bc2c48b5e81f72a3c5408a8315122a345398097840e01e6143806b8b1224ba030c0fb0aa1014614f81b7006100165e682fb1769000e2cd85310b3221642cc845700fa160c48e80df03f500062cc891d00a2001400180410b360a940008531011900d628f8bf680070a94020830b0b3616642c18001006a115c001875b09b614c42a38551096e07cc03c4003854a0104185859b0b32160c0288673000214c40198035012e000c0308cb308ba24740358593092e12c425b82f10aa2048c045834d088204ec08e89b1142222bc48289f1021620e209dc9451272251c43089490fe6049e1fc81490ccd048e05c82a30f39047624b808b01f6147c6028beb049e2ab2085c33107ad03ee07d810b07bd022e1a7879d0212349a035c2a500820c2c2cd85990b060004298803500c2115c2bb858d10b21d642a3855103e601aa028c2ef00c100d62cd85310006000403080410b32160c48e82f7023a00d4045805105de07f208ec2f70b3614c4001804100c232cc00082b7054a16642c1891d0aee141c16e804f05e202bc0fe8051047e002c00d813c815f002400a813c812f166c29880030082018400082a50b32160c48e808d012e014417781fa812f0a94020859b000214c4030808d061616642c18581023a26142a385770b2612c4091405180a22f9c17c8be4800b160c0fd400380c216642c1813b00c20bbc2cc80010b3614c4019800305c20a940208457123a0014046834d06161a1404b812701fd025e17080af05fe0be45db820700a705d44a0400580060b8448e800500a6025c057c0af1271025e2cc859b0002000c298803300820be404b8117840e082c5e0405380c20bc40208cb3054a2474186830b124206040e58052815f147c4f8409780820d3c00182e1000216642c185810b36247437086e3128203ac3f884b102e900160208061000232cc01682f10b32166c298803300060b84152891d000a2f1c61e825704962b2460b84cd03960c34490818100a7164c2af86cd0ad61d2c35089250d6900160208061000232cc016834f0b32166c298803300060b8415b82a504e600145eb82f904aa091c1998aa1177a187c2668603124207142c982d916410016020891d0406094412282530dc21b8c6138ad900a624842664003800600142cd85310002018415280410b32160c0468097015e045a07fc0ff13e1025e27e8507012d00162cd85310082018400082b7054a02340ab84fd0a0e14140028c2e82af16642cd8531054a0104185800100c2160c2c08547023a049c09dc2ef0ce5047637f870101d5045e177867303d2025e6178bdd0496315a045c1cb0a72045c11f402d869e0bc40184003800600042cc859b0a62022c01682a10066175c103834d16b5022e2cd8041054a00040018531011a022c2cc802d054200cc5e98bb9049e2a6c085855917b500b60018001005a0182046c0650345022e0018041069a2dd41258b8e80eb146c00c801106a61bcc03f83a50a3a1b9a01ec185093900d600b801910b100b617782a2800716640008061056e010402782f10b3614c401985830b022474001802c8067141c05781e8805b01041a780350bae00cc3f8858d10d6162401640338ab62f0c61b855904ae31141e18ac28007000c106820b006a29a401e802f8a0e07a2001c531054a175c0018593096e24842a38507005a156c61b85890632252a016cc4918b609445ef40038a6215ac2bb85790a8e000c07586970dd2209437040038dd61b8c34c82e31a01000603082b7008216642c185810afa166c48e8243005a164c29885430a8a15ac2bc80af0ce20b5c17786730002072c12e826118de0bc416c8003005e0b841718033006a1bac34c8d010d5100d6103820b178500ce6238b4d17ba315c6318adf040613ec0c381f6805f1b8c3a587530e921a8428f84a7155e04b435a4003923a16642c08583008200b403082ef027619cc2c982d70a8615142bc859b0a6202bc3388243056e000c6048c0b180a2ec401b84fb00ea355a001c041005a164c030800104ba0b642cc85830b02098448e82ef02760b5c12182b70006156c5d440038006179c30e802f063e355c5548187164900be2ad8bf0800713dc0ed81c1006600bc1088a7a800324742cc85810b060104016806105de04ec339859305ae150c2a285790b3614c4057867104860adc000800317d62f9c5f28ba701162fa2001c2a50616164c12182b7000600d45dc8c2109ee081c0fb82d9165e0e4c132855b182100d6170815705f22edc10386e10dc631ba001c2a5061630bc093815e80030a94020830b123a16642c08583005a0184177813b0ce6164c16b85430a8a15e42cd8531015e19c412182b7000600d400081650ab200160028bdc80031564000405185fa0bfc5ff4001981630140008bb080070a94185813b0a62090c04b8003024e055c00282e118160004602400598ae318c000c4fb0001000e27b8001011a178c2f985ad00060bfc5ff820700a22bf41ec85508007000c26982ab055200140e1855107b20474170820700a22bf208ecbff05062bc2046c4f703b6070401b82071801000e11b8233011a15441ec8afd04fa2bc2000c2fd063a000c30d8619192e17cc0ed8001046d025e09d8531048605b417e831d023a186c30c86030be6))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0441287648057151402080050006164c00884db00560b5c0f6402b8a8a0104002800306ae166422d849d0b2600442738023003e136c2c184610b362474015803305a60c2c071403780c201d45c64033816606cc0c282d3061500ae0208005000616642c984e709b600042c1891d00560b4c08740318ea61a9c3b386c30d3a3402015c00500060d5c2cc845b093a01042c984e709b6160c48e82d3000a000c3888023003e01042cc8457061600ac2ce870c80571a140da8184800b0004020859908ae073426e800f038e072c274802b000a00cc018810f006e151c07783c1098500de25a84b70ce100c6007801d078a02da002c1cb038e003c00e8041006200ec01885990b060a743398004806300ac0e58041039a0c2c0e3800f09ba000448e829f069e09ac0db81bb06e232cc17a804f018e072c0e481cd025230745f18273181900ae0e581c70392137400080410b32160c22e8457005600cc14f826b069e06ec0818109074214a41158031001a1bc42ce86ec8067072c02081cd061600cc01b82ef01de12c403740378e1e000402085990b0619cc2eb851f006100ce0e58041039a0c2c27481c70042003c00e84dd000216642c1845b08c2166c08780330a8e029c08380e28067003c00e84b7017500ae2cc8583006619cc01981cb0082073427481c7037e137400085990b060804032802b021e01ac5e68c4f006e13ec0eb85e90c52151c1d9835f070214a2035c0410396073418586ff123a1bf419586f48067072c02081cd0616071c000800500ca00cc5e78c4d18a2307c12582fb0dfd01960e581c7001e0074020829d007709ac2a280b4806713a426e85470396071c0e68001008200ac087870f0a3a1c0c208859d0e1500ae007801d0165001602080010062156c02080010396073418581c7039200cc0158bb517962f345d5827d000a1c62019c1cb00820734185891d0dc21b9401986f1039a00042cc8457186616741a686850dd900ce19586d8805700c40e5800f0392073400b820701d62f8c5fd8bf900fe0bec178816f00560282018c1cb039a0c2c0e48bfd189a314460f82fb04fa1c62016c51f10c5006e28e8862801b0034108820b042a2952006c0fb0426081c52e4003808233f42a084d70b3616642c08583001a023406f867300660d3c001845d08c2247401885030b26125c24c84b118de14142a8801b05e200b403281b30116025c0d1823d007619fc186801300160264168808100d601e406b858901aa036c07dc19b14ad036e12b82071549035e5e48257159503564358955128225744a787fd0d3a19d203ccc4115ee2fc461b8589050e045c497406b81aa01ac129821102162a9c569807915b501ae5768a59175a2f4c5ec8287042a01aa06ac25104aa2a4454e8a431546082c1c78589129d01960de8123035a035c11e401b8082037c1a7859908ba115c48e81ab05ea006c0b883a4803701042cc85810b362474089801b015e01940d1879c8067160c2c0853118de00ca018c08d001a16642c18581006231bc020859b123a00ec06a802d0356044a06ac0d5184e2f5c1228c3c81ab03541238251177903565e3824b182d00ee29c8d4a80630234020800d069e16642c1858100760bc4637803101aa2f5c56c82531879035606a8ac904a22a8206ac25704aa2f1a046c041096a32cc0d4403b8082000c00085990b0616042cd891d035214c4637801b12422f3c6268acf0346095c01d400d8b32160c2c08c6f001901462ce88a2809321ac2ce886880570b14591400d8092000c67e802b0b32115c03e804109fa135c00085830b0211842cd891d054201442eb80db001a06a400d8921011a035428f803b983e2ff46268c5105f609f44b2401b85660ac400d823d004d00362cd859908c2160c26b845700fa014406d80410aa20a842eb84fd0002160422e891d0aee0bc42c984970a0e141404b80af001a009c65a83df021a03ea006c5d700760ad400a800d010203ee5298b6d040a2d72057c5d70a3e323a01dc5d701aa0b74057803b01d62f442c48bce81d703ac109820714bd03ae5fe820514d900ee01d808080c32d5c5b282071719012667e859908ae01f408e402b99fa135c00180410b32160c2c0845d0b36090c07585030b26125c0158061017100ae02085030b26135c27e859908ae01f428380fb004e000448e802b0092043e087813b1836095c558413b84960934566410f976a2f2c1278a96812f117422b809680570104281859309ae13f42cc845700fa141c28280fb004e12c424f849909e2160c22e84610b36247406f81650aa200ac04bc40d073d00ae15b815707ce0f64087810d035a0bc4015813b0496025a09dca81049e2d62015cb530276057c0158c2704ae2aea015c02b0a59057e6158257157904ee5328257148900ae0158213027607642f386570b12167c49786230ff9055e0af815702da05d412b8559184d05d62ac8aba82db15645de415f82be05b4127824b0ab22a820b6c16d0ab22f5a0b6c24d0ab22b620afc15f17aa093456b41658b32115c03e821a82bf093c1258a9e82af309455c8257177503ee0208593092e090c2cc85830b0211742cd891d011a32d411e85510036024c1ef82b301f6047606f82a281f70bbc087810d01f6025a085cb0115e22b8457f82070b1210c44ae409796ce2e3c5ac8ae7172a) (ReplayFast.packedGroup 6 0x75609683b6825704ac01b87fe825721b40bb84710256075c1db4037810223540ad886d006e25a409c896103b2259424381d483b3020446a886d006e25a425a86f70dea157a01bc91d006e258a0ebc329000107560ea8962806f052c0eb846b00020ca401b82f112c1075e0bb856b0ada2584050832512d6075c4b1814b00020ca42c98075096e0fe44b341d782b6075617687fe83a304b427c401d802e007406c40ed87d603b206dc46901b501c62428070813b14ec04e41cf825209aa0e6c42910e1071604184d50019070e1e183bf07b9070619c8812837f030404241b182f606c20dac4a30c4506ce1d580c31a4106c60608d4c834f0eac0d341ad99a2110c23e85bc835732a40bf41a9887e142466841378a3a2e8a070c11102321034070404d890a04dc02641a78222046405f83e707a1068e0bb812b076d02c620980b08343052c1988c6703e233ca0ccc1630ca233d202bc3ef06ea033c197854b11b1009602b8024830f061c0cc417186b605c40cf40b5891202d2026c369007e1224025804c833f0fa41e740b1816204620c6c417098905c60b8818c8337147c4a1418d88d6129c21940e386f210340714181890206020c5c35506f9061e2d880f0830716142cb41818816130a0bfc4fd0a5105f61f580cf01d905d61f580cf033a32f407641718c8a193a0b6c4dd09ca14aa0b2c05701b1057e282836a82af32a43394143808e07aa09ec39b09a904ee04780d8826b118c339409d813a0902097c1c7039609aa094c50703d5048e0a38d42823b142c0f5408b86f2022a089c337069d043e19b859a821b0f841f283790841042e117830681db152c07641098012002c06c40f58b6603d2016c48b0921006e01685230035041e2138cb081f702ac056802481df11fc09a8d1281d72b2c2188a7a80bf054402f40e5987231042188b3280f31154657406380f601e403140e3874e0e84280867080e30544038817281b7129c32e4077854e01da06bc14903190356234864a81a711a4318402987e600a2065c4a101a5031e0a58d4e8167129469540a784ba08d2046c14f011901ae23d806a8143120c0e84099836a224a04bc2db0e11024e23e8366811b06c4636408b884e3292042c0691ab101e627184db0a55004623d84ad199d00360068011055a2ec41078a6280c70d4c1aa8485074900f62ea818e806f12a40314011801a29ac5e3820517ed001e2778007006e004427783251966000419d8337065224743a987670eb61b5c0a5803d02f601d201ec3570852008c00f83f90ec212dc01e4011806e13bc003807900220d5c2148023003e247400082b3066e0cec0c2849d096a050436184b7096a127c48e800106760cdc194808b010a1d9a045c7290d921c9439b872f02f2345c23383f91a4902160988b0d010a0af42b440858b1a2c5a03cc4ef0046007c00c8079036e06c463486d70d2a247436180010ea60acc19b83410eb61c8406c8317054e030457d407980f2020619d800080f331a436b86a7123a1b0c00084730ea604ac0bb86b880eb050c0cb4063826205dc1a8403789de1dbc003c01f0b3a000419d83370daa090438e803700ea001a01bc59d00021c7400c891d03fe0cec36a835706aa018c00380bf01820f7c3498409081a1d7c3ae834300020cdc38e833b06a60d5c2148023003e2fcc1ad8765096a00f2003c59d00020cec36a891d010a052c19b875702f60ca40ce85db0c1e06242bf871d000e0b9c0f8803680eb0d5c1aa80bf019e0f943b1406f895611dc096838280d712b421f406589061a12030c009002602da02dc0930c010106021802e807705ec68340338a3207ea018c05b03f100ae233877c804f0fe4013402987d60fbc50b402787e60ffc50a4005888e11342608cc3032d000e28f851d1299000601484b501be001400183530b32115c22e859b0b0619cc01484b709b6139c2a380410032007c1ab84b10056118424c812f0aa200cc14f80d907be10841d28023123a160412e8027056a098c0fe800102e20bc40b78031022a1d0a018c4b100c200c2019c34f036e05c4019402b805600a425a8005000612dc25880190b32160c48e834d01be07f4339803b0b3a1d3c377871d0a3e015614881f117ed00ee3a986a70ece1d8436181270edd00ae01484b5000a000c0118011027a163425b84e709b601042cc8581123a0d3c06f82f50a8e09741318027056a0b72014c0290056001400183570b32116c24e835309ce008c00f84db0032000402085830b02115c48e803b03aa0acc21f80cb0a8e0a7412e826303fa19cc185818503622e2c5b2806116e209f436d403b85e200a201bc6f3006316743774029805601042c9800500060d5c2cc845b093a00442738023003e136c00c80010b06160422e8457123a00c415a802903aa151c16b82ef03fa19cc0c2803b053e0d3401b403b869e06cc05a824104d500ce06c83a508420f7a014c005000616642738041196600a2018c00500060044011801f003201042cc8457006232cc02a403180820754002800306ae166422d849d030200ac2c9856b09ce136c0008583123a151c16b82ef0ce600c400c81fd0ad6139c26d82d3061609741a7803b03761674019403b8022006403f803b001a03ac5e7403b8d1a1bac36286a901ca1a62015c0050006139c00f8545047a00aa019c74f0d46)) (q (ReplayFast.packedGroup 6 0x6ec31b4101828e05dc425400789ce13ac27684e309b6001c17b8100823306ec345411383761052011c081004503ee6128c1504a22eea04bc4bf01f501ae2588022802301ac04b801080af05ec02b411182f6048a085cd251a6104062588099004503ee27584ed09b6139c271800681ab051c06a40e9862e0c14098849481c329641048bac81b7052463540d78c720eea00ac0c307e20dd40a38c89002902160a380c1010a0672007c4af001d035623b80691a2902fe0bb80c1017d02ce0bb80b30bea065a042c5b10109031e25180c681a312940bb8d2518cd03363b98642817f0a4c0528186815f2fc457b827f181d021e0bb846d03a9019e23980d6806f021c03380bf0bae00dc28f8998810f167448e897f006e01d405f85d70ab60004044896d0686340a01bc91d00ce021c05f85d7000202041a1803702ae022402a4087810e25fa044c1fb0066160c2cb408385222e0a039c33d0001008e00f8023030a0732036c57f0111019e03a891d017e175c34580d109621a140508d0f099211941f3806712fe265c4078989029204b403681630b82320c06d898f080e02bc0cc899280cf01d42588d0f01420344345891d017e175c03385230b1225d44c388251009019e05f891d01420bd403a868508ae12c42648d0f019a01cc345880b017e175c20a80310106019a066c075096213241f380bf123a028417a8d0f0d0a03442eb80e1100625d406a806d12ee105401880cc81c30c94342845701c20ecc03940e18afe12a4070812d155e038e2b58cc481c31a1425884c9017e00c405085d7100e10543b88b0705360d0c5c140d580da04b406a408982620222033c06714a5034603a891d017e028443e85d70962343c439852309920f9c342868b10f211ac211886f0afe1f440a4806d139a21dc0658407010600c443a815f06b629c2044c4a9011103360418a52819706ec24640c98952074205fc001009e0bcc17580b1068a0d0c08f8ce5010202fc4cc898506da04cc43e40bf810216744be88dd090e260a058c0df068a1a2a056c1d901b901fe02382d503c9016602c816b00fd02ae0558b5304ae2dca055c24f049a2d6204fc2d7043e327a046c37507e20f5203dc50b028501c60388079866e000203ac345000101ce1928cc50b2e15dc32d407180e21efc06f82e90f2a1f243dc857f01021e340bd81a10f4501c648e807101021e32038c7b90f7e1ebc24387c880c705e418c810a807f00fc0d4405f81d20f343d0403d96f6080c5b340138026002c03f40318732135200ac4771245003e0dc891a8013112427f81770365001600281b7053e0c84089400585e200140db800f0c6e002404088f280130bc40078005036e0a7c03d80b100be00240568637139e225c0bc89db05da271c24280e313c2052c19681751341003e179800f00c600240568031036e18dc176800500be01ec14f80b1002a289c4fb88b7121a28240688a22802b06dc31b8009015a0bc402f800f05e6018c03881410236049414f807b0162001404f8015090a038c176803d1232280c3b48a2d0eda284c0ae8a2f118605ec2538317031e172c2e784ff0c0a076c2cf82c9019a032432b81d30b4d00f60db8637024a027c01e891513fe22fc507817b12f212ac18b818f0ba6184201ec1b700f60a7c05880ad024a00f2038c07b090a01c40b9814d01f500f62b6846b0a26320c33c8649089206dc31b807b090a038c28f8d3d11fa27f40be8100806306dc0394015890a06dc17882f30996256c4a9895f10d224d44a484a70262179418b8179007a194a004c2f305da0bc4002829f036e01ec0888119017e105c1938015001201ec0db829f05e20bcc1768111064e12140ab8129006201e41d285f10019005614f81b700f6044409481ae801323444af893f126a06244a4400580be037c007805f036e01ec14f80b100c600240a2814f029a054407d8119081a00542ce8327011a001448b8153029a053c17888f502d23394098890502c20abc18b8b3c800b04641f38111017e05dc0ca834f0bba0ca4322800500ea28940d38a2a811b215c45c88bd19ca0004457832903ba222200ac4a10946129445a4009890a01ec0db8015001205cc14f80ad008e002c193853f04d606dc03d80e1011a090200ac543036e0bc403d848502e6017c14f80b1070a00541bd83a508c610b40a04015836e0bb4178807b090a05cc02f8141002a07f4090842d03d60a7c0588385024a018c0078c6f0a5604d41d183a507ce1174215856b0b3a032c4ae40938b3a21aa007c05f036e01ec14f80b1090a1374272800f00420bcc33882f1012605040b9409380f614ac22c405f80f60a7c02f82f3036e063404981c70392139426e86ed0a560032049c05f038e072427284dd00f60a7c179852b001a1674378405f80be0bcc031405f836e01ec077829f016204e405680ab01f6062c03882f3012612d402f843b064e164a0eec17b02e904e603d81b7053e044404984b5009a04e419382f303d609ac6728c8a826b04d4006405f80f612141d083a501fa14ac28b805e83b705ec0a5832d0339050e16d8142825304a4645826a8253011c094403792d625b401b88d483b30f741f0837f01b102162008084818f0fec69280c682570eac1f680c3095602940bb8d34806f04ac436817708e225841928001065200dc65987ff12d2) (ReplayFast.packedGroup 6 0x540304025925a1674497400f817e03ac04e803d017e03ac04e803900b202a404e816d0ce604f406b8515001e00945188a3b14820f8c02f40d78ce613541ce8462819f02ac54340bf82ae033a01ec103007a2d62046c0a501f20232007cc3b001e300a054c0a917e2045c61e409d817e02745f840158a86005204fc345013d02be2c28088813f027c5bd40a5814a02ba05fc09d017e2f0206ac03b0011033e1a680ce8067247401940d38f4e16743d240cf96b22d9c1038b94811b02345b340cd819e0334603827d1851033e6108c5905022ffa066c289050a2f92028c0511149030e1118156817f081453340b5923a0bd2054c0a90406082c5eb40a9975a084460240a5814a2bcc1368af0814b09c40a4409f95ce039c527409d81c2083c1018a60805300a450d83f71441026e29a809d01360902048ca77151610c4547404b8096073a034c42700d102365cb828116e501de0b880cd033d01c6131809e80d3024405a404b809609aa008c50d0021018e0bb81791209015e1ba83e901a500ee5878b9108622e62016cb631706083452640158a7e14da007c20317a900260078009014201da007c079010200240508057002a01c40078123005a0ff405080f11372247400089a7065200ea02bc0a10119005600480a1002a00b60b98914802b035400781230012015c48e801507f2167450080d1005a11bc4cb8005143d005600781230012015c0008329123a028451789ff029605d45148015005a265419380df05e2256c04489e503e20c5c00284d500063012016c0a9063208bc146825b0bf617fc30a863f005a018a00ac009036e003c0918015000a0d0c0a2405780020ca448e80a11372269c1fc803b8296025c23889ba802b0fe41fb8a1c8013005404c800900ae00ec0388015096200243ed8853028e003c091817b123a00041948885031205d40c088ba8077005425880090fb6214c0a381bb0c6e032c45888bb0076015e03c88aa8077015c442400980f2005404c80d5002a12c4004803b106a240450680c3030201c45028121135900ee00480150962003c091803b0fd62104065807101e2205201dc00901aa00540618071001e048c05284b1123a0004194810d03020ff401d8917120e23ec470806913020a4c07a403b807631dc05f818b136626044d340c38962032c4888a2b123a27ec4db857f034203ca004c015001e048c1d58009106a24040a383eb025601c40dd868508ae330406789ac801303540078123001204443f54009801e048c061807107da02941d584ab01ae0fb4224800901da2382061c0d5002a06ec342846508ae18dc1e5800f024624740008141065204042a4819f0c86191c31d860f0bc200ec06189170afe036c28e816b0b160c940714111923a0004417832902662052086c911017e26da080c9071366051c0ba40f381be255a06ac17702f2240200ac07900290316086841c818723ec4d3810113f5005603b8015011b058c507407782d222fa00ac01502de003c0918081000205cc194806b87f204e200ac91d145e27fc2bf8179010224544dc81a10319003e03c83b302ba005400788bf145e003c5078081123a151448a89ff006e26e418c822f00ee0bc44f2401580f2030c2088075082a01c425784c708ae1324203801507ce01ac04640159076020400a87ea811b2304458851d01020352035c0c300ea01ac25784c9080e131c232841500e2104404081411222241c470854900d20314046406b80ea030c20a8071095e132420384c708ae10440bb806b01e6061a035ca0500d62862061c0790766057445f8075141e151401b89b9063201cc117817c80d7030c08883f50bba16d4035818f8a8a00da00ac187002a03cc0bb87da830f22ec4208121136d03ce061837507e234ba046c40106ea023432186470c6616dc1ca855b01e505ae0c3816a831b037c4ad418b943e04844dd418990a62284458888502f60cb404240d58fb6214c45880d51175061e4e289d313be267c0a5805682bb05740b4417d846a2dca0b9c59d122d05760ae81230a8a00dc0be831900020bdc039823502e505f62ce89ba82e708bc1a28b7282df167442240638656018a0b5ccd511e105a62ce88c082c71674508415d8b3a01e450841238102242c03c8a0702f6289448e89f50afe26d424381a113b20bbc4a84121880203040df85b11621047609187f480f701ec2de812080f7012c03d811d0359054e66d8499062100fe23f816f007d03ee07d815d0496054a0aecbd501f6091c5e24153984a091461d415182a2054c125825116dd054e5aa824716a505465ac8b73048a2dea094c92d0252256c4688869010e1fea0a7c4b50ae2164a0a6c799029a2b6c1248c2a829b09541238abc829309d45f24045884e01120a2c40d19d5050e25a84428083010417781a4828332dc3424139828e11cc04b41358d2e153a076c0c501d904ce0a5817482532344198893e824b0d0c00041238fee0d6c3fc411f867e0002085c079047503c619780be81d709ac3ce803681b314640ff4025807210a4216808f004901ee2de807b199d007e00c801f01b102fe1fe80be814703ac562406b853201aa02fc27b00bd008e03c8022808309a40204097894a042a035c0a301e1001e03c811f0326001c04b806b0ead047e040811e8243333c16d843e823f001c03c86ce8237))) (q (q (ReplayFast.packedGroup 6 0x21a44518887052207c446181570069007648e808900ea004c14f809300a200cc2ce888880270074025802b0072004c03c805305d21e4449c80810a8a231c49480f11275014e00e804d814202d2015c01d009600ac00e84b1014200e4009854500ea00a40a0802319be1a1c687856b0aee15cc004841b104a04d201cc01d0072012e05880008073004c03c88610ef6007405087cf09620204000807510920ca442d8d0f02f60214431402b803a028416f82f4803b01e4193802b05d6013c00e8051007a03fa00ec02b053a013c00e832700f200e4026803d142611e404080010096240a026c15b0102055423981bd00420d3c025c329034500e6015804f00f200e445688c301020126243885480730074015804b009e01e401680390b3a02042a288571112031c45c40398f0e121c0408778805b1674457402b803a004c015802d05d2014a016c15b016900ae00e815b00260b7c01582f5005a337c0408128805b337c00c402b8026012200ec013003a0bbc17887fb0b3a1ff200ec07900260074193802b009e0bcc016859d007a20e2016c03d106d00ae009802b005a16743fe82ed128100b63fd82ed127d00ae03c8013003a00ac4a58327007a24da015c327002601e4015802d0b3a00f449a402d92920204238840311920344495402b8f261e3c04084870f11007602482f30fbe16743ee40138026007425882e905e208040008075011200a41a18d0f05ae0712009c02b003a01e417482f104020204000807502ae02241a18cdf00b200e40168b830026059428f8ae5123226f406087ca805700ac00e404b88e611e4461402b85d20804000807502ae0d0c044802b17062d8c103805116aa07c416b88890b122e1a013c201004d0076000834300ea0c9c1008079016a019400e804b009a00641008157000e0c5c3d889e91342147c5d9404b8a8a0c9c21384b508fe01a404d804a809b01e403a80010686080405a801d00ca247404082010112013442a859d10ad01360158b6300a207c4444848710fd00760328201123a02242a2832700c2018c00c8427096a11fc0a78069004601f40978157002a026c2a7801d009a073a031c7c113de0a3c4d740618f0a220c147889a80bb06ec1a7403985220a6c3d2402b85220a6c3bf401d883200745d28b6b04162e02013c523033500662ce80010652247403c80610032002401380390806119c01580970cc2052c27f805c804f01e403080090102009c010406180f2016202fc59d0fdd01760d889aa803301e4004808100b20064010859d007305dc0008329123a27444f881310296345c05981910636063c50540218b3a241200cc03900b224740048467097e16740138001065200840988317000e02cc08f8327029600dc3dd89ab045e0a3400c40218b3a12fc01089c90f66268c01b80d1000a0ffc4eb40278b3a247404084bf11ea05840988317000e239408f8327006e009c117828d16523334606403980b2002409f8081123a119c25f859d00ba000401c83290d3a347c04b85d907f2173430b80e90042063c4ee405d810223d43f7815511fd00e648e84a5097e00e400383170632266c40d80370c4615141fc89c080730ca4189811f064e0d2c064803700720704098828d161501661788059064a002400083290b3a020423384a500c6241441c812d112a17640c88c83141610dc25b8ce080b30bc425f8021006e0ba402c80010a8a0ca400484670102167402e869d012e0fe4043883e80bb27e4035883280b3151400480810b3a1fbc47f8127121d00f618b8006804301cc0104039903a00e4039800680730c5c18c880080670a44681400f87d2003a014c0731989009e03c8234804b0c8c0a940218632001a00cc1b7048608d45b740178b3a20e2007c35b08d20dd403b4007802e003c00380af0b2d005e0038033001f001c10c8017001e001a00bc0070a3214c40e48001123a15442ca80d90032037c0a784b50a9e140c4c6400f843a0092003c1250072003c0138029001e00042ca8081000e2474298851102fe154417980df029e022c29280170041009e31380268073003c01c802980020d1401440398a621444339817f0aa20e6c1ec840d000201e404f80df01a6109c25a809b01490086010815880532e542ad8b7a804f009c2ae85591879009e61d855b18bd00760138028801f007400780070a6a072c2cb885909fa009200ec00f021e029a007c01d001e00960128c3f0aa630f2012c5570ab63182007c0c3001d007e53f8ad508622b6a00ec00f043e003c131850703d23264023834d00e2050c06a400f804a00e4007802501d6007401e80f7045603f400f804f05de037c0c1810f0b2e053c25a845708ba0ac42c981ab074210ec08a403d801e009407580df014a001c2cb84b5020e115c24480bb007a005200fc3450b3500760128039004a03ac0408059011e042400e801f002a02da02cc5970b06160401280eb014a001c05c8c6f007b1c7c2ce871a807303ac2a283c3006e03ec2aa855d187d009600782a1001e0a7401280370b360d1c067402584ca009404780b9077e0f0c04080ac804b00941e18038804b099401280398b360d1c01c4025818a009424b80bc80732e5c2aa8b92804b151c29980c4801f003c09280eb007202340124039824a03ac0078025014a033419d801f0276007406e805d0386) (ReplayFast.packedGroup 4 0x52c1948d310bb6170c0338016800b020400180df0026046402782eb00f2001445688a30092230a002c00301be1514009811905e6013c175800500a200342ce840f10ae22e40da8888801b017c24387de800b01e401640038026000c08c800903760014006886b014212c408987fd11a6032c4aa894f00de2562006c0050026000c08c8009037601cc14f800d001e04b4258805d0226234c0658329010e026446688cb0a5a015c467400f8232002414f811b10c612c4089815f0196135400d8865001e219a006c1190376046c050811302be1fd408e84d5026d00160028013000606ec34286870062114c25882e900e60a7c03c802901120b5c04d800d020a09aa007c35b001e155c6254005809a000e00e80790102247400a80090032000c4a4893f02520bc449a82cb12bd000e00e8015003200240008329123a022403a808100260c9c14f81570006001442380871231001628f8005010e020c47140059062015440b4003853e01e417880050046000c01e89e88007000c0038317134201544e34023939e27bc509802700d9005648e808900ea1514040801d00260c9c14f8079084e12d466f814f0046026c05a8157000a11fc01f807b01de001c135800d020e061402280150dca0c5c36e40158a86025400a401d80260a7c48e8089003a)) (q (ReplayFast.packedGroup 3 0x4c64e800b0472010c00682bb1652093c53d401384863282007c2430022001c1238255048632740058043008e08e400682bb14f100360068abf048e2ac2006c255049e3032004c003193e000c01780030016059c00482cf0006328c0124009800601fc64c8ca3028601cc01b800f0016010c11c8009001a0d3401d8091049e2ddc584843116f100360a6800d01ca007c1248b2d0862308a007c003005d003600680a3048e29e42188ab6801b09541278b290862304a002c0ab03ea033a001c0750026000c06f811905e6013c175829f00f20c9c0028081001a00f44818a13106e11e40eb81a2801b00f407f8021069e) (q (ReplayFast.packedGroup 1 0x40928041000601cc1a2805b02a1002e29a800b0005001e0038003800600da005c2430215001e10f82ef01be013c175824309b2090c0088007001e) (ReplayFast.packedGroup 0 0x3a800b00e600040048079000d00060398003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18880 : (runProg 6 (evenMask 217) (s18880,get4 s18880 0) p18880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h92 h96 h118 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18880 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4953,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R Z5695 u124 124),Z989,Z989⟩,⟨(R u56 Z2068 56),Z7532,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3553⟩,⟨⟨Z191,(R (R Z5103 u78 78) u87 87),Z191,Z191⟩,⟨Z1161,(R Z6917 u16 16),Z1161,Z1161⟩,(R u107 Z2273 107),Z3864⟩,⟨⟨Z388,Z5262,Z388,Z388⟩,⟨Z1480,Z7143,Z1480,Z1480⟩,(R u113 Z2551 113),Z4328⟩,⟨⟨(R u109 Z660 109),Z5458,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1837,(R Z7337 u16 16),Z1837,Z1837⟩,(R u127 (R u107 Z3037 107) 127),(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4983,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1029 92),Z5818,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z2101 u120 120),Z7597,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3613⟩,⟨⟨Z249,(R Z5132 u78 78),Z249,Z249⟩,⟨(R u96 Z1244 96),Z6941,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u45 Z2330 45),Z4076⟩,⟨⟨(R u65 Z440 65),Z5316,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1547 96),Z7197,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u56 Z2647 56),(R (R Z4412 u87 87) u124 124)⟩,⟨⟨Z764,(R Z5516 u87 87),Z764,Z764⟩,⟨Z1885,(R Z7374 u16 16),Z1885,Z1885⟩,Z3317,(R Z4819 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5036,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1094 u87 87),Z6590,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2204,Z7658,Z2204,Z2204⟩,Z3680⟩,⟨⟨Z308,(R (R Z5180 u78 78) u124 124),Z308,Z308⟩,⟨Z1316,Z6973,Z1316,Z1316⟩,(R Z2457 u16 16),(R Z4172 u78 78)⟩,⟨⟨(R Z510 u78 78),(R Z5360 u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1654 96),Z7246,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u126 (R u118 Z2777 118) 126),(R Z4458 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5590,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u118 Z1981 118),Z7425,(R u118 Z1981 118),(R u118 Z1981 118)⟩,Z3433,Z4854⟩⟩,⟨⟨⟨Z141,(R Z5077 u78 78),Z141,Z141⟩,⟨(R u118 Z1131 118),Z6797,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u107 Z2240 107),Z7788,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3758⟩,⟨⟨(R Z352 u87 87),(R Z5229 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1371,Z7044,Z1371,Z1371⟩,(R u113 Z2512 113),Z4266⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5418 u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1755,(R Z7307 u16 16),Z1755,Z1755⟩,Z2893,(R Z4640 u124 124)⟩,⟨⟨Z926,Z5633,Z926,Z926⟩,⟨(R Z2046 u111 111),Z7474,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3467,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4959,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z5727,Z995,Z995⟩,⟨Z2079,Z7541,Z2079,Z2079⟩,Z3570⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5112 u78 78) u87 87) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1166,(R Z6924 u16 16),Z1166,Z1166⟩,(R u45 Z2299 45),Z3881⟩,⟨⟨Z394,(R Z5282 u124 124),Z394,Z394⟩,⟨Z1500,(R Z7175 u16 16),Z1500,Z1500⟩,(R u113 Z2556 113),Z4349⟩,⟨⟨(R Z693 u16 16),(R Z5478 u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1844,(R Z7344 u16 16),Z1844,Z1844⟩,(R u64 Z3063 64),Z4768⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4988 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1035 92),Z5838,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7602,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3639⟩,⟨⟨Z267,(R Z5140 u78 78),Z267,Z267⟩,⟨Z1275,Z6951,Z1275,Z1275⟩,(R u45 Z2336 45),(R Z4128 u78 78)⟩,⟨⟨Z470,(R Z5328 u87 87),Z470,Z470⟩,⟨Z1572,Z7215,Z1572,Z1572⟩,(R (R Z2675 u120 120) u124 124),Z4428⟩,⟨⟨(R Z774 u111 111),(R Z5527 u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1889,Z7399,Z1889,Z1889⟩,Z3326,Z4826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5057 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,Z6756,Z1098,Z1098⟩,⟨(R u43 Z2214 43),Z7665,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3707⟩,⟨⟨Z315,Z5197,Z315,Z315⟩,⟨(R Z1328 u28 28),Z6977,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R (R Z2485 u111 111) u128 128),Z4204⟩,⟨⟨(R u43 Z522 43),Z5368,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z7263,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,Z2787,Z4484⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5595 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1991,Z7432,Z1991,Z1991⟩,Z3439,(R Z4891 u124 124)⟩⟩,⟨⟨⟨Z159,(R Z5083 u78 78),Z159,Z159⟩,⟨(R u118 Z1140 118),Z6821,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u43 Z2244 43),Z3764⟩,⟨⟨Z363,Z5236,Z363,Z363⟩,⟨(R u96 (R u92 Z1440 92) 96),(R Z7060 u16 16),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,(R u113 Z2517 113),Z4290⟩,⟨⟨(R u92 Z594 92),(R Z5425 u87 87),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1772,(R Z7312 u16 16),Z1772,Z1772⟩,(R Z2942 u125 125),(R Z4697 u124 124)⟩,⟨⟨Z932,(R Z5644 u124 124),Z932,Z932⟩,⟨Z2050,Z7494,Z2050,Z2050⟩,Z3495,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4966 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5740 u124 124),Z1002,Z1002⟩,⟨Z2086,Z7570,Z2086,Z2086⟩,Z3578⟩,⟨⟨(R u65 Z225 65),(R Z5119 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u56 Z1208 56),Z6932,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u45 Z2309 45),Z4000⟩,⟨⟨Z400,Z5292,Z400,Z400⟩,⟨(R Z1517 u125 125),(R Z7181 u16 16),(R Z1517 u125 125),(R Z1517 u125 125)⟩,(R u113 Z2602 113),(R Z4360 u124 124)⟩,⟨⟨(R Z697 u16 16),Z5488,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1856,(R Z7363 u16 16),Z1856,Z1856⟩,(R u126 (R u118 Z3204 118) 126),Z4787⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4997,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,Z6134,Z1063,Z1063⟩,⟨Z2175,Z7610,Z2175,Z2175⟩,Z3653⟩,⟨⟨Z289,(R Z5159 u78 78),Z289,Z289⟩,⟨Z1302,Z6960,Z1302,Z1302⟩,(R u126 (R u109 Z2358 109) 126),(R Z4138 u78 78)⟩,⟨⟨Z478,Z5340,Z478,Z478⟩,⟨Z1589,Z7227,Z1589,Z1589⟩,(R u118 (R u113 Z2708 113) 118),Z4442⟩,⟨⟨(R u96 Z809 96),(R (R Z5539 u87 87) u124 124),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1939,Z7406,Z1939,Z1939⟩,Z3392,Z4833⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5064 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1106,(R Z6771 u16 16),Z1106,Z1106⟩,⟨(R u43 Z2225 43),Z7707,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3713⟩,⟨⟨Z328,Z5203,Z328,Z328⟩,⟨(R u92 Z1336 92),Z6990,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u49 Z2495 49),Z4230⟩,⟨⟨(R u107 Z547 107),Z5391,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7293 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2836 u87 87) u120 120),(R Z4502 u124 124)⟩,⟨⟨Z894,(R Z5605 u124 124),Z894,Z894⟩,⟨Z2018,Z7442,Z2018,Z2018⟩,Z3455,(R Z4906 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z5091 u78 78),Z176,Z176⟩,⟨Z1151,Z6864,Z1151,Z1151⟩,(R u43 Z2248 43),Z3847⟩,⟨⟨(R Z377 u16 16),Z5241,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 (R u92 Z1451 92) 96),Z7086,(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,Z2522,(R Z4302 u124 124)⟩,⟨⟨(R u92 Z608 92),Z5438,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1782,(R Z7321 u16 16),Z1782,Z1782⟩,(R u126 Z2978 126),Z4736⟩,⟨⟨Z941,(R Z5660 u124 124),Z941,Z941⟩,⟨Z2056,Z7503,Z2056,Z2056⟩,Z3501,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4976 u87 87) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1020 92),Z5796,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z2096 u120 120),Z7576,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3598⟩,⟨⟨(R u65 Z232 65),(R (R Z5124 u78 78) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1217 56),Z6937,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 Z2317 109),Z4060⟩,⟨⟨Z405,(R Z5304 u124 124),Z405,Z405⟩,⟨Z1527,Z7189,Z1527,Z1527⟩,(R u113 Z2614 113),(R Z4378 u87 87)⟩,⟨⟨(R Z748 u16 16),(R Z5500 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1880,(R Z7368 u16 16),Z1880,Z1880⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z4804⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5009 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1089 u87 87),(R Z6263 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2179,Z7653,Z2179,Z2179⟩,Z3671⟩,⟨⟨(R Z297 u78 78),(R (R Z5169 u78 78) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1312,Z6965,Z1312,Z1312⟩,(R u45 (R u43 Z2383 43) 45),(R Z4156 u78 78)⟩,⟨⟨Z501,Z5352,Z501,Z501⟩,⟨(R u127 (R u96 Z1605 96) 127),Z7233,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u113 Z2720 113),Z4449⟩,⟨⟨(R u96 Z822 96),(R Z5572 u87 87),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1965,Z7415,Z1965,Z1965⟩,Z3403,Z4843⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5073 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1116,Z6784,Z1116,Z1116⟩,⟨(R u107 Z2230 107),Z7773,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3721⟩,⟨⟨(R Z347 u87 87),Z5210,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1349 92),Z7004,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u113 Z2508 113),(R Z4258 u87 87)⟩,⟨⟨Z559,(R Z5400 u124 124),Z559,Z559⟩,⟨Z1731,(R Z7298 u16 16),Z1731,Z1731⟩,(R u64 (R u56 Z2857 56) 64),(R Z4542 u124 124)⟩,⟨⟨Z907,Z5626,Z907,Z907⟩,⟨Z2032,Z7459,Z2032,Z2032⟩,Z3462,(R Z4912 u78 78)⟩⟩,⟨⟨⟨Z183,(R Z5096 u78 78),Z183,Z183⟩,⟨Z1156,Z6904,Z1156,Z1156⟩,(R u43 Z2252 43),Z3859⟩,⟨⟨Z381,Z5249,Z381,Z381⟩,⟨Z1467,Z7110,Z1467,Z1467⟩,(R u49 Z2530 49),Z4318⟩,⟨⟨(R u45 Z628 45),Z5447,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1815 107),(R Z7330 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 Z2991 126),(R Z4751 u78 78)⟩,⟨⟨(R Z983 u87 87),(R Z5684 u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u56 Z2063 56),Z7513,(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3522,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4954,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R Z5699 u124 124),Z990,Z990⟩,⟨(R u56 Z2069 56),Z7533,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3557⟩,⟨⟨Z192,(R (R Z5104 u78 78) u87 87),Z192,Z192⟩,⟨Z1162,(R Z6918 u16 16),Z1162,Z1162⟩,(R u107 Z2275 107),Z3866⟩,⟨⟨Z390,Z5263,Z390,Z390⟩,⟨Z1487,Z7146,Z1487,Z1487⟩,(R u118 (R u113 Z2553 113) 118),Z4334⟩,⟨⟨(R u109 Z664 109),Z5459,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1840,(R Z7338 u16 16),Z1840,Z1840⟩,(R u127 (R u107 Z3042 107) 127),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4984,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1030 92),Z5823,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7598,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3620⟩,⟨⟨Z261,(R Z5133 u78 78),Z261,Z261⟩,⟨(R (R Z1250 u87 87) u120 120),Z6944,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,(R u45 Z2331 45),Z4104⟩,⟨⟨Z455,Z5321,Z455,Z455⟩,⟨(R u126 (R u96 Z1549 96) 126),Z7204,(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,Z2648,Z4422⟩,⟨⟨Z767,(R (R Z5518 u87 87) u124 124),Z767,Z767⟩,⟨Z1886,(R Z7378 u16 16),Z1886,Z1886⟩,Z3321,(R Z4820 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z6716,Z1095,Z1095⟩,⟨Z2206,Z7660,Z2206,Z2206⟩,Z3683⟩,⟨⟨Z309,(R (R Z5184 u78 78) u124 124),Z309,Z309⟩,⟨Z1317,Z6974,Z1317,Z1317⟩,(R (R Z2482 u111 111) u128 128),(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R Z511 u78 78),Z5364,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),Z7257,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,(R u126 (R u118 Z2778 118) 126),(R Z4460 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5591,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u118 Z1985 118),Z7426,(R u118 Z1985 118),(R u118 Z1985 118)⟩,Z3434,(R Z4856 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z5079 u78 78),Z146,Z146⟩,⟨(R u118 Z1134 118),Z6801,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7798,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3759⟩,⟨⟨Z353,(R Z5230 u87 87),Z353,Z353⟩,⟨Z1374,(R Z7053 u16 16),Z1374,Z1374⟩,(R u113 Z2513 113),Z4268⟩,⟨⟨(R Z589 u28 28),(R Z5419 u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1756,(R Z7308 u16 16),Z1756,Z1756⟩,(R u49 Z2902 49),Z4656⟩,⟨⟨Z927,(R Z5635 u124 124),Z927,Z927⟩,⟨(R Z2047 u111 111),Z7490,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z3488,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4960,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,(R Z5729 u124 124),Z996,Z996⟩,⟨Z2080,Z7547,Z2080,Z2080⟩,Z3572⟩,⟨⟨(R u1 Z200 1),(R Z5115 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,(R Z6925 u16 16),Z1201,Z1201⟩,(R u45 Z2300 45),Z3890⟩,⟨⟨Z395,Z5286,Z395,Z395⟩,⟨(R Z1514 u125 125),(R Z7176 u16 16),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u113 Z2557 113),Z4350⟩,⟨⟨(R Z694 u16 16),Z5482,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1847,(R Z7345 u16 16),Z1847,Z1847⟩,(R Z3076 u28 28),Z4771⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4993,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z5840 u124 124),Z1038,Z1038⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7603,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3641⟩,⟨⟨Z276,(R Z5142 u78 78),Z276,Z276⟩,⟨Z1276,Z6953,Z1276,Z1276⟩,(R u45 Z2338 45),(R Z4130 u78 78)⟩,⟨⟨Z471,(R Z5329 u87 87),Z471,Z471⟩,⟨Z1583,Z7216,Z1583,Z1583⟩,(R (R Z2676 u120 120) u124 124),Z4434⟩,⟨⟨(R Z775 u111 111),(R (R Z5529 u87 87) u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u45 Z1892 45),Z7400,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3327,Z4827⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5058 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1100,(R Z6764 u16 16),Z1100,Z1100⟩,⟨(R u43 Z2222 43),Z7668,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3708⟩,⟨⟨Z317,Z5199,Z317,Z317⟩,⟨(R Z1330 u28 28),Z6980,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R (R Z2486 u111 111) u128 128),Z4206⟩,⟨⟨(R u43 Z531 43),(R Z5370 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 (R u92 Z1663 92) 96),Z7266,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,(R u56 Z2797 56),Z4492⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5601,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,Z7435,Z1996,Z1996⟩,Z3451,(R Z4895 u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z5085 u78 78) u124 124),Z160,Z160⟩,⟨Z1142,Z6824,Z1142,Z1142⟩,(R u43 Z2245 43),Z3823⟩,⟨⟨Z365,Z5238,Z365,Z365⟩,⟨(R u96 (R u92 Z1444 92) 96),Z7068,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,(R u113 Z2518 113),Z4292⟩,⟨⟨(R u92 Z599 92),(R Z5426 u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1778,(R Z7314 u16 16),Z1778,Z1778⟩,Z2946,(R Z4698 u124 124)⟩,⟨⟨Z933,Z5655,Z933,Z933⟩,⟨(R u56 Z2052 56),Z7496,(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3496,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4967 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R Z5744 u124 124),Z1005,Z1005⟩,⟨Z2088,Z7571,Z2088,Z2088⟩,Z3579⟩,⟨⟨(R u65 Z226 65),(R Z5120 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1211 56),Z6933,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u45 Z2310 45),Z4032⟩,⟨⟨Z402,(R Z5295 u124 124),Z402,Z402⟩,⟨Z1519,(R Z7183 u16 16),Z1519,Z1519⟩,(R u113 Z2603 113),(R Z4370 u87 87)⟩,⟨⟨Z724,(R Z5491 u124 124),Z724,Z724⟩,⟨Z1858,(R Z7364 u16 16),Z1858,Z1858⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z4788⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4999 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z6245 u16 16),Z1064,Z1064⟩,⟨Z2176,Z7635,Z2176,Z2176⟩,Z3654⟩,⟨⟨(R Z294 u78 78),(R (R Z5162 u78 78) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1304,Z6962,Z1304,Z1304⟩,(R u109 Z2360 109),(R Z4140 u78 78)⟩,⟨⟨Z484,Z5341,Z484,Z484⟩,⟨(R (R Z1594 u32 32) u63 63),Z7229,(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,(R u118 (R u113 Z2713 113) 118),Z4444⟩,⟨⟨(R u96 Z811 96),(R Z5553 u87 87),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1943,Z7411,Z1943,Z1943⟩,Z3394,(R Z4835 u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5067 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,(R Z6774 u16 16),Z1107,Z1107⟩,⟨(R u107 Z2226 107),Z7769,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3715⟩,⟨⟨Z331,(R Z5205 u124 124),Z331,Z331⟩,⟨(R u92 Z1337 92),Z7001,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u49 Z2499 49),Z4232⟩,⟨⟨(R u107 Z548 107),Z5392,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7294 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u64 (R u56 Z2845 56) 64),(R Z4504 u124 124)⟩,⟨⟨Z897,Z5619,Z897,Z897⟩,⟨Z2020,Z7453,Z2020,Z2020⟩,Z3456,(R Z4908 u78 78)⟩⟩,⟨⟨⟨Z177,(R Z5093 u78 78),Z177,Z177⟩,⟨Z1153,(R Z6885 u16 16),Z1153,Z1153⟩,(R u43 Z2249 43),Z3848⟩,⟨⟨(R Z378 u16 16),Z5242,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 (R u92 Z1456 92) 96),Z7098,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,(R u49 Z2524 49),(R Z4304 u124 124)⟩,⟨⟨Z613,(R Z5440 u124 124),Z613,Z613⟩,⟨Z1784,(R Z7323 u16 16),Z1784,Z1784⟩,(R u126 Z2979 126),Z4738⟩,⟨⟨Z953,(R Z5677 u124 124),Z953,Z953⟩,⟨(R u56 Z2057 56),Z7505,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3517,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4979,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1023 92),Z5797,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z2098 u120 120),Z7579,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3601⟩,⟨⟨(R u65 Z237 65),(R Z5127 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u56 Z1220 56),Z6938,(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u109 Z2326 109),Z4062⟩,⟨⟨Z406,(R Z5313 u87 87),Z406,Z406⟩,⟨Z1536,Z7190,Z1536,Z1536⟩,Z2628,(R Z4402 u87 87)⟩,⟨⟨(R Z749 u16 16),(R Z5509 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,(R Z7370 u16 16),Z1882,Z1882⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z4807⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5023,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1090 u87 87),Z6458,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2201,Z7654,Z2201,Z2201⟩,Z3672⟩,⟨⟨(R Z298 u78 78),(R Z5172 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1313,Z6966,Z1313,Z1313⟩,(R u45 (R u43 Z2393 43) 45),(R Z4166 u78 78)⟩,⟨⟨(R Z506 u78 78),Z5355,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z7236,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R u113 Z2726 113),Z4450⟩,⟨⟨(R u96 Z823 96),(R (R Z5574 u87 87) u124 124),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R Z1967 u54 54),Z7417,(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z3412,(R Z4846 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5074 u78 78) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u54 54),Z6788,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u107 Z2233 107),Z7774,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3722⟩,⟨⟨(R Z349 u87 87),Z5216,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1353,Z7007,Z1353,Z1353⟩,(R u113 Z2509 113),(R Z4260 u87 87)⟩,⟨⟨Z565,Z5403,Z565,Z565⟩,⟨Z1742,(R Z7299 u16 16),Z1742,Z1742⟩,(R u64 (R u56 Z2858 56) 64),(R Z4544 u124 124)⟩,⟨⟨Z908,Z5627,Z908,Z908⟩,⟨Z2038,Z7462,Z2038,Z2038⟩,Z3463,(R Z4915 u78 78)⟩⟩,⟨⟨⟨Z185,(R Z5097 u78 78),Z185,Z185⟩,⟨Z1158,Z6905,Z1158,Z1158⟩,(R u107 Z2269 107),Z3860⟩,⟨⟨Z382,Z5252,Z382,Z382⟩,⟨Z1468,Z7119,Z1468,Z1468⟩,(R u49 Z2532 49),Z4320⟩,⟨⟨(R u45 Z634 45),Z5448,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1818 107),(R Z7334 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2996 u124 124),(R Z4752 u78 78)⟩,⟨⟨(R Z984 u87 87),Z5687,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2064,Z7514,Z2064,Z2064⟩,Z3527,Z4947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4957,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,Z5719,Z992,Z992⟩,⟨Z2076,Z7534,Z2076,Z2076⟩,Z3566⟩,⟨⟨Z193,(R (R Z5109 u78 78) u87 87),Z193,Z193⟩,⟨Z1163,(R Z6919 u16 16),Z1163,Z1163⟩,(R u107 Z2277 107),Z3868⟩,⟨⟨Z392,(R Z5265 u124 124),Z392,Z392⟩,⟨Z1489,Z7149,Z1489,Z1489⟩,(R u118 (R u113 Z2554 113) 118),Z4346⟩,⟨⟨(R Z665 u78 78),(R Z5461 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1841,(R Z7340 u16 16),Z1841,Z1841⟩,(R u127 (R u107 Z3044 107) 127),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4985,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1032 92),(R Z5825 u124 124),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7599,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3632⟩,⟨⟨Z262,(R (R Z5135 u78 78) u124 124),Z262,Z262⟩,⟨Z1254,Z6947,Z1254,Z1254⟩,(R u45 Z2333 45),(R Z4110 u124 124)⟩,⟨⟨Z459,Z5322,Z459,Z459⟩,⟨(R u126 (R u96 Z1558 96) 126),Z7207,(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,Z2664,Z4424⟩,⟨⟨(R Z772 u111 111),(R Z5524 u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1887,(R Z7383 u16 16),Z1887,Z1887⟩,Z3322,(R Z4821 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5044 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1096,Z6718,Z1096,Z1096⟩,⟨(R u43 Z2211 43),Z7661,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3684⟩,⟨⟨Z310,Z5193,Z310,Z310⟩,⟨Z1324,Z6975,Z1324,Z1324⟩,(R Z2483 u111 111),Z4192⟩,⟨⟨Z512,Z5365,Z512,Z512⟩,⟨(R u96 (R u92 Z1657 92) 96),Z7259,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,(R u126 (R u118 Z2780 118) 126),Z4470⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5592,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u118 Z1988 118),Z7428,(R u118 Z1988 118),(R u118 Z1988 118)⟩,Z3436,(R Z4880 u124 124)⟩⟩,⟨⟨⟨Z152,(R Z5080 u78 78),Z152,Z152⟩,⟨(R u118 Z1137 118),Z6809,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2242,Z7818,Z2242,Z2242⟩,Z3760⟩,⟨⟨Z354,(R (R Z5232 u87 87) u124 124),Z354,Z354⟩,⟨(R Z1383 u28 28),(R Z7056 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2514 113),Z4270⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5420 u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1768,(R Z7309 u16 16),Z1768,Z1768⟩,(R u113 Z2928 113),Z4676⟩,⟨⟨Z930,Z5638,Z930,Z930⟩,⟨(R Z2048 u111 111),Z7492,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3491,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4961,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5732,Z999,Z999⟩,⟨Z2082,Z7567,Z2082,Z2082⟩,Z3574⟩,⟨⟨(R u1 Z206 1),(R Z5116 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 Z1205 56),(R Z6927 u16 16),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u45 Z2301 45),Z3988⟩,⟨⟨Z398,Z5287,Z398,Z398⟩,⟨(R Z1515 u125 125),(R Z7177 u16 16),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u113 Z2558 113),Z4352⟩,⟨⟨(R Z695 u16 16),Z5483,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1850,(R Z7348 u16 16),Z1850,Z1850⟩,(R u126 (R u118 Z3201 118) 126),Z4778⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4994,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R Z5844 u124 124),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7605,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3642⟩,⟨⟨Z285,(R Z5143 u78 78),Z285,Z285⟩,⟨Z1279,Z6954,Z1279,Z1279⟩,(R u109 Z2356 109),(R Z4132 u78 78)⟩,⟨⟨Z472,(R Z5335 u87 87),Z472,Z472⟩,⟨Z1584,Z7218,Z1584,Z1584⟩,(R (R Z2679 u120 120) u124 124),Z4438⟩,⟨⟨(R Z776 u111 111),(R Z5536 u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u109 Z1918 109),Z7402,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3339,Z4830⟩⟩,⟨⟨⟨Z87,(R Z5060 u78 78),Z87,Z87⟩,⟨Z1101,(R Z6767 u16 16),Z1101,Z1101⟩,⟨(R u43 Z2223 43),Z7700,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3710⟩,⟨⟨Z318,Z5200,Z318,Z318⟩,⟨(R Z1333 u28 28),Z6983,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u49 Z2490 49),Z4208⟩,⟨⟨(R u107 Z542 107),Z5385,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 (R u92 Z1668 92) 96),Z7267,(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,(R u127 Z2827 127),Z4494⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2006,Z7436,Z2006,Z2006⟩,Z3452,(R Z4904 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z5088 u78 78) u87 87),Z161,Z161⟩,⟨Z1149,Z6834,Z1149,Z1149⟩,(R u43 Z2246 43),Z3826⟩,⟨⟨Z369,Z5239,Z369,Z369⟩,⟨(R u96 (R u92 Z1445 92) 96),Z7073,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,(R u113 Z2520 113),Z4294⟩,⟨⟨(R u92 Z603 92),(R (R Z5428 u87 87) u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1779,(R Z7315 u16 16),Z1779,Z1779⟩,Z2962,(R Z4699 u124 124)⟩,⟨⟨Z934,Z5657,Z934,Z934⟩,⟨Z2053,Z7499,Z2053,Z2053⟩,Z3498,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4973 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z5789,Z1008,Z1008⟩,⟨Z2090,Z7572,Z2090,Z2090⟩,Z3589⟩,⟨⟨(R u65 Z227 65),(R Z5121 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1213,Z6934,Z1213,Z1213⟩,(R u45 Z2311 45),(R Z4040 u124 124)⟩,⟨⟨Z403,Z5298,Z403,Z403⟩,⟨Z1524,(R Z7185 u16 16),Z1524,Z1524⟩,(R u113 Z2604 113),(R Z4372 u87 87)⟩,⟨⟨(R Z746 u16 16),Z5494,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1862,(R Z7365 u16 16),Z1862,Z1862⟩,(R u127 Z3255 127),Z4793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5006,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z6247 u16 16),Z1065,Z1065⟩,⟨Z2177,Z7641,Z2177,Z2177⟩,Z3656⟩,⟨⟨(R Z295 u78 78),(R Z5166 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1306,Z6963,Z1306,Z1306⟩,(R u126 (R u109 Z2361 109) 126),(R Z4144 u78 78)⟩,⟨⟨Z489,Z5347,Z489,Z489⟩,⟨(R u96 Z1601 96),Z7230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u118 (R u113 Z2714 113) 118),Z4446⟩,⟨⟨(R u96 Z813 96),(R Z5560 u87 87),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1956,Z7412,Z1956,Z1956⟩,Z3395,Z4838⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5068 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1109,Z6779,Z1109,Z1109⟩,⟨(R u107 Z2228 107),Z7770,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3716⟩,⟨⟨Z335,(R Z5208 u87 87),Z335,Z335⟩,⟨(R u92 Z1347 92),Z7002,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u113 Z2506 113),Z4236⟩,⟨⟨(R u107 Z551 107),(R Z5394 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7295 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u64 (R u56 Z2848 56) 64),Z4534⟩,⟨⟨Z905,Z5620,Z905,Z905⟩,⟨Z2021,Z7455,Z2021,Z2021⟩,Z3458,(R Z4909 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z5094 u78 78),Z178,Z178⟩,⟨Z1154,Z6893,Z1154,Z1154⟩,(R u43 Z2250 43),Z3854⟩,⟨⟨(R Z379 u16 16),(R Z5244 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u92 Z1463 92) u124 124),Z7099,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,(R u49 Z2525 49),(R Z4314 u87 87)⟩,⟨⟨Z618,Z5445,Z618,Z618⟩,⟨(R u43 Z1789 43),(R Z7324 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 Z2989 126),Z4745⟩,⟨⟨Z954,Z5681,Z954,Z954⟩,⟨(R u56 Z2059 56),Z7506,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3519,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4980,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1024 92),Z5802,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z2099 u120 120),Z7580,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3602⟩,⟨⟨(R u65 Z239 65),(R Z5129 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1238 96),Z6939,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4064⟩,⟨⟨(R u1 Z414 1),Z5314,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1541 u32 32) u62 62),Z7194,(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,(R u56 Z2645 56),(R Z4404 u87 87)⟩,⟨⟨Z750,(R Z5513 u87 87),Z750,Z750⟩,⟨Z1883,(R Z7371 u16 16),Z1883,Z1883⟩,(R u64 (R u56 Z3281 56) 64),Z4808⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5024,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),Z6461,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2202,Z7655,Z2202,Z2202⟩,Z3675⟩,⟨⟨(R Z299 u78 78),(R (R Z5175 u78 78) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1314,Z6969,Z1314,Z1314⟩,(R u45 (R u43 Z2395 43) 45),(R Z4168 u78 78)⟩,⟨⟨(R Z507 u78 78),Z5357,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z7239,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,(R u126 (R u118 Z2768 118) 126),Z4451⟩,⟨⟨(R Z825 u78 78),(R (R Z5578 u87 87) u124 124),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1969 u54 54),Z7418,(R Z1969 u54 54),(R Z1969 u54 54)⟩,Z3418,Z4851⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5075 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1125 118),Z6794,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u107 Z2238 107),Z7776,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3724⟩,⟨⟨(R Z350 u87 87),Z5217,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1358,Z7010,Z1358,Z1358⟩,(R u113 Z2510 113),Z4262⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5405 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1753,(R Z7302 u16 16),Z1753,Z1753⟩,(R u64 (R u56 Z2860 56) 64),Z4604⟩,⟨⟨Z920,(R Z5629 u124 124),Z920,Z920⟩,⟨(R Z2043 u111 111),Z7463,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3464,(R Z4916 u78 78)⟩⟩,⟨⟨⟨Z186,(R (R Z5099 u78 78) u124 124),Z186,Z186⟩,⟨Z1159,Z6906,Z1159,Z1159⟩,(R u107 Z2270 107),Z3861⟩,⟨⟨Z383,Z5253,Z383,Z383⟩,⟨Z1471,Z7137,Z1471,Z1471⟩,(R u118 (R u113 Z2549 113) 118),Z4322⟩,⟨⟨(R u109 Z657 109),Z5449,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1819 107),(R Z7335 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2999,(R Z4753 u78 78)⟩,⟨⟨Z986,Z5688,Z986,Z986⟩,⟨(R u56 Z2065 56),Z7517,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3531,(R Z4949 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4958,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,Z5726,Z993,Z993⟩,⟨Z2077,Z7536,Z2077,Z2077⟩,Z3569⟩,⟨⟨Z194,(R (R Z5110 u78 78) u87 87),Z194,Z194⟩,⟨Z1165,(R Z6923 u16 16),Z1165,Z1165⟩,(R u45 Z2297 45),Z3875⟩,⟨⟨Z393,Z5279,Z393,Z393⟩,⟨Z1490,(R Z7173 u16 16),Z1490,Z1490⟩,(R u118 (R u113 Z2555 113) 118),Z4348⟩,⟨⟨Z688,Z5475,Z688,Z688⟩,⟨Z1843,(R Z7341 u16 16),Z1843,Z1843⟩,(R u64 Z3053 64),(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨Z35,Z4986,Z35,Z35⟩,⟨(R u92 Z1033 92),(R Z5829 u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7600,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3637⟩,⟨⟨Z263,(R Z5139 u78 78),Z263,Z263⟩,⟨Z1255,Z6950,Z1255,Z1255⟩,(R u45 Z2334 45),(R Z4112 u124 124)⟩,⟨⟨Z460,(R Z5324 u124 124),Z460,Z460⟩,⟨(R u126 (R u96 Z1560 96) 126),Z7210,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,Z2670,Z4426⟩,⟨⟨(R Z773 u111 111),(R Z5526 u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1888,Z7398,Z1888,Z1888⟩,Z3323,(R (R Z4823 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5048 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1097,(R Z6748 u16 16),Z1097,Z1097⟩,⟨(R u43 Z2212 43),Z7662,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3688⟩,⟨⟨Z314,Z5196,Z314,Z314⟩,⟨Z1327,Z6976,Z1327,Z1327⟩,(R (R Z2484 u111 111) u128 128),Z4202⟩,⟨⟨(R u43 Z519 43),Z5367,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 Z1659 96),Z7260,(R u96 Z1659 96),(R u96 Z1659 96)⟩,(R (R u118 Z2783 118) u120 120),Z4472⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5593,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u118 Z1989 118),Z7429,(R u118 Z1989 118),(R u118 Z1989 118)⟩,Z3437,Z4889⟩⟩,⟨⟨⟨Z158,(R Z5081 u78 78),Z158,Z158⟩,⟨Z1138,Z6820,Z1138,Z1138⟩,(R u43 Z2243 43),Z3763⟩,⟨⟨Z359,Z5235,Z359,Z359⟩,⟨(R Z1385 u28 28),(R Z7059 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2516 113),Z4280⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5423 u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1771,(R Z7311 u16 16),Z1771,Z1771⟩,(R u113 Z2934 113),(R Z4684 u124 124)⟩,⟨⟨Z931,(R Z5640 u124 124),Z931,Z931⟩,⟨Z2049,Z7493,Z2049,Z2049⟩,Z3493,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4963 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,Z5738,Z1001,Z1001⟩,⟨Z2084,Z7569,Z2084,Z2084⟩,Z3575⟩,⟨⟨(R u65 Z221 65),(R Z5118 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1207,(R Z6930 u16 16),Z1207,Z1207⟩,(R u45 Z2306 45),Z3998⟩,⟨⟨Z399,(R Z5289 u124 124),Z399,Z399⟩,⟨(R Z1516 u125 125),(R Z7179 u16 16),(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R u49 Z2578 49),(R Z4358 u124 124)⟩,⟨⟨Z696,(R Z5485 u124 124),Z696,Z696⟩,⟨Z1853,(R Z7362 u16 16),Z1853,Z1853⟩,(R u126 (R u118 Z3202 118) 126),Z4786⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4996,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5854 u124 124),Z1044,Z1044⟩,⟨Z2155,Z7607,Z2155,Z2155⟩,Z3651⟩,⟨⟨Z286,(R (R Z5145 u78 78) u124 124),Z286,Z286⟩,⟨Z1301,Z6959,Z1301,Z1301⟩,(R u109 Z2357 109),(R (R Z4134 u78 78) u87 87)⟩,⟨⟨Z475,(R (R Z5337 u87 87) u124 124),Z475,Z475⟩,⟨Z1586,Z7219,Z1586,Z1586⟩,(R (R Z2680 u120 120) u124 124),Z4440⟩,⟨⟨Z808,(R Z5537 u87 87),Z808,Z808⟩,⟨(R u109 Z1931 109),Z7403,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3351,Z4832⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5061 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1103,(R Z6770 u16 16),Z1103,Z1103⟩,⟨(R u43 Z2224 43),Z7705,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3712⟩,⟨⟨Z320,Z5201,Z320,Z320⟩,⟨(R u92 Z1335 92),Z6987,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u49 Z2491 49),Z4212⟩,⟨⟨(R u107 Z545 107),(R Z5387 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u96 Z1675 96) u128 128),Z7272,(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,(R u127 Z2830 127),Z4496⟩,⟨⟨Z883,Z5603,Z883,Z883⟩,⟨Z2017,Z7439,Z2017,Z2017⟩,Z3454,(R Z4905 u78 78)⟩⟩,⟨⟨⟨Z164,(R Z5090 u78 78),Z164,Z164⟩,⟨Z1150,Z6857,Z1150,Z1150⟩,(R u43 Z2247 43),Z3830⟩,⟨⟨Z372,Z5240,Z372,Z372⟩,⟨(R u96 (R u92 Z1450 92) 96),Z7074,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,(R u113 Z2521 113),Z4296⟩,⟨⟨(R u92 Z605 92),Z5432,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1780,(R Z7320 u16 16),Z1780,Z1780⟩,(R Z2971 u62 62),(R Z4700 u124 124)⟩,⟨⟨Z936,Z5658,Z936,Z936⟩,⟨(R u56 Z2055 56),Z7501,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3500,(R Z4934 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4974 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1017 92),Z5791,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2093,Z7573,Z2093,Z2093⟩,Z3591⟩,⟨⟨(R u65 Z231 65),(R Z5122 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u56 Z1214 56),Z6935,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u109 Z2315 109),Z4058⟩,⟨⟨Z404,(R Z5300 u124 124),Z404,Z404⟩,⟨Z1525,(R Z7186 u16 16),Z1525,Z1525⟩,(R u113 Z2605 113),(R Z4374 u87 87)⟩,⟨⟨(R Z747 u16 16),(R Z5496 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1863,(R Z7367 u16 16),Z1863,Z1863⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z4801⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5007,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R Z6261 u16 16),Z1067,Z1067⟩,⟨Z2178,Z7652,Z2178,Z2178⟩,Z3660⟩,⟨⟨Z296,(R Z5167 u78 78),Z296,Z296⟩,⟨Z1307,Z6964,Z1307,Z1307⟩,(R u126 (R u109 Z2363 109) 126),(R Z4154 u78 78)⟩,⟨⟨Z500,(R Z5349 u124 124),Z500,Z500⟩,⟨(R u127 (R u96 Z1602 96) 127),Z7232,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u113 Z2719 113),Z4448⟩,⟨⟨(R u96 Z820 96),(R Z5566 u87 87),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R Z1964 u54 54),Z7414,(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z3399,Z4841⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5070 u78 78) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,Z6781,Z1112,Z1112⟩,⟨(R u107 Z2229 107),Z7771,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3719⟩,⟨⟨Z341,Z5209,Z341,Z341⟩,⟨(R u92 Z1348 92),Z7003,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u113 Z2507 113),(R Z4244 u124 124)⟩,⟨⟨(R u107 Z556 107),Z5397,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7296 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u64 (R u56 Z2849 56) 64),Z4536⟩,⟨⟨Z906,(R Z5622 u124 124),Z906,Z906⟩,⟨Z2025,Z7456,Z2025,Z2025⟩,Z3460,(R Z4910 u78 78)⟩⟩,⟨⟨⟨Z179,(R Z5095 u78 78),Z179,Z179⟩,⟨Z1155,(R Z6901 u16 16),Z1155,Z1155⟩,(R u43 Z2251 43),Z3858⟩,⟨⟨Z380,Z5247,Z380,Z380⟩,⟨Z1466,Z7109,Z1466,Z1466⟩,(R u49 Z2526 49),(R Z4316 u87 87)⟩,⟨⟨(R u45 Z622 45),Z5446,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1807,(R Z7325 u16 16),Z1807,Z1807⟩,(R u126 Z2990 126),(R Z4748 u124 124)⟩,⟨⟨Z959,Z5682,Z959,Z959⟩,⟨(R u56 Z2061 56),Z7507,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3521,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1026 92),(R Z5804 u124 124),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z2100 u120 120),Z7583,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3609⟩,⟨⟨Z247,(R Z5130 u78 78),Z247,Z247⟩,⟨(R u96 Z1241 96),Z6940,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2329,(R Z4066 u87 87)⟩,⟨⟨Z429,Z5315,Z429,Z429⟩,⟨(R (R Z1545 u32 32) u62 62),Z7196,(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,(R u56 Z2646 56),(R (R Z4410 u87 87) u124 124)⟩,⟨⟨Z752,(R Z5515 u87 87),Z752,Z752⟩,⟨Z1884,(R Z7372 u16 16),Z1884,Z1884⟩,(R u64 (R (R (R Z3287 u32 32) u62 62) u63 63) 64),(R Z4810 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5033 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,Z6463,Z1093,Z1093⟩,⟨Z2203,Z7657,Z2203,Z2203⟩,Z3677⟩,⟨⟨Z300,(R Z5178 u78 78),Z300,Z300⟩,⟨Z1315,Z6971,Z1315,Z1315⟩,Z2435,(R Z4170 u78 78)⟩,⟨⟨(R Z508 u78 78),Z5358,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u96 Z1653 96),Z7240,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u126 (R u118 Z2769 118) 126),Z4452⟩,⟨⟨Z830,Z5589,Z830,Z830⟩,⟨(R u118 Z1979 118),Z7423,(R u118 Z1979 118),(R u118 Z1979 118)⟩,Z3432,Z4853⟩⟩,⟨⟨⟨Z139,(R Z5076 u78 78),Z139,Z139⟩,⟨(R u118 Z1128 118),Z6795,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u107 Z2239 107),Z7782,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3756⟩,⟨⟨(R Z351 u87 87),(R Z5219 u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1360,Z7011,Z1360,Z1360⟩,(R u113 Z2511 113),Z4264⟩,⟨⟨(R Z587 u16 16),(R Z5409 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,(R Z7305 u16 16),Z1754,Z1754⟩,(R u56 (R Z2863 u54 54) 56),Z4632⟩,⟨⟨Z921,Z5632,Z921,Z921⟩,⟨(R Z2044 u111 111),Z7466,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3465,(R (R Z4918 u78 78) u124 124)⟩⟩,⟨⟨⟨Z188,(R (R Z5102 u78 78) u87 87),Z188,Z188⟩,⟨Z1160,Z6908,Z1160,Z1160⟩,(R u107 Z2272 107),Z3863⟩,⟨⟨Z386,(R Z5255 u124 124),Z386,Z386⟩,⟨Z1477,Z7138,Z1477,Z1477⟩,(R u113 Z2550 113),Z4326⟩,⟨⟨(R u109 Z659 109),(R Z5451 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1828 107),(R Z7336 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u43 Z3009 43),(R (R Z4754 u78 78) u87 87)⟩,⟨⟨(R Z988 u87 87),Z5693,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u56 Z2066 56),Z7531,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3533,(R Z4952 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18880 ok18880)
