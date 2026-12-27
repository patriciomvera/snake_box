import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s42214 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140754267521214) (lf 9002866888664269963312) (lf 57349)) (node (lf 11879686315) (lf 109964249595950) (lf 11879686315) (lf 11879686315)) (node (lf 98531217785703672605851654) (lf 900819985864507438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 129756533751916) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 3326247) (lf 1153055657642852412) (lf 13490135177)) (node (lf 8929061901273685835922) (lf 1080969474624847936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906480325) (lf 8265042165009354391606) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930661) (lf 1071971069651173384) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10256632912558071889926) (lf 3424599) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622839) (lf 1135001674298916888) (lf 16711622839) (lf 16711622839)) (node (lf 974871) (lf 8855355995265201438784) (lf 974871) (lf 974871)) (node (lf 141303419347121) (lf 828759099197292592) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 160531180961796) (lf 3539325) (lf 160531180961796) (lf 160531180961796)) (node (lf 12953575611) (lf 9298239960631389061144) (lf 12953575611) (lf 12953575611)) (node (lf 1810637) (lf 116009886015530) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164312) (lf 8707709969688055742500) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335431) (lf 141303956250849) (lf 8707718984583891894322) (lf 1335431)) (node (lf 61026184060971) (lf 864791188510081078) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614661) (lf 927847081589604398) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 828750301493657608) (lf 1908841) (lf 1908841))) (node (node (lf 1679533) (lf 3424567) (lf 1153055658179723332) (lf 1679533)) (node (lf 16443187349) (lf 1117002669690388552) (lf 16443187349) (lf 16443187349)) (node (lf 131405532684431) (lf 8855446061760190873654) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 8560136005003482988558) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560988180) (lf 3228003) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 33539064487963) (lf 7822239225953552613400) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901717) (lf 9298239982621621616704) (lf 8120901717) (lf 8120901717)) (node (lf 16443662515) (lf 855785095008075832) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952352403462) (lf 878307490654584856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702576) (lf 918834391085056054) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214430691488) (lf 116009886548010) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 9445854496202495295672) (lf 8781496947082539794470) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1153025970560024632) (lf 10000343173)) (node (lf 61027123585039) (lf 1116999922186387510) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443753096) (lf 1135019264605519918) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 7010528434717234380808) (lf 15638257865) (lf 15638257865))) (node (node (lf 18254004238) (lf 3506497) (lf 18254004238) (lf 18254004238)) (node (lf 34638307680295) (lf 1117005970372755534) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 7822320309438543102010) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13503521126143666995246) (lf 6493992585651732906004) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1548449) (lf 3285391) (lf 1548449) (lf 1548449)) (node (lf 1126003273486450858) (lf 7600923333064909127704) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564270233) (lf 9298167929425630068808) (lf 14564270233) (lf 14564270233)) (node (lf 139104933028083) (lf 1044939577892864062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416589989) (lf 1135014318682636312) (lf 12416589989) (lf 12416589989)) (node (lf 9445602263833815416992) (lf 927847087897952320) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892547) (lf 950362886877184042) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 7010591503803715354666) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3277079) (lf 8707746011679214305340) (lf 11208302727)) (node (lf 131954281685164) (lf 1116999922454822970) (lf 131954281685164) (lf 131954281685164)) (node (lf 1495245658989871172) (lf 7600896327959819272246) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 7449960491) (lf 8781478916191355863048) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243039678253408260) (lf 3391821) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 135802505322663) (lf 1117024659922944112) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 8855446063959214129210) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662138928) (lf 765703206855852070) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1843361) (lf 3252619) (lf 1843361) (lf 1843361)) (node (lf 16980091067) (lf 8855355973274968883224) (lf 16980091067) (lf 16980091067)) (node (lf 137453719142602) (lf 9150539936938691559502) (lf 137453719142602) (lf 137453719142602)) (node (lf 8121147507) (lf 1071986464424575084) (lf 8121147507) (lf 8121147507))) (node (node (lf 1400875) (lf 123156846370912) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 1135019267827138636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 950362887816708152) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513900345131228) (lf 7010591507102250238000) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155655) (lf 17249050865) (lf 1044949474571255856) (lf 155655)) (node (lf 130303739125925) (lf 123156241842222) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503843527) (lf 1080963973643681838) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 140753059340392) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885902347) (lf 3326251) (lf 1071971073275052094) (lf 2885902347)) (node (lf 16443187379) (lf 1116998271643877440) (lf 16443187379) (lf 16443187379)) (node (lf 61028197556295) (lf 7822338321638029361206) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314408036) (lf 1153051256106614792) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12282175639) (lf 3440987) (lf 12282175639) (lf 12282175639)) (node (lf 12953526425) (lf 900803493190025240) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 8265069192104676802624) (lf 2023641) (lf 2023641)) (node (lf 132506789224625) (lf 114361021759536) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1315106069256880132) (lf 107213927677976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12819325111) (lf 105564659515438) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 950360685572194312) (lf 1843297) (lf 1843297)) (node (lf 13872496543862660726840) (lf 140751448342564) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597579) (lf 3162371) (lf 1071971072469745714) (lf 1597579)) (node (lf 34637904994319) (lf 918834390481076278) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311039013061) (lf 1116998268757737518) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642313) (lf 114359947821064) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301723147) (lf 3359035) (lf 1071986467645800556) (lf 5301723147)) (node (lf 846777896962130068) (lf 927853686511222860) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1071971074416623758) (lf 9298239977124063477814) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9298240007368016167116) (lf 936856484162600974) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715631349897) (lf 3178857) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576115755) (lf 9297978751853001097240) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 9298077857433082495048) (lf 6510288921) (lf 6510288921)) (node (lf 2007157) (lf 1071957877122252856) (lf 2007157) (lf 2007157))) (node (node (lf 127005875298439) (lf 918841536568459288) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691323553) (lf 1116992774689718326) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 116011094507580) (lf 876645) (lf 876645)) (node (lf 8389615675) (lf 140751448358950) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1351813) (lf 3293449) (lf 8707908139066776682552) (lf 1351813)) (node (lf 91277957943850287122137102) (lf 878307492936286266) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5167996939) (lf 1080980466318344238) (lf 5167996939) (lf 5167996939)) (node (lf 16712016101) (lf 6936768480020026228744) (lf 16712016101) (lf 16712016101))) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1080980469741125716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898653896) (lf 9298059835337991585850) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194343) (lf 7010591491709087449108) (lf 16175194343) (lf 16175194343))) (node (node (lf 1810581) (lf 3441009) (lf 1810581) (lf 1810581)) (node (lf 173727132655674) (lf 9150449835259330035736) (lf 173727132655674) (lf 173727132655674)) (node (lf 1007709) (lf 7822347340931912024140) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 140750240350270) (lf 16443662549) (lf 16443662549))) (node (node (lf 15637880997) (lf 100067102187574) (lf 15637880997) (lf 15637880997)) (node (lf 614467) (lf 1116998272247857216) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1044951123436044330) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347548) (lf 8707718980185845383210) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355835527) (lf 3473689) (lf 1044949475376562236) (lf 13355835527)) (node (lf 11289668611578869858322) (lf 900825483422752832) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912724082885) (lf 9150422830154240180278) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 936852085713371144) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408787) (lf 3440975) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 1135043456478969976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 9298239979323086733370) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107217) (lf 1071947981517602854) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12953329817) (lf 3449251) (lf 12953329817) (lf 12953329817)) (node (lf 1548461) (lf 8265069170114444247064) (lf 1548461) (lf 1548461)) (node (lf 8389402717) (lf 9298167932724164952142) (lf 8389402717) (lf 8389402717)) (node (lf 16712130803) (lf 140753864228980) (lf 16712130803) (lf 16712130803))) (node (node (lf 10994736881380318601250) (lf 131952938975299) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 125908377215173) (lf 1008922876307046484) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 140749837164600) (lf 15906709733) (lf 15906709733)) (node (lf 9335178535360133824700) (lf 8781478938181588418608) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018081) (lf 140751448440880) (lf 77978150488493595035746308)) (node (lf 12685025453) (lf 136350381572142) (lf 12685025453) (lf 12685025453)) (node (lf 57729259987013) (lf 900822184887795758) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 6493893499862860808200) (lf 16577798375) (lf 16577798375))) (node (node (lf 1663115) (lf 3244337) (lf 1153051259730493502) (lf 1663115)) (node (lf 12013838485) (lf 1135014321366990912) (lf 12013838485) (lf 12013838485)) (node (lf 12322920488879339945998) (lf 9298077847537477845046) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091627) (lf 1062937482520002574) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1499287) (lf 3408225) (lf 1499287) (lf 1499287)) (node (lf 16711622809) (lf 1080947480969199640) (lf 16711622809) (lf 16711622809)) (node (lf 1728663) (lf 8265096213702441074752) (lf 1728663) (lf 1728663)) (node (lf 9445818464107209818288) (lf 1098975076840013872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1876133) (lf 819738699561877528) (lf 1876133) (lf 1876133)) (node (lf 1581121) (lf 116559775957038) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 950352989393338382) (lf 193520556818524) (lf 193520556818524)) (node (lf 141303956283577) (lf 1153055656032239652) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1153052358436831282) (lf 1089541)) (node (lf 25841409253391) (lf 954870335600754742) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 1008916274136809518) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757368004680) (lf 6272631650169745866760) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9961593105863866925062) (lf 3277117) (lf 140753461969006) (lf 9961593105863866925062)) (node (lf 1098981675520786580) (lf 1008918479804039244) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 132505178595533) (lf 7600923351756606799930) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007367613317292) (lf 1098992667818098702) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822190145161576596) (lf 3309929) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 7600896311467144855576) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272277) (lf 9150512912042392404040) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867109) (lf 882808891795603516) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11208532105) (lf 1008913529116033048) (lf 11208532105) (lf 11208532105)) (node (lf 106115557105825) (lf 918836590108311610) (lf 106115557105825) (lf 106115557105825)) (node (lf 106994141370981130044981282) (lf 17181179987) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599027) (lf 6789194546121779052586) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1105927) (lf 3440913) (lf 1153051259327840312) (lf 1105927)) (node (lf 62126769446959) (lf 918841538850160698) (lf 62126769446959) (lf 62126769446959)) (node (lf 13758980235) (lf 1117015860944044078) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 6789203534629336137736) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 1080987066810892384) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 9150503897146556252218) (lf 1745107) (lf 1745107)) (node (lf 16040911055) (lf 140751448211476) (lf 16040911055) (lf 16040911055))) (node (node (lf 12819112079) (lf 3539313) (lf 12819112079) (lf 12819112079)) (node (lf 12953559227) (lf 7822320290746845429784) (lf 12953559227) (lf 12953559227)) (node (lf 614427) (lf 9150539935839179931724) (lf 614427) (lf 614427)) (node (lf 16712114405) (lf 127557308776552) (lf 16712114405) (lf 16712114405))) (node (node (lf 15637815433) (lf 105564659515427) (lf 15637815433) (lf 15637815433)) (node (lf 1613893) (lf 954873083708735560) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 140751649718314) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088509751603462204) (lf 1062963872678117418) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1122313) (lf 3195173) (lf 8707908141265799938108) (lf 1122313)) (node (lf 12550856883) (lf 918841539252813888) (lf 12550856883) (lf 12550856883)) (node (lf 15906480331) (lf 7600923349557583544374) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 1153024867827154952) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 3375445) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 837764098891923480) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 7822320312737077985344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074417) (lf 801734202898137130) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 319523) (lf 3187075) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 8265096191712208519192) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 9298167936022699835476) (lf 15101305045) (lf 15101305045)) (node (lf 2023667) (lf 7231916400593078714404) (lf 2023667) (lf 2023667))) (node (node (lf 129205167038635) (lf 138550008840227) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412670172896167502018) (lf 1080987067414872160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1062965523153518652) (lf 16443613413) (lf 16443613413)) (node (lf 17249034431) (lf 936852088397725744) (lf 17249034431) (lf 17249034431))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 1153052358302613552) (lf 1335429)) (node (lf 8707709976289488486564) (lf 837769597188259894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532535098123534404) (lf 1116994970222805038) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911015) (lf 936826796945555464) (lf 16040911015) (lf 16040911015))) (node (node (lf 1417355) (lf 3227955) (lf 1098992671441977412) (lf 1417355)) (node (lf 12685090965) (lf 954873085252239432) (lf 12685090965) (lf 12685090965)) (node (lf 114912858267791) (lf 8265096208204882935862) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 6272631653468280750094) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301641) (lf 3514795) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638710399019) (lf 7084369463003828371480) (lf 34638710399019) (lf 34638710399019)) (node (lf 1108004269683425430) (lf 8855446067257749012544) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 7852679219) (lf 855781796473192498) (lf 7852679219) (lf 7852679219))) (node (node (lf 10846928735012479320070) (lf 837753098071392280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738222010417) (lf 138550008840238) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345441441) (lf 1062965520469164052) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445854497302812360888) (lf 936846590168416294) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 8707709980683172020280) (lf 2483200005)) (node (lf 61026049810447) (lf 1008913531129298998) (lf 61026049810447) (lf 61026049810447)) (node (lf 7969930299079227113608) (lf 954875276826345518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 6789149491433807593480) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288457225) (lf 3375425) (lf 1153055660595642472) (lf 3288457225)) (node (lf 65424767508531) (lf 1135019269370642508) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085556937) (lf 9150449853951027707962) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856700463) (lf 846764700808478740) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3959644179) (lf 3244397) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 9150422813661565763608) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 9150539933640156676168) (lf 15101272265) (lf 15101272265)) (node (lf 13724936103172250681444) (lf 1071960076145508412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15637815463) (lf 1116982327987077144) (lf 15637815463) (lf 15637815463)) (node (lf 7121298999747529801888) (lf 1116994973712973882) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876163) (lf 950352991003951142) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 9002803834970951778346) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 8560145037491505184828) (lf 2617368583)) (node (lf 12953460909) (lf 1008908582051905594) (lf 12953460909) (lf 12953460909)) (node (lf 1679437) (lf 1135043453861691438) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 3424585) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505339063) (lf 1117015860944044099) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 8265096210403906191418) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 792723705108496420) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12751995022) (lf 3228021) (lf 12751995022) (lf 12751995022)) (node (lf 12685107373) (lf 9298059816646293913624) (lf 12685107373) (lf 12685107373)) (node (lf 2056413) (lf 9298167931624653324364) (lf 2056413) (lf 2056413)) (node (lf 16980549845) (lf 17181573280) (lf 16980549845) (lf 16980549845))) (node (node (lf 1044931881714614408) (lf 112163273670732) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734143692805) (lf 1135017068803883080) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 1062965522348212272) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 1153051258388316202) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9740205143286557491204) (lf 3326245) (lf 8781713131959281877052) (lf 9740205143286557491204)) (node (lf 16308986035) (lf 954870336271843392) (lf 16308986035) (lf 16308986035)) (node (lf 14832771277) (lf 9150449851752004452406) (lf 14832771277) (lf 14832771277)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613))) (node (node (lf 1745045) (lf 3490133) (lf 1745045) (lf 1745045)) (node (lf 1405158271937331224) (lf 954857689203769368) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 680007) (lf 9298059838636526469184) (lf 680007) (lf 680007)) (node (lf 141303419347177) (lf 114360619106346) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1368227) (lf 3416479) (lf 1368227) (lf 1368227)) (node (lf 1432179870104207406) (lf 8855446045267516456984) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 14832804045) (lf 9150666047623862812768) (lf 14832804045) (lf 14832804045)) (node (lf 16577781943) (lf 7010591500505180471332) (lf 16577781943) (lf 16577781943))) (node (node (lf 1053936882281627786) (lf 107214597963822) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670172895966150788) (lf 1135039059036438640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 140750105600060) (lf 16443547813) (lf 16443547813)) (node (lf 16846282943) (lf 9002857881465015205936) (lf 16846282943) (lf 16846282943)))))) (node (node (node (node (node (lf 90117) (lf 140753999085758) (lf 936856486444302384) (lf 90117)) (node (lf 130304007577771) (lf 112163272884270) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893181639) (lf 918834384642424878) (lf 13893181639) (lf 13893181639)) (node (lf 7986815079) (lf 17181573203) (lf 7986815079) (lf 7986815079))) (node (node (lf 900803497552822404) (lf 3162411) (lf 936856487383826494) (lf 900803497552822404)) (node (lf 12685090995) (lf 1080969471201927232) (lf 12685090995) (lf 12685090995)) (node (lf 15906611405) (lf 8855337975369133785142) (lf 15906611405) (lf 15906611405)) (node (lf 62129722662989) (lf 1098992667415445512) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268893331) (lf 3539287) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 819738698689396760) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038938879508502) (lf 9150503900445091135552) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057660081) (lf 846773497706807344) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 160535408844834) (lf 3383707) (lf 160535408844834) (lf 160535408844834)) (node (lf 12953575607) (lf 9298275989428408090648) (lf 12953575607) (lf 12953575607)) (node (lf 2072797) (lf 116009215262728) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164280) (lf 8781496945983028166692) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597575) (lf 141303956250817) (lf 1153025970157371442) (lf 1597575)) (node (lf 34637904994343) (lf 878307492667850806) (lf 34637904994343) (lf 34637904994343)) (node (lf 110514274869385) (lf 954868679756480558) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 846764700003172360) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112161729888388) (lf 3178809) (lf 1062977069367787624) (lf 112161729888388)) (node (lf 12684927125) (lf 1117002671837872200) (lf 12684927125) (lf 12684927125)) (node (lf 1071971074416656582) (lf 9150593966940080570422) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104127590605) (lf 8707709957593427836942) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84628054252196339615170568) (lf 3260771) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 67624059232307) (lf 8264961083723387158552) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 9298276011418640646208) (lf 5973385241) (lf 5973385241)) (node (lf 16577880243) (lf 882806692772347960) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282290311) (lf 900809545872900120) (lf 12282290311) (lf 12282290311)) (node (lf 1441187619047669808) (lf 954863188104085558) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214430625952) (lf 116010289201200) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 2056315) (lf 1153024869840420902) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 936856486981173304) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 1135014320695902262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 1008919572671741998) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 936842190108573704) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 149536802717704) (lf 3522881) (lf 149536802717704) (lf 149536802717704)) (node (lf 30239992635415) (lf 1135020366734786638) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080978823360118984) (lf 8265042167208377647162) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 110620845065368920025317422) (lf 6936768486617095995412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1810593) (lf 3342703) (lf 1810593) (lf 1810593)) (node (lf 1126004372998078634) (lf 7822284261949826400280) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711884953) (lf 9150666034429723279432) (lf 16711884953) (lf 16711884953)) (node (lf 16712114419) (lf 1062953976402378814) (lf 16712114419) (lf 16712114419))) (node (node (lf 11879620745) (lf 11544059950) (lf 11879620745) (lf 11879620745)) (node (lf 1597507) (lf 954868685662224448) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 950363986388828202) (lf 1892515) (lf 1892515)) (node (lf 68727732019261) (lf 1153022671085568042) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355786375) (lf 3375385) (lf 8781532987974186729532) (lf 13355786375)) (node (lf 1466419) (lf 1135014320964337722) (lf 1466419) (lf 1466419)) (node (lf 1495254455082893380) (lf 7822257256844736544822) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7181262891) (lf 9002839845076273135624) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268876947) (lf 3440973) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 1117024662070427760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 9150593969139103825978) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792527921200) (lf 792724804620124198) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12953329817) (lf 3375481) (lf 12953329817) (lf 12953329817)) (node (lf 1581245) (lf 9150503878454858579992) (lf 1581245) (lf 1581245)) (node (lf 1810525) (lf 9298113889528636407886) (lf 1810525) (lf 1810525)) (node (lf 8121147495) (lf 1099008062188847212) (lf 8121147495) (lf 8121147495))) (node (node (lf 32438747488267) (lf 123156845822019) (lf 32438747488267) (lf 32438747488267)) (node (lf 97926681115943859833552900) (lf 954876382243618894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 116012436881464) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345131196) (lf 936849889374437424) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 548871) (lf 17249050849) (lf 1062963873080770608) (lf 548871)) (node (lf 15906218155) (lf 123158389325870) (lf 15906218155) (lf 15906218155)) (node (lf 13893165191) (lf 1116992771199516718) (lf 13893165191) (lf 13893165191)) (node (lf 7986798631) (lf 1099008065611399276) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033517067) (lf 3359023) (lf 1098992671039324222) (lf 5033517067)) (node (lf 12685041829) (lf 1116998268757762112) (lf 12685041829) (lf 12685041829)) (node (lf 61028197523471) (lf 8265060179407863906358) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429734148749317144652) (lf 1153055654153191432) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1237139) (lf 3490139) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 918817891967942680) (lf 16711688377) (lf 16711688377)) (node (lf 1777815) (lf 8855365002464456196160) (lf 1777815) (lf 1777815)) (node (lf 141303419117745) (lf 1044931881311469616) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1417381) (lf 107212584632344) (lf 1417381) (lf 1417381)) (node (lf 12819325111) (lf 109962706092078) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457348696) (lf 828737104602660872) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496542763149099064) (lf 1153049058962374692) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335443) (lf 3187075) (lf 140751448457266) (lf 1335443)) (node (lf 61027123601455) (lf 918841538581725238) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035269) (lf 1135012667535654958) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 1044923083607834632) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154239495) (lf 3178813) (lf 1099008065410072684) (lf 3154239495)) (node (lf 1098981675520901284) (lf 954875282128011340) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1071970524325265550) (lf 9298276005921082507318) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298240007368016167084) (lf 1044949472289554446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 119309428007049) (lf 3211625) (lf 119309428007049) (lf 119309428007049)) (node (lf 94905178124558541550665754) (lf 7084387477402337886232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 7822347338732888768584) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867123) (lf 1098979474886524984) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1035927981061849222) (lf 927848735823216664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744817) (lf 1135007173199233078) (lf 141300197744817) (lf 141300197744817)) (node (lf 876647) (lf 14161674400) (lf 876647) (lf 876647)) (node (lf 8255332411) (lf 1153049059096592422) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1613957) (lf 3162383) (lf 8781695115361749106744) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 900822190994817082) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7181295691) (lf 1117009263874179118) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 7010555456314998652936) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1080980471888609364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 7822338323837052616762) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 8707709960891962720276) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120958896832660) (lf 3457393) (lf 120958896832660) (lf 120958896832660)) (node (lf 1423205656265465914) (lf 9298023787849274884120) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778315) (lf 8265069198701746569292) (lf 778315) (lf 778315)) (node (lf 139104933028069) (lf 114362363936836) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15637717129) (lf 107214598930486) (lf 15637717129) (lf 15637717129)) (node (lf 1614019) (lf 1135012670757371968) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1062965521945559082) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 1153025969620500522) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208417415) (lf 3490073) (lf 1062963873886076988) (lf 11208417415)) (node (lf 11289920815357227327522) (lf 900827140743299136) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027432139) (lf 9297996782744185028662) (lf 14027432139) (lf 14027432139)) (node (lf 15906726059) (lf 8560136001704948105224) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268876933) (lf 3457359) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 1135043458626453624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 9298276008120105762874) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107185) (lf 1098969579281874982) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15100813465) (lf 3473785) (lf 15100813465) (lf 15100813465)) (node (lf 2072765) (lf 8855364980474223640600) (lf 2072765) (lf 2072765)) (node (lf 6241820749) (lf 9298276019115222040654) (lf 6241820749) (lf 6241820749)) (node (lf 2040055) (lf 6272640672762163413028) (lf 2040055) (lf 2040055))) (node (node (lf 10994736874783047434250) (lf 131954482970736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117111478853765) (lf 1080980470345105492) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 950363987596787772) (lf 16443580645) (lf 16443580645)) (node (lf 9445872510601273245884) (lf 1153022671488221232) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1106053) (lf 17249018049) (lf 1153049059767681072) (lf 1106053)) (node (lf 15906250925) (lf 136352529055790) (lf 15906250925) (lf 15906250925)) (node (lf 40136939708425) (lf 954865381221548078) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 6789041405042750504968) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3309873) (lf 1153052359242137662) (lf 11476787339)) (node (lf 16443138213) (lf 918844288233209928) (lf 16443138213) (lf 16443138213)) (node (lf 12322920488879339913230) (lf 8265069186607118663734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057873069) (lf 1071944681774759950) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159239) (lf 3440993) (lf 12282159239) (lf 12282159239)) (node (lf 16711622809) (lf 1116976278525034520) (lf 16711622809) (lf 16711622809)) (node (lf 2023623) (lf 8855392024062220468288) (lf 2023623) (lf 2023623)) (node (lf 9445818464106941382832) (lf 140749300826160) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 15369347237) (lf 878301993096364056) (lf 15369347237) (lf 15369347237)) (node (lf 35738356260921) (lf 123156845821998) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556818520) (lf 116012436537358) (lf 193520556818520) (lf 193520556818520)) (node (lf 141303956185273) (lf 6494019617145101828134) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1409359877) (lf 3260675) (lf 7010609525898806263864) (lf 1409359877)) (node (lf 61026049810471) (lf 1008906378532012067) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 1080973869248479278) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196226605860044872) (lf 6789140484234552836104) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 13892706443) (lf 3326269) (lf 140753864622196) (lf 13892706443)) (node (lf 1499191) (lf 1080976073842098252) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 7822284280641524072506) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 140751448162318) (lf 1957999) (lf 1957999))) (node (node (lf 7969822186296669536392) (lf 3342697) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911276715) (lf 7822257240352062128152) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 9298086864632337252424) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867093) (lf 114361827065916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15637733541) (lf 1080953530968047640) (lf 15637733541) (lf 15637733541)) (node (lf 141300197728433) (lf 954865387127341114) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892581) (lf 17181179999) (lf 1892581) (lf 1892581)) (node (lf 16980599019) (lf 6936768498711723900970) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 1153052358839484472) (lf 1006706695)) (node (lf 7583703087) (lf 927848738104918074) (lf 7583703087) (lf 7583703087)) (node (lf 15772278987) (lf 1135030259721961518) (lf 15772278987) (lf 15772278987)) (node (lf 16712016073) (lf 936846588155150344) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 3293511) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1080987068958376032) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 9298077849736501100602) (lf 1728707) (lf 1728707)) (node (lf 1080995317913796814) (lf 1153049057888632852) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12819030159) (lf 3359091) (lf 12819030159) (lf 12819030159)) (node (lf 106115557187757) (lf 8265042148516679974936) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 9298113888429124780108) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114389) (lf 129756332032108) (lf 16712114389) (lf 16712114389))) (node (node (lf 15637880969) (lf 105564660326464) (lf 15637880969) (lf 15637880969)) (node (lf 46734412161093) (lf 1008916279237279816) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 950362887279837232) (lf 1876069) (lf 1876069)) (node (lf 141304224768245) (lf 1071971071932874794) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 1677795335) (lf 3227941) (lf 8781695117560772362300) (lf 1677795335)) (node (lf 12282388627) (lf 927847087293972544) (lf 12282388627) (lf 12282388627)) (node (lf 121510062301381) (lf 7822284278442500816950) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 936853185225015304) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 3391829) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023607) (lf 864785696656195608) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 8265042170506912530496) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 828755800662409258) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 352291) (lf 3219847) (lf 352291) (lf 352291)) (node (lf 35738356244527) (lf 8855392002071987912728) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 9150666041026793046100) (lf 15101305037) (lf 15101305037)) (node (lf 16577880247) (lf 9002803831672416895012) (lf 16577880247) (lf 16577880247))) (node (node (lf 129204227498123) (lf 138550009159804) (lf 129204227498123) (lf 129204227498123)) (node (lf 7822338331541218279556) (lf 1117015864433901664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1071972722408276028) (lf 15906676933) (lf 15906676933)) (node (lf 17249001663) (lf 8560136023695180660784) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1153055656837546032) (lf 1597573)) (node (lf 26941189349415) (lf 878304194132918326) (lf 26941189349415) (lf 26941189349415)) (node (lf 12101460469257547055112) (lf 1135009369000722478) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577781927) (lf 6789068426640514777096) (lf 16577781927) (lf 16577781927))) (node (node (lf 1679499) (lf 3277107) (lf 140751448604740) (lf 1679499)) (node (lf 16443220153) (lf 1008916278633300040) (lf 16443220153) (lf 16443220153)) (node (lf 131405666967695) (lf 8855392018564662329398) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 6936714440123032567822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759285257) (lf 3539297) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399003) (lf 7379517368183718068248) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 9150593972437638709312) (lf 1777753) (lf 1777753)) (node (lf 111830139851395719213236274) (lf 114361155977266) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10847144912193109418018) (lf 878304192119652376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 837769597792239670) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345375905) (lf 140751649538068) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445854497302812229816) (lf 1153019372282200102) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 1153024871048380472) (lf 4630683653)) (node (lf 34637770711055) (lf 1080963977066709046) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 1008918473160097838) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 936839991085285384) (lf 16175145191) (lf 16175145191))) (node (node (lf 149536802717704) (lf 3408193) (lf 1153052362329145452) (lf 149536802717704)) (node (lf 34638441930791) (lf 954876383787122766) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 9298023806540972556346) (lf 132505178579145) (lf 132505178579145)) (node (lf 61030076637231) (lf 114359947919380) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3959644171) (lf 3309933) (lf 3959644171) (lf 3959644171)) (node (lf 855787295844221098) (lf 9297996766251510611992) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711950553) (lf 9298113886230101524552) (lf 16711950553) (lf 16711950553)) (node (lf 13724918087124272316500) (lf 1098981673909780540) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416508041) (lf 1116976278525206552) (lf 12416508041) (lf 12416508041)) (node (lf 9445602264933595545776) (lf 1135009372222488634) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876131) (lf 950356289807319082) (lf 1876131) (lf 1876131)) (node (lf 2056379) (lf 1153018273038991402) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4765048839) (lf 3195157) (lf 8707718990081450033212) (lf 4765048839)) (node (lf 16174686381) (lf 1008913531397734458) (lf 16174686381) (lf 16174686381)) (node (lf 59928551710789) (lf 7084387493895012302902) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255283307) (lf 936849886690082824) (lf 8255283307) (lf 8255283307))) (node (node (lf 46730922074117) (lf 3457353) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015642841255) (lf 1117015865977405536) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 8855392020763685584954) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856913457) (lf 846766900637040676) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12751913102) (lf 3277173) (lf 12751913102) (lf 12751913102)) (node (lf 1548475) (lf 7600977376260437671960) (lf 1548475) (lf 1548475)) (node (lf 1728715) (lf 9150666036628746534988) (lf 1728715) (lf 1728715)) (node (lf 16443547861) (lf 1062977066146562152) (lf 16443547861) (lf 16443547861))) (node (node (lf 1044936279761125512) (lf 116559776604244) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 55531042086981) (lf 954875282731991116) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 140751649767472) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719069) (lf 936846590839504944) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13490004103) (lf 3162407) (lf 9003074060844199149628) (lf 13490004103)) (node (lf 16308920467) (lf 1008911880586788928) (lf 16308920467) (lf 16308920467)) (node (lf 15906513101) (lf 9298023804341949300790) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930667) (lf 1153029265873731592) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295408773) (lf 3539285) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058732695606) (lf 1008900884732313624) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778311) (lf 7600977398250670227520) (lf 778311) (lf 778311)) (node (lf 132507057856721) (lf 1071950180540858410) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400995) (lf 3441021) (lf 1400995) (lf 1400995)) (node (lf 1432179320012849198) (lf 9150593950447406153752) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16980353237) (lf 9298240000213807661152) (lf 16980353237) (lf 16980353237)) (node (lf 2039929) (lf 8560118002699601379364) (lf 2039929) (lf 2039929))) (node (node (lf 8633913990596238000266) (lf 102265520603182) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1630279) (lf 1135043457082949752) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 116012436930622) (lf 15369543845) (lf 15369543845)) (node (lf 16577847487) (lf 1153024870511509552) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 155653) (lf 137455464202430) (lf 9002893910262034235440) (lf 155653)) (node (lf 103915460059301) (lf 113262784528430) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503794375) (lf 954863182198259758) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 17181597904) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3195179) (lf 1044949475510779966) (lf 1138699)) (node (lf 12416606373) (lf 1080971125838446656) (lf 12416606373) (lf 12416606373)) (node (lf 8707854109071898132676) (lf 9150485880549023481910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 140751448113160) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1253527) (lf 3359067) (lf 1253527) (lf 1253527)) (node (lf 16711622839) (lf 837753097467314200) (lf 16711622839) (lf 16711622839)) (node (lf 1777875) (lf 9298077853035035983936) (lf 1777875) (lf 1777875)) (node (lf 141303419314385) (lf 855780696961564720) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1315106069256880132) (lf 136352529055779) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953575607) (lf 100067101294638) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 950352988990685192) (lf 794719) (lf 794719)) (node (lf 13872496543863466033208) (lf 1153024869706203172) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 141303956119745) (lf 1044949474705473586) (lf 1204363)) (node (lf 26941189316623) (lf 900819991971561526) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 1008911876090232878) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129454243913) (lf 855771899257929736) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3211577) (lf 1071984268622545000) (lf 1171471)) (node (lf 16443220133) (lf 1135017068199903304) (lf 16443220133) (lf 16443220133)) (node (lf 936862535504150670) (lf 9298167919530025418806) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104127590573) (lf 8781496933888400261134) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988168) (lf 3309923) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064422427) (lf 8855256894083166552088) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288969) (lf 7822338331533634011208) (lf 6510288969) (lf 6510288969)) (node (lf 16846315699) (lf 114361558630456) (lf 16846315699) (lf 16846315699))) (node (node (lf 15503646887) (lf 900827138058944536) (lf 15503646887) (lf 15503646887)) (node (lf 1441187618913452080) (lf 1008906383632629814) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214162190496) (lf 116010423418930) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 8389615731) (lf 936856485773213734) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 1153029269094957112) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 864793387331960867) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 1080977167783411758) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 8781415865796572561416) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 18254004232) (lf 3547567) (lf 18254004232) (lf 18254004232)) (node (lf 34638307581975) (lf 1135020368882270286) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069898670284) (lf 8855337977568157040698) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194347) (lf 7010555462912068419604) (lf 16175194347) (lf 16175194347))) (node (node (lf 14832607393) (lf 3375473) (lf 14832607393) (lf 14832607393)) (node (lf 1548349) (lf 8265006119719660945432) (lf 1548349) (lf 1548349)) (node (lf 9150593986187708924056) (lf 9298239987019668127816) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104664576213) (lf 1071961175657136190) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15637815461) (lf 11543273518) (lf 15637815461) (lf 15637815461)) (node (lf 565315) (lf 1008911881190768704) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 950367284923760682) (lf 1990891) (lf 1990891)) (node (lf 68727329366077) (lf 8707709972986590625834) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134610055) (lf 3408153) (lf 9002893916859104002108) (lf 10134610055)) (node (lf 32439284424723) (lf 900825483422728227) (lf 32439284424723) (lf 32439284424723)) (node (lf 1495254456089550922) (lf 8264979114614571089974) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16040960235) (lf 1153022668803866632) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876947) (lf 3457357) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 1135039058432458864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 9298167921729048674362) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 828753601639153702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15100813465) (lf 3408249) (lf 15100813465) (lf 15100813465)) (node (lf 12953559213) (lf 9298077831044803428376) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8855446074954330406990) (lf 6510321749) (lf 6510321749)) (node (lf 8121147447) (lf 140753327358060) (lf 8121147447) (lf 8121147447))) (node (node (lf 58827831894059) (lf 123158389948512) (lf 58827831894059) (lf 58827831894059)) (node (lf 117111747322053) (lf 1008919577772163150) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 140749837066296) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345000124) (lf 8560118009296671146032) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155659) (lf 17249050817) (lf 1071971072335527984) (lf 155659)) (node (lf 11879686309) (lf 131952334995502) (lf 11879686309) (lf 11879686309)) (node (lf 8486430125394151096454) (lf 1135007169977434158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 140753327775852) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171595) (lf 3178801) (lf 140751448555582) (lf 1171595)) (node (lf 12685041813) (lf 1116999922857476160) (lf 12685041813) (lf 12685041813)) (node (lf 12322920488879339946054) (lf 8855355989767643299894) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788191944845590604) (lf 114359947870222) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282159251) (lf 3318163) (lf 12282159251) (lf 12282159251)) (node (lf 1515673) (lf 954846689523777560) (lf 1515673) (lf 1515673)) (node (lf 1728711) (lf 9150512907644345892928) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014896) (lf 1062946279820984368) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15369347237) (lf 819738698689306648) (lf 15369347237) (lf 15369347237)) (node (lf 1564859) (lf 112161729380398) (lf 1564859) (lf 1564859)) (node (lf 1585320401457348696) (lf 116012436488200) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956283625) (lf 1153051257985663012) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597587) (lf 3195139) (lf 1153049059901898802) (lf 1597587)) (node (lf 61026184060943) (lf 927848737836482614) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 927851479636181038) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044900) (lf 1062937482117349384) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301723143) (lf 3195197) (lf 140753327751276) (lf 5301723143)) (node (lf 1098981675520901268) (lf 954875284275494988) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 114912858317001) (lf 7379562422871689527354) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855504637150434525356) (lf 1062963870799069198) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6789122479188201341064) (lf 3228009) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105016045559987) (lf 7379535382582227583000) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973286937) (lf 8265069196502723313736) (lf 5973286937) (lf 5973286937)) (node (lf 66528306159701) (lf 140749837697080) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11879637157) (lf 954870333587488792) (lf 11879637157) (lf 11879637157)) (node (lf 141300197744801) (lf 864793394579767354) (lf 141300197744801) (lf 141300197744801)) (node (lf 942183) (lf 130856044986478) (lf 942183) (lf 942183)) (node (lf 8255266875) (lf 1153051258119880742) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221666949) (lf 3375377) (lf 1153049060304551992) (lf 13221666949)) (node (lf 1450033) (lf 900827140340645946) (lf 1450033) (lf 1450033)) (node (lf 13893214411) (lf 1135023662652096558) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 936845488643506184) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3422724115) (lf 3260741) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 1117009268907638868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 8265060181606887161914) (lf 696403) (lf 696403)) (node (lf 16175194319) (lf 1153024868632461332) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805764239) (lf 3482023) (lf 10805764239) (lf 10805764239)) (node (lf 173731159187514) (lf 7527172385566955733016) (lf 173731159187514) (lf 173731159187514)) (node (lf 680011) (lf 8265096220299510841420) (lf 680011) (lf 680011)) (node (lf 139104933028053) (lf 1044942876427747396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416589961) (lf 102266125443130) (lf 12416589961) (lf 12416589961)) (node (lf 1630403) (lf 918844286689706056) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1071972721200316458) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 936856486041649194) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 1071971073140834364) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 918839882200645667) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 130305886871749) (lf 7379562420672666271798) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 8707709954294892953608) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253525) (lf 3490127) (lf 1253525) (lf 1253525)) (node (lf 9076653868811560468630) (lf 94568200912920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 7527172407557188288576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 140748629737510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 15101075617) (lf 3506553) (lf 15101075617) (lf 15101075617)) (node (lf 16980091053) (lf 9150512885654113337368) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8855446078252865290324) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 1153014974101405732) (lf 16712130791) (lf 16712130791))) (node (node (lf 10994736881380117200906) (lf 136350985904248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 125907571875973) (lf 1117009267364134996) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 116012436914236) (lf 15638241477) (lf 15638241477)) (node (lf 17249034487) (lf 7010609521500759752752) (lf 17249034487) (lf 17249034487))))) (node (node (node (node (lf 1138821) (lf 17248952545) (lf 9003074054247129382960) (lf 1138821)) (node (lf 12684992677) (lf 138549404860462) (lf 12684992677) (lf 12684992677)) (node (lf 57729259986953) (lf 1008908577555300398) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 6936615357632695353352) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3162419) (lf 1044949475913433156) (lf 13624270987)) (node (lf 16443138197) (lf 927851485340483656) (lf 16443138197) (lf 16443138197)) (node (lf 131405666967755) (lf 9150512902146787754038) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639757) (lf 140748226936846) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1134990677302951960) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 9150539929242110165056) (lf 1630359) (lf 1630359)) (node (lf 9445818463007429755056) (lf 828760198708920370) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1368103) (lf 837753097467224088) (lf 1368103) (lf 1368103)) (node (lf 35738356260913) (lf 131952938975278) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345441489) (lf 140751649488910) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303956054201) (lf 6567833615037838524454) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 7231970454783723536440) (lf 2483101701)) (node (lf 34637770743823) (lf 1008906383028650038) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107132035209) (lf 1117002666804314158) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196226605860028488) (lf 6936714436824497684488) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13892706439) (lf 3162431) (lf 1153051262549065832) (lf 13892706439)) (node (lf 34638441930803) (lf 1117004870861127756) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595529) (lf 8265006138411358617658) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856929839) (lf 1153051256509267982) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7969822190145161576584) (lf 3178861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610995) (lf 8264979098121896673304) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 8265096218100487585864) (lf 16711885013) (lf 16711885013)) (node (lf 66528306045013) (lf 1044938478381236284) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416589991) (lf 1080971123154092056) (lf 12416589991) (lf 12416589991)) (node (lf 106115288670369) (lf 1008908582655885370) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925349) (lf 950352990869733412) (lf 1925349) (lf 1925349)) (node (lf 16980598971) (lf 7231916403891613597738) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617319431) (lf 3490065) (lf 1153055657374416952) (lf 2617319431)) (node (lf 7583834161) (lf 954865386523361338) (lf 7583834161) (lf 7583834161)) (node (lf 13893197963) (lf 1117024657037197358) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 6936804508817045258248) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 945853788350218387) (lf 3375433) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802102669491) (lf 1117015860944044067) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 8265069188806141919290) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 1153051256911921172) (lf 1974385) (lf 1974385))) (node (node (lf 10738647182) (lf 3178869) (lf 10738647182) (lf 10738647182)) (node (lf 12953559227) (lf 8855337958876459368472) (lf 12953559227) (lf 12953559227)) (node (lf 1810643) (lf 8855446073854818779212) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 130855843659886) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 828759099600830600) (lf 105564659540032) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336097181701) (lf 1080973873275338824) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315726437) (lf 950363986791481392) (lf 7315726437) (lf 7315726437)) (node (lf 141304224768237) (lf 140751448391722) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1677795333) (lf 3260709) (lf 9003056046445689634876) (lf 1677795333)) (node (lf 16308953267) (lf 927848738507571264) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323589) (lf 8265006136212335362102) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 8781505937789120135176) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 66524279136281) (lf 900814493675225112) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 8855337980866691924032) (lf 974937) (lf 974937)) (node (lf 141303419363505) (lf 846770199171924010) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 417827) (lf 3375485) (lf 417827) (lf 417827)) (node (lf 35738356211759) (lf 9150539907251877609496) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980386013) (lf 9298239993616737894484) (lf 16980386013) (lf 16980386013)) (node (lf 2023655) (lf 1153018272636338212) (lf 2023655) (lf 2023655))) (node (node (lf 837764100167843978) (lf 138550008840259) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412634141899923931268) (lf 1135030262943416416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 140750105501756) (lf 15906676901) (lf 15906676901)) (node (lf 17248936127) (lf 8707709976285125509168) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1138823) (lf 141304224751841) (lf 8707709977384637136946) (lf 1138823)) (node (lf 34637904994347) (lf 864791188308672547) (lf 34637904994347) (lf 34637904994347)) (node (lf 12101532535098123534344) (lf 900825483422728238) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15503777959) (lf 936830095480487944) (lf 15503777959) (lf 15503777959))) (node (node (lf 1417349) (lf 3326259) (lf 1153049061109858372) (lf 1417349)) (node (lf 12416491669) (lf 1008916280780783688) (lf 12416491669) (lf 12416491669)) (node (lf 113813078204559) (lf 9150539923744552026166) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091597) (lf 1153019370671587342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330428896601853558792) (lf 3162467) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624193466427) (lf 7527091320773662916632) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510288981) (lf 9298167925027583557696) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 140749435043890) (lf 16577896691) (lf 16577896691))) (node (node (lf 10847144907794593103878) (lf 864774695634100248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 864791195556511798) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214430691536) (lf 116009483894820) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 9187586568371679461560) (lf 936852087726637094) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 8560145035292481929272) (lf 4630814725)) (node (lf 61027123585063) (lf 1080971125167358006) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262138234951729288) (lf 1080976068271767598) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 6494019600652427411464) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 18253725704) (lf 3440961) (lf 1153055660864077932) (lf 18253725704)) (node (lf 31339772698647) (lf 1008919579315667022) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353741) (lf 7527172404258653405242) (lf 132506252353741) (lf 132506252353741)) (node (lf 61029808201775) (lf 1062937482922655764) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1319061) (lf 3342701) (lf 1319061) (lf 1319061)) (node (lf 1126004373065261234) (lf 7379562404179991855128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101272217) (lf 8855446071655795523656) (lf 15101272217) (lf 15101272217)) (node (lf 13724936101522781798484) (lf 140750106132540) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15637880999) (lf 1116999920173121560) (lf 15637880999) (lf 15637880999)) (node (lf 9445602264933595545760) (lf 900825490133680192) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925351) (lf 950357389318963242) (lf 1925351) (lf 1925351)) (node (lf 16846315707) (lf 8707664936990316838954) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 1153025970828460092) (lf 9597689991)) (node (lf 132504104607917) (lf 1080971125435793466) (lf 132504104607917) (lf 132504104607917)) (node (lf 59929625468997) (lf 7379535399074901999670) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 8560117987306438590472) (lf 7315742795) (lf 7315742795))) (node (node (lf 1243006692703223812) (lf 3490121) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 100617327796375) (lf 1135030262339436640) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 9150539925943575281722) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 114360216453156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1319065) (lf 3309941) (lf 1319065) (lf 1319065)) (node (lf 16980091067) (lf 7822338305145354944536) (lf 16980091067) (lf 16980091067)) (node (lf 2056403) (lf 9298239989218691383372) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513108) (lf 1071984265401319528) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1044936280432230536) (lf 116561320181844) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734412128261) (lf 1008918478260535372) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 116012436832306) (lf 7852630117) (lf 7852630117)) (node (lf 141304224653533) (lf 1153019372953288752) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10268778629) (lf 3211559) (lf 1153051259596275772) (lf 10268778629)) (node (lf 102816619585683) (lf 1008913531800387648) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306960629957) (lf 7600959378354602573878) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 1044949471886901256) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 1080958478770372632) (lf 1515703) (lf 1515703)) (node (lf 974919) (lf 7822338327135587500096) (lf 974919) (lf 974919)) (node (lf 132507057856689) (lf 1098971778305130538) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1466531) (lf 3473789) (lf 1466531) (lf 1466531)) (node (lf 106115691405495) (lf 9298167903037351002136) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810645) (lf 9298276029010826690656) (lf 1810645) (lf 1810645)) (node (lf 66528440393785) (lf 1153022670682914852) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1053944578863022218) (lf 107214866432046) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302198343) (lf 837769590141796398) (lf 5302198343) (lf 5302198343)) (node (lf 9003074085041038983332) (lf 116012436979780) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140754267586798) (lf 936853187909369904) (lf 140754267586798) (lf 140754267586798)))))) (node (node (node (node (node (lf 90119) (lf 17249050873) (lf 1153029268558086192) (lf 90119)) (node (lf 11611234469) (lf 116561319460910) (lf 11611234469) (lf 11611234469)) (node (lf 13490512007) (lf 1008906378532012078) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 17181573215) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3244331) (lf 1062963874020294718) (lf 2885804043)) (node (lf 12416606357) (lf 1116998268757737507) (lf 12416606357) (lf 12416606357)) (node (lf 1695823) (lf 9298059833138968330294) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 1153049057083326472) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10268893319) (lf 3391835) (lf 10268893319) (lf 10268893319)) (node (lf 1581241) (lf 864774695634190360) (lf 1581241) (lf 1581241)) (node (lf 1777863) (lf 7822347334334842257472) (lf 1777863) (lf 1777863)) (node (lf 141303419314353) (lf 882802294725836848) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1315106069256880132) (lf 94568939978776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1581247) (lf 102266124582958) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 828737103797354504) (lf 778319) (lf 778319)) (node (lf 113643491687329514818043960) (lf 936856485638996004) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335435) (lf 9482761497348356702400) (lf 1062963873214988338) (lf 1335435)) (node (lf 61026184060967) (lf 900827140072210486) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 1080969471201902638) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642341) (lf 882793497022201864) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3154239499) (lf 3277113) (lf 140753059315816) (lf 3154239499)) (node (lf 16443023509) (lf 1135017070347386952) (lf 16443023509) (lf 16443023509)) (node (lf 1071971074416656526) (lf 9150666024534118629430) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104127393965) (lf 1153024868229808142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028832560971784) (lf 3342691) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 67624059232299) (lf 9150404799263056248856) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120967257) (lf 9150503904843137646664) (lf 8120967257) (lf 8120967257)) (node (lf 9224480056519836713138) (lf 1062950677867495480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15503515783) (lf 918823944382414872) (lf 15503515783) (lf 15503515783)) (node (lf 106115691389105) (lf 1080963977670688822) (lf 106115691389105) (lf 106115691389105)) (node (lf 843877) (lf 116010826072120) (lf 843877) (lf 843877)) (node (lf 8389615723) (lf 1098992669428711462) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1220741) (lf 3211529) (lf 140751448506424) (lf 1220741)) (node (lf 91277957943850287122169870) (lf 864793393975787578) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7181279307) (lf 1008922871206674478) (lf 7181279307) (lf 7181279307)) (node (lf 16175145189) (lf 6789194527430081380360) (lf 16175145189) (lf 16175145189))) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1008922877850550356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080987069898670280) (lf 9150485882748046737466) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192090831) (lf 1153018271562596372) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1548437) (lf 3408241) (lf 1548437) (lf 1548437)) (node (lf 68723839311931) (lf 8855301930079440338968) (lf 68723839311931) (lf 68723839311931)) (node (lf 761931) (lf 9298276015816687157320) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 1098982773421408318) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416491657) (lf 13087637550) (lf 12416491657) (lf 12416491657)) (node (lf 581699) (lf 1080969475228827712) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 116012436766762) (lf 1925315) (lf 1925315)) (node (lf 68726792364093) (lf 1153024870108856362) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 1153029269363392572) (lf 11208351879)) (node (lf 63225878470707) (lf 900825489529700416) (lf 63225878470707) (lf 63225878470707)) (node (lf 1495254456089550916) (lf 8855274924974350483510) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 16846266603) (lf 7010609499510527197192) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220755) (lf 3359055) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925142) (lf 1135039060579942512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 9150666026733141884986) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 114360350670886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15101075617) (lf 3424633) (lf 15101075617) (lf 15101075617)) (node (lf 16980123837) (lf 7822347312344609701912) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 9150593980134220103758) (lf 6510321741) (lf 6510321741)) (node (lf 7986798647) (lf 140753461575790) (lf 7986798647) (lf 7986798647))) (node (node (lf 10994520702000933650442) (lf 131952939393136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125907840344261) (lf 1135020367338766414) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 140751649833016) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513899808129212) (lf 8707691961886615994416) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 548875) (lf 17249018097) (lf 1098992670099800112) (lf 548875)) (node (lf 130304007577765) (lf 131954482479150) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 864793387331960878) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 6272532570977943535624) (lf 16040927463) (lf 16040927463))) (node (node (lf 1400971) (lf 3211569) (lf 1153049060707205182) (lf 1400971)) (node (lf 16443220147) (lf 1135012670153392192) (lf 16443220147) (lf 16443220147)) (node (lf 12322848423038629232654) (lf 9150503894947532996662) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788193594314358860) (lf 1044923084010487822) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 2039993) (lf 1008889885857529880) (lf 2039993) (lf 2039993)) (node (lf 2023635) (lf 9298086860234290741312) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 1071953479075741744) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351813) (lf 819744752580083736) (lf 1351813) (lf 1351813)) (node (lf 1564855) (lf 113261241024558) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348696) (lf 140751649439752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956283609) (lf 1153052357497307172) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 1153051258925187122) (lf 7158066364012550996100)) (node (lf 34637770743847) (lf 954863187500105782) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595131529) (lf 954873077803057198) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 140748226887688) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5301985295) (lf 3244349) (lf 1099009164921700462) (lf 5301985295)) (node (lf 1098981675118133396) (lf 1008918477656555596) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 123709085573325) (lf 7527136375461634375738) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368015970476) (lf 1071971070053826574) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7969714099905612644488) (lf 3260777) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105016045559979) (lf 7527109335172172431384) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901657) (lf 8855365006862502707272) (lf 8120901657) (lf 8120901657)) (node (lf 68727329415253) (lf 855787294031331388) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416508069) (lf 1008895936929988632) (lf 12416508069) (lf 12416508069)) (node (lf 141300197728441) (lf 900822191598796858) (lf 141300197728441) (lf 141300197728441)) (node (lf 942187) (lf 134154579869812) (lf 942187) (lf 942187)) (node (lf 2072827) (lf 1153052357631524902) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3408145) (lf 8781713129760258621496) (lf 13221798021)) (node (lf 4362477615) (lf 918836589504331834) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 1080987063388209198) (lf 15772262603) (lf 15772262603)) (node (lf 16712081641) (lf 8781442887394336833544) (lf 16712081641) (lf 16712081641))) (node (node (lf 3422740499) (lf 3293509) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 1135023667417153620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942163) (lf 8855355991966666555450) (lf 942163) (lf 942163)) (node (lf 16040943823) (lf 1153029266679037972) (lf 16040943823) (lf 16040943823))) (node (node (lf 12819112087) (lf 3506545) (lf 12819112087) (lf 12819112087)) (node (lf 173731159212093) (lf 7600959361861928157208) (lf 173731159212093) (lf 173731159212093)) (node (lf 1007691) (lf 8855392030659290234956) (lf 1007691) (lf 1007691)) (node (lf 16980582645) (lf 140750643003460) (lf 16980582645) (lf 16980582645))) (node (node (lf 15637881009) (lf 107214867365946) (lf 15637881009) (lf 15637881009)) (node (lf 1663171) (lf 927851485944463432) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1098994318964588586) (lf 1597603) (lf 1597603)) (node (lf 14020088513050138345532) (lf 1044949474168602666) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 140751448539196) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 918839888039215168) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 13758980293) (lf 7527136373262611120182) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 8781496930589865377800) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295441557) (lf 3539279) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 819749700382408728) (lf 1515577) (lf 1515577)) (node (lf 9002984002601856041108) (lf 7600959383852160712768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 792727003643379754) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 3539321) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 9298086838244058185752) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 9150593983432754987092) (lf 8389369933) (lf 8389369933)) (node (lf 16712130743) (lf 6936768495413189017636) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815948431499) (lf 136352529481848) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377247941) (lf 1135023665873649748) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1044951124644003900) (lf 15638241445) (lf 15638241445)) (node (lf 17249034479) (lf 7231970450385677025328) (lf 17249034479) (lf 17249034479))))) (node (node (node (node (lf 1204357) (lf 17248952513) (lf 1153051258790969392) (lf 1204357)) (node (lf 15906218149) (lf 138551552344110) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 1080966172666970158) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 7010402333927667777544) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3195187) (lf 1062963874422947908) (lf 13624500363)) (node (lf 12685090981) (lf 954873083104755784) (lf 12685090981) (lf 12685090981)) (node (lf 114912858300559) (lf 9298086854736732602422) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 6125057700878335901710) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759301653) (lf 3490145) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638710399027) (lf 6863008534118911098904) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 9298113881832055013440) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 846774597218435122) (lf 1990771) (lf 1990771))) (node (node (lf 56628540203047) (lf 837759151089598488) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356228145) (lf 136350985551918) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622460577) (lf 950352989795991572) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445854497302812360920) (lf 6936768496512700645414) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 936852088934596664) (lf 4630585349)) (node (lf 61027123585067) (lf 1008906378532118582) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769540) (lf 1135017065582231598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 936838891573641224) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113259295359110) (lf 3350935) (lf 1153052362060709992) (lf 113259295359110)) (node (lf 31339772796967) (lf 1135019267223158860) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353743) (lf 8855301948771138011194) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856897071) (lf 792721505279934484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7969822190145161560200) (lf 3195245) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001528610987) (lf 8855274908481676066840) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 8855392028460266979400) (lf 14564368537) (lf 14564368537)) (node (lf 68727329300565) (lf 1062952876890751036) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11879637129) (lf 1116976278524944408) (lf 11879637129) (lf 11879637129)) (node (lf 141300197630113) (lf 1080966176693944378) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990885) (lf 140751649669156) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 936845490925207594) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3522833) (lf 936853188714676284) (lf 4764803079)) (node (lf 1369155863667154990) (lf 954870335869190202) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8634004080183119200394) (lf 1135039055815114798) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 7010591485112017682440) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3408201) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 1117015863829921888) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 8855364999165921312826) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 1153052356423565332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12751995030) (lf 3195253) (lf 12751995030) (lf 12751995030)) (node (lf 139101174472891) (lf 9150485864056349065240) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810635) (lf 9150593979034708475980) (lf 1810635) (lf 1810635)) (node (lf 16980549861) (lf 134154378543220) (lf 16980549861) (lf 16980549861))) (node (node (lf 1044936280432230564) (lf 107215270019136) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 55531042054213) (lf 1117002670294368328) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 116012436815920) (lf 7852597349) (lf 7852597349)) (node (lf 139105067245757) (lf 1153049059365027882) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4899151881) (lf 3309861) (lf 1153049060572987452) (lf 4899151881)) (node (lf 12550824083) (lf 954868685058244672) (lf 12550824083) (lf 12550824083)) (node (lf 14027432133) (lf 8855301946572114755638) (lf 14027432133) (lf 14027432133)) (node (lf 9224444023324234301610) (lf 936856483759947784) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408773) (lf 3473749) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023577) (lf 918828892184739864) (lf 66524816023577) (lf 66524816023577)) (node (lf 729111) (lf 9150485886046581620800) (lf 729111) (lf 729111)) (node (lf 132507191877809) (lf 855777398426681386) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1351843) (lf 3391869) (lf 1351843) (lf 1351843)) (node (lf 34638576148527) (lf 9298113859841822457880) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 9298276022413756923988) (lf 1843421) (lf 1843421)) (node (lf 2023607) (lf 1153019372147982372) (lf 2023607) (lf 2023607))) (node (node (lf 1053944578930204834) (lf 138551552737404) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670170696942895236) (lf 1117024660526923888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 140751649865788) (lf 16443547845) (lf 16443547845)) (node (lf 16846348479) (lf 8781496952580097933360) (lf 16846348479) (lf 16846348479))))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 1153024870645727282) (lf 1204359)) (node (lf 26941189349391) (lf 864791194952532022) (lf 26941189349391) (lf 26941189349391)) (node (lf 12101532535098123517960) (lf 918839882200645678) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9076870068535266164902) (lf 792721504474628104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1679493) (lf 3359031) (lf 1153051260133146692) (lf 1679493)) (node (lf 16443187365) (lf 1080973874818842696) (lf 16443187365) (lf 16443187365)) (node (lf 131405532717199) (lf 9298113876334496874550) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 1153022669206519822) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573011789929414664) (lf 3195235) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 7600878297068635340824) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 9150666030031676768320) (lf 5973385289) (lf 5973385289)) (node (lf 16846332147) (lf 846777895753318456) (lf 16846332147) (lf 16846332147))) (node (node (lf 10847144912192639614982) (lf 864780748853870616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 900819992575541302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013430876934635680) (lf 116009618112550) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 9445854497302006923448) (lf 8707709970787567370278) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1122437) (lf 3482023) (lf 9002866893062316474424) (lf 1122437)) (node (lf 61026049777679) (lf 1116992774085738550) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 1117004865827602478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016103) (lf 6789167505832317108232) (lf 16712016103) (lf 16712016103))) (node (node (lf 149536802717704) (lf 3473729) (lf 1153055660998295662) (lf 149536802717704)) (node (lf 65424767508519) (lf 1080977173353726030) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353737) (lf 7600959380553625829434) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995278) (lf 140748226986004) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12684894357) (lf 3162479) (lf 12684894357) (lf 12684894357)) (node (lf 1126004373065261226) (lf 7527136356769936703512) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885001) (lf 9150593976835685220424) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250566740) (lf 114361961283646) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15637733513) (lf 1134996726496591896) (lf 15637733513) (lf 15637733513)) (node (lf 9445602264933595480224) (lf 918839888643194944) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1990887) (lf 950360687853895722) (lf 1990887) (lf 1990887)) (node (lf 16846250171) (lf 1153019372550635562) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3293461) (lf 936856487249608764) (lf 10134560903)) (node (lf 16174817457) (lf 1116994973108994106) (lf 16174817457) (lf 16174817457)) (node (lf 12249124504285601153092) (lf 7527109351664846848054) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742763) (lf 8707691939896383438856) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243039678052057092) (lf 3375437) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135801968418983) (lf 1135030264486920288) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 9298113878533520130106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662171696) (lf 140748495519780) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1581217) (lf 3342709) (lf 1581217) (lf 1581217)) (node (lf 12685107373) (lf 8265060162915189489688) (lf 12685107373) (lf 12685107373)) (node (lf 2056395) (lf 9298276018015710412876) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 140753058922600) (lf 2023543) (lf 2023543))) (node (node (lf 1044936280432214152) (lf 123156845821987) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681079912863791333380) (lf 1117004869317623884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1062965522482430002) (lf 7315693637) (lf 7315693637)) (node (lf 139104664395965) (lf 6936804530807277813808) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13490004101) (lf 3227943) (lf 1153052359107919932) (lf 13490004101)) (node (lf 133603213631667) (lf 1080969471201902627) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832738501) (lf 7822320307239519846454) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478797) (lf 1062963870396416008) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3691192343) (lf 3408215) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 1116987275789402136) (lf 12416639129) (lf 12416639129)) (node (lf 581655) (lf 8265060184905422045248) (lf 581655) (lf 581655)) (node (lf 141303419347153) (lf 140748898172970) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 9150666008041444212760) (lf 12953575611) (lf 12953575611)) (node (lf 16980353229) (lf 9298276037806919712880) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 8560136017098110894116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 97318390292645) (lf 107215269134382) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302181895) (lf 864791188308672558) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 1062965523690389572) (lf 1892455) (lf 1892455)) (node (lf 140754267586750) (lf 8707718983484380266544) (lf 140754267586750) (lf 140754267586750)))))))
set_option maxRecDepth 524288 in
private def p42214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21fa30bc5b1107a249a206c3cd00d2128430b840ca2ab197c0f451538fea3a128a8c6a9229f199c3348560a283095c43d8971111906a62e8802f0352174401787792217044c175495983d2197c10b8e7e915b21f44b9888482a706b40a948a386320ca488c8e528d0f225441588ab06910eae33581f882a70eac7418153114517760668268888308bc8a08e4282a7054c73983ab1d06110418b8686888308340a989591c860eac741910b1c76070472d81531ce60aec1d58e8302e2177470e80931c32071414980591cfa394c22080cd1159442e0bb834503ea442c149833ca28308f411d912ca26f07e43388e8092b3070472d81531ce638ec15d83ab1d0605c42ee8e1d045e0c640e282931cfa394c30380cd033622b68a1826882a70eac74182a51cd2054c7218e3b02e2177470e81c11cb607141498e7d1ca6181c06682b7063e09a444b882f10fa44dc0cd415387563a0c71d85dd041a070472d8177009207141498e7d1ca60adc0478e1d1ca6033430381711b1a07e40fa85c70ce20c547408269112e20bc43e819b088208fc0288e19005e054c06a48a3854a39a242fc7011d09216e4b888a28d0f0a4c72943ab9c761a1c1d581c51cf90eae10691411ca6070472d82bb1ce60a2c734885f0f8a39fc74283ab10b5217e8a08e530516070472d877f0bae177470e8607115a18c420791490e7e256441888af10be18b22fdc3cb009e17ec1fa485f841a070472d82bb1ce6453c42f8e7ea29f1b5c8a6ce8522971fd4740514989b2137473b89578796013c2fd83f6915b08340e08e5b0efe175c8a08e530bba3874495882f115a24dc4ab873f0e72136426e85af1cee0f2c02785fb07f21164145885f0d1a39fa463c33321c5217e734834f07223a1442dc70104c11a1e71d91411ca6177470e820d0382396c0e28e7d0bae1dfc303885b09b2137473b83cb009e17ec1fc83f708b2103c14586311cd224ac497882f106a24dc4538e8522921b5438086f51cfe3a043e286590d0d216e71d81c51cfa181c0e08e5b0efe175c8a08e530e52177470e81771b1a217c73b83cb009e17ec145885b0c5a18c436a840f07ee0fd42bc84ed0a0e142429a8531118e0bec452882f12ae1cfc3e08e851c520edc41348c78daa39a41e58e3b1cfa181c72d877f0bae1ca40b883911d0a0e4c4138e730f821fc43fa873f0fd23a0430f895508da1a5441584a304ea21ec64a86b90335216e0b88929125620ac417887b10b6110400088c690bf071473e86070382396c3bf85d702e2177470e803b10be1b543168929125620ac417887b10b61104463c00901bd217e2ee8e1d0076071473e8607041a070472d877f0bae05c442f882b10f6066c8a488a5105e255c463873ea293396c17d914787220982463c20d2282394c3e088c71cfe1f1488cc28b1cd1231e2fa86ab0cca19ac88c485f878a175c463892912aa0f8c316873f08b21a143e086af1cfd20e641c885ea28b25c44415141841a070472d82b702e21c642ee8e1d019a09b444a882b1252228c0e28e7d0bae1dfc30382fb0c5a0e4436a82608bbb08340e08e5b0bba39fc2fa81ad038a0a8c14882a71c7639f47348e531d0605c430382b70bae1c648a087c11d0a1c0435586650cd63a047218233063e066c135914390fa25cc44b51418e3205d40e091411cb517760e08e5b05460a441538e691ca63a0c3e281750e3217748a0c1ad038a38ec73e82b70efe1ce44aa882b10f62254220913f801209b289ec01d03f144ee29991398afa13b2465c961119544de1198e81226e1bd47425137845e39cc10683a984c20ea47145135927244ce4b08872a263178401c8188a25f19d404b81faa25b3864740912b812644a633881f8a17f180431646b18ae214c42cf46af8d5e16d43584e7582e60164118819c9c9f0f4c73b4e4ba08e41bc1c9908c9c83390485c4e4580aa181c0ce4e41a17a1b5c85f4e3d9c7a390472582371c9d3906110821d1ce938f671e8e4504563902893c0970ac1384639085eb0eb9383e7088e0f1c82087c70b4e0f845208747074e119c96384411a8e3ca24b1414891c0950ac14486049866b03f9447e1d1896b92ce25a445e48db8b32165c3fe855f0945210618f8b86907f25ac4b6883f1082236c435841d09fe048a88ec94d11b5446e71d8e4d0436390a88cce4304663a0288bc255049e2c4288ac253178d444e29d88210b414446257844d0949443e33886d2a21b17140fb510b8ce607e2884c7bf0f7a1742220c607033d10ee22085070875441e1e584e70bee0fe2882c66f0cda1582881c4530ac219b425551018a8204d287fc9110c6b25e447946338c6a169c31950fd92f2244287dc44508c143e622a84aaa1ef05dc0bc81daa1eb14643f68560a1e714643fb856091db210447650f1871a3042877c30d01e604ca876c403089a12b425250eb880612a2874c7bb1001439e25c85730b3943963da87e8a1c719c40fe413783f219cc33a8560825b04dc285812ca1c3197c34450df8c02198436150dd8216056a86dc6cf016d1a8e2f586548d2b1a5435185d0a1b31a5c35285d0a1af020421e50d58a5e0bd43c250d38b0a14742b2858ea1a3159c2c850cf8ace1182866ce811cfe1b6472650cb8b0a14a42c950c98ace431e2c2858b8a52162a862c0910ac1430e0b98237063207a2860c16f0309) (q (ReplayFast.packedGroup 6 0x20ba418c1531c9a002c7218e53063e20bc1c2c21d070a39ca417c19102a639340e481af1cb60e640d98e7d0016390c0b981e9110620ac44688ab04ae0d2c36a86db0dba1f047408e7f0cca1aaa1c2c00b1c86054c726822122990cbe110821f1d02386430c820580ce06aa0e4c385050a394c0c581c9110e20c444c83850016054c88d832f062a08120e4ce3b070a072473e86070016054c88d8e43124620bc18a832e905f05cc0f481e70b5e001c006819d228609ba1c2c00b02a6446c71d8e4302e6396c1c288591ca60adc0cd887d105e221444b89591cd20c7c44a85af03d125660058e4302e60a8c70e80cd04da1c648b649238016390c0b98959063e257242cc3851cb6002c0a9911b1c76390c0b988591ce60aec0cd887d105e221449189590632257610a8e689247002c72181731c76054c88d83851cb6216473982bb033621f4417888510f620ac49488ab1c9a0e5c0ee85ef05160a4c4518e691d0607a48aa834b0b52195c85f8e7e90b3054c72d8e4d12ba0e140058153223638ec721828b1cd20a4c74188591cfe197c3e29165223121660a981dd0bde216433286e503161aac3fc86ad0afe0a2c3fa87e490b3062c1c2815303ba17bc72d88590016446c71d8e431c9a36347408661221a4464415888d04ae248c866818f05220a4c70e8e8322e6028c5e18581090213c288cc17310f6220c0ce800703d544360a98e4d12bb0e6488c48418732095a1c2c18b031e16b40a9800b223638ec7218173226e0e14734828b0546394c70e910d019a001c4ae4385a26e054c2d58e5b0016446c72181731c9a0e6442081e9114639cc5c48385170921060a98e5b226e07742f78e3b0c123a042d685ab0b4e002c88d8e4302e62214417887d0332001c8868e5305220a4c70e8e83108244b28b2c82b11560d3a89fd14d1ce544de72d8e3b0c123a0415d8356a25b054c72683990016390c0b981e9110620ac455892912aa0d2c4e2866522e642fc39e510d8016054c88d8e3b1c8605cc2d585ad0c0e07ac73e8885110e072441788311cb621f444c82b7227e06624f4c98312c52486443887f1ce921660c580850052002c0a9911b1c76390c0b98e4d02ee064442c831503ce220c443882b106222ac44c89210b5a17fc30486071d0239f40e48e5b112a394c145829304f239a474185d1073219941a589c58f8a39fa490c0850016390c0b981532236216418a81e7110a20bc43e8e3b1cea023470c489b841239ca42cc00b02a6446c4e28085004a38ec72181731c9a05dc1978e5b11363a04330860903d6220c4428887105620bc4188859115621f4490819b033a0acc15b80010012394c148828b05260a0470e8e691d061c5c1cc85b1069e1cdc06f489b82a6002c88d889a92bb09b48a181989247248c71448299052004244dc00b1c862e1c420c8a306af454c739432f8016390c14b82851cd22104729400b8016396c0a98e4d06ae0e5c73983991cd20cbc0c5817706fb023c0fa4357811e0d5c739889b1c7606cc0c581531c9a05dc89b81f503f219ac3388e810e1e2f1c5ca837d045a27a470c489b86ae39cc0c5800b1cb605dc44d82b71ca60ccc0fa83571ce6002c72d889b056e394c19982b3031605dc012910d0501226e04783571ce6062c0a98e4d02ee07d40fc86711d02089c5c4837d17090d5e0c5800b1cb6054c726817706ae20ac43d889b1c7605c411182bb0336066430480592259226e4ae808f0316054c7268177226e226c5ca5137836639f40c581531c9a05dc36e83ab1cfd27a603381f90b7a06aa4aec08f06ae20ac43d89e90016396c0a98e4d0cd619c4740870f045606cc71d8171057618240cd43578316054c7268177111a023c1ab86d504ae226e115913686af023c45581910316002c0a98e4d02ee0d5c5e389d712ba39fc86686dd0ce239f40fd860f0ba209e40d9836f1cb638ec15d889b173925760c8818b02ee19ac0fd86ab062a1f041ae895c86af22ac44681531c9a0d5c4f486711d024334115825693d3062c8bd43578322062c0bb866b03f61aac3e0831506ae25761a58e6892470eb4742489b8ee60b9244ac171056e09aa005c8950ce2002a44ac1af1c7605c40e48e7d02a6393474086db03160a5c14f82851cd23a0c72985d70e32002c3358e7f0e1e1f144f491648017002c0c5831502ee07da416c82d0021002e4ae800b040920d64b088ae841305447144205835e38ec0b8829f053a3a0c70e8719019a09ba005c1af1c76054c7268177001608941138e191d02024c338818b03f1002e005829f1d05002e0d78e3b112e20bc43e8171039239f4303819d00b23864049800b113620d44918895105622ac0bb85d70e3216c432b81f9040a08247348e7f22fb1f141a6517b82ee07e28bcc6010db618b285fc7c10d563a1436a86e70df23a0473e877f217d45de3398560a2eb0504714517389b2137473b9171879645be24083f8a2db0a94741447d88fa11b42b0516b90562254136516992e222528b3c39506320d22436c1251087210c436495d850a394a41cc73d01be20e44ae51658cb2180434485b1126a25c448e47e38fc615643f551639c52054470c514b9d0a19848a5516187960fe28afc06d0a312336466915d9282256a8adc973111d45667408e190126438a49ec83d1279455e4b8887a924f1b9c742487f9062) (ReplayFast.packedGroup 6 0x6824adc00b1c6e084c73f85e10402390c0b78183042239a432b800b1c6e05bc43789711106256c0f68315119d256e43789711106084473485bd02fa02140438e1900ce06ac16d8e73125a436c74048cf8cae002c71b816f03da0c6473988b385b6256241ec85d128221d2380c53f0ca61e721d3c16f047a066a169c5f10b061f920c4c87b11060682007c7011cfe002c71b82891d0617941698315001e05bc0c482111cd21f14459800b12ba38da0c4c00b1c6e25743808e7f001638dc1448e830bca0b4c18a816f031221cc4b088af074e390c198917d1cd10e9e4398961127221bc4b888830e0239fc0058e3705123a0c2f282d3062a003c0b79155107a39cc1d3832d1cd209843e286d521c1217e8a2886e8e031c043dd82d28e03363424187008fbb24344674701801e084c007817d1b1a1c0433581f9012e158442f86af0fba3a12493d15710dd1c0649380311c860b4c18a800f05060cfc1d38261001638dc0b786fd0dd639f4740895b0cc221bc4b8888303d208cc38049278146021472182d3062a003c0058e3702de249c35786fd0dd639f4740866103da221c4b0887312b6257601c82871c39256e00581af1c6d249e0518d8d0b064312491c5830ac122ce0c4887312c22236457834c890711c42418560907b08bc380c1b51c750fe6237856085a7002c71b82891d0617941438e1d00720a0c734800f02fa05bc0c4886f12e221ec441870107f20a0415982d105a639cc71d81a11c8611fe100837c834308bc18c81e903ce16ac00381a087f3002c71b816f0bca00e40c48875128221740be80c701be00b400b80251b1a136426e8e7707f2223472143f9840220f489785b50ce60fe423f8560911b137473b800b1c6e05bc2f28039031221cc4b088af127222342f685f31cfa39fc3e2834d10620c6489f488d89ba39dc26c802d002e002c71b85e507f245cc22c8e7f0f8a197c3464701801638dc0b782891d0617941438e1d00720624439896112720a0c734800f02fa16dc2e285cb0e2e1c947428701116639fc44687c104261aaa446c17d001e0a1c70e82831cd20a2474185b70b8a172c38b8725116639fc0058e3702de179401c818910ea25044ad873d09ba2232459c00b1c6e05bc2f28039031221cc4b0893910ea25044ad8d8d0f8a1cf426c84dd1cee012c1fc845908fe1a34862865f1c8620f610081fa90631b5c41e4701801638dc2f286d50dea1c044184897880e00ba418ce811cfe1f1441e473b878a13741f0400f9c9a20c4007831505a605f40058e370e7606ac0de86191cfa3a042ed86db112e390c19883331cd239cc1158922912f002c71b816f04421984415c1e9110e258443981828e770c540058e3700ce38641418e69112e21bc439897112c2220c457882b1c86087c043873a801f20c41698e4d02fa002c71b816f070a22cc4ac81fd1c8625742df87170e4206ac741805100ce06f42f28e191cfa021c0c1886f12e2220c425891d03d6003c32f8e811cfe249c369848701612576459817d05a625640fe8e43070a0a0400f81ab112e06f42ff861910de39f474089710db6198449f86c092b305f42de85c50356007c140400f8cc21804007492d8cc2430a491c897072a231e438915b04ad22ce16988a382fa228a1c2c17d070a228e00e8025035616fc140438582fa228c0d5801f00ce0a0470c85c5043e0e12451c5bd0c3207f474082211c8520c6726817d1c7620c4112911b044e088c70c8e811ce6024c4634831906225c44378896828f00e40a38e1c912f002c71b885b05123a0a448c5f1001638dc018803d007239dc70e83cb09ce45ba42dc16f0bca060a418ce3b02fa002c71b816f050e0a0c1448e1d1cd23a0c418885b1c8620bc18c8e731d0a1fd474086090cc24462446ce77009645ca42dc00b1c6e05bc7348039030221cc4b089390bca2234338866b138a216a446c08f03f9216e73f8e81219a20f632c86889063002c71b816f1c9a387401c818110e625844578e3b062a20bc4158e42905f220c43d81e903ce16ac003819c90570c541998e73072a0d223d0c87312c222bc1a4473b82de079a1c2c1fd1c850d5e36a86a8865f14cc28c41c982de06020d7c16f0bb606220a9c04d220d002e0c581c90016390c19786611d0216ac0d78e5b02a639a41458e530e760ad41ab41538016390c197865f1cfe17d43308e810cae16bc2d481c9036639f40d78e5b02a639341cc83851ce60c6449386ab1d0a1f043ec834b1d0622cc3bf8739107a257a1c2c00b1c86452c197c1c9036639f419786011d020e14734882f06ad0e160058e4302a639341c281c9035e396c0d98e7d054a3a0c3bf828b1ca60cbc3008e81105639cc5cb87f50f331e6428487a0905707240d78e5b0016390c0b981531c9a0e5c45182b503d20bec42d8882865f20c4734828b1ca620ac19782b30e77002c721817305460a9470e8e83019a1c648b5873a905720c4734828b1ca607240d98e7d0016390c0b982a3054a387474187190bae1cec4158883123a003e0f5800f0b611cee0e481af1cb606cc73e877f0bae24a44aa86310e76103c8a44831839206cc73e81af1cb6054c726839910620a4c74185d70efe20bc73982db065e454c74086db04ae18b4448885992c224b2197c1c90016390c0a98e4d02ee0cba417c00b1c86054c726821d1146))) (q (ReplayFast.packedGroup 6 0x44f608784070a311876321861ca26f0bc41d151198e861d442e8474b84a20e8a3a0c80f0ed61d043a587af223144be3d483470f9944b62c187e6a23709c419e51198ffa443636286c90ba136362a1813087070e0c6c648738a4613344395107a1a643f61cf90e1922e436e48c88c0a19b14fc326879ea18715fc34e87e69d071dbc088827106020b9a740c0ed029539f6077814a9c770e246c6c11102ad257607580e3005d256e2bb892d8a7623d640885a091e7100c21f48cf8f421f32463c97912ed22d620f88a591e6226e4bc88d6912325a447a4883899a1474271887ba1fe434a439c4e3024223cc4bc886490d71eec3b5881307021ffa2ccc53b0b3120d60828130905f183c3fe482b8f9a163c3d0d0fd12ed18763b586370ba21ee436287fc8c371d043a585d08b3315d440e85a0888301c406143a9922e24644b64185807a06121d3c5330afa13aa1c2c57907ca13aa1bec2f70a5e04921bdc08f22510de630e861b0a310cd63dd83318eee1ffa196c96d05a7246443540b1a2d221ba036c5e90d59003e005806d001e02c40ea4209808e00ba058c0b1030221bc4b8888300da003c0be800b1c6e05bc1048e7305b6256445182d303fa3864721821122990b4e10281de8413051c1048e4300da393405882d305660e140c0886f12e2220c007817d001638dc0b7831903ce077c04382051c3107ee335808f041607ea169c06d1c9a0824721821d001e396c1cb818110de25c445a83788413003c72d806d1c9a0e5c104808f016201b4726817d21c607f433590cd118e0602104c0b100da39340be822b04524562058c00f1cb601b47268315016239cc1cb82091c860cc473487a1030108de15d8609074d081630a8204841301b472680b11ce60c540058e3702fa05bc10e8209030221bc4b88883116a20bc0f38e3b010e186470c806703560acc1bd4209816239cc0368e4d043a002c71b831502de3a0433081e9110e2584439818081630c540058e3700da39340b783331c86060443789711106454c74082210cc207a2036c17d016208241be8e4300da051e8ba8e6880db08dc73f818110de25c40a3817d00da0b4c740866112ba38ec16d80670b310b4e0a380b10dd60ea2036c2371cfe08240c0886f12e2220c0a380b102fa002c71b816f1c32021c42f8e3b05b6233c1088e810c321bac0d586d3003e01b414084a50b6e11c43564237830221bc4b88883028e05f40058e3702de197c169801d010a023411b81ea85a7051c8b182d30cbe060443789711106051c058817d001638dc0b7808710be07ac71d823905b63a0430c81ab05bb004c05142d38cbe002c71b85e1030221cc4b08939028e02c416e4209828e002c71b816f062a0ccc721818110de25c444182091cfe197c16981ec85bb116434586d5075108260a383331c86002c71b8315030221bc4b8888302de08240f382d3810e458a104cd8d028e0cd424183331c860cb40588208846f386411c82311d0238ec30c82db035508261048e19047208dc3328e80846f08e474086eb0d5e1ab43fa82d2831320d443941479136051c18a8e73016205f40058e3702de062472182371c761104417897110de060211bc1b9001638dc73e85db0312390c0a38271062a39cc0be800b1c6e05bc12081ab0c323a04330823710550906033806b02b506260a38e730162003c72d817d06620ce4734839304e22e7415d8e3b1712061c74088050482186c44841878c3219c489e81aa828f39cc058800f1cb605f4005818903b6051c734839311362eb418c8e4303ee07d44ac809305ba056a0a3ce73031222940078e5b1cfa0a3c741877f001638dc2ed814710e225cc49581871d0a002c71b85db0daa1bd431686011d01061e0588260828f002c71b816f028e061a0c4c1b91c7606247348e8501621c1c1d98260831305f40588441001e396c15d800b1c6e05bc0c0886f12e221ec0c4819b1c861824740867103ed22961d98e84913738a41db8e849123081470c48858a86216e3b5879c90970dc45c344a1862a0d22108c6610472021c0f540b182fa0804721885b1c7602c403382111cd209642508599909606aa250c4a110b638ec1008e43001e396c16d8e73042239a41c9831904e2303a250c17d10b638ec058806712b60804721800f1cb636341088e69030221c4439897312c22294457825904b6212c0d582b305b60b7416f8e7307260c6411b82fb06963a043bd8e850f821b4c41384a10a321664714484b830221bc4b888830c323a04496889a816308047218e19016208d411c913e81630804721808710b638ec4ad817d001638dc0b782111cd2221416d818110de25c4441884b03d6197c3308e7f1d021bac30c86d30356121c02880b08303002c71b816f030122160058e3702de39cc18c81e7110e258443981830bc2084c73f485b8402390c0078e5b001638dc42d82091c32217e02c823102de22140ce85a70b56060c42f895e910b05bc43d887d12e225cc4378885030616a44af485b801638dc0b78e7305760844734818912e221bc0c0c18310b606042f08e83112239fa85fc0650a31236e283850911b522c64a088b0938b1ebc3f2495b8402390c0078e5b001638dc0b786570426084473f8e690bc2256c71d818310de25c443d8883034239cc8b1895f810e08c40f5495d8466182488c41a18576) (q (ReplayFast.packedGroup 6 0x25344724853929a214a430c96910c1242e4b4896691a725e446948e192f2238238dc9830e3523fe4c188fe9153260c454488b9306222a45bc8b71285242645b893291a322dc4684401921a1002424c90d109104064a08100914f2504453485d928221722d8c9710b6120a64b88828920f25c449f471b92a61c6a2d8c91d0b61241649285b09207247c2d845539212154a480c90b0aa523fe482855291a7241c2a945039206140a430c9010a0520ee47f85028803234c200410190c20402008c83b002120ce4198010a4f7181c0cfc171033d16362c2858ca2db14cc2bc916ca4f3057493bc10502ad43563b290d4a33b05ac8ce43a789a20e9a102c179040908460b9821086f705ec1bd512182f6448293ac619221d438e0bd90e287e30f2c1f843f787960fda393c4d50e4d035626b80d4835705e40d541f582f607d2278c4d109e113ae26884ea89df13442774457879e115a1f9c3cb07e50fd61e583f483fb05ec0fe41f782f607da0fcc17b03f138de0058e369ca7003c729428182fa0a02922c539248947ce1c491f28707057c1c151f98f5e47e20fdc17b03f5439e29c90e6a37f15dc40a91bea4e71ee43db86c90c3a44643cc44e98a6a13a2938c80f0f3d49be052926d871e47ca8cbc5830e9e0dac8cb8798a4d72f0c276c53509d94906920812089db15f426880f909d949a635786851e4d499e34290aca3f71abc3428f6489db1d4c2765191973a03fc2c5c5290b0a162c092476d8a5221b486944e98b0613443a6919109d21e5c3b680f70bda1ec48fd83f4a4cb1594433c585023a162e43389691226162a436c86d1235498e3268796a4c3160c3a7836b0f5e201c3f2525f9036160c3a7836b0eda1f943f587b0a4bb1ccc5e1925b89a2495a91ac4bb096a48d45df5259829648fe1a2835b247e1f3292bc57d0e5203e42765255a3be2f0a929c0ff059d20be3ba882e8e8b1d543a2910ca4a31d945ce924f8f5e0cc28a6c729229949363f586910fcd492e3a3910ca3bf15f426880f923bd1a4634891ce8fd71a643ab87eaa493100c28c52478712044417352458ae612e42cf5243897e1692920c0ff173948fe3d48baca47b23144bf523b8e521e6244dc3fd21f6106c44d88e0a4731e6c3cf87430c3948de08291a88b1f16142c75235a1f62f024bbc52712ed48ce3b28784a4631ea4415522f8ae612bc242497792ee1f32916c9650f01479e17f91e6a4571d7c35987fca45325ac1ce522781ae45ba3d8c7b30f62174246cc96911b148968c6811ca447219c4b488bd073d48262ba920892c315d440f85a09133258444c522187521e228a9c76f0e9e454a90fc0a50d6612aa90ec4d70a31486e35c8b88a4331d943c451598a6e4562198c38f0661138626684e082cb15d429e81650b41485e274916d07d21ab290ac8e710992526371896712d22522909c53523211b9637287e2a423201c907c76b0f3520de008890d106d45663ac9158a25305ec894520d899a035c27148f9880645fa462c91911f1215e4628856a417047488dd18b10a1239e4c188e687571d3c3f2435d8f6a0d7488d412782f60eaa08ec12709ee0472904c81f237d481e44f88b8a40b462c45e519189a246428b6c4d122d90e162688384a4070ff420e5201923647fe46183a4929725344a551fd8a16145c3cd51fb8d3a1f823b6c76d0c6e1e5a8fcc80723ef1dac3ff512b8eee44ac8b951918e9a46428acc4d10af645628c3c6990d22461a875c4b521d525de3c282e585ca25da8fac8c7117544ae3dd838b225647ca8f4c52f23d1475e8eb8784a3071ca43f240fb81f6460a8f9c11102b547c62bd87e8a3df11342b051ed814a02f248bc8c11232245c86551eb8f76446a8e0c4d10afa47028f4c121065a1e12172c97912c90b8e171851705c9467e314919f0f01479e077810923cb14dc09851b5901a46d28f1c55906794786266873309c5477e3ac84eca3bb0d1c1cf433587160cd28edc11123b30e3c0ab519d8a7a042417f919ca3af18d44b2482b8b0a149c2b4882aa277134489d517b8aee45ec40c850b0b41475626683d309bd227e4c1889ea3a725943c24e7d8afa39f28e8c58512ce25a4489859293d31e144f4889e91fb260c47e8502a39f1dc43ba85d0a39b057c8e5d17b070e145c3ff51c984c60b2a8e3d0cb238b43841d1513989a244e28e1c4d1238303bc29b84eca37f12fc8dec5390b3946ee29e91a69187231446150db922e0d1c86d51b981da46de2c1836b029523ae4a688eaa36b1ebc3ff51b380ee04928d8c7590af61f928d7c309025946b622684a2a25744ac19f51ab8c521a1483851a9871a055a8d3c80b0aea16828d2c52b234718a43c451a189aa15828cbc637232e1ec43f2519f89fa10728cec0ed0261465e32191970ba1466e27f811ea33301dc08f51978d221ecc3f0458d8a4a16328cac51723270dfc0ab51918af613b2450c9691141463e090918d9226462e4b48866a3131a1485e51878eda1da42e851858aee45ba8c1c0e9005d436e86d839ea303260c44f82caa2ff1b34251517d82be45ee1c38156a2eb1ee43db85d0a2e71eec1c68804a2df1344276516d87ca13a28b5cf2107323c128b2c4d109d1458e2c1914aa2b7246448b515981de13b28a9c3010f351b962bf86650dca01b28a6c7af22970dac3f2514980ee030c89fc0a502b5) (ReplayFast.packedGroup 6 0x433c87d80a308862f0404692e3880612921f3c95307ce4b765e1844f8a66477a1f3cbc5178e2bcc294925f0b26244431a890f11ce254c2c189d313ae159496e83e70c9619043d8846f226210e428285090ac2110c227844d17824b8c052815109221acc40252e397822f1c5c486d325c31ae40578eaea2630fec28684030ac22f04221913088df160c1e884df0e520dac24087e887cf2f142b285830a5210ec1f3850508de4b7e3d78560a5bb2f145e38af30a522f242c9891b10ae244c8c592d980e24b3671b8b9d259649b21f3c58313a6275c21d843f07a20f9c286840509be1ec4394847d25830dac3f4525f92a6274c4eb853f24be38064a988072599254e5798bc50a522f2c2b48e0112a62efc2c789131236242c8c5885725822f2470e92d9177a01dc71b92d517394b665798bcb178a15a4294858f1226242c5e48e1d121e239c32892d91786134429992dba4ba4b1686a8b9d071e056c05292c50eee146296cc56915e614a42c7891b10ae244c485927f256a2e741e8838f0876056c03891eca5832f145e589531c024b0493552718ed649c2960c64f0ad22bcc2948bbf0b1e244431a830f25822ef41e984df0e524afa960c30f0c9e4b0457952c587f6100c96252c18a7e15a4294858f122218d44e989d7257e1ca426f83d1086e144c4a652bf901e1e62877c729257d254e7008bc5179615a457985290b1e244c48d890b10ae0ae45e192c11792387487780a52586254a877cbc9178a2f2c2b48af30a52163c489918b12164b645de807702b60e3c5ce8e3781fe0bd40924e1d8a16044492e90ee83032f0c7298e37030203e443a8e1d10ba033401c80dea5b32f24579916d0e52435496bd26d17394b0670082b924d5464657982ef060a464215ccbc5179615a457985290b1e246c42b891312160ae45e4927f173a04449608bbd00ee4b561c791ed02b54b065e28af30a522f2c15c8bc9256a0f442b4858f1226242c93f8b9d1236215c328843b00e23e668f6926c8573160415c4953977a24be03b80bc87af0ff424742b9861e193c3bd84cd0ad22bcc294858f1236215c488863512261b544e88953177a01dc40787990e52137c27183d7258214a42c290a7208e104408b88610c0618b4495892f10e2229c0c282fb1f120ae415f81b105263e62968c90312554b0600581df049a03124a9c64f122218d42b48af30a52254a700cbcb178e4b045df86af0d0a42b44138e0124d54b1694d8bc09c031dac5e28bc7177e1a14700856915e614a42c78911118e18d448788e7061e4b14329853f25a21e74052814d0e52146492487c907f62f042a7848ea58b13645df8af3177a01dc1e992c5212e4b4e02283f2a5a31dac329853f0f3a1ca426f87c907a21ea421b8bad0a2a0e340ad52cf8e66467a966cb8904c2249480852cb814a4b1c06152c1978a2f1c57992c1177a01dc5e585690a52163c48d885725930314963c25317114b165c48261124a3932960c58125822f0c961c3e5027a0e9a960cbc5179615a457985290b1e246c42b891312164b045e4882724fe4a645ce82fd208e046c8f690ed1d662f040578b88a5832f145e5856915e614a42c789110c6a194c1878952a57f0f4426f49538a7e274c4eb876b0f3a1ca426f83d1086e14342028751223245d422785608227044c4a952bd8a7620842ce52bba2c217cc2fb87e8a57314a495a8bcb0d3a202438a52b786c21fa295ac5650e6643fe86990ff09bd4ace47288f6a56306540ec52af814a1242956c4e10c6a24442c748ed91da253a955c0f90eb94aa6085802ea54f1a1436f52a58a160552951c0fd02a949a65df8bc724d22f2a139c27301a94a862fb83f4a53f02941fe8492a3a7148c399856d09c621cc31a850123a54a762bb859e88271d9429184cd0e6615b486a896312ca23f431a841309bd4a6e222848ea533159439992978b1e43fc271529582160352949c8a508354a4630c81aaa51f4414369528d89e217ec158528b88be19e43f15289864623fa943c83712094a16007800b05554a0e2f683f4a217068c8855241a4821e028cbc90b232e48e41e892818e5213c293fc73321a949f6092918b242d490627e8418a47318a43c552179226164a8cbc8d9121618a420c84fd0f1145563d787fc8e8b1d143fe5131a436123288ac445091943be86a8b9ca1a318840ef49838a261e724bccaf305de0c14920418f8322063c8b049778ede1e72416c82d108d25ce201843692e3010402284ea92d3018c28c49678e52257e33c87c892a70434017494d901e48e24a1c4d1242d25062c290d0927f206c8cb49378ad225da0d0c173034120fe296883e826f05ec09b461d901e1872441c565110523e625a88f8830b179c0c248318baa20c2499c17112bd061e0bd8186924b093c88a45dd82ea177248fc17322a924760b79130923314dc877419982e206622c9c5850b2509b60ba826c84d705d4135426f82ea09ba134c17504d106760b8819c833705c40cd41eb82e607aa0f3c17303cd07b60b981ec83d305cc0f443df878a0f7a1f0c3c507c10f8e1e283e2830705bc0c1448f8b0e123a271c4cd09c5137e26684de8b2316142c844938b0e124a246c587091912462c384909203246448048559232215246ec91911b9240e4b98902905b25cc41648c992e62322438c97310e124364b9893691cb)))) (q (q (ReplayFast.packedGroup 6 0x61c25d8bbf096a2f042228af30b362f1429485931226242c48788e724aa2f24963d27f25321ccc5ce930324de046c24784fd0f0949564078186912702f406280ad015202bc12b8837112548ee2cb91dea437194c32483f492f32bcc291918b112225e491d84e2a30701740415131871a11ba3cdc753061e1e6a237c7bb0ffd061e0b08bc703022bcc0c3858308de2ef426384c900ee11349668bc92262460c28292dea307160c4e989d7061e1d3c3cc879b0c7e192428787b10ac144c65e3846f15e62ef403b92cd22622f22237c1870b06060423791830a0a0dac96487af0fce1f942b085f10cd21ab28c1c46f030e2bcc5e28529178e06049638bc924a2164c488891312164b242628403259a01c492a8bbf0ace160c579852913a6275c1b5921b230610f2966cbc515e614a42c9891b10ae244c8c592cca307188432586410f021ec48c1521b977e18d41e884df24361ca43d987e30be61ab2964c7af0b060dac23d87e6a58f194c3a7830f0f3111be0c38af3178a14a45e385931226246c8c58857258e11bc0388807259a2f22963cbc503022bcc29485931226462c4858911030e160c282853f0a662f245e187af0aca158423584c5177e4b1c90d8b9d01fe0bd486a84dd02414836394920c88df2f140c08af30a52164c489918b121624440c3858308de13145df84030ace44c45e487af258e2e7407f82f521aa486409087290c42035c21e916f07a2486c5e152c7a4da0e3c3bb925d8936201290dc63511c2160c26f872906d61fa433c8466a263201c0c3446f978a060457985290b2624544a589110c6a243c47381870b062f1c2568bc10f5e44c490d843d07ca2f0c2b2846ea437188490d8bada58e1b820c3caf3178a14a45e38181179615a42c789131236462c42b92c9098a2efc35784c90d0a061c5d692cb1d1210d4219925d179238dc96b525d978a15a48c89304975b1a145e28af30a5215a42c7891312162eb429f853317922f0c94c927f02362e7417e9050975b2f143428e0d15e614a42b4858f1226242c5d68bc91c3a497486a92490eee2e725d6c071178a15a4877926a830f2f2c5e392c9177e1a140c084c9098a100c5e28af30a5215a42c78911118e23844e988270a7e194c3b592fd23221e7439487c90fa21e8c3d48345175a44ac1c69173067a0cfc149818704c2075a97ec76b0ca614fc3428071087a0f4422f854f0f921ca4187879ca5932f1c5e592fd15e62f142b485290b1e246c42b8af3177a01dc96452fda5fa2f0c29980f907094bfe2808784a5fb2f145798529179615a42c789110c6a2f1c97e92ff2532138c5e48729061e194c3cc52ff830212b45e08581178a2bcc29485690b1e244c485930125fe4c0c5e4830f0ca64c163b5879ea6072f147cccaf30a5215a42c7891b10ae244c485927f1f3143be187865321de144c3cf52ff95e601c408d92fea6032bcc284853f179249fc5ce838f24da0bf404d910b016d4bfe5e28af30a5215a42c7891312164bfc8778bc9256a1ccc3c583d10c4210f2877caf30a52163c4888635061e194c3cc90ef08794bfe5e28af30a5206042b4858f1226242c48888c7121e239c28983fb084a44c43d192ff17921ccc93f878b0f922e7436b926f09254bfe187879ea5fb16045e28af30a522f2c2b4858f122218d448788e7178e274c4eb88270a7e0c3c329876b0f3a1ca426f83d10ea24bf421e807f00f6026c01784d70216146297ec9d313ae10148ba9130a5f71dcc13a8726a5f3431405152f78ba24bd622986c709452436486892a865b38dc1969218a5d30104041418182c20602700c5bf0eb9229620f88a509bd09ce086827292a7024c89443e79c6e0cb486a418195e62f144a983e7177a01dc70092e9177e4bd495c8180a5eb159c2c6891323162364488863515e601dc29483d3127e107c20d84df17924bce27f877f02494ba67008bc507ce2ef44a98af30a521a749748bc325de2f242c98bbd15e601dc29492f19226246c8c5885725854bbe40d92130e9a04fc3f152e995e601dc29485650b1a244c8c5893f179238dc5ce926d014a4ba249fc56513a6275c8c8893ea50318a494052ed8a6a484c3a680d722ca047c1e892e589fe106a95cc03f014600740414e01978e2f141f38bbd15e601dc4a985830a524ae45e18e01179218a42c98913121623648c59281883e10741e884ff09fa047c3c080d725014ae65798bc507ce2ef403b8bc70aca1634489890b11b2462c92f8e011791497e2948629083e107427f84fd023e13743c043e7978a4ae45df856715e614a42c7891b10ae244c8c5891111c20f9c328925f17924b9421d8071258738dc7cccf9917394ae61f3925f1792254c5e292c317864ae405292eca573159457985290b1e246c42b865125d201c421d83d12572093406052eda1da2f045c480af10123aca974c56515e614a42c792d99236215c05e43e7a4be254c1f39124a44f1ca49135125978a2f1c57985291792164c489890b1222238448788e70b06274c4eb92e525b2188432586410f6244c497484390a0a1424285856124322e741c7815b224a2014975d105093e115a90cc2f524314ba65e28af30a522f242c98913231601c40e981bf1c6e2e74973c111071e1ddc17552d9978a2f1c57985291792164c48d88571226462c96c843aa5cb2efc2b383d10096) (q (ReplayFast.packedGroup 6 0x2e260c08af30a5214bc5e28599179125c640587e4924b2f1c4b88181057216645e4923b177a18a45798077101638bc7af81d1124a2e2291ec60f0da522d61e9856b116a138291dc181057214e48d35187a3ae138a4b8cbc70572160c5798bc512e213b45e485931226242c46c918b230e2ef4908c0772501461e4b8844f057138768c7858e92e32f0c4b885051c3a15148c382b9030245363d7914c9c3b2bcc4b8853f177a01dc5e28bc70aca163c48d88571226462c0c08bad1c3925c65e28af3178e15942c789132316236448582b912e22ef403b925f17921d3c1879210975b0ae40c08b9d81ae46da4b8cbc7178a2bcc2b2858f122218d44b88b9d230e131420182b9179224544a58913231606048db80d7008e138c0518455011a4a8c25581210d661dfc5d65187973a0ae45e2836b0aca163c48886350b0606048db80d708f6138c39491258f5e1fa25cecbc50aca163c4888635057206046d587af173a44928a6c583236e011c97c4b9d85720dac2c18181236e120c06b87e90e52138a4b8c2b90e9e194c18788070f3123d602583f487b348f43e442b983022bcc15c851b0a4614a42978bc3178a2f242be88f485732f2c0c08af305722f0c268857d07b2461c8a6923b178a14c435891130b4212f43858bc90e0a495c1f38b9d0afa03e417e916f09d61d6c1fa85fb12e2077a91dd14d177a15a42c789111226231c46c918b09da2f242be818115e603e49359258a29b06048a6518787b20ae45e18bcb03022bcc03b8bbd229b3d8c5e285690b1e244446385690a6615f40c080f922de1ca492c4e1d823e4b2c95149d5816a05524e8c08d014513a629886b108ee13aa1eccaf305722f0c2768bc907b22f1c5e580f909d20f9c5ce818123b513a62be84d10e52495c27885310a660f445e28bbd0ad2163c314891311b2107a1ecc0f9178e15f45e5818115e601dc5de8533070a45bc5df86af0d0a3af408d89d724d10ae65e584e91c3a06048ec82b90aee444c1ec8bc8912712f425b8bbf17820f4c1fe929309bd0f660c0918715e50ae65e584e911262ef470e91d90daa15b457989d513a22f142c78911123618d442b84df09c60f641e980d9177e453415c48939c3a47642b6818115e63d8c5e2858f1222246c31a88c710ae138c06b80d901b648fc36a818113aa27440a58557112602f45e080a5096a4b8a8ecc7290e662f248c8c64f232138762b6818115e601dc5de8f63178a163c489890b24762f2493f8e1d23b22e7291dc6510a7e466e1879270a3230c3c95f4f63897e15dc29c859e89d32f2c0c08af309d23d8c5e48733230f0f9c8ed8b9c924b24947894f639ec606044ad4f6389d22f1c5e5856d03022bcc5e2858f23222444489891b11c218d446388d92316215c7b187291f322ef4877862110b6142c0aa80a51712249406150ef883e107426e919a9f3314fc329885a9ec715b4271923f01ae052c2c08bbf0d0a274e232854f0f9113a62748bc50aee2f1c5e5818115e601dc5de9245177e1a1435789d317921ccc7b189d724d2046c17a8ebd173a0a5496249d785420a6c0a549d3830214e447a44e9979615b40c08af30b12163c489890b09d22f24413929924fe046c5ce82fd1e5913a6579856d0b1e244431a8077177a060429f8653061e1dac5c482610f3a24947808729030f046c27141819f3206042748bc3030e48ec5e2418795e643bc5de852d0b26061c5e48af321de2ef4296807725e113a6961818717922bcc8778bbd0a5a01dc2b292f10b1d061e7cc90ef24aa061c4e989d7258e2f0c977918709d14b1e7cc8af321de2ef403b8187127e4b0a962c1110eee0e3c1734f9997963e64961c16117893e667cc8bc315e643bc5de852d00ee15a42c789131236462c42b84ed260149ae296872909e20f4420f92f30835494627f81249f3349445e48161178a2bcc8778bbd00ee3e62928c161178a061c327856d15e643bc5de852d00ee495436a818113aa27442c7830f1222244c48d87990c6a25e442b872901b2036c26f83d3177e45362588893178143be93592dd030e060425f926b0b062f14579852909762efc2b3858f122218d492a90ef229a138a91ac1a50ef2187a877d255030e060425f926b21de2f249288bc515e614a425d8bbf0ace163c48d88571226242c48888e1096a2f0436a89d513a2036406d9234a4d72f2c0c38181097e2f14579852909762efc2b3858f1226242c48788e721de2f2470e926b178613442999257258949ae0c38181097e2f14579852909762efc2b3858f1226242c48788e7096a2f0422292c6a1df49ac29f8187030212fc5e28af30a5212ec5df85670b1e246c42b8913096a2f0432892550daa27544e890ef12f201c406c80db112549560c3818115e6166c5e285290b26244c48d918b10ae495440d8bc925922ef403b92c2a593495496492dca4ab06042cd8af3178a14a42c9891b10ae244c8c592db177a01dc92a9300a5fb011404152db97964b245e184d103022bcc2cd8bc50a52164c489890b121e239c0c384bb0a662efc92a8bc91c3a4b6a964c18115e6166c5e285290b26246c42b89132316061c9648bbd00ee4bf45e5881b26034b0c5e452fd95e64b245de80770302166c92a930317914b260c38809259148d691a889309ba046c3c252d78eee0e3c40252cd80e210f2964cbcb0302) (ReplayFast.packedGroup 6 0x4f6607784eaa753149c9d48592a7af252c48a53a9a75224529eac40f0ca91f8e2f985f70fc54f4e15880d305014d262939348a25b1ebc89651cd901a1ebc8e653d195b618a454e53cf915e44cc8604fcb863e3f2a9e6c85712353db60bb817b1ed94886910858e805700ac01691ce977f18645df53cb8ae214c42d053c9886e074c21c53c78a4e163a9e2c5670b1d4f0e05a80b3005d4f0605c8e94a547029495153bf8a5201dc2c9918d1c6d4ef61e3860508024eee498862ea77313049dbc71509361c329dad2d10c5d4ece0bc817703b14ec62e085c70da54ebe2da86d2a75b06ac3ba86191009489e2be91648e8b1f9c3a287e4a3a3242c8c59226a347149c8e891a2870b14cc8b683850e52035c8f453ab82e205d416653a992961b7a9d3d35712214e962b4858ea747217406f53a18a5e0482983c52f260d489e29790d5244e04828f4c76523d14e7e2ac833ea73b0de40d5539ba1ba056c28a810f094a4e6622a802ea72f14cc1c253958cd2115a9c9c0d5005d4e46023804b09d51d163d786910e894e3e8e78802a71b15f40ab93790a16043c0ac84eb011a012c017538b8f521f32482c08d016d15369c0917c888f1534222844711fa241402b8400a7130d541df5387a1824e163179383921221e29c0c50b0a2a10f2958c62125614dfe2ed90c1124e067294bc565252d4df60af93769c3b159428e8e1ca6f7065416753778b064dda9bcc10b02ad4dde1b3814aa6eb15fc35387e6a6e721244985371893613129b7c44509211a7e34f87e6a553043c954536d8a4214ac5a851cb8ab2472a8ebc73323ad4cee2b9933aa6d71a143d487cea48714e4921536987a63d3a8ebd1d709bd4d9e1aa814a975b15ac1e98bac90e715b443953658eca4cfa9b1c7b910094d7e293935ea6c301dc2c5535f8a4214bc5b846138ad6138a212c431084a1462308c6130c2214629aec56509c54d6e28e85230a3e2d4a9accb750a5235ba9abc8e108c94d562b584652566138a9a9c17303094d460c1818983120d3a9a7d18f21914d3607f8120a6970f4c27053498f0a0ea42c753478a5e242c8c587890a0204829a2c3d312494d0e25b85a2824f082c093534183e2174299fc521267b1ccc2b69186a3d303fc8f4533b897a168a99cc5390b414cde46387cd068a052a181c08106060424880533587d603dc1d35319a63210da999c93d0d151a762bf869d09094cc63998784a4e71dac3ff927310054cbe30a81aaa65b0054041532b84a6030a994c61700e60042993c68508c94c9624d84c6a6474b44318532185ea474a98fc7291216435298ec08f03f14c6e44f8862a497492c3fe5319808a45828dad2ef06ce160c40687af0fce17c41c090e9067e46d4332817b0a1e473c98bc3cf0ac117e62fc875ca62b49fc1d490d2a627246c42b80c2a6230c2c966530f8e9e4bba986c73307cd4c2e3a886490f314c2628b815aa60f01dc314832ca607158419f93018cea025c0fc52f38e524bba978c18f05614bbe40687af0b060d9c3f252e38be219942e8520f9026483a96ec9050fba0f7a96dc7bb06794b3e1698124a59b194c3cf52cb82be0602964c19505994b1e86088d191a221e2961c64f0f314afe36886cf0ba14ade2f983f4a52702cc0aa4bad89be4acc23349258ad643ec95984de830324940c04af380ba02da0c0caf3175a060429e8105061a04c2945d15b0b1d49c6186812c975b2eb40c0853701de2bcc9388834a50302340aa5271975a06042be853701de45bc57989d6a4d31eec40252578806128a34cc97f22b61642348c6990d2148fe22288fea3b3012c1f94bcb8bee0fda5e3c3fd22292f162a1864f06261e7a5d6c92517592f0e2b2851d07a64ab25dfc06703552eb692b8bac977b1ebc3f04bad978e2eb45de8bc51786159428e8bcb247e2efc1e9858f122218d48ec84dea47f2f2c5798bc7178a2f0c2b2851d0b1e244446391d9179648fc932c5810295497e34e857f224949663da92b6a24b0dac892494d8ed625325e3c925178e495e57991b6a4ab201c3d78bc98ed61ff25e3caf3178a2eb45de8bc71786159428e818117961634489890b24aa2f243148733253245343c580d700e20bbc096525595e606040828543124a0c4c098524f892602e4370523b84fe1c9a904c6490ba1453646c890b259d2eb60c0808117592f061548e1105612eb60c080ed030215045798105025d2e26475891495e705740c049798806131249fc6650d592496076818091af0f4c44d489380c2075a3bec3d10e52459215cc80b249d06060c08af30572160c5c489250efa482440f8bbd0b42168c03b8531097a12dc5e18bbf178215ac1e983fd088a224c20d872911ae23841b5928a8efb1df407c82b9030246da3becbc517861df449f85450aca0ae45c4858f122218d43be85050aca0ae45c489250b0606045d684e309c21ca41e8836b2476453249fc77d15e60ae45c489250a7e2ef403b893e8efb2eb42b284cd15e60ae45c481810b1e243c48889130c6a462c27184e10e520f444bc8bc906d646dc07a9257177a4954280877d0241495e579856505722e242c7891312f22f24488863509c6462c46c807724ca1dfc877525595e6161415c8b89124a160c0c086512476028c04692a311fa047c1fd92cca4771a7425d84850abe1fa24bcc2b91712249440d864f12f1))) (q (ReplayFast.packedGroup 6 0x53443998ca88a9b15345bc92ef1ada03e45688ad302be0e1c9c652ef870632843b282f50a5e15ac97780d72992461c9798d7aa5df0e0c650876505ea0d8c2b5852f15a22b4c0af845926ee052c6bd855923ae0f440af838722fa4de40ac850b0a2a145c087808d100a00bc9b894d88a9b4bbc2a691e901ae149c07c8b7305ea4bc607f934ea3d30e0c07c8c9a8a9b4bbc8f48729070644ec5b98c9b06c603fc17a87292276159c22c90c90b16244c038890b060e1e6c1588621031e1532977d1e90e661ca497880d729aa4bbc5c08e1d85ea03fc70e54d587064bbc654536ba6d6055a978c36323d21ccc1c1815f26ee32a45c082f501fe136439484591c3a137418392f11e4547a61c194d529b647a29b5c159011a4daa8f4c38302be0d8c0a580d701f22dcc64d82f523d1536e2be8b7329b6326aa6ac5270ace53549be80d709c618d448893c4a9ab0e0ca6a8b811952536e86a896d22b64322a6cc03f0871535e51d8a3d005d53561c18e3707a245f4087810b0ace149c2c789131216149ca6a876521aa1e044d989b50c424e0457e803f282d535651d8a3d174e0274a0b4979887a25e421d51b78e6646dc29b8d12a36f1ca439991b71a25534e8ad93c4a35f05a407691aea9a3326c64190ff87a643faa67c4a70956100c26454cd8be2532e9f493630d51532606b80f9267e35b2a63c7bb224e0cfaa62c92b0c5d530e03b926aa51b0f44278516fa51a45ba12cc25907714a36299928ca98301840d554bf8bf613c2a5ec177055152ee3f489438a66250aa5cc58301f21d6494654b783220ac2a5ac6790e521fa2a59c94b117d52c61288aeca95f0e748fa8548a95b1ae4a5488ed0dbd52ae35c94a911da4a9aa54c6b926dd527e8fa83a091e714e425988f2929325243c45499a93e405a780d4991e01529e1d19207a40e0b2aa52c34726b2528e8fa83a4a943098c157549f9e1a166c805549ba9363cdaa4ec6830cfa240aa4dd07d0b3641aaa4ccfe30b363faa275c5770a6213aaa3ec52f05ee1e22810c63b0c8e45d280ec0ed28f93f260c581d49f7b3ef47e49021063e416a7ded01d1f8a0c5c7de501d86520c6480e5497879a134c28c5495a7b214dc95091b6a92709dca48c10301a9523e2828511026152360be817905d13b0e7f78ff909ba3b0aa45c5ed22c152267ea902b063e41baa43c4cd0ad6234aa42d36f11da1b823c1c78309ea1e2aa41c629116951162909444a9030ac41548721050151fe0a58369014551f60409270a36f03bc89c4209a36e039c104547b8afa0d6ca3cc0f9029551de29c84b30b3d51d62b783d323ad4db62bb936ca8e7141c2cf536d8a6203e48b7534b8ad64d2a9b5c10f01a200ba9acc56f26d50f9e29783e6865b14bc19640958aae025245ac51f116948e629292388f0f14bc3c352b58bb6060a90cd35f26b138de28e92b48f3714bc90c471b8a5e38da267c5350f351006267871a878f0f1c20051eb8a5e4db20fac09303e90d761c591ea830b0e241ae416f82de061223fc17b08fd50b639185c50b7e1b4c3928804a55b14742b292ac8f9714c43e5517b82d650b20b3c16722f54e6625484a708164e62a38c15d029551be2c6946d922a252c371546b84be205c1dd54698eea1dc48ba910d10010cbe268832ea3d70d6c8f5546789a215f4975c561012b0254975483582ba20d2a32c2b105521c843ae47878eca0bd43c3532b80ee4caaa31c3cb28c315f4275c0f909d5517e22283d6a8bb134c1e6854328b71dac28c5459868e4daaa2bd45513fe0ddc511545586e60dc44fc516ba2d60e4c1ca8f00a8a714a42918ac6a8a314d491349d993b21a144f553d98afa4f62917c3cb079e48baa27c5310ae24592a26c7332171512e1e593d8a88b1ccc1ec50a581025112851d0a320121b648525449937a18a44d254478ace4d229e8d3d115a551161e583cd0a8210f2a21d3dd0431435e2a083cb079a194486b54418b060f3c269943f8f6a158234ec3cb079e1a729ecc53727b150f63d783cf09a6248aa1dc3cf079a45faa1cc535286f15f427554358a6a13aa084c54309a60f343b781090a3150ce53883d314f150c617b93a0a85f0d640c582aaa413203c5e44973a7d21aa433387fc87b315b41ec84e28fa312d44b947cb8ae213aa31fc63f241119b6307866d0ba115263e585490fa150b62bb82c8a533149c94c5171809617cc8b8542b942a285c2e8542982fa05ec1a04127811e049a722c1711c89509e066803310731c6441c40b1816209ba41ec83d01b95096a0c90c0a8474804869542180de00baa0fc66103d1507638c826ea837241c4945419909221daa0bc099005d505632f81eaa827031c8b48268a8230a1419e540f8cb21a2aa06c92727fd4a261909288a8171494678540980aa4ff211ac235010e07aaa03c055033d501633081eaa70b176c36d8601270a060aa01c6db2803180431753ff80b208fc9fec60903394fee36a93e8a7f30164303819ca7ef024c87153f58b22164c2a384f3091d4fce4848880859314f42d042c78592140416353f1806a43029f7c42d0bf54fb62d385ab0d154fae35c8490a7d3199435453e78a6a15ec3a69164a7cb10bc2f6804507ed2eb628f8baca7c714949d253e18a4a164a9efc06727594f7604781fca7b719243ce4f61808a17b421783f49ebb3d8478786dd1eb9) (q (ReplayFast.packedGroup 6 0x563623b91d89e83073c7a0558b8ada5626399912e87df1d6c1f784f0aa4700eca915231868e48c2ac3c0d7268d561646183a0ab0709541d0558186b6052aabfd0c508ad55f606b933e91d70f4c4758bc6aaf7149c9d251e18ada4782abcc3e527b155de2b6912ea93f0d1c3d4949f0f9951ce2b984af28e646b2abad0e1274955ce460915b27c155c645b8878aaab0cd4aaa882691db1b844768492a3ff47fc4b7556f902a4cea97fc4f725fd55b62218464883318a4295890b083213f48d2556b86de0e8aab4c6cd2aa523ae4759562aacf0f4cab152418ad60f4c3149240aacb0d7c0a5504f861a413aab1c5210ad6137a348c7af0d215516aa28560aac30f4c64c555f86d6413aaaec255189d556e26a87730a31556610394b8aaaf0da40c055558de6554e3bb838b24d149062959240aaa30dec19f469f86da1a7aaa7d1f5073941961e99064aa9b1d5c3a385d0aa970dac3f3459d8a7212cc2ce55498432551e33c8464a483137c47b8635223a2594920511fa23e1e12aa2c7bb298e550e19f95418cea115aa9fc255074954f612780c0aa77093c582553984e250ba46dc57711b511060528440aa6f18843cd55358a1e1ff28c2c531230954ce1d19205286152b629c8403096610e2a4cc1930431225e1e6889693a7238446389d2a79f094ca56531985fa442a479c53127221f2a3c5c26129311df625984030a724c64479434fa79e0d3a20cc90b11b21e2c3be8418aa63095462b552f84aa3512a96c8bd074554ae42980c2aa53026408955278c42076a46dc8150d9a12dc9a188db0b3953ee03b94faaa4b1ddc3fe4137a24e04daa91c83310ba0372a90c76505e61e128a1c5e90ca9228617b890b231622843cd90d528620df416582cf0e3203348a147eb97e209445c9469186d6160c40487e70d221faa8a1c26f22863912a8dc0f92a35547e15885f128c946061319180aa3b1ccc3e6524b831606023f5c7af06d6160c40487eb2496458aa8dc75b22711d563aa86a50fd1546631486e08d3f1ebc404869e91d723ac47b55178ab612aaa8ac1ab0812186425554f58b6653d2a89c5b90b821952a88c3d32129543e25586f30949543610186aeaa171ba43fe550987a62ccaa83c0771c5d154e4308552aa0b062c9e9d3d30555536e2be84f12276536c47a47cb8a62461495087ca88cf025c0fe446388c6151c233480d901a4b42a81c629214d387640c8e1ca50710ac94153cf8bce4f3a8f0c52123c154063dd833ea9ff125c2b054fd8be619a435454fb8a56467aa7cc03d0bce4b1c1f054f78bd21954a7ac5bd0d5119ae33581fca78338bc9e08f12a9e71f1485a54f180ee235a793c40700f610f2716ce2d1e4d53be10b86aea9db16d42e2875ca9d714842978b729c5b3af408d8e2ca09f062c15850499fce412436d904ea983075ca6081dea9d30804a5c54e78bee53960259160a5e7536497953778afa0a7c9bb54e38eee200aa70cfeb20a61b6c82654df84261abaa6ec18b0431536e2f885f309e153662db85c50d51535635992a6a9a314842958d34a99302bc9b754bf8e52184aa5cc08f01454eee0f7833ea73f462c09153798afa4dde89d94bea5e717c43ae52d585ea1d9448588a121aa0b2c394826305594b463d787e6a49b15f42b051e988060cba02bc60500ae0f1e1e393ba8a9f24442a788e108c146de2be84f0a30f063c0ec48939126077a89ec6930ba1224e4498082877f0aa419c821884bb156440b838110020efc9cf825d06f5407640b8e1d87020ef21dcc307077129fe36687af249a1ff23d3c7a725a106160c2854d1a3203b493c8567071e31dc3b285270b1e244c485815d237234848db878505de20d480e853719ea43fc689454d820a45f20c2c54d1a322d1c0c28cf514fe4efc63b4a7f8ace33d403b8a7e95070daca5c4a7f8222149c2c7891b10ae4b520c2c54d1a32149c5a3818518ee0bd453f80d725e129fe07f82f50eca103c29385670b0a29fc541858f121e244448992f111c2242c2c5879b21aa175c394913b1a26133439684dd11fa181422390ce830b153468c85670a4e163c48886351c3a035c07c8d1323c2184c69087290b060dac0c28cb7022211641c7815b0eee1ebc40287e926e24bac8908dc71bf60c646f64e1d8a9a387468984d1266a14cc1398a851502060404c802f0eee44f270ec1110a9a34642938567168e116470e8d2106d6163c48d8857071e056c052808d017a0bf48c38729056201240c580a2a30f01c468c85270b1e244c48589110c6a220c26f83d102361e143c1875f0c4210ec3d79371100938763bd854d0f82209c39984d9022234642938567168e11642c78e371226246c1e8890b10ae4a640c083691c3a1e143c1875f0a0218842c58071071e200c21d937102b538763e0877b05de046c0c5946505620aa42da85f104e2031412694428a9b0e0c2a68e1d16f2328469e852f05ea47a406b838319421d9407c94c91ada35ec2b592f3230d47a61c18ca10eca057c9bb8d7b28ea4de46b64e1da3d2534470e80f929a947a6a688e1d23d153461b18e1d29a2057c0a5857d29ab2dcc9df8d36a9a3057c1c18c9b26f315f4977c363029538761c192ef01ae2f0c5aa8e1d19054bbe29385670706057c9bb92ef26f243fc39993bf17014de61c1815f26ee4bbc6a2931516a94bbe26c85270ace) (ReplayFast.packedGroup 6 0x41aab4bc0d726f953cea7990b8ad2b00f4963d2c707bd5a4e9dd802e914b0f4c45255d18d8e495a1f0c0330bae105c26e83e12ba218c2a03c035280e5a4649390c0ad1f089c361568d8f5e160c0b091a710161414284850b0ffa4bac0aa55fdabfa25fab45c38706c6057c8e5968982965a1e07a936aad0b1494945d28b07415a0e0ae9236ad030bcc1ba839eacff0d1c1b9839eacfb0c3c0c5863f03ad59ee0b08e3aacf314ecb3bc57702c216828a9c38f22a559d60b091a6ace718743db9208ace315a4294928b2cb559be1288373074159b626a8518a53b14f494e566b820a59a60768d8d862236328a9c1112c25207629d881d22a5599e371894f22b6164ab0cc0ff05ea0482ad3cdd50fea376aad1c36d04c14b769848804a2d74f14b0c890e92430f1496e45a9ab4645acad38f1e83cf248449940b18ed6200a006c1e703d2000c00685a90b5e02c486048cd8bc6233211ac65f0469233626e873b119a1cfa77acef71e5e0c5c1948ef4a9cb17b4a724ef7862e0c7c77b41ed8cbe07b2b32d13521815036a0690c0acc71784860886f228a197c49956618db2503a38ec71d0e460aba9d1d3a310e9597e38c826cacbb179401c90c0ac7f0adcb1f488991022224844c19d000e07aa7a2d0891e8a166c849565b85e247729a6c2f1269946ce29691b2acb3035c1ec565780ba2412b2ac45909b20f4c713d1d91c4d594e40f9342aca3033406e564fac9625e4264564d9ce2105c833564b8a7e14ec264564988a612aab23c01f004a02dab22c6db0dba42ea910c52724414e9e2b784450d0a4e9c2c8564392824f369e680c0ac830e3423790e90a2e254c0ad563fa2ae45a4a0385ad04d958f629386290b1a0ea43c0563b9e1e1fd478956398f5e2024198536b827a4daa464c5d91c8a0f7c464887cac6f179cb1ac871218158ce04981fcac630174041962f802a02dab16c255181158ae1c695458f765512b14d2eb261113de27b84ff0839589e3dd917312a60cfa9d6d3ad27be5896087815aac47057c97741198a5a13fc08c841ca35f04148d7836301da055401f926513a14bbe2be80f925dd58862938592ac3f14bc17b8784ac3b1b343d79208ac370164112819c92e31ebc2ba89708a8f160c3da83610fcd13ce87680a504aa0302246c945129e239c8ad85910b26151c279848cac33161c2b3923e977b15ec5de44f986ea1d2a244c4f90912234ab0bc7771009585619a877703fa19cc3fe561382c2055ab08c7bb0ff9583e20b83dea95f0ccc87151dd86e24772981c3910f822e345ca86af04c21a1412a8f0ca483095490085908bf30d842fc51e784aa2e522fcc7b526050ab62fc82aca30b479c29087330ada44bc4bd890b2a42476c5c2430383022e342b7918517221ccc1818965118e44bc8f3d237170d46165c686850daa1f04357877b23ce2e14920872901e646144138f64a48306041798685246e2e1c1a3837104aa52ba181c7330a4254849208b8506062e2a8fdc6d50f8214ec40885a10ae647ec5c655e38b021a9c1b687e8a9fb15a42c8535d8a3a4d72a68c51d2bc548ee3b9923aa697149ca68446d88da53f24acc51f2695119e33a846691470b6c19988a30a9725640fe44478a96111a976c57b25d9474617a91d0a1df14b487751978a56465a8a6c51f2299104e07f8412870b0bd41c2530d8a424c32939c80f24e5229628f88a4a8b315bca2c560da1a634eab05c0712c13194c21e5607a112421c36b9084978b1dac4078bc4ab0b561448d56058a4a14746955603860a1e72b00c08303b9463e8c790caabff18fc0ef55fda2b64e92afdc5690aca35daa5bc307296d57e629493a4abef43842c955f5a08a105c82654b5aac652d422f52bb80964aeaaf9c2fd03bd57c63dd833f026e0dec287926887af02941eb404f809e0fda34ac6950e8e17443ab8694abdf09541278c16a62f134c98b55ed849e2e1a2fcc5f90551542e37f950aaaa305040509550abd71b3441354bd82fa52f2af4c6a70fd1509e8699426abcf1ea42b493a52bcb1e843e755e38aca137aaf0c4d709aa0a02aefc4dd193d577612a8ba6abb70dac86155d981420602aebc651086d49f603b927cabab149c31485931226561c8cb55d3a0de1f1485655d1919224aa9cbd16d052a4e5aae7c58109a203e41fc84f0ab9b039c139519f80ee467aa61c0f92985572e07c84f0ab930c647db55c78e661e02ae2c077018546862e89109234146c61b591b084fb09f406a55c38c5251baae0c30d00f956fe17f80ed0259430e3d78809218551a6a3487fea97f05f40bb82a90556035ca5f55bd8be64582addc0352b6717848605143ab663cb2417c5e103051a8e41791430d461f82adcc2f305ee2c8aadbd229234956d6a588afcab673c4c1cc8f3cab6322dc44055af87fa4f84ad6c90f11ce4452945d28b11811a5697d86950fd15426a848b2ea9270394a4955ab82fa05e417655a9a7ae1b82ad3c393072e3c0aad2cf590fea3cfaad1d16b1e5d56860be817b0675567e3f19160ab3b0d7464451f18eb247c2acdc3fd083545962f985f122c923b635c88ecab3325b48ad957aab2f1ae412350bf80d242faacac74925f5564e38388269c5b1abc716559180ba00ba998c5212661563e3999240a8eb14aca3a55318a4215b4399952105ca44ba078c24f2a6101f603e80f10259))))) (q (q (q (ReplayFast.packedGroup 6 0x44c2650c7c508c5326e3b588112261046693580d7023a047c3bf8118990715ec2b04c77881e0f4c8d74c098a561ccc9a24ba7a79a1642592c3511c3928f61e9959a9477505c04f466f849e3cf4ad18f12813f027c28485a9195259d404f876b194e5ad463b8ca1164a0bdc29787710eea16a465487af0ebe14242c18a3b147a0dac8ef8c9b21a6244c48587850e521fa486c8ba6813f5ad463b8f012d6a31dc6048ca7282e2c9417b866f1942149ca62891b1186215c1d1836f26d644fc641809f116b0294060409f8b5232a43d78c9b06d65ad463b8c09194e505c59282f70cde32842c1815b21ba142c07e85110a2a043c3b68071116a431404f94d6916b1ebc4028561218a4aec45a8438a27f49f4ae280fd227d4daea62891b10ae505c59285a91952113c9b554c58cde32842d48ca921a64f8464d844f1905505e2d48ca924b705748dc4e2587a6400a646c15d2cd530262d48ca9100e3022633c7af236130262d48ca90e9e1ebc8b1466f8cde14f4592466f8b5232a4337874f194e0dac2c196b518ee0bdc0b089d71b4e160c3d7968d1016120c3f3466f8b52106465445a98b52058433796b5191a302463387c1104e44c2337cc8d194e19bc17785090ebe389465095790a4e244c48593310f0a496c64d538d81f244e2646c30f0cdf19bc5928c0918ce1f04b5a8c7706b6389465095790a52244c4858c8d194e209c17b903b174e3c047f596af2262080c3af90510f8a1e12646ce25194255e448d88570cde2c9429496b518ee13b464d876b1e02323406b92970e521c049b5cc831e4f01dc0624c8d974e062c2768c9b1c4a3284abc89110c6a19bc59285290ad23024633835b147628f405082b105523234394827729a243fc1e88c830a7e194c793897900fe5abc0f788969e4f3c9c21e807f282d38960b085a88cdf05742d4c7c12d6a31dc33785a9194e209c7128f2d05ee2c940828b9300e24daa712c7c12d6a19bc2d48827194e3284abc89131216244431a8c0918ce0bbc5d380a1191a3d64a3d830d0316132464d8b251dbe103c8f080db0e6638dc99896370f060f6c3b194c48b530c3c6048c67235216a43378ca12af2244431a8c0918ce28ec51e8517020a2c9471280771906194c38093810e520f44a68838d1936139c9c64e25ad6a31dc6048c671c420e34712835b0726388a2d4d6b518ee3024633807126d6145c1c6815906b6589cb5782010b514daeb5a8c770cde3284abc891b10ae05540528f01018519be2bb8c0918ce28ec51e8ba72aca011c1c6936a88af19bc22b552da31654b2abcc569274a434c4a0858d0a52326c6468c832af22c92604d6b518ee3024b5896b518ee0d1c3d4816102ba328459285690a52163c488891b118e230c3e6839f07421ca417795dd06d2062c09e82b0ad635ac465396b712b63282b5bd6b1194e13b464d856d2d6a31dc1a3851d0b1e246c46196b718130dcc60456b7ad6a31dc78083a0ad635ad463b83470f525adc592853d194220ac39487332d615adeb5a8c7705ee5aec64d87332aee260446196b52d6e31dab5dd6b518ee0bdc1a38a3b147a03e49c6836f2d72328487e957aad7315f407c814b06d24e3426893cb0a6213ac358939108ee1fc497c56b7acfe3022b5aca3d14760e1c0af81572d6a4aa404e8ba6ad6b0e1c0af808d02b15aceb43938ca35f47647a5416982d246bab58d1c119350b8e0be817905c5583e2ec960ead5f1eec1c6833ead5b16b40cf50898c12198411990889267455c8a28e750b5624cab55c15d02a9386670c84171d515aa67e684171c855a9e1c691f8ad4b17a4354546d84aa51b42c856a3a0fe3f1c1198fa2a2030d1cb374d8d861a040e040910081cb040c0728d8cad43041c4ea5225a44a163ab4fc74f2d3b0c3c961569b86e60c0a7a2c34717713d0e7a186d71e89009e0108027016d114622880b6ac5b05f40bd8342a6070414921c835039a04ba8fdc36904c146762b5868526621ccc4e9896491db02bc47651859a3e094c614511d849e3152780c24f2c5914f629e8e8381da2e761868834972703b49384b8f8fde431445a856092e355fc2b049618bca4fc2475c10502a922d6882849508ad1696385826086070c0c5c9441986d625c21c4c3891d050c0e0b085a5172a0c0c0b3818104c209547894303883215cc181892d172d0c0e2d28b95083249145c5830315da18a440c818105ee098403b82551c3e3c040e98f0a8b4b55bc20cc419102a10642d28b97104b15dc88945a5a7962e445c6841924862e2c1e9830315da148c4128b990e66559c47888f711ce44744758559116a169428487fd0d661b345e38b8e916b12dc45a48eba7962e445c6841924862e2c1e9830315da148c9a188b5971e01dcacd48258832490c5c593cb17222e342ba89612ca61ebc2d18509171e1ff4a8586b30fc21ca44754419971a0c0c5768b9508322e5c4128b990aea202c9e5933917222e2c3148077173a22d2412cb95171a1f0434286af26063d9440c818088332e545c6859917321abc342969b030220947b2430386062e5c20c882122f510661818b970b322e648fd8b94860715dc29e85a110165a748ce8b85172a14f42d0881903020bcc5cc8303230a49145c88b8b083248dc12a88bd170e0d1c1b8839cad3b14f42bb88150b415a6e2cc930317315a6683690690dae) (q (ReplayFast.packedGroup 6 0x6041e3804f17f2164c48d8857121e222c1968bab02222e6412883050ede0dcc1c7815b05d6098405281952b8a37541248bd90d7214fc9248be6878f0cb45d583c706862eea1e3cbfb17320f040c08373173e2c0417b8529049e57dc1d143c1865a0e0c5d5432d973e2c041968bf50a520f1c5fd84ed17de434c488891b0c6a230c18789f11f321ca494b94d101ae0f441e0818105e2013c20843c18ca614fc1878bf509da2fbc869891b10ae057c1b192650782093412f80c513eb01c44bc43c182be204c1e049f1865a2fd41e38bfb09da2fbc8698913231615945cf8b0101fe2f649b0919900ee0bc406b818125960d8c9328be1257259521e3cb9f16020cb45fa80ff277e2f641e38bef070a14cc5f090c9122615f48e843c7973e2c041968bf5277e2f6417a87650a52161407f89f513e2133426c856521a61db44878913123601c4039889f11fa242c8c588c307f643543cd93a10e521cd430280d709ba2f545dd8db103020dc4165839f07464a2412a93b508960f1a6d8c15f06c636c25eacb9f16020bd407f891312161e6c310890f113e1d943bd835b17a936c618394b724ca1bf47914bd58f760e34b57833d2c82098c166819517aa10f421f8bdf2c4e145c8be88270e1612ec8c34bdf82b24b740af86f3104d2f561c685090a16140eb13815a865b0584196441197f213e45cc432d973e2c045e68bfb05ea14bc3b280ff013e46cc983807710862fe41968bd517be140c1fe8be7096e10425efc8151b612f5640a8db288231ac420783fb082238a47a592d3008a460c8884b9f973e15340c04b9fad062f5429e8bf521a6246c4618bd717562eec1b8815d1732093c1d18b9f05e62fea5ebc38f24f12f564fb8bee964b02945d349f78afa03bc8e0853702ba275c41a49f381e613ba267c3071649013e5e68bf50ed6203c267804f21a613b45f744cf86de11bc5dd83731731013e48d88c31226462c407876b17aa2f345fa8529074609344f98bab01fe0494038864f061e4b0c26781df219a1d4402795f517b127ce4fb89f3179f0c145e74bd593ee27cc17782f117562f3e327880f129a4b0c28387430ea23e548869234979b05844ad4b9f85e259ac5804343aaa60e2c3dd91f312a609c41a1482584c23c0a26dc1052d55027e29e809e88a30984789409f813e114426d8bd688a3027c57a816703020bdc2288bd5102a4f2c5e885232ade16242bb85a10a165a348ed815717b22e7c181836f0e66505a3c5c24f0605136e04f8451104a2f52228c09f0b12136c5e784510d720c0a26dc09f09b62f342b984af28e6168c2cf87f50a16055a228c09f02ce060426d8bcd04aa1b542c4848708a22ebc181826106e658da228c57323521eec1c68511021e1584228815889b7027c26d8bd90d0a1b5422c86af02ce060412a878a89b71164b46409f82ce027c26d89871312491457b8539030215dc99c91a71602204457f91db15de0bcc3b2919d2d722be226dc09f0a72059c8d384da93d702941b7815889b71b5492286af0a7215dca3b9339030209545ef8f6313d606045f384db23b62eaa26dc44504aa15dc17883a3117622f447084db125a2fea26dd18b121603fc8e890d528622fbc26d84dd08c13d8e922857703020dbc7b191db02b2055c5d585110a2e0dc45dd87bb2b034bac9344f638a7249142bb933917be060412a86d50d5e27aa5efc18104aa15dc2c48be110222f7c8ed8ba11ec60dd41814f638eca03fc29782f7223e0e8c39988bd23a22f6a4f5c6850f15279e4938e44813f059c7b191db15fa14e404f818112b62fdc3b282f1234e2fdc2bb89eb13ce06045fc96b917d6474c399933101ae2594ac088c72aee2eda9dac7350e5a4ed28ccc52d23315b1e1c794e2ad775aec969812cad8b05e40bb81d6ad8710d426456c1a3662f4ab5fc65303b95af689a816eac1f00dcb07449380ee0ff405780c3242a124a1cdc39b23653e563a8874322ea44345e4440d881a056a7c9cf931f2e0c7c7ca56bb809a0fcab5bc0ff23654e260af9388ad6b12d492b48a58ad62292b58c0d726991d162bd87af0e8959d68c6934c8dd7199437586aca50711dc941563f8bda23d297cc11b006601e2414c6070c5e4fcc73a43f980960fe497c417382e6021c02988288d87241c36147df862a0a023ebc7d70fbe4be42358560ac771c2c4135637ac763c12acdc9090c5d1cee01d873aab330334b1f4955a2ae2552abcc42d253a020aa0ec0cd283955d626e8f4e8e73179420b896110ea21e48ae89090e7216b431846fd80960fd489d916080db1bf403652b7808a4ada9b9c63126e601e2ab9c40f01051ece35786ad0b061ecc862556589ba00ec41cc0cd107122863b288a0a9af01dc17b8629074622f446c918b09ee46caa62c76505e6566499854958a421ccc8ee896b2a41505e3b2824f223d4dae07f91d0873748141cd5305900e4c1294ed49507e505ae0b5929ca59b14fc3b7830525994d16468816ea653019c05b52bb80ea4ca2935c03f010548ae9548518826b150c09a431385e60e7209ac31302691a7e2c1869ea427093c1d0520f85e655cc1d151af868e55d41d0511585e647723f0c155004600a405b447d8af61344909874d27ce1f84026847d256d21862c291152456218289fc5350ea63c06185920e9c3b0bdc97f94309953481408e4ca78ed6) (ReplayFast.packedGroup 6 0x123429e89a10d3a2a341e5801b079a00a454887a90aee2af453c88dd0c4218a45358539086e12e45388685288a058406b947e91bb2a345488abd14f21ccc2b687a90a5e383c3e68db112fe25ec29c88dd1216467c5354e0f951a2a4453c87330ada1ea42dc83450302062c70787c90d0a02845384e0f8e6625fc4bd88c5121647843c180d705de51926d8c52f14a61d7c3b294970222288a55ec53128c5294e3e688c72459123625d8a85065605b424686b913fd12365428a8d14fa05b41e583cd091a29e4869890f1226245447388d912962af45358a53134202042a084392bb21312529c16d151a2a1453e848d14f2434c489890b287a294a246ca8d14fa0f2c9ec89a121961234487891311ce236455e94630a6629aa55ec52b0c520ff46d84a7587960f3453a44bb89761f5c53e4a758a7212fcaeb47d7902a00a4011967702c2142c55e469d879e134c2ba92de89770cac34e84bb21ae29ac3eb943d15211f5e54683cb0b721f043d493e31222231c18693d901da29e439987cd068a492ca3244bb8d3a05b41958a8d07960f344d090c714ea243c489807100ee239c4858a6b0ca210f421d85090a6612ec53c8a71088a1f5c529ca9124fe294a3ebc7af10121ff44ff86b3015e124234ec01b09a615a42b38a9114e21a7c861869d0fae497a53ac9a106562a34863891323161c6c529cabf14450cae18a816d0036171c014802306560c243b58f1914a6385c4d08a910ad2431c48d885713fe07f405b80af1f2a030c1268253150a203c53a92cd071e020c7074a7593fe2684863891b10ae3e540618253150a17040118a23035629d27cac0771f2a14fc5354a758c9e268407f90c71236215c00d80230b16030c177824d14ea58027cac3cb079a01c403b960914d5385e1c38023005222a2529c76b179a0cac53e881314a614fc9884a53979a0cac53e816d06120e1c5298a391362006c014802301062a7403b80b7141602bc1bb8e169e332f341958f19261e29f278cc309065605b478c930f24aa1acc4d090c9121e239c9b780af13fd3c663d7930f14e215fc98b4ef78a3a43fa560cf2f1dee3c6255dc4ed158d22a60af80b702b115460578a16865b04140148023230d0cae195832d06122f344d8432b865a05b4184832b07af50f44e0432b86121dac1a38ac113260444888838f157614fc4d689a521a6243c45488e706020b9c131832b06e6262a195c7a9065615441eb815a95830dc41a3830909da26b4869891b1186484c4c547e182221f8253ac30f219926ae2768aca865b0cb44d5943d157e290a516c38f23f126ae0b689ab065a2f3418a8a2d21a6244446395770e522b0453a8ac5957e272a560c34702da26ac869891b11860e7c55f945494eb0bbc55f836914e92afe1c78a5294eb172ca824a538052008c088901c945b00a401190ab14710cb60b689ab05e22f341969671068e148c8ee88bb117a231c8c59577269a13744f283cb06d202848338ab1101e4d64569432d86e20bc407f8bcd02da26ac2668587287a2b7c3b6856521a6441c038890f1236227c461832d074609340508ab9088a4a241638195061e3f224d5ca2d2cf228b44d58a53287a2b3a529cac728a61dacb3893a51462243c0888f95071e239c29f94e31532056c359929e945b26ac403880f10222b3c5658ac728a60d1c9d2891b11862816b378a06935714d4a31416d940a05b45e68ac0899f1ca4abb416d940a133c4d5816d14ea0f2c17b91b514a650f40b08ac523b628b43b284eb157d46d6502913d8f7615dc98b4abd816e055255dc5350ede525a502d43d099e26ac0b68a75227a2b0417b8abd0a522b149d2891b11862aec5028a529577133c4d587bb262e15f455d931506ba28b2502d67f140944f655e913d14a646363b5913122e6203c9d8513d899e26ac0b68a750052008ca1e8ac52ce228b4855c111071e407605b815a957f2aec554d3310e66259449bc8c72aed133e267853d1579133e267943d1589133e1848ac107964f6455d873302ba49e40b68a75071a476c5298a2d068e1ea43b282f3126d0c26082945c82db0c240b691b5158905b6183815f061251ec0af830906aa4074184816d227a2b040af8355099e035c0a5858115522aec39987c10b9616e43ae85c7157e1aa434284c52155133e89e8ac1157605b494c8abc82db0c240b684ce86134734562913d15820e0c5168765005a172c140830913560bd40af92ef157655f48e6913d0b960e0c016828106c64632184c3630796172c18493d901da0ab28c6c307055927ce29b89f2a30f02dcb55513d86c60c2c0af913590260e1c1de51118ede3e5608894969eef157428c4f6d8cb21784344913527e13d8e9e6858e9e471a6c89e4db38bae105c39d4db1a49e480a5fdc5770b452fe6009962e85bb023416e890497eb03fc17a93a1231a4f1a079c0f323c92fbe327870c97cf05dc0be8f7702ee3e1418f8f6c97c3075499781de97b315fc8f74bd585e213e2228c04f1016013c2288bbb82ce0602228c16108a24cecb4646a381fe1a8a228c5890606093c1c8845097570bc41798afe973f52cc36f4b998e9a1f92450c8a111792c061d189f1a40a46ca351c0770a5a0bc4208d52d02490f1e1a287e687831ebc351404f809e2fd419691531755013e1968bab078e013c1c48bba809f2e7c58085290782))) (q (ReplayFast.packedGroup 6 0x1eec98b857d11ba50f42e580a90ef616e43ae87bb262e158c293858f157e244c485838d0b1205b41e583cd24f224dc3a5850b0a2e44c48b988270d661bcc37695af086e121454c8a2724fe2a9a49bcab9145626a498a8aac815324dc054802d1482296a529c99b105626d2054cbcd015129068c680a8947b14a45ea90e1278913d62b384f509fa56b42c749858ed6203cb0849378152261449b4993a87a298a49bc589005a0f2c1e68937098a46344c98a4d0a7e194c21b49379c2e05b4016882b126d26b629f843c926f294452489371226246c46c918b118626b452b851d1482286c88881090a7e266c52680771479290618489fd133628c61278a0586ea44da4d6c3cb0a6a4f642be9111133650d450d85292d6122a6014802306fe22a24c2c8dd1309264e2c4840f098e00b452e816d0052008c4fe80b727624b824c2c02d0142273a49bc3cb29fa434c53193e714ad20ae3b5880f226102a6054802d227a2982054c16d015200a401180b7105626f456d816d005a2984a208aeb0ad2431c48788e710661acc9b78ab511bb1604430c7bb262d20ce3dd838d25b920ae0168a61020a1d2e0148023071a4072312c029004602dc8f9448d8e662b1a242c3cb135226944e089ad0e660f4c84c43c38e520f2c39995cb158d0cae4d6873313810c8e565873315cd02b63998aa6805b385c55f8323015a0cac016848d078628ec51c8161065a49144c9825514560bdca52874a87870c8c056832b005a12341e5876505e60f0c5698161248a2acc31284eb0ade121456543c3891a00b419580ad06460dc417987650fc2095445e890b105650f456f83c32662146c46e482b85e614e40b09677248a15dc98b81610b8e16e4a1e87ef0fe21aa47908f051e863d023f0c25507450c8e056832b005a12340b68abf065a0c8a3e6c2550b530bcc1d143238a4e164c48d88c3081e1f3417b85a90e960dc41d18255064516a61a385692ce249042d447cd932644541eb474ba87a290a312d43d15cd112e1b9874a815b2afc195802d091a02b486b8a75147226c4adc844a890b1214ac4444b8a5e0f0ca1e8ade87871d941e59115117a242ca9093310e521f5c56340ad865600b4246816d0a4e18941e185931222231ca1e8a430f520d1c2b495890f9a1ca405643c38daa103c191c37105e61d9429385870786164c48789131236227c485918b118654843c49115073e175c1eb80ff0e364d349d582cf059600cc3038323064220e49da84cd0aca112c47f47d78a66489a312d0d7005916c6460915b2c4115461a3856d0a421ea43998a52890b0b94998432b865612342428adb005a15444de943d15d659c455f8a408aa31a7456685410aa2435c571455195b60f3c26983cd21a62444463943d020a49e457590f328b2160455a44858656121429e89bc890b1214405802d0a7259da242c48d065600b457584851302230c0b087e12cb62902242caeb068e05848df924515c64d6455a41018eb213c2016d43d02020cac0169513091a0f0c41384850aa21f5c56d8985154657ec5758acd27c61ea41a38911118e44bc3e787370e5e19ec4f7882b0c4a1b5c2d8818b10de060c9d88f8e90570d1c1b490768faf172c2dc8101065612340168827090a1d74a8987d727a22b7ca268ac68faf172c2dc8101065612340168827090a15443ae951307961f5c5538acf0c52434c84e90b91226137476980ed13820bdc9a347d7865612340168101104e12142a8934b068e15a42c789111236231c461912f0e6628122a8cae315a62b9c56590d30e6624dc488448586560f2c2428a9f15c62b4c573856927c6244448d88c7118644bc39489f3136a0bdcb3f8a0e890b0cac1e583cf0aa22b6c5518aeb27c61ea41a385691222231ca2c87cf156a19e42bc84c7090915462be85510656544ca259449098e429a2a8c4d90656544c1e582f70afa1f5c3d4834701f213c4394882b0aa24132415c82b27a11f5e17b8adf2baa2a9a2a8c551079642742e585b925560a2414f8ed3205a3e2c01d80cd274643022a8c3cb213a178c2f390b9053e3e2a1eac2f1236504062bb802900464c5c05b816102aa056428587f12ced00b63eb848d005a2a741958aa3287a2a9c1a387a9079620ac39487331c322a62016ce0f158a05b422c848d0656130429293c5121e239ca2f891b118624444638567005a15443d483470f9a02a439485510e66029488a926d015b0f2c70c8a30805b14949e2890f11ce517c01680a9815e284a016c3cb0786172c0168525278a243c473945f015a02a41fe8445178e1acc48d88c31226159c18a85870f5e2024701909b1002549443083d506de0a0481581752512033c1cf883305e60bdc0804ac59c1e12341958ac527c224444638f19287a2ae278cc7a9068e15a478c87cc958b383c24680a1065627bc4e38373049e483c5624f198e520f2c55a8733155a386607c91b69c1f383c55880a113c9383e1958adb02da11642608e0f1c32105c78c83cb0052008c05b8ea89c3305b41958adb08b2130470783cb003600a40118f950106282c05b80af1c313e561fe8f950a560f2c47488d908360f4c9ec8ac69f2b11141fe8f949c1f111429583fd1c1e107446a88e71f2b123c78cc0af1415383e0388077136236c60ae8b9291bb518c563469d8a66518a25dc73314f1123619584bb150a) (q (ReplayFast.packedGroup 6 0x280c2578f430ae60d9c92285a3125a280432a880b1032284c31486ab22be084c785436782c204221a9c10902c20424507802d0796006c01183530b3215d48d3880b2376284ca3b85310782262c5008a070c520f4c04180771cf10d4e0848a0f005a285c1a98a130aee2af4a3b8a072b1e28021a9c95b0213283c01683cf079a16e408483670776280c26484a3239a285c9f4868506a50d9e084838706ce271c126815f06ca0ee21ddc0a1138d0d9e0848367142614fc50583cb079a0e1c0af815924f202944c590cb1236215c81743678212282cb1089131236245448588571296283c01683cf0b8e172c1e685c10b720f1c25583bb0d6650ac36f83670b0619e440643c78796029406183870706057c038927902ae27e49c0953713150eee01683cf079a12ac87686b3254e280a084ca0b141e27fc8af810913fa0f1c50996211236245442b894b2882285c413856909e628048988509077513ce5078a0b078e284cb108915129604244fe915f005a0f3c1e686290dc21acc5ef84a2878f282c1e38a0127c2246c42b810913fa457c4f9802d079e0f3425288dd09910f1e08489fd141627fc8af8a0f0a7e13b450390d30aca246c48a885712960eee505802d2882285c1dd84f314050eee01683cb079e0f3434292a728da1acc31084ab088210f2084ca0b07960eec5098109078e432c869898b27b2281a1e3c53f22be27fc1e583cd1236215c1e380a5205f582c06143c7922a252c48d88c31222231c29f8a0f005a0f3c2e385cb079a17042dc84ab21da1acc50186e128b21884a15930523f20bbcab541098776284c50589ff22be283c2e085b90b8e172c01683cf079a28049f0891b122a230c42b894b021250ac4f984ab094a1acc26487af23f2201c36f857f06de19e41e383a093e7029406195c500e2262c082815d026904264ff834707420dbca2b8109131604448a443bb9416457c507802d07960f3c1e696211236245442b894b13e6281c1dd84a50946029435980c30dc201c43108629087628024f9c5c10b72171c2e58a0b13fe588448888c70aca5624a1e942a8777172c2dc85c70b82283c4ff83bb2856271c050844f09910eee50596211226462c46c890b1222231c1e585692b121ea48978347140e1ca43e789f30776262a5efca0b13fe284cb1089131216510450b87bb2aaa27e43b282f326624c5c2be8a06877714bc0168685140612b42bc921114010d4e01686b3141615a48c389151296271c48888c70f821b3481786df049a457c8c6835302be3d4a1a9c02d10d60d4c1c0849b060e2f7c1dd518d941615a401490e313fa1ea43e789c7068a53728c3c591141540be1e580290ab21e8c3fc87ef0f5e1eec8488a1721c627f42b48fd906520c64817907d0f9e25fc147828d22b613c48698a06a2bf457c542825313fd457e12a824f141d06260c490c0a26f0bec1a582b30fbd43fe046849b265124362ea86011062243431750d78dee4dc2466c03b119913ee0ae9302891313ec24450ab871a589a464c03711914266296927c9dd3094c7744ee18ada3b82520c03d148140b62979618a057178cab2501d86fe4e22541c44f15053bde2b38ef69c1f179c7074fc982ba5a827cac4532ba11cee2f1873a9ebb15d4b2940958ab6025204bc0972a813d6ea1d802c9e8748bc0164f41849e0602223c56b29690f261e484468d2b15fc34a4f1981fe4b52171c52d25d906a617181a89e1b15eca5d43bf86b20efa782c529269d29fe4048a7e9df714a49784ee9815e52aa770c52123ad23ce05793ce8ae315c44794e1781f24dda707c03d07c501ae0d5806b22bd2f1e3de923a958b176c01c9386957f046c03c4a758b0215f48b04a418bce4b1a50dc21f010e50524c9cf650dae3d7a49bc51102a922a62b0851102ad218604981588faf14442b0474b9eba1d2c36c86db1eb51d2e78686d71e1518963128ee904423b82312c22704363bea0f4c2210cc20c7c0f444efa352145c8b9448d86e630121d3c271285e07e2196c48d15bd09760c58bc082db429c85686d7216102a62628f58805b02a4196802d04ba266c297816d14b615dc0b093170f46385c52482f70f5e476c5318abd1436295c3b2933d0ada1ccc99880d7266e259212ec32d02da02a489e89b128822b7c1d3815f0706464c51c850b0eca0bd4a318ac72afa0e9c0af835526ce0dfc8ca85c70b8249a412e86d2874f44f40b6944115be02a419689b114fa0bdc3128a390eca03fc1d38ac72662258c44f835b071a4b6c13182cb06ea282a1d3c57d10c105b60b6832d015200b41d388a9133629341c193bf143512163b280ff11f90e9e45480a9005a266c1d3848514c61a7452b8383262a286a242c485089e295a242c5272d2e4a5a1d3c02d01520e9c52b873314c65a5c0168a5721a6244c8c580a91336149cb0c838314350e9e39483cb0fad05b60548527005a05b41e583cd090a2924196899b05ee1d2c1d38071126e163c4898a410e52264c52b8533087a13bc3109586932712140168a49015229043998992948302a4293802d126e163c489890b2a422afc50d43a7874e24de2b48992874f0bdc29383cb0b1e489448980d71216462c1d3837d14ae140499889928e9729244cd82f7149a4f84489918b11b2242c1fe852700ee49f420d811d25fe137452b857d023102b60568a98890b) (ReplayFast.packedGroup 6 0x135c28685110a0a1bdc1da83b10992027404c843d22c206d42dd9420876b0d2c6dd86f703360ec49b8434b9b8e36141a580b91b210d2e6c283b502fe37241a586ef081e066c992434b9b0a0ed40bf834a876b361405c8d9103360ed46e483b106960ede3779370869737246c28035039221bc8ab80051b7e37341d6834a876b00d40e480b91b2221e4484886f22ae176ca018dcd21fe36e43038e4504a618ba1d8c45908ee29046e243af8b3637421d6c22728110d2e0de8db882ff13442d641419b8e37440bf85a5028109b620b88c882ff0504002817f1b7d09a64f381ae82ff0ed46d04141800a36fc6dd814102fe0a6c6e7417f9b7605fc0a0836b009d05fe0a0817f0bca00146df818310de21d48b4885d0532365c01c8269050636f2134cdbf0532365c6e883af03020334a0e965f2ca2037cb38873317e6066e0b08da082ff00141878dbe828337040028dbf060e06041ca8dc31ba20ec40a08dc90bb637040028dbf060e06040c18879121224f443a885d10de45a46e88d810db618049c2862d05fa0c340cd872905420a246cb8dbd007205fc066804f068e594406f85dd08260f9a0cdcdd11b8213446e78269009e1f143998dcb03362faa134c52b1ba236042ae84cb09a215543e087e908a2066c57e8beb14762fc407f90d30eda243c20a848483371bfc6e3417f8f821f644188dca828337046e880051b7e05046dc81d3060e36140c08035072a370c3fa8dcd044e502443e88710391050600281bd1b7d00160028db9028209b40bf819b10ea229c13442f9875a3742134cda11b760be41348d9085f302e40df8d8484d337046dd839900ce18540d581bf0566361417c811b13f905fe1368dbb028237041cc817f04d2086417dd2cb1b4109a66d082fb1b0a09b46dd8dc90bb6060c43c8909127a169c17d8d851b9237140028db902f227e409e8d970696103c6e3847b04d237421a5c26d1b76176c0c188770fba00146dc817909aa134c9c2873b1b9a373c30c92e285f709b4177817f00e2077a136c3b705f637340a08dc104da0e4c4f9426d800a36e417d8dcd036e361430c817905de1354269850d0a1e141413686650ba217a42f885f31b92373c3ce8dc5087a1dfc20b8cf684db00146dc82fb1b9a06dc6c28035028237046e581c910ea21dc45388b1109237440dc8dc913fe22546e390ff1b22014c1a5862904d90d2e1a5831509aa135c89b87f50de122560028db9036e361401a81c910f224f42f088950b561a224ffc50d028237040028db905f637340db8d851ba21bd40dc8dc9006a072443c893d10ee1f746e584d10a0a1f146e789ff112a4fb422c94e71b8a10f420b8cf493ff13443428dc72c1e371423b94e693fb04f46cb42fb9ba21acc0028db90ab614340db81b91b92180444a86d50dae371c6e582fb095627f217dc55d0a1e0bec40249fd9b421434282859b098a131c23a843c912b361401a81af10f224242ed84d10c5a18bc3bf840f082e373c6e2804b179520ee38584a2876f0edc6d046f19b860e4c177850f0a2236f41738317056a316a0a0c1411b4116b620784171b8a56346e345a784d601142688bcb25a60fdc6e784590be61dfc6e586dd27da18b2135c42d1b8d09a62ad850d0b361304a8784c8800b13441348da1000a066c1358dc5007a37440a88d91281a0ec21d9c7e90f8a013a1d8c7f51b990bee0a88da084d721e4484826b1b8d09b655f80ce84d7012c268928308ee3724a7383f30c0e373c207877f0c61066e0cd84d104d10016268800504d3179c2f08dc522e2372a002c00510fa21c40cdd0c10072033e6cb8009827a3682002cdc305761344002916910de002493d819f1b92169c860803d006a37149f28d84801313440008055218206bc6c285e71b924f946e240059b860aec002819b044636ec1358da0800b09a46e08dc3046e373415d850f05de14440ca82eb1b02157426585a70b5a181c306860b1b920ec46de826d112a001400480cf019a43040cc887504460dcc4538dbb05f60be4378852f107618d44fe83b30ffd27f62688c7323c2568c63d43b18c0e37246e182371b9a0aec28782ef0a22065417584d509ae05f4140835106b20ec40cc82231b761bc413043b180b201546c889f91b0909ae1348dc10762370c11b8dcd0a1e15743ff86f523f509a66e182bb0a1e0bbc288819505d6157426a84d7068a0cfc1408dbd062e09a413580092d590ede1db8dd093f300fc26984d7011a56424f9cdc30fea37424e3c5050ac1262eacc884492b725049f08d2492331c2c26448ad89a24932406c51f23a91276286849d0ac115d630494068ae700d40e444f38cc208cca0488ad03d512c619b8560878f093caae43c1861e3e621b3c57726710426084802d0d9a0d9c4ff8387102e200c28b917c86cf00b408483c1096a2804a1e8a170962280c1e38a1306ce282c29385690b1e244431a8353140e244c8c588d912160f2c27993d90afa262c08c82f725fe0df2279c109005a0f0425a8a01287a285c2588a03078e284c1b38a0b0a4e15a42c789110c6a0d4c503807100ee262c0828918878f00b4084961d021200b41b38a0b142e1b344078985016227f41c78387061227e44ff967113150f067ad8108877700b41dcc4b70aee4af21b3c02d11b604221a9c7332acd042601685c70b8216e4507810906a6)))) (q (q (ReplayFast.packedGroup 6 0x33f46a793a50cde246c1a288c325b609c44ad8c889a4b0e343dd85150a261434ac0815a957f352440c8cfd2d1a354c55f8d249a9305840b38cfd2d1a354c5ef8d259996320e1a3866e97bf46a428b913096031eec5804bcb8aee05842d14b01871a1e8689887a121d12b0612a958492b72f5461c491784aa4802337cc39049e245c66583730cde353429e857702c25a345ae91db125a354c6448d5105e203fc88a8b01117e349442994771a921d0605780c08cdf30e448b8ccb06e6093c1d088c122b6256ca7e8d530cde58846a8466f98720e445568aab100e1d0433790cb02ba2d7248bcabf122e353255fc38d0f7615dc0b0961309de056428892ea922f093c48b8d53071a49e45ae8529274a246c461921306ea567248bc38d24f22d74b53968d1aa2353417b89170749285e8ad95f8891f02bc2474a13812e12c2507d3451c1d282e3b29220940f141c284861e94070f341e784a30059280613b833c93ff18ec2e8480d8ad620324fec4d1190527ce1e9846285d71dbc17549e78b6638024ead3132195262e9e690ca92ab02cc87c457f8afe57a21d9cac11dea0ecc18c8ef092771d94a3e48cd8abe1fe4255472784f21c9a34cc5690d325162464d41d1c8a0b32453c7bb28d1225693c8b048e831d0437847e78f5e201c3f34845820a05740974831a5b2434a3e7c24f06ea529a0fcd18b1e32035c816417f82fe2eac5d441f783ee531c0fc47a18a1e58a239fd2eb02b51bc629f876b101e498a343c58324b1082695489d504110ef6aa687b122c50d461bf83510779106e29688d92316494420d45dd871a4b6a2d6c05d093616922d3c6d7281d169604980b689a7201437a87fe882734f41e98d6c87ef48649af851d0a462dea1f0c60703cd0ece77a8f1686534174194901e87631edc3dc910d271d0ca61948fc686971b5c3e741a5834a0baa17dc7a10f910be6293851d1aed0ad6a0d86c080d70de403542a780ce4e72152c371293d0a8e2f096650d150a4615887d92a3d09ae2ae9534842b366470584dd1bfd05fe17b8bab15dd058e16d9290819f135426992e280130884a024005800a36d406781cb0012368409f8d97056a37146e480051b6a13442878505054a0a5c6e78dbf0f3a13743bf818b17d9033e00480051b6a033c14b8dbe82671f7449d893127da18ba067c0cf1b9236140028db500120bbc1518d970236141428881330a1e0a946e7879d0efe062c57f40cf800a36d46c282ef0012143c2888505042a0a8c0d9828b1b2e04cc6dc82e91b7a046c15b8aee801300246e080cf1b7600146da855d09a2365c0bf816307320d1c6df8285053e0d046e787c51b96085c8b88bb309ba37120b1c163000a492c6da419f8daa53ba0bfc1631b82033c6dd80051b6a05fc6cb819f000a36d41428dbd0aba0a7c6e785550fd2013c00282911b69067e6cb80051b6a13448b88dc5033e0a1414f8dbd2056373a0cfc0051b6a058c6e080cf1b76143c2888dbf0732067c1498dbd054e06c46dc82e9056e09ac63d42a79b2e067c0b18dc1019e36ec6df83990a2214146c2813302362d2c135c7d91ba1067e6e080cf1b7636fc1cc84d122e237140b18d970a2214146e7826b09ba178c5a182f90265058e6cb80051b6a13442888505060e36fc0cf82931b9e0a9c13582b51b8a13742f18163042e0be40998af885f3033c6dd80051b6a05dc4fc81cb036236446e48db90efe0ebc4aa873e82c7365c0028db5033e0a4c6e78307054e09ac15a8dc509ba157426885550fd22ddc0b1948e856b00146da84d1031e11dc6e3426b9b7e00146da84d10236361415a8dc504d6255a15acdcf000a36d42ae8555056a1fa40c5804e856b00146da811b1b0a371c08a821708f6072c95c8dc9081e1dfc46642a79b9e0e446e080051b6a1f146e5821705f5067e6e08d9707220c1c6df8dbd033e0ad418b86870bb90a46268902b1b8a02840c7419f9b420be46e1417f9b7e0e6492540cf800a36d40c580cf1b0a00146da817f054e365c01981ad038207146dc8dbf1b92015430382911b8a105c55f884522ae067c15b82931b790a4602a80051b6a0a9c6cb803309a2255c2078293157e262c6de417f819e00146da855d09a214342aa85051b9e05fc0d681c1038a36e46df8dc90bae1dfc148818f12ae10fc15184751b820ecc6e542919b92181c6c28055000a36d46e284170c6224a48ab819f056e0a446de417f800a36d40bf81c11b7d05fe0678d851b2e00cc0028db509a2046c0d681c51b72372402a86070bae1dfc1f08dc512ae103c9b940cf800a070c6da4005800a033a0a0c6ff0d5100160a080051b7e07340028dbf02820d2c6c8803902fe37246dd81c910de455c1fb83af8c0e586a1a5c03902fe37242ed8141000a36fc28685050696368409484131b76072443c8909007e27e48c18179081e4f246dc94030762066c6e686d5075e4dc2209c0051b7e07340a0434b800a36fc0a08039039a05040028dbf03920d2c1fbc1bb1b710ed602295bc869705fc6e4860702820114437915709a236ecb0d8d91069609ac1fb434b8b7627e20cdc5db0c0e18ba0bfc141000a074c6df414182820d2c6dd8005039e36fa0a0cd851b9205fc6e48d85006a072443c89090bb60d2c6dd81411b8e066c6e686010c5e1b5c1098dca83370d2c6dd819b028200146df84d309a2) (q (ReplayFast.packedGroup 6 0x11fc1608cff1aae48b46458c3b16be3fec3b28cfd04c111fe0888dbd071e2ab2160cf3d09921264931847f20ba08ec05a9371100620043ba87b9035658ccb518c252422301a11dd05d02b6368475390dd0a2e043c36887ff03561edc7d1828104760b0480f447f88060dbc0a8814f1d4e233427d847f078e150c83f89552c9208e40fe8fc68a870dbc1d088bf1296100c6fb86b30ff6125436f9249065e1584342851b0852160c6be8ca516fa35c46a791ff09ba419a23fc36f09f631d468d8b4505ea094c81d8ffb038206d47c28fa310be11fc7e344fb984a31445878c07078e56e429787852b061d9407f8ffb2076353c39488b90382035c8c082ae893337dc08284990a861dac9249250893341bc0ae8105252649e41c78fc91cfa136c9318df709924dc424c84970a824924879875f0eea160c0d584fb233a30ea27dcfa320fe136cb51822702f658cc7fd85c712ba13ea8cecc2518a2301c6298c4705e6467293ec4c520dd498e0af8f3c93e303fc17889f1073d497e6ab8d6f07a634fa92cc4670ac12e7e3598b9ea4a31324837524f8bb65a42926c1d11ce1492e10c944322ef119c8bb5247809e2fc43428bdca47f01dc29688d9231648fa8c2c03f11250b061608c069f6708bc7d95109a212461291fd2e5233148ee057945ea45f23cc5984779a4220dcc63241a58ef20692914c76501fe48a2916cd5504a230ea141c111071e1ddc1414dcf8316096c0ec4cfd8a5e0bdc07f968106ea22e44b58d4f113e1ca406b8cfd059506360c68dcea4530dd416552258eca0bcc3c4435984e20d62910d0210c8e47544025219806a01e4a0c87bca42b056c052929a8c13198402a860904660674ad886c0a4230dc41ba8c149b2f1ccc6cb520d84aa093c5ca520b957e2bb2901c2f3158110962128654a3ff1d94179911e9b730dd45824d9785e648a4a9048a78d72365a3b8c7bb226236d43218335071a229c6dc87710d8a2efc6a485ad13fd0a0e14192e68b2f18a42cb47858eca0bcc8ff8784a30b4d0419f496b873e25acb0f490d8dae24326e8cdd123094806304968ea3f7510434851e594064e622d3c5d50b4d1ef601a81ae8e4f1ef439351d780964a0a7cac4b51f29475636486c50d9a00b42e8461ba4aa1b14364961d005a186a08cc52b02311ece04c87b298ef136463b51d1ab425a1a8e1c40f2ca9383e70795fe890b14bc242429b84aa535a079d1c3053603ca3b9c7790a261dcc97b51c18f7647cc9759552a37709dc94a492fa8be485449751b784e2491a8dac6c703e219da8d6c4990a3119be3bb8111071e56ac33749ffac5a077432389fe8e8b20243a2444b879a0f3c225519f8f1a43da8cac255049e312240dc81b2d3d4636394824f230f0dcca4f51658dee41ba8b1c6cd241143f687e894097132e249b751498ede580a89bc4d122ca45425c4cb890b214476252802ca21b14b46a750ed86e2353a1d3c2fd074d43ae17e9538a05f161c91f4ef59dea0aaa785c24f18a10d661ac8f0a9e770dd48834f3986ea484a78cc37903ad3c5e394969c8fa3193429f87d09e17062ca178ef5a41a0aa2778c4af23593ae659b8e79957e2c42707c17902ee0752705c3fd11ce4a6a700c6cd21d537fea9588be9ba3095488e4dcf8b66191ca604dcd9b8231a41ba8c189b970dd49454dc9849e2e5a143c111071e1ddc973828705d937168988dc51b69352612d8d489b8f1ddc3dd838b09a537163ba910e9b87073c0dc92e69b830dcc1b88c0a85070a0c1764dbf9d723cc426e8f3a9b7b1ddc1c7880299071ee4b1948039006320c4024dbba2aa1a5c8e74db986b25aba6dac38d21d1368698488028c8744c41c693088c6f4fdc0aa461d8602203c3cc86370c8618748ba92fa919f233c9d24d998042006404190f69b230dc46c84d97815e092406186e1032a01c4a934d9186ea305a6c2c0af27d536061ba8c4e9aa70dcc6274d51a69a481427c4d4f85e2488c9a64d4da52602d40174d498d36191c38a4cfd8316528244ec24f0a5e0bdc1ba80ff0eca1a8c1d187cf223e22e445e889f1216462c167947d269a065c2eb941d2b362272665d20b0179322617984f899071ebc413496d90aa25b2480d5a51ea923b648088c08b2f0ff4476440da3b60e3c08887770972166c2cb83312d8e10347bb467788a619da61cc77305cd2f6e1098f6496bb456c4a046d38dba3d422e1c5c30b921b4a1d8c3b128d123b612988ec9583149c5ed4abf86e6484a556c49b02b52aae3fa8f3892b72b042c8486b871e0ec4198466f8c8e4084886961687530ea4a90444b895600b21d5c76b10090a5e03881dd83ba076414b94108127256c67e8093199621ac1d5925b16b90eae4ad8cfd0126332c5568aab0756353c33783470d22354a1d5c09319960eac6a8895b19fa0bdc55f8d4d0a4e164c48d88c3089630e25edc59321c21f824adc95b013a2f6a4adcaad0126332c55f838319122aacb458817070e057c0ac917d0216043c01780b3187213141bb8f3e87570eac67e8813155a2aacb4543ab8126332c3378345068e354c3d788070b060eaa435cc831aa5024e1c6809324f22d72049c38d155a2aac435917d02be0d5428b81592d5e42ac049809d255121aeace8cfd10d6354417b876501fe0e34337834525b6098c3e78c3890d72afc6a68529071a47e4435882b1aa6) (ReplayFast.packedGroup 6 0x24ac438816e81933e147fd91d720ce179c2c486fb0992103c33c93f129f22904437856521a6451448880b911c23a9c232862b089241fc00481271f8d005610e80150192070c7c2907d0b1241bc01f94e91f8e178432f811720ee0814207842d20ce150c0b7907f04bf21e44848892840b045c83b84c90dee41fc300803f29d23f1c0db825b1f46028c0f3825e822f1c24b6140c9802a0874064858920de3fec01f907d27de419c2ef95591f8e045c20784350c2a41dc75386dd105206c47d14117807e55647e38ffb20fa132426084991d4e072c50d9077110e21fc0d884fa819341f47fd8f85002a0874102906f081e17846fa8df9085a10d48339077007a05bca7c86dd10ea21e428e90d310ba24f4484890f122618bc319890b0b56180c302868911fa4a64998811701920372102d06f20fa3fec7c2803f0b1213242608487040a0edc75383bf29724ae47e3929d27b2087c8338b9117160f4c5c643bf8b121324260907d007e3fec7c28487040a1c343638495076e37dc10c9443077e419c1f9929d0afa020c258805f02b50efe75390771ff63e140b7886f22ae0ebc7d181bb1bee3cf409e8143077e1582102c6d51ec21bbc833907f02de19644378907240206fc7d14015802a081483e81c520ee083402494e901463f1c046865f1d4e06b41f08fa2840b005410e8589040a41bc7fd8e710c12103c23f8615a0fa41dc2ea8ffb0dba012404680a3040e3f1c32f86151f4643fc83f870d2806180411084c51252121c36146158436181c3178909111118267fd86bf1ce10ede9dc84c8840b41f48378ffb1ce211fc2c48e71009202341db80a320fe081c7e382050db21822102c1b31f4505ce1d695b124010056738907d043a3e142f080151ff656ec43c890902e6103c05c8ea7040a41dc36e9403033641fc7d190ff20dd0816837840f01723a9c2c491d720ce53e428e90d31226242c1db907f0db21884add80b91d4e21bc8ab8df7075a3db47d18615040a192c3298651070604442128dd10ebe571a0b9ce71043a00542c4906f02e63fec35fc4c909824edc23f4173843a3e147fd907d2b7641bc43791570b1258fc833817329f2136426486d50dde41fc1d68f6d1f461f0432781bd1e7a04f45e041739f0a41f4837963f20ce56ec43c893d10ea21742f0821d0b12132436a86ef20fe196434583d3006a01dc79e813d01c23b3200ad07d1f0a178473885891bee41bcadd801510de21e48eb804b228a241c484907729d23f1c0b9840f0842224c83f86f721ae13147538495046a417479e8415828623342b041738cbe41bc2c484c909821b5437b848720fe180435f4015a0ce0f1483785e11ce200d42c4816f10de21dc43c884912121e2c264840f29f2105400a809d008e3b344009077112641fc86b91291d4e05cc7e348938dae5002400c1b9039e3e8c81d805525f11056833906f0b1239c42f0816f10f224243c584c9081e53e443b884910de0f1401a906f29d23f1c869891b10ae1624264840f049a03040b9c05302e601e406c84148f171b5438486f720ee41fc20b94008ef3500c753907f0c571ba49b8460da11206dc7d14543a1ae06dc7538fa3126621bc0b7449983964eda245c5f311e911fe05c8ea6882b3b3409e8f3c84bf0234753421d88fe087419a825e873b103c260425f8a8608741ce825f20390e762a1821d073a20ac61296831a3631d453e8a7b0daa2d1417a903b082a3fec3b88f40882b073c0da81cd038241dc7d18e711f0a176c0cb803500ee4e1a1cec543043a20ac2a1821d073a40ec24c810502ba39f408196bb20ce122c179925e873b0c3436a860d073a1e2c7fd439d85de37d46fc824d039a07040e781b51ce23e1483b8fa300aa00d42ed8607035e21bc43c9157121249ec722862d0c5e0dd420a839d1172121457d460d84b60e346da95a10d9a00b43b84543843a41bc6da93710c85016e306805b033913ee1d78fa2893356e45bd82f11945122e64595611901109e29f88928583126c887423b82a23cf210ec47f04760b040888383071e49b4b6383310eee41749fb87b72b563f1c8ea821d20de435c3748ffb049e5264181421d984a08748b28ffa858308ec79e815d02be13ec160815120ba48443bc8c06858305740af84fb1d4e0b047fd8427049e02e460a8c31180e2c3c296837101fe0bc49118124884f05740af84fb05823a9c700802d1ff605746fb824f017230545048c07161e0c0c8378e7106e20bc403f8433084e050c04c905d20764aa40e390f3272a492a160c4fb049a0b04753848b0ef202bc24c8b6919261a8c69644999d4e1b3483f8239047e3f1c7d184670956102ca8a448b982a30c46038499161d0b0675384fb1c02103c36a848b015e2da464982f1058240ea245c24d0daa37d46fc8c15180e310c5878371074241bc45c87030dee1c2483e907f20ee19642ea848b0c021214360941b0c5513ee5a28c25196a31d41bb905d02a23a9c0578d090d9a380483f8cf3045a08fc03b8ffb1f4606dc738449986e21a8a11dc23b08ff058479e423ba4fa498c11d8d1919c2313c1e383731ff641741c78a3b08fe40ec160840f24a111fe17982f11af232345bc42c1839e07340e081b520ee39c47c28fa30bb64fc49c1819a847741bc160876b1bee1324b25924902223cf40a7814d04750b06837849924c6))) (q (ReplayFast.packedGroup 6 0x5fca9f85df117a18a48c596b71751150e03b809e89d3205429e836915fa05842d5881510220d6c1b491db14760bc42a1860d0aee03e42744543a3b628ec178835b06d2150c306cbf7176e52545f5454386d2150c207809e8c170dc43b295b68c130444a468d4d02a9180e44e8c168bbf095403b8e211c56073c70f45ad8f760e3427788a9012a05622d5c36908a1169e3738a028b4b15ac46b455386d2013a2a1c0f90ae113ee2b78092896315dc0b096130a16167a24cc56d2a39122e2bb8161254a167a12fc5db04be1ef223fc099027a4e4a23ccb4505ea31d2239d0691cd2105c82f4469879a0f3c88e4449803a4cb220ec497012d0f862c1943e8137026c4ae926487bf1a946dd43bf845a38521dbc0771c450dee3d79374858b103c26442c3926621bcadd405f80be25a215fc06712090af64c28c83179109b66f680151e6508f6338923c8477441410e422fa552055210fd2a902b508760a1957f0029086e0eb86192981082e8c281de83ff01dc69e41eba7e639120f3c50f0029072e291856b29e106b68a2908883370eb411391408267103c2614117a0b6054479b40dd844e4ff2064d6bd0bc25982042c40f07e900560a18560800f41bc0998015000e032483e808520ee03747c2819b01ba3e1410681ad1f4641bc0658fc708b211dc833826d04623a9c37b849b04c22414087917c81bb037473881b71f46181c0658fc70cbe079c753805d022e24120cec68b127244cc0c140dd88b21ef443b87dd2c1e419c23b906e810b001c064808501ba3e8a08bc49b20dd037683e81c51f0a032c7e385e101ba3a9c499886f2b76493206ec0cb1f8e07147c281cf207649349f8886f22ae015479e815120ba08bc15d8198819719c406e40c9833a41f400380cb20ee045c064819b838639c2064c11720fe005422c85a71272232c49a9157000e37dcb07906703363e8c72293ff20de5a8c11e8ea708d211cc0ff80c920b9066e0d68006822f41fc00a84590b4e24e48998935228a455c0038f850f7a39c408b860d1f8d045e00a84590b4e24e48998f850f7a39c442c893522ae1b5c0bd81171f46066cad993ff02de103c01c8ea720ce023c766805d0796257497e41179f0a1ef473881b7000d0376100931c8197001c0e2800720fa49347c285e120fe032c0428fa281974fc4437915728124ffc11e8ea704764172042c1b9000f41bc09980dd000e021400a907d20ee116408b85d51ff61b7422c81b11f46181c0658fc7040e0dea08bd07d20ee3fec83f81b11f46089c30086590dba169c49a89070d81037600381cb0109001e003906e8197197c10d93331111001e83e8ffb1f0a1784042801508b237d46fc803f08ee419c01e800720ee1b74ad98a41141e21bc43a8879081e455c42e893d1212169c9f6868f0d1641fc316856d0cbe196c32e8fc72a3a16b44ba897f1d4e23fc46283af23c23e8c06580dd00c2045404140079f0a00f483e8ffb0bc237d46fc8621037e3e8cad98a41141e21bc43c851f22ae451449e966120fe07ac7e3821b282a016c0e98007022e40ea0f5c0711bea37e404785ad1d4e089402c961b00b60664305841d11aa23f416282c320ba52bc80f4085810a0676837813388f60052064c4b103e90216837907d010a39c47fd801508b211dc83385df019241dc36e964d0266583a064cffb20fa032483f81770bde183c23584791bee02e4753849b005a45d42b041178cbe177c437887710f2455c8a287dd127a0664a0a891f07c61a3415f82bd0112022c2b687a90aa5032623b90670bbe1164b3089351272455c46583ad2c1e3e8c0d99076810b0054042847b20dd0216837801508b23fec83e8f850bc239c401a95b310f224f4b30907f10ee1f74437914508ee419c1ef960f081e41dc04280c9022e3a9c50d837b1f8d045e7fd8953093643fc7e384c71f46162410d83028193028400a40858daa1bbc345865920fd01b603385a4802b087400a806d010a03240e18f84819341bc042821300da00fc051808d1d4e53a47e385891bee1c0c08b83bf29be41dc3f19067036e00f47d18607249e39d2042c06d010a085c0e5907703623e8c2fa8ffb007e16246fb955901463f1c04687b304363a9c36a83af110222dc83781cb20ee17d49f783b720ce41fc2ec90df1052121c1ce408580da021483740018bb6181c0cd89291256455c438819d00024302042cf851ff600fc33c8589041652e40518fc7010a02340648ea720fe087c374893f09921abc3f1840f03d5082e2c4867904163f1c064907f0dd24dc42648ea7081e10b410f808703d7419c9a994f9148221bc2b290d3228a24440f588e10cc61192064c0c920ee176c1f0840f085a500c833892b10e24d4a1f0c221019241dc36d84c1256e121c83390df2ae24d4a064c6fb2d8501b66fb80c900da01242fa906f077f084c38187b3014501b68378f850192084c2c48703098a537c2c1806d0dd617c44e24205a7ae4f12036ce7129be160c0369077042608142f887e321021f94833855f299e023405180471d9a59744688db2840b537c2c182131bee453c356406d842637dc8a7806c8193081406443b78dd224fa102c049042e3fec73880a3011a11fa064d06f1ce23fec7c28589019241dc102840f0f7a176c43c890901721de2102cf850bb63fec26486e920fe122c833964d2806) (q (ReplayFast.packedGroup 6 0x526a3a0c46927351cae1b5928485330bd414c472789ae248a15ec80f057917562ea88928e3b1efc8da470986d6413a37bc36b23e11bae1b5871c855f0dac15742b186d60ac2155c36b05550aa61b582a88d870daca5e46bf84a61d02357c0ff114107e61b581f884bb0dac12e469586d61a52356c36b1de90a461b58290855b116463b40f381e60ab21adc35b23a117e62c185f88d1f0daca8f468d81e65192345c567171118ce393863f0f39185612986e28aa714cc9b5436b86d603ca2a4c41b12250e6e057959686d30f2422f428fa742509c38d41458e66079209fc4ed167103ce2a980f3027e1034345413f881a18540798145027e0a3c1b48bc509da203c3b5830f2322193c29b90cd0e521d0c6cc91d515f6203c327840d078215241cd949e8a9310341a2824d0e1a19e42a4898111860e7c1788ba4873715b45f4413f828a03cc206813f06d2323457d413f828a0c3c1b480f30c2a0e44206839b071e476c0888261078e04fc0ad80a517e20d1418183731d8a3f8408d86328a6f0c3c985439b86d203cc30a840d07822e9430a834505e20e7c45d88c706d203cc20687eb028a0c3c276836901e61854206834517d20e6cabb8bd30e523e621e0c37106e6301a0a2c0f3028a10341b48bf281e703cc1b486150782013c64684ed06b60da41a285370d190a3e18092c5051e4642346c68d139e27345e78b9a8a6f0d143478987131214da347c3450a520794394919087830da41e0804e8bbf0dc41b98b02878318540798c8d06b60da41a283c10ad20e4457e8bb7172a14a41b98f4125150f0630a80f306d20d6c2768c8d0bbe0e3c088815b014a0c04962828f068a1a3c35690d31236215c5c38af126560f045d746ad81e613b41ad836917651a3e12a85690d1e1474869928b12360dcc42b8aed2b8a0f045c5468f8ad2256c30ec3731721177e1a285df147618746c895b52ce20bc48838cda8c3b187459b8cdb05e2508a30ec56906e259c4945851d16e5177e1a285df0c3a2e6c2b48ba30a3a4a2c1b98b848c3b15a430e868f0a3a434c945891b06ea230c58282f107491a3e2b48b33182614a46e5468d95e22e1c5d982f11e7518762b483712ce24a2c28e8af88bbf52c41288b852ce22e1a29bc80f061e5a744a687290a6d03ce30a81450bbe0da4027856906d20d14082927902ba0dbc0798bed0a3a372494545df8c2a05141a2836906b62bfc0278bb90a524e9448d88c3157e2e5a29bc51b03c90d8e28e940a851b1374783428b8ad2233a0f2c56903c90a0e40783010eee18748fe948c83cb57f49c5414583ca18540a28bd7061a10341b4804f174a0d6c076876505e62ed45548be90a6e20d20f2c77b06c618540a2840d0bbe1ddc17e83690606277c4f18afb009e27941ad82f7176a0dcc1c7811105064b140ad828d20823b240ca828f051609d405281f5104e40fc7bc866f2cfe3d047e0872b0e62597481e88b903ca21e444586170c0209222efc615081a05141b48afb009e2e941ad85df176905161b18369009e55ec48d88c31222231c1b4818106b60d140a2927902ba04141b7838f01e60e7c1798b9b2b162e8a0a2d57b1236230c489918b11b22444463856906d206041ad83450d1a0e3c08891db0eee0a340a2868f2b1644bc39486ad22761abc57694c317151abeabd891b11862afa356cabf17211a3e0c08b8715e20bdc7a083a48d1b1dec0bf839f0d1a2e14b3f8b9a8d1b5a04425468b86d20d6c5da45df8a5e0bdc20683450eca0dc407f91dd1552353c4b588bd17d2035c394918b22765b022d2c4cd0ada234a079c57d01e515e61c795ab10d5150eaf2957a87df15e41f7411980ee242c46c918b023253ea274c077113510362ef836306d206041ad857709d245ec20683450b4a05849e58367125a150c04f45a588a245ec3bd816127960d9c2d2809e8a872bfc5f6807707a6150a2d2d1db089205fca838af915e21694577466380ee2e0a32dd2052229177e0b084e906d210341b3917b013e1124717807715ed16963b282e48b0f382c46f451f8a3e16921fec58707f9154675f95751ed1150e0b084491c4d12f691f88511e4d1036274917b08190ff61fe8484881b0d8c274967909d2439c2a1840d167a2d2425e8bcb095e177a25ec40d0a8613a45a384bd179510361b5840d09d259e2206c65b0a8613a48738bcb2cee05842068bdf095e142c28d853102ae198c1b78255068a154458f8b6d16de365c5b345518aa20da457f45518c52165c5828b15161a2c0c3b285508cc72d645ab8b1b165a54c45a8465b86d613a4b3c8543068a13a45e5967702c210345ef84bd0a6228ec5c08b7f166e2dcc3b282f305cb1ccc2b6933105ca4e2a2a1c1610cb613a41b485431c5d124e12986b909250e6e17880ff06e20e6a32ec2fd236d13ee2b684fa8cb70584922844889d30584274853d0892103c1b4809e8c6709546ff83a088931124011926a889349ac224801300420174117462d8a5e0bdcac58aa912fe140496740db81b64a1a315cb4710422d2230ac3632aad13a61b184e92aad18363148077107e4692305c95302b1177e5a08597160d0b9eaa991f30d664aba14cc76524a50a3614c828d05cd16ae399809289d30584274881106b60da41a285ab0a7a09548ed809f15fe2bc4577817f0c1516ae40891db09d214f41b48345013e) (ReplayFast.packedGroup 6 0xe7c45d88bd118e462c8d98bd303f62fcc27686f1099e040a0fdd58b020615f42a941f995f605a40c0830306162ed20e0c36b02d206041818bb517e209540fd81f915f607045d2830b8ae20bdc31941f982ba20920e0c1690302095457d86a317a607ec1d088bb118e07e402787af038107e60b4818105e209541b58303176a51645ee81f917e60c3c2a48fde83f3562c1c28102838305a40c0825515f61a8c5e980ff05e207ec1d088bd231622e444f836b0b0649842278bf302060fdc3c28765205a07e439482cb01ae13743f48263055e45c40e08fee83f705a40c0825506d60c0c5da8347009e160c93087af24b62fcc57d82f705360e8c2268bd3117222f45d2844f113e242c8c5876521aa40b40fc80ff02061ca406b84dd05961fa4131831f22e207ec15781c11f6907ae0f5862e81470dac93283ef014505a60af816915f60c2c4f089e510265a2a185c30b17e50c0e181968315f50cf61c0815f0c150c2e1b589e113ca0c0c1c196232d1647345da8ba50206205c02782f50eca1ccc2b687a926ca4cc406b896524ca231c92387c88607187419e8bf324c20dac4f2830303024b2c185837f06b605641a8926513a2208c01f92471c590c0e181882b17e10c0e17886d507220e3412a830304c20dd41878fe0867b0d745d2833d009e1fac081857d06d60e34af8433d871a279444681810f6a0d841ae8ba50eca0bd407f86e5067922361bf835b26f91fae07f876506d60bd43bd84d90f821ccc8e9930d1dc2035c038807707a22f4c3f5818125960dfc183919326ce3cac9c08e1123c51fae1b585dd0dcb098c3e783028c672fcc3198a2d009d18ce5f9838907062fcc1818f4103022ed41b5834706e60e3c2a48fec8ae31134319804f17e61ea41a386e5020612642b889808dcb476c3198bf302ba0e440d44633889a013c1a3839106d60c0481d880f04c21fac7ef444d945a58e4b4d8bf10b0604441c8838f0f5e36f40ad86b3014a098412a87e12b4e22e42b0873f11ce110c226849117c918761ae8ba48a9313b4081856d061e09344f089e5228e49cc8c8882b06de1ca4a4f8bb487df00fc6d8432f86d61d3c37242dd861e18ca0d4c1110afa134407c95cd05ba1ca470c83cb07f2012c4f1838f0f72056c04689d107de0bf40d442dd81f206041978e1922760b721a1c0770a924f8216ec57d00960d0c26883f902221ebc1c7804f02b60b748c189d115f62f4c1818bb508ee01dc1b98e72865f573408881810eb2013c1a182dd176a278457d82f70eee0e3c0ad808d065e2f4c30e896f0ae3230c2b8461d85ee4bfc8d9918b117a15c6b3f8302865f4cd444b832e85bb04442b4957b1222244c463890b231644bc578838f02b6587c3af82f725fe04448d982fd258a2ebc9cb91e905b913ae08184eb02c2027a275c40f02c20d5635880f909d611dc2b8410382062fa45dd810317d2114420685770a7a2be41aa8bb3068e058404f814b23b614b406b90ed17450d560818be9025f10340b0838d0c15040e081812f06862e8a097c12f03020d540ae8af905e203fc2948103062a276c30e804f06c25a9c8fd85dd17da2fac13187650b261f3c48789131236227c485918b1186548449d934d024a54fc440888c8c3b040c097818106aa057457c83150c3a1b544158bed113a2e4230ec35502ba2be429493a51236230c097818117d62f545c8435582060e341b5860b020504be081815f06fe0d543054103976604bc0c083831746040c9658af9070e0c1c5c883771e923c8440982f517d904be30e810315f214a4afb8b9102062be40978347009e0e447a083a305ee49845f6412fa4262e42081c4db24f204140ae80a506de05a40c08a0117a204bc5f189dd141e0e7c1778102941f05a40c0815d068e46e402749dd91722304473915b27e904be2a0815d020a136c4ee89db1f9202cc4ae8081025d28060b4818124f20dbc0ae91db17222e8c7a0920f191a2fb23aac24d1402428a2bdc57b0ea908fe0bd9340847308fc7b582391d2d08fe11f82331d3113ce80484f32015280636d90a893c71edcaca42ab892a0f82021c18b11be0aac021807b1269277e04e95289097171c4254829905246624e7c80d107e2f0a1b2d36b242d0966183836502be0e1c12c42fb8d0a0bec9e249cda2ee07f2155c2b100864ba48c1962481a70ac406982aa938b271428a815a938b43e410f4989a6360a624c2cfdd063e3eea4b4c5670aca024a4b3c8132395254e48990ca929b3f2c811493f99ca314c1bb8ca488df473c23749398a46138a49ad5a12d25212e2da85bd109524cea6c8800924756a42c7491f9eee201247ac36b0562259c10c48df86d62802021c0430083010415848d787b61cd4a6848d585764d22469c7510561233e0578ba6919b423418c8fd4919705f40bb82aa89e71b5c80641e383c613ca464c17d0b7605dc2e6875d055515e608883350eee22642bc48b783160aba454d2c903b12286053882d00f1226e18782b08dcb1ebc40392550fca1b943cc427584ea30e244cc36b112716d40c9869b2885222606b928c9103226443f88c890b3411c15d908c909745d4b0b86710cca086241fc7291053035c158460b89de182cb57439b84a60e6a2a1c5690a8511e6adc847890430114abc480186d64f4a3dfc36b29011ece1b594be8f170dac8b74779881a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12402781a914d601dc050853f009e29ac184801b0046020c29a83cb2c9650cc73b41a98612006c011853f010614d41e581a915962a7c03b81f72c96393c55941f7814201220fac347157d06a629f8535009209540c081a9153a434c48a894b014214fcb258a9314061acc953943d154d06a629f83090036008c041804900ee0284b258e850f1e1e54395418195322b1c865891b10ae3c9a0bac11b1105057e1b68048820725a42c8409fa2be013e12c804986d6027c0fa804f0ad2057c0c0804902ba49dc73e923706de040c28e81750e6632346e48f45251505d604f804902ba39f408190d31222231c26d80a5246e07d4027856902be0604441912f01ae07e4932964317610126024817482ff149c1d4957a809301240af8f4115d905d6024898703ea013c0af8181013e05fc081851d21a6244448988c7121605d457f87332b165484578912b15dd05d604f817f0206434c48a894b1236230c02481f5009e057c0c0876b02ea2bbc0d4834715e20e34b57882b215649a457e815b0d6619c428892a715ee16040fb41a982be06040248f3915d905d604f817f0206434c48d88c30092261c0fa804f02be0604895817515e105fe024817f09da2bfa0bfc57d009207d4027815f0302027c3bd957b1236230c0d48aef02fe44541d18af106de57c20d4c15f013e16240d441f582be0604024809f0b061ebca1e925b130e07d408184d104c21d1457f8afd0a4e09542c9891512960cf43f48679229e1b8c786862915e90cf60fa8759020507d692d815f0302012419e8afd04aa07d219ec987060f50f434841f5860e07d404f925b02be160c86989151296246c4618913121614742b2818100922e9c052833d0fce2bfca90926d15dd0cf63d786790fb21b7c19886b315de2bb492a8bab09f10c1e0fa809f21a6244c485851d24b61ebc2c1815f030201243f287e9100e202433c8aff15fa548412a8aef27521acc96b41f5813e496c0af858321a624544a585650f5e060402487290fca1fa440388090cf22bfc57e82550dc62e9c9d4877f014a1acc560836f25b9057e0af91cd009d057e04f856902be0e0c024854d22fa0e1c577850b0a2e042c0ac860b03ea2bc41d982810f6e1c84b1188051e02040c5df8aff0e663bac3b288d51e8d0a5e1b887cc82eb0d1c905404982ea0d740244175809205d41c1818084c31ebc4038b9882eb05d414b809f0a520cf4024877702ea0a5c1c88111071e056cad58307009e160c3d7963925ae09849068dd5220a4bac34a861906a30bf497343078722027c2948569068e4a2c4ad8f41060e2e5219ec391013e50f4084804f1e8246ba197d0db274905d6024838f02e90a5e1b7829702e90c2e06b8866852f01241b98297060f027c2949639009e4e9448888c7068e07943948391022a16240848283172e562c0d48102852f0dbc024811102b607d41b9829723ce0e4404f85290b26246c46183a50632098417e8fb0852f0dbc04f80490222056c0528397131505d6af68049013e04440ad8137814a262a080d67521a501260248181026e0bc414b8307009e50f40808175170e270c1b883a304aa1a445ca41018f5e160c0248181026e027c29488bd1182462c8ad934d21a6035c08184d107f20402183c181013e14a49d29671123607e45c383039186281214bc049030204dc17880ff013e1eec1c696af275a4c04456810321a61db448d807111860a5c027931502ea2e5c84c882b061e2e2c13096be82eb06047a08a04826f05d45cd8137009e0e3414bc5f90a22143c2814137813e14a49d28915129605d45cd87bb009206041c696af052e1dac41590ab22e628ecaee815b0d6614449538ba10b0204da14bc04902ea2e6cb579641013e16243e08827030204540bf8ba9071a14a49d289132316242c3dd93ad260222b4081873326621e0c97f875f0c420df4269829682eb01240c0809f0a5205d402793a5068e246c4618abf170905d60248181022a027c1818ba12192246c4618b851e8205d2181c0490302045404f90c32bba432c48d88c3170a05d61b983a305de0cbc0bf417182e205d41634121831e539c15840498092027c294833d02be048404f852922fa4734285804f274a4c5448981030afa4daa090c09f173645f41c391cd0216056402781f5274a1ea41d989110502588c463872102061ccc24c8efd06323d1a024c15f00922ea44e589c9070e259cb44404982be012489f89ed13de0e1cb5940498206057c19e812101ae45f41c39265021605644e88049060e1efa090c09f21a6244c8c580ff02be0cf4294812105de44d45dc917d070e145c085815928d607d45cb83b306ee0a0479f87b724ba50b217dc57d06d651e20fccf41170d06461b58f3c82d30644469412f8a3a159417d40a386d6499204fc0a302d206040fc88110a7a15dc228840d025e05848ed809f029605fc06b830317722ea47a28371221a2bfa181c45109d647849b28891173607ee4bd958a83f3028c29e8577081a07e40b09677013e0d9c0a5850b008e05548c1950683f305a40c080a30a7a15dc228812f22a605845788aef279624b40818aff02fe52520b4c1670147028c0b4818106062ed41b7837124f207e45d241c195563cf2051c1c102ba136c076808d014507061818bb502d206044f089e503821a44027834715f607e45d282f101fe) (q (ReplayFast.packedGroup 6 0xbdc08486d5005a227412783a306de056c05295c5149a55a451341818ad2027c2be93170f46059ca3185330a120f2c9ec804f015a171c0148a6b13424efc9f08a231222231c024825b01f20bf432e818b03fa23d20b3c09f07964f6404f8abd0b7207dc02780ad013e06042e0882702ce518c29981a90caa1324553950315cd06a604f81810796006c2e085b90046146c29980830caa1324853909b1d0a280c9e884170d662a4c54f82550409059e0c0804f104e16e40fb85c70d52027c5488a71150a499c34e84c8815b0604a1e8aeb013e0f2c1e79463157a146c56d85691c321ca40278a8d274a2444463912f14c21eec456409f805a0c8c0b3917b0036008c2bb859d010616e42e0832d03021954a1e809f03f20cac056807703523a1c1848aea815b059c01683230aee1674a1e8181015a2a8a0d4c09f065601dc0d4432b82ce0c8c8bd943d03020cac4de41a9813e00b4191816722f6006c01185770b3a020c196840d287a171c2dc8e851ce212bc3e286a91d11027e016832302ce45ec00d80230aee167404185b90b820cb40c08655013e10342e5943d0eba0f2c85c8e8b2142420420b8aa7068e44f45264167864600b40b381a9096e169a0d4c37f02cf0c8c0c0802d065a059ca8984b314061fd42584167813e50f40c0832d06463d0c20685cb0b721d74016877d02ce06a454f8aa3154e1a14056913d20f60d1c52641a986463d0c196943d0302059c1e5913d06b62bac5678ae70c520f4c0d4909486b7027c191840d03020f2c1ad834706ce1a148d5906107a62b321b3c323081a172c0c085b9287a1d741e58acb03f241921adc18114ba2984ac78a5682cf16e4191802d0efa027c20685cb030250f43ae8ab906b62ad45598a930c5241d41a3913d14a1027ea1e809f009e2a4204fc04f013e060425d8a8c813f0c8c1b3809f02ce3d0c12cc6a10091059e0278a70813f0c8c20685cb030216e4a1e875d005a171c1e682591e863bc41c081670d56049c3fa809f04265abc7fc90011f720c64524425986ce0c8c2e581810b7250f43ae85c714e21aa412c881913b242f21c0c323005a12bc5e543678b7250f422c85c7065a1aa419185cb03021d7401683cb009e2a141b38685295a1df48af81d120290d9e0c08a8d14f229acac78a84865b0c8c46d802c864750f40c0802d079e013c19181f7065a2a445468a7914e21ccc77b8a6b11f250f4027832d152206045468a790e6607dc53885cb0b721d742e386a9104e4624542432d865a04221adc1810b562ad2196c323065a0d6c22580a5049e2e9a1adc35b070a0e043598181009e50f441385b903ee0c8c1b38527065a172c3ae802d070e2b2c0fc858f2166244424d88c70c86562c52e4205840a4a9a1c3c2510a4e4e9448d89151186252c8808c89254e294419a8a2a870b0e04359832306ce149c0fb943d15ce2ae49e2825112362454461894b0dc254643108aa7214a270451e82f714860e8c1ae837314c50e060278323065a457c592844a86cf07dc1918181287a013c5668aeb156a14741b3882715c64f141288911122a231c4a59459254e29843598db486cf0c8c0c08acd0a3a07dc55a943d15d6172c2dc875d005a0f3c024824f274a246c42b835b08965ad40528aa31786571406b870913790d6e366802c865b50f42b28569159d0c8e0fb8181287a013c5638adb065a29f42e585b90eba00b41e583cf15620c8c084824f06b623e47ad8a9d12320f4c802435b805a0f2c85083d3216612d454e43239562060456d943d065a2b7c02785cb0b721d742e38ad30d52209c8c44309a87a18a405641f9a87a06041918ae283533d342cd909c830306a41b3804f070229f40c081f9153a0c2400d8023010600b42e585cf0b720d6c407916323aa1eec22580b114b605441a3836b076d0e0e5018e850dea04241278e4c87030eec0c0436786b615a4184801b004606040fc80830352013c01685cb0b9e17042dc880f22c647543dd844b0162029415e8151218e246c42b836714d6476cae28109035618921b3d507149a476cb388a2686b70604016961d0612006c011818103f2020c0d485cb0b9e16e4553880f23aa541c2258151016107e601683cb0fa106a6184804f134200b40c083b913621b541e78109049e06a44e0856914a623e41b983472d0a26920d4c30903f106061848181035207e63e083d683530604184804f134226d412a89c1179a26c4a7e891b122a230c4a5876b035207e44cd41a991ba45cca6a89a883032f34027915f030226ac0c08ad321a6246c4618181009e2a140d48109140a444451d41818092013c050915f06b6060429185931236215c062835b0302148c2b283670d66248c31085931236215c1e580712c9e22d4234436786b606a41e58a030896132405289d500e2194c4bc435b8092013c1e58a7d04aa0d6c1bf80a106ce25fc4be885512961b8c36f86210d66280c22584412c9d0dfe02485c70b720284a1e86a886cf0d6c0278a7d04aa01240508ab1067a2b7ca2c8a5b06ba28e43b5810922e62e7c502433d867a01221adc0490cf20284558868515be0cf62c1836d0fcd060655d8049014250f40c084ed012506060c084ed159d06062948593122a252c48d88570352013c1e5868509da29e412a86e30dbe1884359844b014a030c4fa818083f3440408441a98a7e) (ReplayFast.packedGroup 6 0x52c1bd80a1009e2d1c0fb8b611282246c46185830a4a2cdcb5782031622445c6e98f39238228ea292c14b06f602840278b4703ee19bc5b0437b82be202c1bd968c848f1ca428e852516e645b45aa414b8296091c349c7af068b03e43ac81f729b61bda123c04f029615f45a38b81068e2cdca3d84ed0f760e340b0882703ee1e820a5cb73048e2e0404e8099068a013c5a3814b02c20284869891b118615944d98b11222e2e9c052821f071e28ec2d4926116fd052e0278b470b0626cc04c81f702962d84b4680470ad6028411791171649091e0278b47068a0d1c59b8043809e2d1c1ae8a3b16220dd45b9804316fe53ac399911723fd010e0278b4706ba28ec58883750f760e349d696af03e207842ee827913661dac64d917301421acc869890f11160c3c0c58397222e076c1238043015e1d441c38b6a8d230dac79b466f928219b648d88c31cf1197688b928a8b4f0dac2c1874f21c9001e1b58006830b34040c28d1e8093169c024457b8af6012200dc01b009108fe11f80488087010c0244655912601220c6c18d009118fe42580488c674eec02445038a060122312c8b70091187644c80488a031404024447f88fe01221bdc37b0091186638e80488c17373c02444b1896201221acc35900911826384804888a3114402445f9a1d601222e8cbdb00910f7e1ef80488b733524024457faabe012212ec25d00910fe61fc8048899f55240244413abc601221b0c36100910f3634b8048842f085c024420f841e0122103c2070091083610680488427084c024409d813a0122101c20300910806100804883e307c402441f383e601220c5c18b00910f1e349804884b7096c02443bd8d4a01221b6c69b0091064e0c9804883df07bc02443118afe01220ffc6a70091065e0be817701da0c4415440a1809e0284670838d24f22de462781ff1af2346444e85b28143012405081ff1af2065c68c925b16f214bc17b80490f5e0db42c18ad1189e0f1c1b983a3117222f4473918b077a1fa439487470eae47fc88f8a3b0ebe4b5c1c7811105fa442c1c3890502b50ef668c81ff1af2065c92d8b7905ee01243d78ad10d4a1a5c1bf83bd25ae455451d87d90eca03fc3e7902d04c6035c45b43bd8092065c34b86a50b0602743d78ad10d660f343688387077a13543fa856125d6115410f43cd9aaa53246b241ffa4c2065e0cb8b79191a01240cb8b7906d616e40ff815d014239f48ec8d550992104c84d41ff820a05746c6419786d635ec0248d1903fe174451d80ff0bf20f341a3818b23ba22e445d88bd113e231c485918b236634f42678d79104e065c14c879b00023e12267cd1909da1dac1878d6d099e1c020cbc5d1147603fc6bd81ff079a34641b5834723ba22f48c591b3121622e444f8049031617e46bc882705321e6c8168f85032e2b121e6c04919c21eec2e88a3b06d62b441c696af0bba4eb40f88279079a313c68c889d1af10f360248201079917e66c08d188ba335ec0ff8d1906ba33841a3838f1aa60dac819905d0602209a0ffcd1905e228ec0ff835d19c2354c68c41ff86d634641788a3b06ba33841a382f71af213b46b6856d05de0e3c97383c7293e3fb439481b71f3207fc73345cf85e2172e07f87ce83d7181c0f545c786d6052a2e0c14921891536646854d24b616e629e88268b530dd42d445b386ba28ea2d5d0390efe41c20d6d1570359169e0c582fd055116760a485608b27046c2bcd42500f115c6338835e8037006c4ef423f803608fa021c01b0085154e00d89c48a93006c9e1446f803611ba281c01b12690a0e00d828285bb006c16e4501803615e2275c01b0c1111fe00d847e8137006c04d44bb803648aa117c01b045d087e00d821e8963006c88444af8036488223ec01b0ee511a600d866e88a3006c3b8444d803627fa1efc01b07bd112e00d8d4c8883006c4354209803608221dec01b07790ec600d83b087f3006c79143ef803655321ebc01b25510f3e00d9672879b006cb3e43cb8036383a1e1c01b23410eee00d8a7e8773006cb4343b780364082089c01b02250ea600d866c872f006c31f4391803649ca1c3c01b257d0e1600d87b08707006c88c43818036257207dc01b01f50dfe00d91ce86cf006c8ba4361803643621afc01b0ba100be00d802e80cb006c2888065224600ba1add0e90ed6209a196c01b2552055a195c37513f50c8e34f804886133f647d6823321750c0e48b8592805b201c016428f84c228620c0c361030109863bb817902fa0e3c08882ec84331eeca1441f9938e167a0a0c5c90b76167c2d0847b028106a610c804883031ed4a14401d803606ac00e8067045d026604c804882cf15dc206816102950426181891a815b281451d409f8b664eba016c7af0b061344130874d177a11f48a7836d128500a61af8048804703fc17a828e803750f4056809f0796013c0fb801b15722a449ec94630afa2af44e0853315be0bdc8648aa72132244c280890b11b2462ca61961e8037059c02780ad013e0f2c00d85c70b96173c01485b900464f64a31857d157a14cc0419317021200b453e89b107862a7403b838307ce28e48ea87bb2d8e0e3c0fe870b1c7900b604f857d262e518c28d83cb27b2060401687bb1c32266c394834703c900b60c080ad02ce042404f957b1236215c46194630a66142c17b967f015a))) (q (ReplayFast.packedGroup 6 0x22de0fe90e326c522d67478e930dae3a42453c529231d22668fa912e912f01b40ec4893acae04b2446c549045d19be1c7866e90f70dfc402466f822219ba435c18b04ba077a430d6172759212e42680be8d3b1a7480848438e521822412c2fd050115e601a8578904703b4361481f82ee05ec0d44159aa861582068c38f1b7a044439f406580ca03448d440658f760e348d4806502b1206640592d08163203c05842eb86020baa3f4c5830fd1120e0a1914f0906087240bc0352819204e0628853122a2502408c60f0ce219940d4480d861e1b0a404c36b2d5e0e3404e87868f1715f407c878a8ff30dac7fd47eb85fe023403e812d0fcb0174017402385ee149c1ba80228fa3366c6f3811b1b1d1f3663d82f516951f2e04c802e8f633df47c8877f1f151e861b596ae8f130e5c0ed478782ae21841eb471d8a22143426b871c8f0b0ee40b3477d9f663fb2089c113243a00ba3b9c3931ff9008e07f83a323fe22e445e88c1113e242c8c5915b05961e249d285d700451dc629496752bf11d3604b939503511d1e1b889f081d303a42a4461b901e186a0c9c19303b11c0617891c48c371ebc2c1861b0fc91a964ac92b313e519feabd90e10b5119762b4895a8cab32a41d1462b82f21c0230cc25b0ca9063612d818c8c1f4f740d4444184c211022d6c1790c1d15c60bd85708b0f0f1c30c4169861e05a2295c18123f5147e0be872106bd13a63d78809236112de12988a68477050c11d435985fa0d62258c2f712d5114612d845088ff027423f440dab4212c2189c3d30a3e02e42c390fa859323dc47283d30ad643ea132c6cb0d49072e0ca860a82d701c430541658316035c13182ae82472054027812302ce035c0b0857703ee4f2c2d093430592142c0aa8157014a0dbc0b2816b0126072c1fe8b6704ca517c47788c30b5a454c5998b0d16420d1c127831287fb01dc17b8cca84cb07dcb468b76839705849e5816b03ee059c02391bf07e63d3c0c594f91dbd05ae0b2804f024605ac0b085770b42142c0ab8155014a059c06b91bf0396478447b889110a625ecac5953d21e1072e2bb8161059246fc0fb81cb2d1a2d620e5c1610aee16842858155014a146c0b380d7237e0c8c8a98c37190e093c9a6911b018105ae0b281610aee07dc0b38047237e0b2422493cb07e6013c091936902c215dc164816701ae07dc0b591e12a0e22444bd85ad2b162cba0b5c1610aee0b240fb95072d1a2d920b2c1f702ce05842bb85a10a16055405291bf059211249a193cb01ae444c0b2816b03ee46fc2bb81612226013c091934303965a346a341cb82c24f2c2bb82c90b42142c0aa80a502ca112428d816701ae103427d816b1a4e34c422281cb109e03041278c348397238431a84650c261f1479e416b82d6541c5b1416b92b223c4473945f16da01dc8e1416596ea34e4049892f1ac1048e2bb8161222646fc0918cf702ca348c0b5874d1a2905960fb8d03103e05947ae93cb169234340e58d1482d715dc0b0911303ee048c681856f237e33dc5448167008e035c36a84d912b20f4c1f988f711ca43ec04c8d0d045e12dc9a180b502d618ac93580771ced048e0b380d709d214ac8f088f1099a46fc0fb812319da236c29e915319f62cfc1fe8c6e824746fc274852b024609941e9865c88970f5c11780e7089519768df81f702ce011c29584d907e6058440a88db0a7a1d1c2248e7a84cb236c677412382ce035c29591e10c6a259447d884311e2227c399856d0a4213348df81610aee07dc6048445124a29a45328a6726aa0f6c2d6853d22a60ee433f8cad167a31b41b787a905ea03fc3b282cb0f0e40bc091865d04ce099409d92ba8a57058417d816701ae46fc0fb809319e2236c29e91530a56341c6118b4318e648ec03b82f501fe4e7c4744767816a03d23aac16105f513a6274816103ee5a3468b874d902a4f2a274d1bf03ee14843a6837b1a0a236c29e856b07a6343c2748b4a8e9b5a3467c474799de01dc5a04745ab9a00ba39dc04f16911c76037802e8e131fe43894701ac8e183a37bce711d161f1474446f187a6328440646e59e123a3405c8e288d57234439d40f581ea039c01746a781f61f2a352c4090d4318ec91a460f811a019c01745718c1e15c2024c27100911a7e131862488af125422b469da15a1b64858469b9fca1b5c7f4469786ce201234ac6e725ad0ec640783b08cdf1ddc176435b86b649a2336c80f23ed19763b38607059d149606a802e89e7285c46040f781ee134407d8247845e01a425d415f871a1fc492c414b89e61d5436e90a2808721eca6840298296013c5a3815f1702091c2bb80a100522cdc33694fc805300a4123857d02be010c5c042478a4a091c050452582be2e040278b4702c2059c49691db01ae2dfc51d82f326ca03e45b942478a4a197451d835d166e013c5a38b1106e6091a32ec15f009e2d1c5c0814b16223ce4460915b29f9091e0278b4702be2e042b4814b222e1974123949e8a4b2d840278b470296250448d88c30a4a28ec79c8b108a4b013c5a38b611282246c461814b0a4a470475c4525871e04440ad85890296157496b9371067b0dac6f6415f809e2d1c0a589b30f5e160c0af837b014207dc5b089411226242c292833d0fd22dfc39485272a4228ec04e809900360e3c96b821f0e7e4dc46f6452582be) (q (ReplayFast.packedGroup 6 0x72c14c426b84d61ff48a7837e93530544252477d888a36121b5c36b022d0efe28d943707ed0dae1df86d70ef90c461b5831088e70dac23946a986d61aa24d2c36b2285207e1b5881e90230dac40849a186d6567a0acc36b02b120661b5881893370dac968498786d63a0230dc36b0c351bde1b586f68e9b0dac3a6409b86d6026a31fc36b0c7d08661b5821883830dac0e0497986d644b22bdc36b0af525ae1b595008c330dac30c463386d618ca281c36b0a05259e1b58ec292bb0dacaa2494386d636fa206c36b08191f9e1b587e686530dac19445dd86d6177249ac36b17cd0ece1b583b2925f0dac7c944cf86d6133a496c36b2d31249e1b5962a888f0dac223492586d6574a48bc36b2b4124261b5942887770dac1dd48fb86d63ef247cc36b291123ae1b594708fc70dac3f1460f86d6183a44bc36b1c9521fe1b58dee90fb0dac82c483d86d640d2412c36b1e6120861b5905e8f7b0dac6f9477d86d641fa3bcc36b1db506a61b581a88d8b0dac6e946a786d63fb2348c36b20ad19661b58f2e8c570dac6d445d586d637822d5c36b1bd50cfe1b5833e8b470dac7f9458786d63dba277c36b1fe1131e1b58f0289830dac81b448786d63c7a1a0c36b06810cee1b5833a88e30dac7ef441d86d63952205c36b20650efe1b59076876f0dac81d43af994a2df417a8d7c875b5aa47e740238eca008a0fcc16708f611c40fc43399016168a16bc17d055d025e0c58096843b07dc10e42b586d61df47cb426d86d606a4408808f2c29097e1b5906e82e71eec64140c98eba4aaca1b409786d605cc12d881f0352023c04b88110192027411bc38d043d032636283ad071a1bb4323846e812f0dac0b9825b035203241d6870f046e048c047881f0daa045c04e81f7012e1304207826d056a10b412f82d71d3602e471a42d786d60b5c75080b91cd50b5e1b585e10cb218042ea89291256241c43886c127e20efa12fc36b1ede3fcc12f8e48856b0dac207881f022e17f415a8f6f1fde3fcc0b793830ba90ad61b58659067208b416b8f7f0c020ad42ea433986d60ce474d43adacae225a19cc36b270a3a8216bc82f06d608b432c886f10f2241c48486c10baa17fc6f78367002a3cd2136c36b20e63fdc7c1826d2cae01ec2168ea5005e418c069816f037621bc7d09157075d09b61b58ff703b239bc31580b91d490326091825b02e6045c32880c906d6096c0fb81730352025c40f83b706d609b2064c36b098e475c2608ffb1f0a41fc8338459019108de12d82d7046d06762f0819c85af203c5f7423786d605cc12d81a903ee025c191808f03ce07f4339823683cf1eec8b981e709dd05ce12d836b02e60eb40d4808f06721b340fe84670ce65924253851308161ff445b870503b2077c16b9514875b0dac0d4808f1c021b3401f833903fa119c33996490a1a102c00a88eb01050ce63668832857b0e04a48417386d6096c40f8173057a16dc13b85dc857b55a419c825b057a076219cc7bb071a4f7a15ec5870d9a191c1bf917282e70dac12d81a92c6616f42338c830d9a02d496b81ab06d61b3405a8f950cae096c0d482bd103e121c36a809d0646152445684d7104a0c3404181d906721c147fd907f1ce205cc7d1433986d639a48368f9d02e63fc211bc8ad29d9045e1b5811720f2245c79b907d1be207dc0a18b8e822f062c1b583ad1f3e1a4441081170352207c48b8df1029a07dc11b841d1cda017419c43ad86d61a4441081170352207c48b8df100ce01b40a6849706730054641833908fd08de1b581171fea245c7c083ad124e1ef208bc36b022e39b448b88211f0237c402787bd040221bc43c8fc5121206b47cf817900ce06e415f90710bb618040da825b20fa08dc318877b0b5641ec3bc963b0fb61f4ca7f423786d60234207841720c211dc02583f30d4e132208bc36b03a241c41b58f810bb620840e69039030621bc8ab81b71f3e08dc08b482186d63a8c43f8ff5104202e473647bd86d61ef2410c36b10fe3fd47c08917104201440308f9f01ba21f4438816f20c2475c95a907090430dac48b8821007e21fc7fa8f8111f241c447d883d010523ee1b588fa907b0dac40f803f1f0206a4047802f018e04541c08ecb007206bc01c883c923300fc328808290430dac835836b10fe3fd47c08925037e018483885db03ee2084830816f10f22424a01840f123124961b5887f1fea3a8c7c08f9f00b2037443e887106d605bc8308477085a24663bc84c891f7103c21685db28064184495803d2c6921fe1b58ea3123239b41008fc50422221c43f836b036e23ea48cc07106d63a8c7c08e6d20d608047e28211110e44cc3dec7bd20e2475c0b79060922f0dac83548fba7fe3e7a47cc36b0e0a41f247ac0ff04a228141ba920683f304f40fc48ef811a03d2472c36b1e69209633994ed0b3a0ac2392c2af05621c9441247e986d61fa246ecc9f05e2345a3f2cc13184631345868c052ce2311a3ebc6cf0ced1c5612d81de89eb13d49a447118c862efc6da45b7807e02343f2446b8b6e42dc85a86d92025115e23584568b7f1f5c0ad45b98e2a1c442dc8570847308e47c745b7ac8a405c36b86dd20310e1676a8ed70dae3b4a188c5bf0b6e0e1418846a98b761724354881e875317ac1d448d59ce6420c20b9084898f1c1426348d386d63cca468c5352c05) (ReplayFast.packedGroup 6 0x30742c181f9049202c40ae8b3d2196244c8c5890b121e227c3bd80d10397013c59e8c6d01fe1d9486a82f5205a0ddc394817381ae25720acc04f0b0607e4124815d167a432c489890b0f425a9c8e08cf718da435439481270d0d02c60278a6702e602c467c8583077502c602780b119ee057459e81f90492299c3e081f7039601b4636931502b233c20e5c04f03f209240b980b119ee55ec489918b1216243c44f8c1d02ba2cf4656827324da31b438d879b06ee01c431081ca84e7013c6568c1d02ba2cf4533814d016602d407a847f0b96098c1398c6d01fe1d9417a8377059505ce0278173041707dc6764173809e082c1c4815d167a07e412490c71222238412d8445016233dc487889f183a02bc34586b30316133cb21822704560a64636926d02e64b5a105c04f03f209242b4856719f2576c67640b1809e07e4124815d167a299c30d8c1d19f215a40588389015e431c48d88570c9e0c3c060824d041502c60278a670d9a458c05883cf0abe05442558507233512be0c5868c83f32f34027816106aa33c467b816701ae14f459e857723b631b417a936519f220643d781f92d19082e0c5820a84ff193c187818b0e29064e26d8fc911d602cc1c0416b8daa0c54295838d24f205ac5ac806d190e227461b406d871a49e42ee87a104321eec3bb926d25ae55a46e3827f095e01b4364840d2c62064a0b5c38d24f21dec29587bb04921b5418a8097074a1b34430883322e655ec05285090ebe244c48d890b10ae12c458d8c01049e51f4061862102d512c6abd891312160bcc0bf93310e524e345a8889d185d0d46127867e86970bc45ab42498492330c1ae804f0492330c67984b11a820d4429580a10bba098c1a58d3f16a60bdc640876511ea30c2258c04f0492330c1a58d3f19e60d445a987c1012e0e943e78c80874b013c19a9569104d0d46124968319850d2e0278c3119e60924661835d19020dd42768d350ed61eec54d824f071a45cc3d085dd191a4eb4338827916a64d6c17880ff082201c40c5830f0f1109260278cf306a2350454d83a52b9a49b41248d3f012e0bae04e85488493013c67983a524da029454d838f02220d446a084ed06020bac69a8391032a15b4050825518620e3c3d4834706e659bc35388b91176370c44588c710fa0d2c12443a5809e0d446a0831519e612c44fb8c8d074a34fa258c4b1190120f61a3945904a2553a258c04f16a633cc178837106a235041a391dd096222ec69f88c709da34d49ad95771a9e1ca406b84dd061e20f44ab82b086a3013c6798a9b24b60c1c9308b53014234fc17b852f04aa0d446408371052e1d9407f87eba3fe22e445e8729113e462c165816582ca40b21a8c04f19e62a6c18380a104aa498469f925b16a60bdc3d7926d25ae02943598c3106e60e8c45c888b049206541a847cb8abe1fa234ad5cd02ba136c07687ea8b9702743e544c383ee130a04bc965012e05744fb927917ae48dc9a5836f074a05160a2834718ba531466041458b9631fc0a28c5c8b970bcc2e591071981172e179832e874b330c64095311a69025e4b283890b96272434a87c10ef60d1c04b87b9071e0e945a982f718620dcc17e840a8a87013c4138006874b55ec48d88c3068e0e9455f8b08874b55ec48d88c3068e1ea42a1867905ee0e9412683151397062c3074695809e1dec3e089cb06624b5c41386950dea0d740c58810939749b405287bb198615a429389c51821025e0278331104e1a5404b49c99902149c2b48c01015e27161278f628b97172c5a984b119861f3e2ee826301fe1d9417987cf186112c65a980ff0a5e1d94179834706e244542588d4f11721ca406b89c3913e257634f82ca8b971d9417983890ad255ec0bf891112361ca439988e1118644542e58cc11c320f440fb90fb1979172e2ee826312ba2d442e58c2e92bb1eec1c684d10afa573c4ae49658eaa25944dec16701ae011c0b0857723b626f463f8a2523c2019444881fb18b926f60b380d7008e058417b853d23d615dc9b28a970f0a01941b78cc1136b0d1c6a749658a7a47ac5a8873302ce058406b91e10c6a476c4b2952116350e260278cef071234b429e8b4f137a34cc4da8d3105ee059c0b080d723b631f49b280f91a5526d61c489b4937b0e2469689bd179a34c24dec04f071234b429e8b4f19de0bdc54a812302ce1e1469780d706de1f8445e918b205a0ae463e4389937a34ac349838893831ebc3f449bd809e33bc4e08b4f137a34c42938585099a434c48789131236242c8c588c3138631f4a9092250e36121439a8073277a322461649c3809e33bc4e08b4f07120c8c9368d2f014a09544c549c1a4b60e224ded261071327042768d332c0a4e9402789c11a6626f465f8cef1236230c1c48c7d071a20ac93c8d2f185a2f545a749c1809e34c42938d33137a32fc6778569274a244431a89c11a561ccc0bf835918f9270669989bd197e162454a81f702b126f60278cef138234c429389bd274927060278cef191a2d3cafc89bd9236230c0fa8c2c936b2f3469649b3a5ae519c93647cd809e1f32495c3730d4d0f5607f83d4851b3c441468eb68013176c8bc8929125645144388009000606ba44dc18b1135056602785dd04ee1e840f7838d0f7613442be815916020274af585490aa526c61a3895a9357142c28b82dc8397)))) (q (q (ReplayFast.packedGroup 6 0x2d6405882f1005a048c12483a3004623046a3915b079d04de016925b026e136c052927906de2f5c0ae89f7016214f41248bc500da03b4051816b0a4e05120b5c0b1186a03a4693413789b602940ae80b10a7a092461b80ed014634a4074c24f2c8500b6036802d016233140748d4302d628ec3b282f3026e00a44fb8d371552496c6a24137805a03a46a1852f016201b4662816b14760dc409b816706f6035c4da8d44826f02c401680e9026e350a0b5c02d01d2350c05891db17ae0584014813784920bdc09b8c33049e16c41d14137805a02c40368137198903a601680b100da3314074813786e630ca074c0b1179a0924016806d198a03a451d8c8d005259c49308d4482130bc4646802881d302c45e68249005a01b46628bd7145a00a46a28529041646ba056c307199101b61c687bb122e1e1493c802d016201b4014816b0cda2d5a036c0b1122e1e1412480e9005a01b412781092d4e3514afc891b11860d740564109816209240168d43004616ca036c0b1122e1e1412480e902d619b41918d4700da093cafc8109190903a601680b1186605ac3368c34805b0d2c07487bb089609441dd8249005a04da238c09d065900b605882510776092401682f108960dbc8e343bb81d20e341a5878484a303a41a5838d0f0a03a41c6927903ee2d3401680b116120dd422587bb0daa09242649203128242345ab8915100e0eac4a594d516b103a60748251165a02c41dd8249179a059c1bd8cc7199203e44de43bb81d2094459680b1005a432c48d88c317aa30421c4c099013a262c1aac0a5043d094607480b10a7a27dc26d82491822330405281f704a2147465e93cd27890d2e0748219149503a61a580e904920dec0b08bcd0a7a02c455289a315420d544de434b805a03a4124853d179a0d2c1bd816701ae0c5405883bb068e0e245ac8c3709f21126902902c869702c4179834a87770eec074824902c2059c22580990aee0c54224848702c2059c02386d5013208bc3c281cf01ea02d42618bcb0fea24b2224c6c508e2273414e81a8877707dc074824906f614f40b0844902ce011c5e683bb0daa53dca7a8213042e1aa400e81d881d3112c24880e9016200b41b883152406351c1c4865c892303a4058802d06e2496c9018b5708331c0486540e9a4c203a4058802d06e21b54a9784190b22246c4618c8d07460bc45ac441981d2159425840e9816200b41b88569136100b61dd8c01077600b462e838d0f7649e458d80e9049202c412a8a25026f18cc04e8137046d00b60748249016209541dd8373005a31fc869851d123646bc4618c8724b60e8c9308491163500b60748249016209541dd86d513ee2c6c29490cb235e246c64388c3005a12441d140e987762894058853d179a059c0b08b1b190a1e1402380d705ee0dbc3f088bd1216462c70e93a10e5203f420c8155190e025c07489bc896313b469d449185ee3212244c685022d112e12a80b08777454c1dd43cf89da58321ddc0b1049249b45eb80a504aa0eec1e78b59145a2d5c9e69620879f2f5c1dd8b09049202c4a7e891b118644041ae8b2c877709240588255026e49b21c4c0b11a8e0d1c6634363868e001a105c24f186507e6291856d06b1072e1098f1282b314342ad8dab135237ea068c2f7223d02c602781f9049202c406885c701ae056467b81cb19f24a6417d8cf08397013c0e5925b1679072e02781f902b233dc06880b10b8e035c8ed8c6d049203fc17a88a682b3013c0ac926119f10566027820b009e03440588a670b8e011c0fc824902b233d49d383890132112a0acc04f016203442e380d703f2092440784ed19e23c5c44140d1809e07e4124857d0b020d8c67680d107124f1448788e702b21acc9b780af1839056602780b123b631b42be8cf103f209242c18cf902b22cf498a8cf701a20e242c08ced0ab2482467a8ee918390566027858119da07e4124857d06c603441c493c5121e239c48884450b0633e467885630ab202c45348a65022a136c91b80a5183a32b494d849129521ea41ff84890d6633d409d8139241233dc94c95231c6d034602781f9049215f467880b114ce034459e84db1f9202940598381106201c493840d1809e1604676858319f207e4124857d19e2156405891db18da299c98a8cf71012458c6568cf50f521a1409784c90e520c3c0c589331ea502c602781f90492057459e80b119ea432c48a894b01a233e40ac8c1d04a6072c2ab85590b0233b426492a70d66533c25181510a260eac40141cb809e034467c83bb195a1ea40e5877b016233d460e825303f209242b4815d167a432c48a894b1222231c5348a6503ee33b434292a70c2a1f2435b86b50bae13b4678872f26450eee02781cb0ed602c467a8c1d04a6034467c81f90492057459e8529071a1eec8b986b3040a554467641cb809e056406880b103f233dc41381cb195a1eec58091310a1e47ba0e5c04f02b230740fc824902ba2cf486589132316242c487889f14ce072c139d26d2b9a0baa0acc04f03f20924058815d167a432c48d885719ea05641c440d1809e02c40fc80d1071209240ae8b3d2196246c42b8cf502b31afc60e40d1809e1ebc2c181f90492057459e90cb1226462c485890f113e299c60e926119ee034426b855b013a152493685bf03960e3465640d1809e1ebc5ec8159195a) (q (ReplayFast.packedGroup 6 0x1dbc468480984322022189c56b06251e1e0bd878688df245c23747d7843228f2388c04b14e51516327919a828b09840a2443f8f721f5a1d4c3350e210c0638f83a885af1dbc180417782ee0b5a207c40f0a890fc620783f087e7103c1f94023887e008a21bc437004510e621c802287d70fac01144ad895a008a25ac4b5004510ae2158022885b10b401143e587ca008a211c4230045108621080228ca31944011464d8c9a008a03fc07f0045190632080228c7318e401143e987d2008a1f6c3ed0045191632280228c97192c011463d8c7a008a218c431004510be2178022886b10d401144298852008a219c433004514ce2998022880f101c0114405880a008a29fc53f0045266e03b90ee8b2700e42c9401d82f2007231fc5c90c7d21b6afc852901fe0bc4436477583160ac2392d26103090f7e1ef899a84fb105c742410d821a09f234dc6d5104d194e4a886e08bf71434a8b457b8ca6008a25fc4bf004512e625c8022889f412434d86d90dba412a1fac7750a3104a61fa80ed07ea160c22781290b8d113e1fa915902410fd62fd8045089e0fd495092d30af61ed407c92fd003e1c92227c58314f6011422791610eae449253dc3b5089e4ada53cca3b00520bc417a84c294ef11d4ade47918f1a1e4220bd0a7082e426a539c47722c1296e288815a8673160c19c443b8876296a259c4b300451406364838f0222187428091d506ce1b9c13a92fb053e2042538c9a90d7216ca537cb7d068e2cd24e5c029238e028248cc25b1395020e30e818b0d1a2f842be89f7139a020c09b89190a663c624c4cca51afa2df44c4934c8a8315040114a6d90221c32477c1550b8e019c47740099e123d547a88ef900123b72069c4a723ca114c1c180d294d73d4c7aa86d91e1129a63c6882694cf09dc15448d591aa0e424d6c9ad0045115e04884568d571aacb2e4a658716554c065896a8f231e440ed443d887a008a2fdc5fb089e063a531c53d005129863dd801494bb0e1c25546078c0e4dfa4e0c9c1104d1f563ea91508ab315642e34473887611cc01147d583521d343ea856094b7105c0114209813a02641044a57871e49b496b854909ae1cfa529c0051bf60c6419e4a51889e008a083c3472bcd0396b3480e5020e172a03dc07b004529368cf88ca8f4b1e94397812e94971dec187818b05621ca4a688ef707b618c2238c5c70ab20e3410c863308e119d626887bb0f4222b433a8a270a12546c1bf4a278f7649a48989551144e08ea524ce17055d291e0c595f286030c04a4644038806008a0f9c8b703e658ca077c57d01de171a522c1d90c42489229cc539004503de0b381610aee134429893cb0fe21fcc86280f6948746f40114a3d871a1e1251cc65d255a268a16ec76b0d9e1b441c182dc8a9705ec046806703be16dc0bd80f52b9a0aa48dd854a846308c4a0a4a2b84ee0aba3f2c3150c1d013e02787e491bb013c46e435b809e0d6a0c2c04f0309289e02795ea88f3013c23c4803809e200a512c04f1b79288e02795929443013caaa4a1f809e2a3a50ec04f1501286e0278a72942f013c5454a0f809e2a1a501c04f151128060278a7a933b013c4ce499f809e267a4ffc04f18f527d60278a2093e7013c50e49f1809e287a4f7c04f19f527b60278d0293cb013c63749e3809e34024f0c04f14d9277e0278cfe93bb013c53749db809e34324ecc04f1a0d27460278d0a9393013c61049bd809e2d024dac04f196126c60278c709353013c68449a3809e32ca4b2c04f168525760278c7292af013c6884933809e3452492c04f14ed209e027882691eb013c687487d809e3482430c04f1a3920660278d16900f013c69147cf809e34123c4c04f167d1c560278b4a8e03013c5a246c5809e2c6235fc04f19711a9e0278a448cff013c62d466f809e32ba336c04f165519760278cb48c37013c52345ef809e30aa2ebc04f181d17360278c1e8b7f013c61145b3809e30922d8c04f184d15b60278bfe8a57013c58344c9809e31e2261c04f1a3d12c60278d1a8923013c6894469809e32ea225c04f196d0fe60278c74879f249485943bb83160bf415843918876008a0cbc197069716ec0bb85cd0eba0b5a183c5570abe552a142c151211902060408022850737143d04251a4ae008a124c18b03bd082e2f7835e82d74b9c142866e826f096c0c583f9035102c61c7811104b60bf40c581df04ea11a2056c2fd034a0d9a04bc24f0b5101b617b9228805b013c6144023805a01b40118a4b015a008c0368c1100da04dc0118b2d005a048c12480b12bf2246c4618a4b012e331c0a28a3118b905161c783010721025e0368023005a048c12480b11496025c1a8827318b9008e01187a901620d1c0168123049205ac10585292ce20a2c3948145005a30d41418c00828b008c0168123049202c40b5820b2bf2244446387a9068e14a414587292ce2051404b8499185e300470c926d2b9a012c2a4420b826e2c220b5c0b1049e05ac0588373004600b409182490ad204dc8d7949f0a361474394938d16a105ae058837300460d1c0168123049215a4294824f25150516011802d0246092409b80b104c2268cb388a24804700b419180b1005a04dc5ac8aa5186e0dcc0118c87071e093c0a283a305de0bdc1c88d46828b00b409182491182456c4a081f71a51008e058824f026e) (ReplayFast.packedGroup 6 0xcbcaf7410780d203741c78a3b00520bc41c6836f003a02840c283a309e633a206ac29d03ba03741c78a3b071a0dbc034801d0142171c05185630afa026404e810701aa093414690d31236230c1d1810905e631546bf81f519cd0a3612685c70afa03741c78a3b071a0dbc034801d014235d466d8ac9030a46bc1eb851b2485035614e85c70afa028c0ee801d01421aa40d4822f07ae15240c780a501aa0a4c16b9643051a024a16bc5c70afa03741c6806901e257bc8ca83471285041e04e809901ba0e34034801d014219e410986a9045e029416b80f12bde465428e810685af00745d380a0853b035c07682d683bb1f042c187af24c20774174829c85af0b5c01442e981ae04f416b898700510b5e06e838f147601a400e80a101fe0bc4453429d81ba0e3c51d836f00d2007405088eb03ee171c0148a7902a214a407f85fb0ac2110c86591c7114e243c4888913049e227c470890b187a315486787652a4240ac16541dda4c21ebc2c180dd071e28ec1b78069003a028435987f50da21b3caa5914b077a1ca428f81dd02ba00a429483ef15c2283412791fe83bb1ebc2c1954b01ba0e3403481cb03823bfc78e831f2bdd03760ee826124da0a743d792d701ba127c39382ea81bb007406e81f7098903760ee926d01ba0a743d792d70d66029400e80a103ee0b5c667868b19ad0b5e0ee926d053a1ebc2c192d701ba4fdc0fb8a5325d50a760ee91db027a07dc14e92790052007405090cb1236230c16b8069187a07d46ae42d7853a01a400e80a124f200a40ee926d014a590c078801d014214a4034834703cb079439483ba853b01a493c802903ba49b4052801d0142432c48d885701ba57bc06041dd81ba00740509279005214a40348a3b03ba0a7467493a51236230c5188c16853b07740349279005228ec06e91f90c06339a0eec06924f200a451d82f101fe00740508529030a0934127818b03ba1ebc8fc834503ee25a42c789131216462c0928071275a291462a41dd80d249e451d8185003a00a4050967101e1061600e802900d20dc417889ca81ef008ca45843881bb0d743dd8315003a49e4014806914764eb417880f72d4e077406e87c100d20bc407f801d014214a462a8765030a312486985650eda508c487891317ea0d3444f890b115e4894440952083bb01a493c802905e203fc00e80a1049a093c62a8185189215943b6807103ba188450541858b06007405080ff00d20bc484c853326d6254a07bc01d014249e40148a3b01fe01a417890990f764eb42ee82190a520d6c35980f7274a21b448d8071118607dc5188c3d030a093405c868b188a091e3dd827903ba192c1c34185a4f200a400e80a1147601a43d0835b01ee21b403886710f764eb410c818b030a02940ad8643104e1e444d54185803a028429485691ec503de034802905e200740788c5701bb0dd44e5401d94c601a400e816102ce59dcb3c93cb01ae142c29c815500ee029405e83fd109e35cc31a895903ee356a00ecbcd02ce035c3aa8069003a2b8456482f723a60dec572401d82ce039c00e80f7008e0584123829d05ae037404c822e81bb05843c28167008e02342d685b70fea00bc0c28d8300a236746d68d9f1b5e25844379157035a037400282011b450b5e0b380e702c2142c2ca853902aa01dc2db8e28848f059c073801d02c2091c28585950a72055403b85b70e55091e3c28bcd02ce039c07b804702c204541238a791b4e1fc42e08184848f0e3c3c2401d8e5203dc0b3804701ae15dc0b0875501ce0a8414a801d0b3214ec1238a3b02220b5c47782e8848f01a407f82f11b4e02640c28ac910e62b920c2c247005d00760b382950542011c2bb81610eaa045440587d723b623244f38a790f0a369c2438f150fea057c00e8f291de63b9418f8233182d03de28b87f32c25032e07b878480d3032c0b3806902c2155406b85b109a21244247837b10f9032e03484d10922132c065844b01421474261887d0f5207dc4f1818513a213148b5833d06420c6c6ee8dfb071e57820c2c06909a2124405081f7013a06142ad84d509ae143450e854914ba1d4453d45b182ba261a261c4c303ee278a261c06909a212440508459030a1d3c53d406983ee01a4392837b00d321f403481610a7a059c17d80d70922123e8ed8bcd147629e49b284c280d301a40fb887d0196112c0508185191a13b401484910a5216c40f2406983ee278c43e856f0196112c3d4848f00d202840c28c8d09da00a424890c91222231c3e485b18e5229ea247c1f713c621f42b78a1d0f8a123c0b0853d02ce0bec04e8099045e00a406b80e7092202942a4893913a223c4473929b23b62f3427e8a79267e130a247c87d0f8a07dc4f180a1030a13b4248804308b61dac0fb89e30142061464680292192243c47384ed09223bdc29f8a1d0132027425d83fb0806274424785b080d30274065844b0f5228740b0816705f6026406b80e70b961244117944500d2130c3b5853b097529ce0c58a7294f7278c4a089110c6a062c187876b14e7273c29f857b0f3929be143838f0481032e1ae87d7019607dc0c240cb871a1e843dd83ab0ce2177450e8279061e062c1cb80cb0435129620184a493a715bc4e9483d86e620f227ac56709e916e612d85b880cb01942384a3d94de1c02136c33504d926164c287f891a3))) (q (ReplayFast.packedGroup 6 0x3a417a8765234602a423480ff0a5e1a9c86985650eda243c488891317ea2384485879b21aa189c31187290e5a137420987e90cde19e41b440a9815203a2247c67f01e21afc07482f50eca186c1bd8167019611a406b933f1345121e243812301e1121e35f8487064611a407482f501fe15a49b04487864611a4074848701e202a698a80a90afa268a243c577102a121a054c0e90a5e4e9498a89130152268a243c4bf1485119e21b81290045117e299938c8897421ca6f8ffc82271ddc08943b1851e094c12a85d6851f0acc147838f0f0a03c41c480e884b31d0c1828111071e0694174815a81d303a412c853d01e10966074825917ae0ec217fc2ff10450ec603885890762028426d89f7014a20c463142598b1203a41d880a10896117c634925b18d655ec21c891113ee18d463180ed06a6096222fc15d2b7d112e64680e8887307dc62f43fd803a193414943b189b627dc05289a321a6246c42b83819b6201c405e42598a822112074c0e903ee2cba074c66d04b203c40508b1724da02940748b0485d71ddc1c7961709a6140212cc25904e7048c00e4259932e07dc597825906f62cec342816702c2027407380990b9608bc58280b5245d09660fb8b2f04b22cc422280f10ace164448788e71b0a2c1212cc66d01422c5c4cb8272827f09fc00e40a1827e028464680a113ee028407680f105d6337c67582f904b10bae92d80a084b3434c489890b108654820f5c323003904d60408134827f07dc0508c8d027d05fe5e2801c827f03c409f81eb0f8a05fc2b480a113ee136c66e80a5183214744e241eb814203c40f5825919a20d440bf873313ee304a12ccc8d014107ae05080ed108603c44a089d3122104060768608814303c409f8101014207ac59c817f2af61ca439987c512222ccc47081f70afa03e42788b2f07a2118a0f5c101014226644ca80f10ad213b4599851d21a6244448a863512961dac0f5801d04aa0c3c0c586ad03ee2cbc3d282050d0a29cc3718729052a1804021812f149617643d341eb814213b44078b3301e2096c8c8864f0a8a062c394853f14da010c12c95088143040407880a110da01c413f80f102020bc407f8529213221b405086d50ee2035cafc890f113e244c485891b118628c460c876502fe489439487310c4a098c0f582cc82030bac59d80f101421b5407f82f121320ec4675805b19be15f407c8533286e44e41f287290701016e44e876501fe0bc484c85290b0a13348698101121e244c44f88fd1216548491287350c0a18bc494915722d2016ca0e82cc876303c484c853f0a890bae19180f1014200749308b391b72480a080c51d020104fe17589f705d603c41d883fd003a04fc29382f306050ff61d882eb07fa13a459d43fd87620bac09f80f107620d4458243b181e2028429480ff05e20bac2be90990a6613a427680f9271a50dc39483d107ca0e046758cd10ad257e42a7828a870303c407f82f1213214cc9b5817f12262504669433d83ee0212195c54500390bae17582f106560dbc1ba889486570bac17982f105de0acc19580f114be337459c851d0aca16c40ae84db020a496c076928b12b615545c995c1011a01742928609049a00743908082865703c417582f1191a2ccc28e85652a764a2a0e0c1c10cb10bae17580f105ae0cac5998cdf06460282195c0f10a3a441c1818375003a0c8c60d42eb81e20bac52a832b220d0bae07882eb067a2cccafc891b11863ce4609433d81e215a4920910728460dd4582824d06de00740789315067a18741d8433d85663732175c0f105af49e41b7910721fa041e0fb809281e30b5c632865d020e338c179876501e22cd418680ed24b616c441a89f719ca16042a08cd928ea3332078c65d182a093c16b8c652422041c0788ce2820f0b5c632865d182a48441278c8d166a1a8c29f854503ee041a174c75106ce0eac1c3890485af1ddc52c838f263257342e5429d917e214c0624293896a0a36201843683bb1884452864c830b062cae6830f0c9e075c0d185ca82cb096c00e4125880a10da084d49d1206117c2ec86e2820f02840838ce3003a095452c8c152422281435188bf0a7e026404e885309da03140608071014a02bc1178cd50af604f4201830f024210f2083c0a1003a095490880f18a5e0bc41d191ff117222f43578729113e462c0b2806c81bb035c394869e81ab100c25440a98a664daa051c90f1226227c4858299256224ea050c01d0137095420c837106ea0dbc4fd838880d315ec29f8403004500a620184aa803b007404d802900d203c42a680ed014602a2034c107005303542ad815d01e21ebc2c1802901360074050848325821f9c39490cb01ba0e3c51d80691226246c48588c321aa28c462a40d582ba03c43d7858300d203741c78a3b00520bc407f801d014214a40a8809b06de27f42b081f7098a25a42c789131236462c4618125074602e46c9409b81ba0e3c51d838d003a028403480d502f6119c04d815d02a200a407880ff05e2160c3d790990ac2100c26a85fb14ba1fd41de89788137026c083c58305d2171a04dc0d502f603741c680f10a9a041426d89f71f92064431b929319064484b19838101362f247b285b529da1bf42a88f690f8a35d206ac1dd01e2057406a40f181ba0e3c51d838d06de01a400e80a1005214a4178810701e2) (q (ReplayFast.packedGroup 6 0x6840d68900810b04a42f6812300960214328412382523d8471485ed00b2062c76e88d30ae6012c8b888752436021426c86b1116245743208f59104e1f043ec834d1eae048c2f2873d02fa1c5c1b0412980b2062c76e8f510bb606bc78481a922e217cc240804b010a4e140c18f591eaa21d437393e922ba04a49d98f590a6613640c58edd1ea2176c3e083cd0fb2119c7ab84050e7a1c5c1af41af84b6084c7a9801d1ea21b5c7aa95a500b23be4469819d86de0c640cdc96b0035000e1a688af115644cc8a281af000607b20ccc7071eb106167a88e2908763d2a02cc09d011e05ec116819b00b209fc79f4059824e3d4c1038edd00b2234c0cc82011e1207dc0938f53040e3b7446981850732093c18a83331e4a3c6c417819d10de21d4a3d830f05fa16bc8b488b1012630fc601826f069a03349b2419b845a080478481271ea6081c76e88d3033606141ca8399062a3cfc7928f5906663c6c417887510ba22c41a687c51eae0a8475d8039019a037c15687f504b1066e1008f09045a00740fb812700b20294047817b1b5609fc79f819b00e216dcb2b80bd11b62134429888b122a250412585b31eaa06fc1138ee68497023c9fb8095295e0cdc2ce9294837f02940f08195037e092c35980f0833705ec0478059045a09fc79f8f590336019c2d688a301ea4a520cdce2904023c24773819b0fea3d5213fc36f065908b6100812714d63d643fa87868453094c2e64199905e067443a865711621284b194059840208a40478e8d1e121b9410381271dba3d4c417886f10e2455c447822d1dce01649ff93f903323d547a881d31e4a0adc15d8f1b295e3cfa116c8d3037606fc79286d3108108a60478e8d02f6049c7a982011e121b94112822d045200fc1038ee71eaa3cfc76e81bb00c206fc0b18811043620bc0178f1b062a0acca09886e84b329ac07881a58ca200720c2c01b11a63b747a983470bc220bc43c893d0d12195c307414b8aee14e42cf412586820c7c00d41239df20c7c78d40f182961c3c00e40e9876602a619d801a8143193400e40438c7a049200dc04305d607dc091801d04aa061400d80a1060a010c52780a90a7e0692054c123003a095407480a901e2432c48d8857014249bcae2418581d202a407890cb1236215c00d8f270af5028605080430871048e02181f704b6028400d8c5f149e0612021c01b01d202a40788529278a244431a8043060a13b409187b314a9048e0918043003615ec29f8305034b25dc00d8743060a063e3b7811124da0e3c0d2910b05d1010e00d81230a7e02845fe832b0142010c07480a901e214a49e2890f049e286448a894b122218d447385670036048c2bd853f0ed61df46309261080631ac95386b312aa13b4187818b18c61e7435687432bc20a0400b84ba8247006c091918b12264f84147412381d214b4050801b015203c49e289110c6a048c276830f0316273c631412381d2010c05480f10246007412a807724de2752091c01b051e096c0c7862101d214b4050801b278a244431a84ed061e062cb6289cf0245063e07480770086063c12a80a9102603c20c7c01b031e159c147418f80360a3c00e825b0036193c07480770a5a02849e2891311b2107c27b83d107a6162c08f82ef01ae5b14a1c8123830a318a021c01b051e006c021864f003a18842bd812308d21a142b7946f04a6175a091c0e900ee14b4050867f003620740788941122623648c582e3083e0f4c4d14043808602a40788941122218d40c787290245063e00d80a10cfe0c143b788d114e6268a091c01b1dee13b44d140438036028433f83050ede14fc3ce804300f6186c12c4043803614fc050867f060a116405480f104fe010c21e839108061312050c0a1031e048c078801b09da15148c889a30a7e1ca477b82ea8143028400d418f8036063c050cbcd0141063e00e801b031e0a3e5e680f0831f0acc07490cb122218d40c784690c36006c3a784ed061e062c4d188010ed20c44539866e831f03a486589132316244407f801b061e0a3c8cc818f05d707dc337428f83ee03a486589132316006c2bd853f09da268c18789110a5203fc3378043031e047c44180710e52260c21e418f8d0a274c06b87290ee9010e00d84ed134616241e8818f147220fc02140a9979a006e074801b051e0bdc054836505d631ac50c832306f60074078825508250bae074801b051e028409182eb00390d9600d8365090e048c050448786ca006c0548487049e2ff2243c12301e202a4074801b051e0bdc29793a51236230c2b48a1907460dbc1b4c09d01320d545d34365851e006c07482f7015200741b28a1904aa0da40b380f108272b041d8c36f07110da6074801b01520a3c17b80d723a603e46314365803a0a3c00d80e901420bae12a82f702c2059c06b902d10d2462c42988bd018227ac1d1428f8152006c0748a5f18d20284178812302ce032c00e80d719ba30642918d50815b100c25a917e81530984054801d05d602a400e811104c20e3c12d861d015902a600d8255051d006e30d80a906ca11a42c183230f5e07dc04e801b0cde0dec9368a2514ae03c405286b30d1626d21b2c6bf01520ec400e812301e249b4052957b1236215c05e8071016102a607486bf0cfe0bd43b2852f090e007424791a3015211a42c187af06d2268c299836486d3) (ReplayFast.packedGroup 6 0x8bc1b78443027a0a542158311030a08040c585f7049a1f8c2e9842d07a2048444d82ef036a0fdc18081e30bde4d4411c41e38746078c4608d5f29a635f20f1c3a3158222ec6b88d5911c215ac23041038b76001c256801d092e126c2a480b3021612ec08181fd03b60b8416f81e283fb0b5416c81e381d24a52081c185049a390405285b5054e076c17785371b6a006c0fe823301d20e140f180c110a622fc48a810310c224fc3f042339b6a006c1538e4106de05448798149070a078c1198c0d0bde314c9018c5884670c241198faf121a3eaa119cf67121a08cc7eb41e3a9e61bdc3e280331f1a3eb485d8fd900aa078c3034337852a0c4421084290e2216ec2fb83ed13820ca419b876b09750cde4aa87f501d205a2194c5bb09ae156c2a48a5b0fea12aa188c31122e10c8e332964886230a5418884b508ea17cc214857d09a2477c8a84311809629dc268818b052a10a42168421085617cc23a84c50e061bfc0258311011a02dc03381d8862302649e0848306224ecc25d4311878e0dfc3fb827e860b45c40d4430186d639043e286f71f1a3ad47d6881721750aae84790930dae424214ac29503160aac23b839d060208d4182804b054616ec1b685f7035203e489c82af1456142c199854902b50c1618082ab03160a8c2da836d0c1d0c0612d82ab852a11dc1624295852a17dc151c04b06790a569b68235809608c60fb83f2842319040d041ff896a00720f6c38d0035058e2ee801a81170e2c00d400d801a38fc10081fe81131c2c00e400d8602397c1828e33054617dc00688872266247470d84e70e22396a006c00d060a0c0472f81e1011621d404480a5010e08c411a821103da38e472b8163062a0b6c00f82950f7d022e1808e5f060a38cc48e82951c350226709841d01120c641558e56811322c41808e5f083a07fc1268d871b1607b4044808b069a1f0c3e38310801b0c0472f83051c66078420e8e51063e003400d81ed0676029c70982ab82a23882151c301060a38cc72f841d03fe09346c38d8b1cb20a8c22e845b0556394418f816f10de21d48a288b1001a07b41a68089014e1f0c188c8ff10950aae1808e5f1cb2396c1828e33007a07fc1558e5d1cca1c2c00e86d703b63984ad990ff10de384c8a2832285570aac0ff8e650bd61c843c68311144614c406442a38602397c1828e59054638cc01e85e1083a07fc1268d8b1ca20c7c0b7886f10ea21dc8a288b10fba00340f6834d07c60224053808b0f86169442780be85470c147198e59007a0c0472f85e10cbe0aac151816f10de21dc8a287dd1cb60f8c73284d90622397436b81db1cc243fc7098323810e0c8c0f643118f1a3842182c20d03fd0c0610981fe85570c440ff820d1cbe0c0472e82ab1c7e399418286d71cc2396c22b83231b120f8400d4323883a0c643fa8e56860b07fc182801c8557397c73281ff05560c163858e5a855736243e987db224e0c0472e801d0dae398472d867103fa076c1559274860307fc1948e650fa61f6c1918e5b23ae3964182886f228a080472d81ff1cca1c1c6c481f7098a0c04a7f8210864707140ff430582de38ca0ffce4704920c047308e5b03fe397c36c8305003907fe72d8e650646092472d86fb1cca07fc3ec8a6883ff391c1248e5b0df600747328255083a398c19b88270f8207fc162842b1cb2178c9a882171c650cde1248e5b0df611ec162857a86530ca472d432d875a0e42194c3231cc90c067108e5b0316115c6c48015027a1b0c18082b08647166c71043118fb23992182c7051cc90bae74f80b91cc908467098e3f04223982174c7f10e110b8e321801a85031bd441d40a9803602a419440e9850204f41dc817d01d10a060bd83b883df07bc00d40a9850202a215dcfdb062e3ff215bc3ab104d0ab6413853f21e909f613e839085030a044a6428f8f42006a13fc17d02f6245c00d832904fe0a0618c83171f7d09fe0be817b122e006c4a6832884df414482686d720a506be0d7847284b3177c3f0424b9d5e3aac36b8eac845b12cc02c422784aa094c4e44221937a1ae429541e98ed622143ce95730a7d06fe16284c50a7e100c25d41a383460c1497341af872223540ce83ac834310140114199887a0b1413e418588d61c3400e4129898a0162091cbdf003502165208ede80b33d64004c0591df2234c0ce80091e1224040c58edd010a3d2c02c816f10de3be40d68ee7037206dc0c2400983163b740428f4b00b205bc43791450246007477c88d3049a06a4094825303321dec0fb81a1033a3cfcad28f55001206b40f4941f2d4a3b9c78d8315116506660c58edd010a3d2c0b788751162048c00e81991ea21b6c7aa80591df2234c8b395a48343062c76e80851e96179c01e81a111a50666094818b00b209340d481231dba02147a585e7007a234c0fb819903431f040c441998bd2209ca7a93d5029504a609182550039048e0c58edd010a3d2c02c8ef90daa096c78481a902de21bc48381231ea23d643738f550442198430086c08247062c02c825b03521be47ac40858316016409480850342066409141a1890206a2091c01d00b2062c09486211dba3be412681d1037238a4773803510be072443781ad0182215c32940858316016404281a902523b747b08e29006a3d4c2f090c110de45148ab8ef911a6073c0dc8f251dce))))) (q (q (q (ReplayFast.packedGroup 6 0x27dc13989571402277c93c810509b6057442288eb00ba155c2c19281007e218429282d107f21d94b2b9475015911f60fb8c408037110c00d4293852607fc20185c104b6108423e85f68c0307dc2b485670f9d17e61a3835c86270c4c71245f7acda0d7a0c8c729230d048e0c88347024517b60ef81d700c255ca262c0f50989178e276895687fb14fc1fe45e18aa603c21c1c3830f3917760a880e88bb715ec2ecc4070879175e406834a8ba73d3c7898eed1dbe3d7c74a8225007a181a2e4c18b0b721714a76846c8037298400d423d8daa08f2174c6d526e10076174801c85030a0400e41dd83ba0072123c2470035112e36a844a837f1b540df42c58daa0b12099c6d502651316533801a862b1b54262409b862a026a094c6d502510ab636a82ac815b02b400e42b78daa0ada2e1c6d527a91706322801c83331b540cc4293852600722ddca6500350b7616e801a8b730c5448c801c83e70c540f945af8cea006a2d3d683003511c6238801a8b4b1f5c00d4083803a0c5404145a1862a28f22cfc6d51381166e513801a816302c400e4145828a007209bc137003907e60fc801a8a871b542a143a5874a006a11bc2370035079e0f3801a87530ea400d404f862a013a2ccc315139916062dc801c8ae70c5445b45638daa1aa22aec8090035154e18a881080cb019400d409f8daa027a2a8c6d50b85153e350801c84cb099400e40498092006a086c10d00351536305801c86b7006c36a835a8a8f17e400d45458b4e006a10cc219003514ee8dd801a8303060400d452d8daa4a3a11fc23f0035148e00e83150c3106360c6801c8a2f0c54af0446f88de006a141c01b0daa0a0a287c8df0035140e319801a8a03140c00d44f3803a0c5430e44e9a3220072173c2e70035139eb3d801a89a70c5464144cb862a4962160c6d50581130e653801a884b1b54212440d881a006a1acc359003511f623e801c88a3006c228801c889b0074226801a897f36d400d44b99066006a25ac6d5100512b636a8a248943349400d449f9602006a248ca1300351106220801c891f1a1c00d44898daa5332243c3152c65120600d882b003911ee18a93f688ef1b548a84475978e006a1d3c3a7003511b618a880088d70c543df44698daa5a92233c81b00391166898801a8877249c00d44398a8e006a216d50b00390f0e1e1801a88434bd400e441f922e006a20eca2100351016a87801c87e71b54a8643ed8daa53d21f5c6d529950fa636a846c87cb1b54a6c43e38daa4bca1f0c6d529bd0f1ea49801a87731b544b9435d86ba006a1d9d1f300350eb68b9801a866b0cd400d43ab8daa49d21ccc31521c50e563da801a871b1eec00d438b878e00721c2c80f00390de6382801c86db1bfc00e436b8de600721b2c6ef00390d86376801c86831ba400e433f8dce007219ec6cd00390cee363801c866f193c00e43338d960072188c6c900390c2631d801c860b0db400e43018c8e0072170c6f900390b7e19f801a84f30d0400d427784f2006a138c2710035008613b801a8033008400c9572832f03b40cb42d983160c3434742d581f2103a15ec5b700ba0af4ab941f183e2006a02fc05f2ae509a6496960706323f447e786d71fa5001e4668006806300c4002818b1f123ea413490a6852b1c4c00e425b8c7200720bcc1f702f2157437e804b0546539c38f83d70a660de41af424186fe1a5a119c5f30bda03c2054c33b015107f62689170800b019c0b08004809b176c2c94005852a10a403385770b42026425984bf0972062c002939503fa084c02641fda2e213441f09136809b17cc335830509a21f52002c2950852019c2bb85a1013212fc00e84b3097210ac0c580050e9a1d2c04f87ef115a1c42002c29500ce15dc25f801d096610ac026850f09ae13442e382010e2200142dd809f0b9645cc537801b2bc207f46d2831f10fe1b5c3de41fd822e0c7c6ef41c1868e1222026c29500ce10a404c84b3097210842bb85a102ce013407481038fe21fcc4b885c90975037e71d801a819b239408b86d70381019e03382950852040c11981fd00ce0a54214842d084210ac188810307d20fac1f284d109b204f437e91df05124a541208151029e14643fd87f3030a096c0da801d098a01bc1c284ab0b96157c484801b126a00e40e4886f10ea455c42e80df019a40c47cd93ff1d39090604c8239098a096c305881f0482172a11cc4b5104e09fc2a4821e846715f44eb938c83fb13b408140fb8b5a042c1534067852a040c1f2842d031610ac0ef825b098a43dc0ed80990afa0fac2688421085207f424b80670b5a158407d810b252a3ddc16f82a683fb0a5408183e5085a062c21581df04b6131487b8099085210841f483eb0afa1344881837f0975040e0c58295085a10ac18881030e2217dc1f681fd096a026405b806703b2096c08141fd8b7616d404c822f043e04f4157825b03c706a4199860e8207040c23b84c48207040c38841219f163e344868f8e82070cdc00e8311052a10ac216818b0b760fb4081851109ae38347048d8f1b6e152436e8d9502aa376c04c813d00a61c7490c81b50fa1040e19b87e3052a0fb42fb85bb085a0c4421584210852062c0818121013212ec3fd821e8243062c14a8429085a10842158311066e17dc1f687e30206136c2dd8007095a00744aa85530956) (q (ReplayFast.packedGroup 6 0x1640a8887b100a17042848022831b07dc03e852f12d2163c489890b032e0bdc0c692ff21310af614081f700fa14bc4b4858f1236230c0cb82bd193e28c462642bd83ee111403e852f12d2163c489918b1222238448788e7017204740d2818b02ca153487d84cf057a1ca426e86252862228c07e84ff24290af6222807d0a5e163c489890b1222238417b878309ea2434232405783ee01f429789690b1e244c8c5890b122218d44878585032e358c64b84cd11ae4efc49d848500ae1c6a140c1970172047403e82f704e6329407f8765085a0b5c1b8807702ca062c0d281d9032a0b3c44f88b9080d065e05c811d0ef6059417e886a81730be40fb80d7023a01f4297877b022a09cc14080e906de02e46ac8d71194a26249a6819510ca18d44ac8196817307dc03e82f7023a14bc4b488670b1e2fd403b890f1222246c6488c9f11ce18d446181a51e0a13841d184ff07a202e494d839103fe325a140c07d01ae0bdc8e9852f04e603a41b7842d068e0cbc6a78c98823b01f417b827300e20af406b811d0502462c45e8381084e474c64c91150859109e1c0807d00e20bdc15e80d7023a462c45e828104e63294203ca3118a50e0615e82f9871e03a215ec2bd0ef610b40c5816505f20bf41bec4f30d190be603e807105f20bdc316852f04e63264246832e85f3196c38d42bd8ef60d2c03882bd085a0b5416bc07d05ee09cc65280ff0e361d941f3837110c61ca44e142d5ab9a16dc93642bd83ee01c403e82f70a5e25a42c789131216462c1be871b25fe1ca415e83bb193d0af60fb807d05ee14bc4b4858f1226242c038918b06fa4bfc394871b12222384433877b069613741a1842d03ee05941dd8c9121f6325c19e80ad03fe100c21084a90abe13cc02c815110f50a060fb807d12d2219a13dc21908a1065e0d2854c831b01f403b918b08360f54aef811c82ff04f449b859c82af026425d84d70b9504d60fb82732ae60e7402f805d0bf504b629f807b080e176c033802281c7057409a408382ca02740c585ec80fb020c03e809d02ca062c19b832b061e109a03ec08300fa267c071812ba4da57342db80b081c707dc041812b01f20bec03e86c501c61ca470c938d0dfa148c16a40e383ee020c03e873b0eca04ac07c80e30f12159c293858f1226242c48881eb0e2a267c4e994470f02027404c867905de18841eb81650316075c15481a91146152c0ad412b83ee038c03e80830f12159c39d85270b1e244c48581eb0e2a259494c80d702561b143b2933105de062c0c6868c8257038c93680a5106201c4058408383ee055c2d3817f0f8227dc076816509e60c34257407d81c604ac0ae89f705f21f045eb817f0b4e048c1a382d70c560bbc4fb8197020a136c0ae80ed0b622e7409688930aae023403e85070a8201742db82bd050209ec04142f9825607dc0abc0e313ee25a40f5817f05f2163c48d885709b602941c0412b8256055c0fb80e303d626fc5b28b150ace250412783731222246c31a88c307460bbc2268b290b522e0c0c584ed06562ddc4e7853e889b038c1c7836882af07dc09580e306ba07ac2408b65162a2ca45c1894121c2025a095c0e30ad204ac4a08911118e055c240912f0e5213a20abc0e3025625040ab842d83da0e341ae8353a75a0a4e0b1827703da03a429d828f03e207bc1c6821902ca0274226850100ba08da0abc1f71236230c48888c701c615a489781f50e522c4cac59115161a2c0c17e878a825707dc0958b0b03ee038c5b1957b1236230c0fa835106ba2c72095c1f701c615a424084e9231a2c2a071c27301c61c04095846709020e1458785a1049e05943fc412b8526055c095827301c626bc176c57d09a21ddc93690bf011a4e443a2429383ee055c088812b04e6038c5bd8b5f0e0226bc5b881eb16fa1ccc176958b12ea25fc3bb838f24da239c46280a52ac60d4c1e8829316d24a6c9b783fb0d66247a176c35d02af09cc071842d02ae07b40fb827301c62d7c2b78b7b16461d9423c812b0e022aa45b882ed2719055e0fb827301c62d7c2b78b7b16461d9423c812b0e0203a40ab8aa916e244e4176c729113247720abc27301c62dec0ab857d16e20fdc292415781d21f0413980e316f62c8c3b284790e0226bc2e385af16e2128c998412b84e6038c5bd87010a0a1424285812b0a662dc4238815705da2c8c23c876503d62df4554859a85db09cc071842d03ee11c4285815b04e6038c5af812b0a662dc42b5850916f61c0439995cd013a2c3c2d6824f05da461c138452581c609cc2c18b7d0e661c045919521094725bc4618097161d11c61c781ed04e6038c5bd8b230eca11e4095853316e21c04554842d83d62df2095c1f704e6038c5af8701081e15f409585c703d62df42b782d5161e093c8c387290a461bf470c42d583da1424282827303d6166a095c27305aa038e6468e8301da057493884db02ba23ac2c185570ab2142428380e324f227dc0958165134a476c23887f52cae128c21685c881c709cc258852501c60b262a080eb81da20d2071c1f713ee09cc4ab8a0113be136c2fb80d701d6038c4ac8549059226a22fbc1f704e612c429289f712ae277c0ae88eb0b0621843998bad0cf2476c2e484708a4b07dc4fb827312ae277c0ae82ef01da23ac29285830a822184a3a876523b60fe2292c1f705de) (ReplayFast.packedGroup 6 0x4794241406380fa000405081eb00ee14a4300858f1236215c8f6406180020284028805902ca0104808818b21663ea47c485e5030621c44478257044a088c1428eb280a307dc030827301420e740f5806700fa04540b28041003201dc00085290c02163c48d8857013a02f4ab980a500a2018c22b833306760d041b2818b0aa617f42e981430785018e0fb80a100fa04540f5809d2ae6018c13980010a5218042c7891b10ae01dc05e80a500c20e7425585570abe062c050807d022a00640f58077000214a4300858f1226462c46c80890c42074c27b8828811305940c2830504d501860fb827301420e740f5806700fa04540b28041003201dc000860106d60de41b6803f2ae6018c02e84052c92155c0c581d70bfa0bbc1bf8867026a035c3ca84f1081d002e12d80a10016010414383ba8017002c0448379148d002e03e80a100ee00040f58601001e1cac00582af05de0c2a020c07d022a01840d881bb008255ca050c24f014207ac051926d23b6036c056833d0fde0d840fb80952cae050c11d89c70a1a008a056c1f703d6028412780a301b649b4052838f01d2098403e8529000218042c7891b10ae4b5c2af87b70f7202b40c6965701820e4412682330df9036e1c7926d0eee09cc0ff836d011210745fc964703e606a42d6816a814707e405080010ada13240a2827502ca08ac06d80a28457016475881512116403c1158223215e2efc7d3427583d600044ff873308be25720a2c001014a0512127c1f90002093c052926d0ada051605789b1067a0512127c24f04b70cd42918440849f09ec00081f903d627fc2b680db00b20f3c759838b02a2064206dc1f703d600040fc89ff0142132403e87a90a5218042c78911118e27944fa89f30c6a243c473858504e607fc03389b11c3211149b7929b12ba521c35e86bb09fa0ffc39988d72532126409c813b0642100406d41f983f202863b583850a7e02843cb41f980fa14a400081eb0c02163c489918b01fe06940fc80d7114e047c177807102ca09220fcc18b00fa14a400081eb0c02163c0d280ff121e227c15882af05de098c2c5807103cb15340cbc2b3032a0b34163876506de00b49d683770719064612f8487119906362e0825b06bd05e60fb80f90eb229220a2c1ff01a900060f58000823b069c18481d680af086402b40fb83da0da202bc27309da07b42d7400180ae000417d40bb8b5a0762000c057013202740c580f902ca000405d853b043203ec0ec85ad046d03ee0d2830106120a8c70c8749047e016a05dc1f7000209cc02b8099031603e427681650afa13442cc81a929b61ca43a4805b02fa4ecc07d82e1049e261202dc099013a062c0b283d7026e0c240ec81df034e0a2423f400184e6015c04c809d031603e427681650002093c05d8533034a01ec9c6951b28c21ca4033842300b617841c580fb06fe055a07dca15142248c450440bb80fa045404e95730032018414980990afa134405d400180fa045402b8099013a15f426880012ae6006403082930177148c2cc82a328c238643a4813706120c44503400180ae026404e80f900f6000402dc53b043200ba000c0570a6651842118071034a09cc02b853328c2019c0c581650bc20e2c26880990afa1664a8d938d0002261414a83110a3d00060fb81a504e6015c299946100ce062c0b285e100fa134404c857d0b324e34394809d09da0cfc00089b309060354052815101f602ec40281d710a2214c3af82ef121622fcb0f8dc1074500060d2827300ae14cca308067031605942f0838b2a36026404e80f909a21fc43f68179097605f449782bb0b0e168c15a800080af015c08e805b028a02e4655414583ee01f40c6852912d2163c48788e700b6015c13981451abe2ba493680a5032207946b5833d04ca065c96b41e5a4da02949b7929b0d660fec96b854f032f148c1b3419183ee357c3bb83ad074a1acc9b78d6a831b047402d805704e632940a28d7c823b016c08e819100fa09cc629824f06ea1a8c0c64191823a01f407f82f12132063629f832a823b07dc03e805b00ae04541398d7d07ee25a42c7891b118628c462c405b83ee015c03e811504e613ec02d80b907ee04741398c5100fa03fc178824f06ea28c43518411117222f40d28071113e462c9a6854d01ae0654163826302c60644312411d80b601f407f82f1056659c4436909900e20e340d2854d03da4eb202dc05b01730cac29f830f066e01f408a808280b7016c02b807d04e6328cafc891b1186028c0fa8c0a81470e340f6835280b717e40a2805704e6016c051816518a20d741c7892a814709cc785405b83ee051417e827300fa04541fb84fb00ae57e4488863500b60934127818b187e312c0fc89cf0d5a148c0d2868d03ae0b6c074405b83ee13ec03e8273022a05141fb928b06de01f417e8273022a05141fb811101d209d407981e504e1015e02b805b00fa57e448d88c3014607d421640a380ae065c02d807d2bf22444463811504e610b4ac5804e80b7047402b805b085a1d9403e80ff05ee0d1c8ee83710e8e22e40d2889f26f6153202dc057032e01f417b8273193210b41a3958b1302230c1e0839e80af07dc08e819700fa14bc14089690b1e015c0498c9100b60dc40c581650145015e140818d0ef602e41a5811d057a015c19e80ad03fe100c21080d50abe))) (q (ReplayFast.packedGroup 6 0x7dc9754293a54e0002143c00103ee0ee2142d45900010a060fb8f6084f700040fb93fa84eb4d640004273a34a0002135d307000109968a68000812b07dc04a425ba32e000212bd2390001054e0fb815284ab0eac00042538d6e0002127c6b5000108fe31380008477188c000423384aa0002115c1f7192108963418000844719f400041ff8dae00020fcc6dd000107ce36c800083d71a0400041e58d0a00020eec67b0001075e0fb8357000106ee0fb9160836307dc5af41a583ee355a0c6c1f713dd060e0fb8d5e82d707dc6ac416583ee2d8a0a2c1f7134d04fe0fb8a28826f07dc58e413583ee27b2095c1f713c9047e0fb89e0823b07dc645410d83ee277a06dc1f7155d02f60fb89dc817707dc5ad40b983ee352a058c6df000102b6314800081471a6c00040a183ee1f3a049c1f7156d02260fb8788810707dc5b2407d8d720002033c6e10001018e129800080c31b8c000405d83ee300a02dc1f71615015e0fb8c3a80a307dc2e6404b83ee012c0288c8f03ee0ae46af405180020bdc025825502c2059c06b80e906de1f8445e88bf2316214ca1892a30181012e020804b03ee000418a84ad093649b2020c1f700020954020804900960e3c13080510712355a028c1f7000249b41c784ad05ee14bc0288d590d360c0c19a847b1199014600081f7095a0e3c08885830f5e1cfc17e8de2809707dc00082551452322c64782f7082501260b08058808307dc000825524c232449369153014a262c6ac403f80e201dc034401d83ee1414285873e803300049c684ed0eb21a6a005c533286d000605c800b0e52007400c803f1dee13640f589e729da434c489890b1222231c2b281a5008200040c5816529820a240b1800b0e521ea44af85b88003002c394800100fa201c86a89fe808301f400c801d21a6244431a85650a520d6400c800b0e52007417e81eb1106035c26c818b0a461a3201fc1f703d601f400c801d21a6244c48589110c6a002c394888301ae159426c8529000227b486a89e505fa05940c5837d06b1007e08685ca803b01f400c800b0e52000400e90cb1226242c00f893321aa257400089250255007e03e80192196244c485801f03ee002c3ac87490eb603e42be84d1013202740b2818b007e01040bd8491047e14ec1eb815b061216dc05d4041813215f42688598807f000400c860100fa432c48888e100161ca426781a9088a19e44e988f4803f07dc005874901f201f42be84d10e5200044ee89ed21aa2794ae682fd013205940c580490b96166408e8136803b07dc03e80190a52002c3948001003a27744f680930eb61d243ac86010b1e244c48590d513ca09941af8453115a19cc09b401d83ee002c03e801d00e201dc0ff8403003e539c27281a50045007e0d28390803b07ac00c89411236215c05e80a5007e007c00c89411236215c06280bd014a00fc04c809d049a002c394891113a619e440f822f0286000400e893309a21d24025805a803f027404c807d00161ca40008a1f100e206411783e709a215f43a489ff003e0eca01fc03f0032250448d8857018a093405e80a51222002c39480010132062c0208a03126613442be8759100e274c33c81a90097166411b40418132007600c807d1282246c42b80bd014a002c39483e700322504488800b0e5200040f5833d24da12e42fd89ff12ba274c2be86790b3210fc2dc401980161ca4000807d04e6280400c8071003a255c3a980410961007602581f700161364a73801d003201c4000827313be1ca403e811503ba0ff4187808280970004139804b0961007613980011402006416a83f903d6218400e895700e201f498680b90961012e0008273003201c4500800b0e5201f4020c2d507ce0fe200ec1f7013a026400e800104e626a400c8a0113be002c03e84d10afa14cc3a98a5128c212c443083d1084612ec2b790fb11c64dac3bb83f8803b07dc00e8679000209cc00c8a01001601f408a839d0082059404c809d07ae55cc0c5874900ba06a43a6858102b61fc4456404183ee0594139839d000226a44ef8957046a0c4a00ec00104e600740f58860803b07dc0008273135216cc05789df003201c4005872913a6213c05e4019827e00041398a01001600644ab84d10afa00743a482fb00ae026400fc59900b5007600082730032255c3ac800a803307dc00082730962277c03e811503d6218405883f908f2002c394807d21aa258c44f876528ea03fc0d2818b02ca15340ef819505120a641668163062e0b92005c00104e6002c03e811509d212c400e8479003100760008273001628040954019800207ac139800b10c200644ab84e909621ccc03e91d301ae0eec31283f904c603fc98690d500e201dc4b181a5113e079200cc07d0032007403b845e803b03e40fb857d000209cc0058a0100fa4de415784f122720f4429994db0dfa012c2da841b10a202f406280a5049a02640f1821e801707ac000807d0c02028403b800b0afa0074433888906850076005801983160bbc07c82b08017062c00c81eb0142002c03e8077000214a4300858f1226462c46c801d05de0ac406b811f09ee0594868401d83ee01f403b80010b160d0c07f89e507a6257200cc18b00c201f408a80a100a20164005816500820064031809d013204f4ab9821f05620abc00f81d3052600743fa85e10a2e) (q (ReplayFast.packedGroup 6 0xa1210ed227289e0b1429941d381fe229a0c2c1e513a502a605481cf015217ac18782a1053e061405181d30e9215f417f81a9001615c421241d3853e0a2415083e9015217ac18794ed13ce1d7420881d3037a1354375871f013a026413e821d252a0f5c201854906e109f604c809d0bd60fa41eb83a500b10616150816681530a841878167053e0a2405481850be20b840eb86670cd222b20c2c099014606a40c2839902c502a60b3830f01460a2404c809d040207340da8307252a02a417d834b060a223418a827c81534a540518201015205440a788f9062a0b14005840306960dc603785ca86ab3acc7c48fd510be3ea2005c2c5000a002a183c38d04f10bfe2f882e109a20d6214bcf8b1f1e07fc7c64171858a05c2139cec109ba3dca123d0111f123a140dc85751f5106067f1877309dd05c618a8005080626b204bc403062901ce04b925b03020dc4041804104661ebc1bd807305e61d9414b88bb117a22fc0b888e11216214c4a58273135e060c11d87f30fea05ac0a8814f046603040578b69080617ec25585190886146c29991ff16e21ca42b595470fd105ae2c180990b8e011c08ac16b018101ce1bd858315ae01cc2168b7a80e70dec08a8a31117a462c03980d7269a146c8ef83f680e708cc2c1837b15ae28c445f88530306252c11d87f50fe60bc414e807500e622f48c588bb11c20dc4351811515aa2b642e38151013a026406080af014e359c20181ef000a0efc9a685fb0956592425d84430a6610c46b7856b01b2119423088370cf208940c5887712621f2c3f2816f07de17fc30f8631036a3dea11dc58312f20f7c33c86b3016107be06a84a50d661fd418386790161060e04e809906aa03020c0c08306f63144041809706f61ebc1b8804104660bcc14b817124b62c3a0b8c765117a242c13988b9113e05c48c588bb0c6a23842c180ff0a5e40b414e879b21aa0b2c8158075047608fc38c88390792111a0b5c0a5045d025e0418233012e060414785a706f607bc5878c51013a049c11b848f014a1ca4060896d21a9025e04b816b05e2496c1bd8b7a82d7169c19988b9117a462c445809706ea06041ca82b30466058c14781ed275a0dec13181e116f6173c1cd83d5053a1d7c1008d6700e2091c1c5409786ea0bcc04b88b9117a227c485876502c60a3c13182cb25fe049c394848e81070104119856701060dbc1b88093883e0da2041c9411236215c46189110c6a238448788e70ace1624159823308320ffc1d182ef0b06496c4db89bb13720c0c0c583f716ea1ab44e780830a2e1ebc2b084431626104c5b68209027a204c06090cf08d6014c01b8079014e031c4164083813a26e40108b1308262db414781ed0a9207bc10f40418082024c041816b03060dc404d83ff24b605920c1c23303060dd420c83ff0b4e05920c1c1ed03020e242d3805a82d7060c0b583fe8107024c020823324c23234041841902d70dd423e4093812601040b582ff24c2069217fc58301b608cc22081b105720dd402b42b98a5e03fc3b282f30fd60e8a049c53d179a01041bd81670b4a020c0c180d708920a5a020c0410126109c21d82ff057206c217fc58305fe110629e842c8877047429e8136884f024c020842724b604da216c15d032604a2213c0930b1208ae1ae80df8f5e160c5168111070249b41c7839f08f60ba4529401f8766037c2ee80b5003d024e020822b17ae020a025c0a306690106020804b084e0c54162840324c208ac3b780930a7e15ec096809d02ad109e5e6804a8003264c000423d847a00020b6c16d000109a6134800084df09bc00041f783ee1bf20e0c1c10001040e0fb8102819b033400042ab85560002174c1f705d20002212c69d000110860fb94e4844f089c000441da64e000220dc1f7089600020dfc00103ee06fa162c1f7058a0002099c00103ee04ca18ac00103ee0c52114c00103ee08a212cc25900010426084800088271df400042218442000204dc09b000104a600081f702510fc60fb83f0855b0ab4000424b8496000215bc2b7000110462e1800081ef07dc07b419983ee0664000440794e20002202c59f00010ffe901800087fb20f400043fbaa0600021f9c54300010fb60fb897087d722d400043e9800207dc2b143e783ee268204fc09f00010f962a8800087c707dc3a643e1acce00021adc35b000104be0978000852f0a5c0004205840a00021e7c52d00010f0e491800085070a0c000439b873600021e0c6150001046608c80008773124c00043b583ee13ea1d5c60d00010b061608000874b1094000439f83ee1cfa1cec59700010e2e25a8000870b12dc0004381895a00021becac100010de60fb84a086db07dc24f436b92b600021b3c1f707690d9634c800086c300040fb848886b300040fb847686af07dc86b43538fc200021a1d58f00010a6e14d8000868307dc2348000867f07dc5c7433d925a000219dc1f708750cde9208000866713e4000432fac7a0002195d5c300010c86a7d8000862700040fb83f2862300040fb83ec861723cc0004309800207dc1f5430583ee539a181c1f715050c061f4800085f307dc1f2800085cb07dca6d42e183ee0f8c000419f800207dc0cf42db83ee0f8400042d7a9c20002167c44f00010b367748000857b520c00042bba90a000215ad4a900010a664a48000852b) (ReplayFast.packedGroup 6 0x22417a91530255005e03180c4801300ec0048743061e02f400b818f0255005e086803b09da041c86989110c6a0024394935d01ae323400b80888013043401d84ed020e434c48886350a3a15a4187889b01ae138c004804b0f31005e08694fd002e246c42b805100c63c9a00bc0bd021a00ec29494fd0a7e15ec187885b0e5201443b589110c6a13b4083856909be0f4448a894b1236215c487888b0566062c09686ad01e611ac1bb8517004a005c1c281bf051a0632079c18b0af60c3c29f876b0f3e0e340f6853b275a140403f879081171acc1d64009821a00ec3b584ed020e434c489918b0e52035c07680890096002429f91490f3a04ac17781d28013022406b82c52332002407f85dd24da04aa025c0ed011213b408390d31226462c46c8621133615ea01dc10d0ad204d49e3891311b2242c48888c70f82028c01d80890096041c94c8733262a38dc06b832102560bf419a87a90f92062c12e8a410cf209b47c4829706ae49b2025c135017a15f408c853326d60bb4095403b93ee03b43e080a300960b6401d404b821a15a409a93c7122218d429381070e66137c1e880ed12261f0405182ef05920994162825d082d00ee01d8135061e043401d813509da041c86989110c6a14742b483b720a2411c0f587c5058a137cb4a818b1ef900ee08685690f824f1c489803b020e15f407c825b0a664e34054800b208d00ee2b493c71226242c48886350a4e047c94c87332662095c26f87830eca1d843b1803b047e04ac49082fd03ba4142018c0290096319c01883b7042e084c8b88f7d1fd6411401e8233069d00c663385831bca37a41db905101e610e4aa5809d044a3fac3d183e7208a117422d820d04023df47e1803d06320c940188188809700a402580f31fd641441128de51bd20edc8238005208a117422d820d04023df47e1803d02de062443a88b1069a0c6404540f3a0a207e40f9904d208e414c16282e9086a0baa025c02903163df41db9047000a411401e85e700960622045c327064a00c647683a2805300c407987c1014600a40f29051009708cc16d8fea805300a4045804b16f603cc1198ad70ade03b40828ca30c121ca415283c702ba136c2db8b92820b00a456b8694809703cc01487c101460bc465183630095022e07982f70f82028c01880290ade07c408284790262097c44b8347011504c611987c102620b845b88b0f0a8e1ccc8c3410582ba0164162810483e300a407987c1014607940e081171eca0e4c848815d0117022c23c413181f2002a079c7c101460794079857d01f20a2400582ff215903ce01484b112ae0d0c01882c9005212c44ab85210e661f04051803103ca04c40f882e108f23da407983bb0f525962098c7010a421ccc50081e520a2045c8568479000a427c0c583dd07b63e34860887511620d243d483d902360b54744410581da04142a0813083e31f040519047000a07c425887c10146255c170873320a907c62be82ff0439012e3e0804a805300c43e080a3005207c4107852704de08cc150820484df12fc14182e307520cd40f6828f0da20b047d488590ad9083e2b781f1278e244446380290f8207943d482850f921ccc39480a3051216fa0f8c0290f82028c4a08911122a231c4a581f1050a00b20f8c1e5005a08cc169402983e20b3403187c1014607944a08915129602c4359802906ca12fa014c1e5128224544a580b10d66244446387c1014615bc4ed84bf0f5209d43e48729051224cc0f28941122a252c05886b3122218d4470856f2c86119437880a5088600a20f8c1e50ade4f1c48a894b00621f04051806305260f0419586b303e212fa079c27108ea0ecc2ee80f283e318842b793c71222231c0f287a90f921ca4399877f04de0b5c823820f000a1ec4a7c9044833314242898023000a0662018c7c103e20c143e080310152028c13e829e860b1f0401880a9060a0c34399802c861b1f0405480a3006216fc0f28288860b1ea42b781e50f9225fc8ad85b3278a434c9e3851b271a24ca14fc7a903ca0a2417782fd061a062c1fb8371060a04bc14f84b086e3255c499895d12ca250477d876506ee03fc48780d7113e4724157430583ca1ccc39b872f0962283c50b84c90e7608141f080ff049e094c84c932280630bbc1fe803083e309f405481e501460a242b782ef060a00c41b883950b22246c48a88c312960e8c0f880b0872b0e64399835d0b4e058c22c8c99072a2dc21ccc35d0b4e058c22c8ca316f60e56131875f0b9d0dc60548370860b09f405481e501460a2418284b112ae1ccc1b8d0bd20360c1e189828e860b09f40f280a3128224544a582d381620a8635984be84fb02a40f280a305120bbc150830d04f90a8611980630ade00b42d985bf0e664d243af845884fb08cc031827c853f079414f828912ad0a7e2b781e505de1ccc3e4897b12160bf41fc852124650a2607c800b05ca42b213ec5b30f5215bc0f280a91282244448988c711b2462c3e4802d0a561ccc2df938d0afa530c29940318ade0bbc01883650466164448d89151186252c1d1829303e30dbc359835a806308cc13e835d071a301c2ae815d03da2c3c1ad850f0d660a4c4a782d307aa0c3c14781f1161e0e340f693ad180e08640518c510ffe0a0c23782e30e361424289864b0a9201c4018819884fb08cc17783472946)))) (q (q (ReplayFast.packedGroup 6 0x64201bc00901521ca42b393c71226242c3b290d5065e0b2438a400d800e160c0408097013a026400682370a761522006c5830102001c0428099013a0f5c3d7800d043e152426b8727073e114c3ab887a801b160c040800700ba007c0428097013202741eb85c70fb2064c3d7836f0fea05442fd815f0ac219dc221834507de10241fa84a9081e10c45038433001a062c0da81a8801b00240ca85ff07ee1ca400684790ace4f1c0c581a717c22444235824d11c2031c4098ba7219e014c1e2803701120bd44ce88a10a550226362817512b900360048729059e0034126820d055211ac13180c701121b141fc89f313ea15b44c58567278e511c05389110ec24d5c048c0090446089495d40898eca27a416340858012001c2c18081032601742028679077a0f341bf80850e0214ac2b393c700c6244448a832b11c2252c20180b10d660e2c0488151011102461048006810b00242c1800700ba10140408679003e064c014852f010a16cc1fc847900c61d9414c823f0122001c04bc13d041102461de82e503ee084c10b895712ce4d441398f70811b049c1474085800e017420283bd0cf2160c040801f0f5e0214046401f81be007a046c0090ace4f1c48d8857122223842c180810cf2001c02e856d00c60e24195816b0fea05442018089aada12aa042c0090ace4f1c489918b121624444708bf5277e1e6c38d80d70806188403881f7087a55b44e340818012098450089f10b62159c3b2899f05ea2fd49a480d70e5205da02ec0090f5e160c1b6897922960cc4394805d140227c42b38765269216c417a899e80bb0f341de87af22960f7c36880cf0a3e1584265849511f1009e29e800702ce0dec0b0915301ae08b407c8009004e201c49981e50d49009e00480270e2a0d0c4b24027801201dc15e895d05ea1d941d54007800e15dc0b38161008e03a404096770fe2009c0aa817f0a2214540488102804f001c0b380e9010259dc3fa87f302c2009c04680cb016e42fc6d6800700ba059c2d2915301ae14f411080850f52022403e89b113b64c844ec40898012079401694450b7d021647a807d0bdd02060b380e90b4a454c02381610aee141428585310a72055409982312cae02340738bfb0b321fc43fa83ed0b6a16f42e2914f08221f7c19e832d063e409c81481ff204901760038161000e469c19c81330a71001e004805d01020574380800707f200a443089a9096216cc203830b015e4dbc33c88e912f24c7c2024081801200a402e88610b0626a42588a01062a02642e3809d0b66101c1178063073a0c2c0578af3057619e43108979080a054c1c8405d862a017402c403380122504489918b1216159c014871513fe028c403879b17ea1c6c12f823f006606240c58f8880bb002402e8941121e239c20989132316242c0ae8315000e00a42b685ef0a5600b413587af21aa1e6c38d87290c4201c43f4839103fa120a02ec009005223d492d8009000e26c44ed805d06de159c9e389131216243c44f8765137a03fc17a90d505960374782405d8012159c50d822706d1001e5eb8007137a286c4d4838f044e0e22003c0090052001c430838f24da0e043d780df0a06066c2dd8af304aa08f410381d8800f00242228941121e239c11580a3071e49b41c082e7062a11ec003405b858a025a02bc5410102014601180050879012e0048029100d010616280588013002402080a106f60104086804b011202f4028838f04520e22028c041025601040258089021a432c489918b01fe002405087af1216243c44f9261031604d43b282f521aa1e6c38d902d0e52188403880d70fd20abc13182131151012e020800924b60282020c009008100ee17b953280130174028804b007600243e0815d0466016c0d880db023a0bc402b8375066607b4147835b0d4622e40f0888b05720e6c0d280b90a7e0b7202dc04b0012017402d856903da04fc119836880b7016c00485690466012c20c836f0125016e00485690b22243c445803b02ba0174028804b0f8204dc0a2805b06a20dd40f68163051e0d6c0b280e904ee07840b4839b070e02ea02ec04b06b901460b0803a809700ec0b08009068e1f041f98bcd00ba015c02e803b00960144004834703ea0dcc45e918b010a04741ea82f10a7e0c3c20585d50982053c18a840328b502163b58111071e49b42d58691062a0b1429f91ac80bb012c0048051068e1ea42b4852901360dac145836f06e61ca407483bb00b901460048347007605840d8856906d60dcc02d404b82ba00ee01d80090096155402c8315058a100c3e08123014614fca2d810f021615f40a485d70b95012e01d800900b20b1411987c10b8e03a41b7804b03da0d1c26382db0af60332025c0090f82028c091403b80b20024002804b020e00ec2d28347076a059c074823306de527c41284c707421cdc10688bf0ef2214c7939694809714c4358800528c100ee025803b03622f3401d804b036205140b280510196041a028c16701ae00248f0889103f61692025c03b0a7a036c07781070096069402886950875014600482f30eca2aa42d3404b8a7a036c072403b8076323400485690b22246c461805b03ea157201dc7c10b12028c02c82c5000a3d3c0c58084804b176405b4009801200945e68135017a059c065915301ae041c9b2812a804b00245e681350a7a) (q (ReplayFast.packedGroup 6 0x840c587af0066177405a80b3093a1b0c2bf8291005e055c3ab8201087e00aa019c009000e08c4207926d00520f4c7c3904310423aa46fe83932106053c3f9815f00d63f3442f8fa48053001c64e8a2f16421d041b7829a804f49840038009001a016401388970a6e411c0a883f121360f4c5bb926d11b9009e0c5809d0462009c07486c3113605a415487410f1a1c8405a8549070e55cc29d82b709a606ba013c76b00b20dbc0a887f502b212a4283840900be29340694021800e01641198dd7202200840c0814f02a2009c93083e90fea12a4204818b013a034a013c40f0fe60274936805f031601ac0ea4021801a0024003823320220bbc18782fd014601cc04e823120060f4c64e8c99164228bc1d8837c8037001c1198fb709de04947ed40178466001a008c05b058a015a006c009000e00340e085a5002100360038011001a1f040b081670466026402c80e9013a067c16d8127098e368c00285951db20fa477783471e0e00f40e4822f07ae139c3fa886f054e3c3c0d68ee280230024003801100521f043b58233002e0d1c142897f1302215446183a106de03a41b081770305005e00487c100220be418880290ed60eb41c681ed051e1034332850306c2006c18985e9001200a418783a70435004600480070052079408b81c103da0a3c0088393061e001c004823303ca08047f34011800e002411981e504023ffa006c009000e0794119800d02c2072c7b2400d800e0d8c00484c30051001e0038c8d000e2f340048017000e00cc187800d0f5207940138567049a250448889150c6a231c4a587c900c21ca4310885b0a1214d40088a7312c900460048011002e093401981e5004e250448a894b00c21884003830f001a1ea42b38911118e1f24394885b0a6a14fc28382930d66246c42b8635004201dcae28037014a070c93684a9139e00240198011001a2764166804e8067002401380210022005c12680070e2a17bc865890f11ce104c47a803f10250086008800700b60b14019853f0af604b403f8021143e012e3b58156804300240038017058a15ec01981cd0a7e216c39480270ace00340f287a900421f2201bc01700960032013c0090b66004443082cd13520794003876b0e02280400b800d004e00fc01b804b9cfe394c0a38313063e390a01bc0091402004443080070ed616cc16689a9004e016400b830f03ca093400681d1036e4b9c1fc8377009600dc0a8841a8097002400b800710c20c3c00687a90ade079412686b30162251c46387c90e52226c3cc87f501d100de00482cd1352001c3b58a01094e12a4229850708120e0a013c009002e001c187800d0f5215bc0f2824d00b60b14019853f0af601c403f879d0e521f244bf897d10aa252c0618293014a1acc2fd90f9037d00865ae897e802f001c9308007179a009c2d9876b002e14fc29a8020802f001c1878017006e4f6c1519451004300844ab4037801221840f280070e522eb42f140178012003443081e5000e0c3c3d4856f0af6216c39487c912fe21540c581df00e2005a013c027033e0274003830f006e0be43b5838f034618fc1b083cb068207a201bc007061e0be4188876b001a530432482870f1a11b2013c009013a0264003876b07d2003401b81e50f520c3c025806309da062c2df80270fca04bc1c785c50e5211b2025c76b179a402c6ec81be806f00240038bcd001a17bc03180370e2a262c05280af0316204c47a87e50aa601dc2019648806f02741f4809907ae001c4fb80e300422062019c2c50af605c2016c0090ace0da2013c1a9011e15ca00dc5f50611003600d800d000e2f342d984ed12ae0864187818b013200842bd812d098a172a010c00907a608d403182c52005006e0088307001200340038bcd0b66006c4d4801110c20794276895704320e3404e8099040209e421f827700420e5c017812d07a60b14118909680370024008800d000e2f341668860801b02340064011a4c2001a006c0110036171c2be800d004e00b40048941122223840f289d308c6137475e401b84320044023814900c9004600884c3000d0046004800d12822444470801107a2118c0f2802c8023002409e8143001a250448888e10ace001ca1a8011004e006c016c0090432159c2f7806301f5006e004813d03ca107410a801a804f0024003876b128224544a588190b7e018c0458292802300240a1813d000e50d43b5894112221ca43c6878f00223bdc0c28818802316240f68379075a10dc19f82e914b500362a280078012001c013800d009612c450185830ace1ebc0c9802d0e76018c86583891222246c48a88e110ae252c0b5823b02a21fd42fd856108860044aa392c080230024003800d004e012c3d78583140612c4016806303261cec1c490cb122a252c11d87f51236215c0b581510bf6158422984430fe6053c488863511c2243c44f81ed003e132407f8567142e283c39480971e4e262c4098465080607bc02980a700ea088c1128519001610c4499935d01b2046c1f780110bfe187c30b8267032d003601380090052001c00688610146017401b85a7097e0a3c17186d1058200ca01bc009005200344308007014601744ff8037020200240068029000e17bc051805d13fe0ddc43080370eca159c9e3890f113e1f3438a80ff02e62fd202ec3352d8e0e3c93686cf0936) (ReplayFast.packedGroup 6 0x934417887710920124858816d085e073c1238e85208e012c01a805500f10126100825f1f1242b44178875116201247028355119a026405b87fb217d01ce299857d007a005400083151c0a06e40db816d03420f3a033c315013a10840dd809f02d900f601c8001062a00540c58e0504060c042f9827b03ae199c3fe8359115a29d41b38bf9033206e41aa4039802a084c0008315002a062c7c4909b007a097c7038e03049a42b402e803904023f540b7886f10ea455c8a288b100920c9c19288ff109a25140338071036e02fcb318fa880cf09341c886210372019c8448fa8802b005401dc0010251005600a8001002e0c548088dd709de049c2418fb70fe206747fe40158002005c18a90111bae028c04c818b07c600543f787f101e21e4c03940078076001a039c181000d00360068073000d020e0068083000d02d612c80068013042400440b388260022058c8130011026e04d8006815b471c00340a987aa001a050c0d1000d025e00688dc812b1954003408f939e0022046c8d70011022e2ef800681130dac003408786a6001a042c29b000d020670e800680ff0cdc003407b888e002203ac30b001101be4ac800880db0aec004406b856a0022034d487001101961ee800880c30f4c004405f88ca002202ec45b0011015e2b5800880a7159c0044051801a26fa027c00d15d1013617b800680970bc40034049801a0d3201fc00d192d00e622e8008806f08940044033801a35aa018c00d1ad100be0068ac2805b003450a4029801a2dda013c00d16dd00860068b14803b00345be401b86e6001a00cc3a3000d004e0068c5880230034629400f801a3032000c0070006001404c800107d2003c11984b30022028c803801308660064054901b038e3dd403d80f50d563b1a009c007014608cc0098f13027a3b1a009c2490152062c80d86ab1ee9004604c800107d202741eb800f000612cc0b880070a7e08cc201945b09aa156c6ed89f906522972000c009000e00340078003046612cc20180010a7e02740b88071025a204c56e804a8003003c00184b30022001c004800d0006004c11984b30002204c0628b7d1afa21448c5871b05fa3292000c0030966028c16d800f080601c4028850b003604f4000815505d23d9a00dc00d000e003c201807100a2142c00180130152001410e820d0132027425980a305b608cc1a5801b02b600b411c82e90a760aac1b98c5280370024006800701520bbc119836f074622e4460889f22b625045be8d7d055e098c1688ca500da314a009c0070012000c25980a305b6003c11980190a0a142c28d84290a8214cc4648099041a004c00d8941005a590c488891b06de029402986351186008c0aa83a3003a08940108ed30b263e2a010c009001a000c259800f0146007411284030042048422b84148043001c00680090b2615e476782f729f21ce4309401da16a3e340268ed4803303ac007840300a201c4009c0070012000c25980a30466204c00d400f800e002400182330966100c3108435085610c40108013001e15ec0e786410c960064088955b0192087446583f700360d7c2b396430786114c90f4019837208040e781c5003204f4a1b825c8033001c004800d04663d3c71785d11dbe3bfc7968eed08ba0ebc1618ba6802702641f48003086a100c00e8013021e02d40378023037a00a400c80268053100c0018435016a043c0d9806e804f0fa410f81a911460aa200ec09d07d2000c20184b3086210d4010801d014a008c01783d7043e055c11784d7252a18440a191030e460d0410581e28047011c09e822e804303b4422401d800e002400682330182590c4298c5316fa22fc5028ca5013a044a00dc007001a00245be8d7d05ee00c200cc3230681003e00184b30af6028a001c021000e006400784030466059c02c814d0006375c8088027000e006402c81510466000c6eb809d016a006c2af8453003a143c280401d800e006402c81510466000c7fe84ef090e572200dc7af0029000e003800d0032080410680a5001e08cc0a880c110ae254400d82510d66019c058801d04be3e247ea88cd0005007600381670466006405280c110ae2544007801b04a21acc033862102a205340a180b5080600a40e680690046028c3d7801c8053050c36185cb09ae0a543d782ac803700640a882010426003c2af8453012a0b7c13486410c96073c36182408033027400380090042003c2458233003240447598ed1041a084c1008f89215a3f5401c8225123a021cb31886f1f5245140db94151d0a02ac03481b50b2600c200cc00f094a155c01084550abe035424584030052087c00e817d02f61b0c00c801b039a03da014c00f0fea0352013c0a30a7e516a007c00f02ba0162010c13d00b1003e0248009000e0034119800f09b213b407c86930146404412f8ed10426083410090ad1f123f54417803910ea217445880e1069a01dc18c8813053635f2007c00d000e08cc010802705de073c0e6830f05fa00a404e8073046211cc0198077053a003c72983a3062e058a019c009164e2c8405695108053003405183fb0cc63a12013c0070012009c01480a3112e0dbc01583d3046a426a015c00d000e2ddc14d8d76805300340038009004e016404e8073046200ac44b909b02a20f4c936802880570034003802700b201cc04e8583081e))) (q (ReplayFast.packedGroup 5 0xc546eb4005871e0004007800524c2328a002c00100120dbc0078a35002e1ebc0268085010e22ec45f88e110a6252c0b5823b180e05443fa800b0e521fa433c80751926000c20184ab000a110c10e8c9900ae017a005c009009a005c043829d117e214c45e918b121622ec47080850a5e28cc51b80a101021d8c3b080d7018202bc0538c930006100c255800b0886326402b80d90122017a007c001000e0032004c00106f6001c0008011001e00244d78083131d00260008011001e00345918b031322263459380530b22149c48789111236239c31a88c301662c7c001805b058a004c04580b505de062c3498b2100121ab2009c053002e07b404940098002098c0298591122218d404680171236230c00c82ef011224544a5823b0f5e215c0b588e1121e222c2c280110b060da428b814f0fe615840af8519088610cc218807b03b601940ca80130f561eb419382450486094c05580090c2e211c43c807902de38c2009c88b002e01a409c813b064a0914121824f04a602ac943872d0ec21002008c00106f608aa007d25b0001001e9308001801e001c000802d02c2059c04c805900461d9c099400f8026001c000801700ee0044029858d13aa244c052918b015249b40074011800e0042009c001058a01640ae8021000f00040098161058a000c0038063002a00740138053119d0056000801302c20b140018063077201dc058803080270bec00a800100260164099816701d20dbc02380d7000e018c015802900ee0254177809701ce1dbc27540158002004c0b3804701ae001c031806100de12f447b809900a2214c08a401380820002003c0010a7a05740204001804a001c00a85390aee00040b080130296595c0a083e5005e10d405783ea804b001c00a8001005a004e0b380992cae008a003c015002e14f4012802d00422f34009816722a61e1406b800f06de03fc00340258066005400b85390a7a00040138051015e01f40b0816700da052c04c80230c4200140124033802a2f3429c80012cee05840b391530b4a0264074801b0fea1fcc01a804f0066008c03e80b71b5a42fa01ac01502ce035c0b0801700020134003808701fa03fc45c8155007e239c052806a802b062c01a80a3002a00dc01c8423050201143b5853f025a07340f481530d86055a01cc03501460c3c01a80a30a7e000418a857b025a08440ed81ab057e49b201bc0350146000418a80370af60e4201bc03b006a028c00083150a7e010c00a807103a210dc2868035014600540968001062a09341098905028602c41e78031002202bc1254035807a00e400a8001062a062c033853300e63ea485680371f12) (q (ReplayFast.packedGroup 3 0x246c42b89110c6a243c44580170026026c002836f015a001c177804d03160c0c6058a3f070a327411d816b192a023c3fa8151080643e4011800905de14a4029801705621ca40c380b0800b002400080130136432c48d88c3122218d40298585002e47e41c480e902fa05ec51f827f02ee1b0c0bc804d010e1ca43ec8a2f00fe0c7418d94d111f601740344003800200148fc800300160034603400b84560002001c00104560024005804d001e001400b8a35013a026410f80a50182213442988e7117e01ac0438c930036000c24d849703cd002e000800f000a47e46518001000a47e456b8583002e037c00f833b0b76) (ReplayFast.packedGroup 0 0xc1bd80008007000411580030012000486589151296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42214 : (runProg 6 (evenMask 217) (s42214,get4 s42214 0) p42214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s42214 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R Z3261 u111 111) 127),Z7665,(R u1 Z3 1)⟩,⟨(R u70 Z1124 70),(R Z4388 u87 87),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1807,(R Z5523 u87 87),Z1807,Z1807⟩,⟨(R u49 Z2576 49),(R Z6658 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3506,(R Z7796 u64 64),(R u84 Z187 84)⟩,⟨Z1306,Z4574,Z1306,Z1306⟩,⟨(R u70 Z1988 70),Z5675,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2745,(R Z6871 u40 40),Z2745,Z2745⟩⟩,⟨⟨(R Z533 u15 15),Z3719,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u90 Z1443 90),(R Z4964 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2224 43),Z5764,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2881,(R Z7333 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z3879,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u127 Z1602 127),Z5052,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5903,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3073 u64 64),Z7457,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3307,Z7708,(R u65 Z26 65)⟩,⟨Z1152,Z4475,Z1152,Z1152⟩,⟨Z1864,(R Z5544 u87 87),Z1864,Z1864⟩,⟨Z2628,(R Z6769 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3575,(R Z7832 u64 64),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1349 90),Z4610,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2041,Z5698,Z2041,Z2041⟩,⟨Z2776,Z7140,Z2776,Z2776⟩⟩,⟨⟨(R Z588 u16 16),Z3769,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1472,Z4996,Z1472,Z1472⟩,⟨(R u43 Z2245 43),Z5784,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2928 113),(R Z7354 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z962,Z4084,Z962,Z962⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5446 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2484 u111 111),(R Z6242 u16 16),(R Z2484 u111 111),(R Z2484 u111 111)⟩,⟨Z3104,Z7536,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,(R Z7747 u64 64),(R u65 Z63 65)⟩,⟨Z1168,Z4504,Z1168,Z1168⟩,⟨Z1889,(R Z5564 u87 87),Z1889,Z1889⟩,⟨(R u84 Z2664 84),Z6810,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),Z3618,(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨Z1371,Z4664,Z1371,Z1371⟩,⟨(R Z2097 u72 72),Z5719,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2809 u63 63),Z7190,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z3823,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R Z1517 u77 77),Z5014,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u107 Z2277 107),Z5809,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2973,(R Z7372 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1026 84),Z4116,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1677,(R Z5466 u22 22),Z1677,Z1677⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,Z7589,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3427,Z7778,(R u65 Z117 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4544,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R (R Z1965 u6 6) u40 40),Z5656,(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨(R u49 Z2694 49),Z6845,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3672,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1404,Z4710,Z1404,Z1404⟩,⟨Z2177,Z5743,Z2177,Z2177⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7307 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z807 78) 79),Z3854,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u78 Z1555 78),Z5032,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5840,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u43 Z3002 43),(R Z7392 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1042,(R Z4350 u22 22),Z1042,Z1042⟩,⟨Z1755,(R Z5486 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6534,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3205,Z7644,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3292 127),(R Z7673 u40 40),(R u1 Z9 1)⟩,⟨Z1128,(R Z4402 u87 87),Z1128,Z1128⟩,⟨(R u107 Z1827 107),(R Z5528 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z6686 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3525,(R Z7805 u40 40),(R u1 Z211 1)⟩,⟨(R u90 Z1337 90),Z4578,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2008,Z5681,Z2008,Z2008⟩,⟨(R Z2756 u22 22),(R Z6880 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u107 Z548 107),Z3737,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1451 90),(R Z4970 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2229 107),Z5769,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2885,(R (R Z7337 u16 16) u40 40),Z2885,Z2885⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4064 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u79 Z1610 79),(R (R Z5421 u22 22) u87 87),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨Z2435,Z5990,Z2435,Z2435⟩,⟨(R Z3077 u64 64),(R (R Z7478 u40 40) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,(R Z7720 u40 40),(R u65 Z30 65)⟩,⟨Z1156,Z4482,Z1156,Z1156⟩,⟨Z1874,(R Z5548 u87 87),Z1874,Z1874⟩,⟨Z2645,(R (R Z6773 u16 16) u40 40),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z304 8),Z3589,(R Z7837 u40 40),(R u8 Z304 8)⟩,⟨(R u90 Z1354 90),Z4624,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R Z2047 u111 111),Z5703,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2781,(R Z7152 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z608,Z3793,Z608,Z608⟩,⟨Z1477,Z5000,Z1477,Z1477⟩,⟨(R u43 Z2249 43),Z5794,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2946,(R Z7359 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z982,Z4092,Z982,Z982⟩,⟨Z1659,(R Z5451 u22 22),Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R Z6258 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3115 45),(R (R Z7556 u40 40) u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3357,Z7759,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1173,Z4516,Z1173,Z1173⟩,⟨(R u45 Z1899 45),(R Z5573 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2669 84),Z6820,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3633,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z4678,Z1382,Z1382⟩,⟨(R Z2101 u72 72),Z5723,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u127 Z2818 127),Z7249,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3828,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5018,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2300 45),Z5817,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2982 90),(R (R Z7376 u16 16) u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4322 u22 22),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5470 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),Z6430,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3179 u64 64),Z7608,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3436,(R Z7782 u40 40),(R u65 Z127 65)⟩,⟨(R Z1275 u26 26),Z4555,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1970,Z5660,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R Z6850 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3683,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,Z4722,Z1410,Z1410⟩,⟨Z2202,Z5748,Z2202,Z2202⟩,⟨Z2869,(R Z7317 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z815 78),Z3861,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5037,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2332 45),Z5845,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3028 107),(R (R Z7397 u16 16) u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4355 u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1771,(R Z5494 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z6567 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3209,Z7649,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3296 127),(R (R Z7677 u40 40) u64 64),(R u1 Z18 1)⟩,⟨(R u70 Z1135 70),(R Z4410 u87 87),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1840,(R Z5533 u87 87),Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z6736,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3547,(R Z7814 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1341 90),Z4584,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2020 u40 40),Z5685,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2762,(R Z7064 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z3759,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u90 Z1455 90),(R Z4975 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2234 107),Z5774,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2890,(R Z7341 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4075,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1625,(R (R Z5425 u22 22) u87 87),Z1625,Z1625⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6118,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3091,(R Z7488 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z35,Z3322,(R Z7731 u64 64),Z35⟩,⟨Z1160,Z4492,Z1160,Z1160⟩,⟨Z1880,(R Z5554 u87 87),Z1880,Z1880⟩,⟨(R Z2652 u20 20),Z6780,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z326 u15 15),Z3602,(R (R Z7841 u40 40) u64 64),(R Z326 u15 15)⟩,⟨(R u90 Z1359 90),Z4632,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2078,Z5710,Z2078,Z2078⟩,⟨Z2786,(R Z7161 u40 40),Z2786,Z2786⟩⟩,⟨⟨Z614,Z3799,Z614,Z614⟩,⟨Z1497,Z5005,Z1497,Z1497⟩,⟨(R u107 Z2269 107),Z5799,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2957,(R Z7363 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u84 Z1018 84),Z4104,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1665,(R Z5456 u22 22),Z1665,Z1665⟩,⟨(R u49 Z2505 49),(R (R Z6289 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3137 109),Z7568,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z88,Z3394,(R Z7765 u64 64),Z88⟩,⟨Z1210,Z4524,Z1210,Z1210⟩,⟨(R u109 Z1925 109),(R Z5578 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2673 84),Z6829,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z4694,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5729,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 Z2830 127),(R (R Z7282 u40 40) u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u79 Z758 79),Z3832,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u90 Z1546 90),Z5023,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2310 45),Z5825,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2987 90),(R (R Z7383 u16 16) u40 40),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4329 u22 22),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1731,(R Z5475 u22 22),Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z6446 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3184 u64 64),(R Z7619 u40 40),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z7787,Z141⟩,⟨(R u90 Z1281 90),Z4560,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u70 Z1979 70),Z5665,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2720 113),(R Z6855 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3707,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1419,(R Z4955 u22 22),Z1419,Z1419⟩,⟨Z2206,Z5755,Z2206,Z2206⟩,⟨Z2873,(R Z7321 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3866,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,Z5042,Z1573,Z1573⟩,⟨(R u109 Z2356 109),Z5855,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7427,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z1077,(R Z4361 u22 22),Z1077,Z1077⟩,⟨Z1778,(R Z5499 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z6586,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u127 Z3241 127),(R Z7654 u40 40),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3300 127),(R Z7686 u64 64),(R u65 Z22 65)⟩,⟨Z1143,Z4470,Z1143,Z1143⟩,⟨(R Z1858 u40 40),(R Z5539 u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2614 113),(R Z6742 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3557,(R Z7821 u40 40),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1345 90),Z4600,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2029,Z5693,Z2029,Z2029⟩,⟨Z2771,Z7069,Z2771,Z2771⟩⟩,⟨⟨Z573,Z3763,Z573,Z573⟩,⟨Z1468,Z4992,Z1468,Z1468⟩,⟨(R (R u107 Z2241 107) u111 111),Z5779,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u49 Z2902 49),(R Z7345 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z957 u20 20),Z4079,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1636,(R (R Z5429 u22 22) u87 87),Z1636,Z1636⟩,⟨Z2480,Z6218,Z2480,Z2480⟩,⟨Z3100,(R Z7516 u40 40),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,Z7737,(R u1 Z43 1)⟩,⟨Z1164,Z4496,Z1164,Z1164⟩,⟨Z1885,(R Z5560 u87 87),Z1885,Z1885⟩,⟨Z2660,Z6796,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z359 8),Z3614,(R Z7848 u64 64),(R u8 Z359 8)⟩,⟨Z1364,Z4644,Z1364,Z1364⟩,⟨Z2086,Z5714,Z2086,Z2086⟩,⟨Z2797,(R Z7179 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R u45 Z637 45),Z3813,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1510,Z5009,Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z5804,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2968 u26 26),(R Z7367 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u84 Z1022 84),Z4110,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1672,(R Z5461 u22 22),Z1672,Z1672⟩,⟨(R u113 Z2509 113),Z6350,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7576,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,Z7771,(R u1 Z100 1)⟩,⟨(R u84 Z1238 84),Z4534,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1943,(R Z5584 u87 87),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6841,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3654,Z463,Z463⟩,⟨Z1393,Z4699,Z1393,Z1393⟩,⟨Z2155,Z5738,Z2155,Z2155⟩,⟨Z2844,(R Z7295 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),Z3845,(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u90 Z1550 90),Z5027,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 Z2316 109),Z5830,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2991 90),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4340 u22 22),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1746,(R Z5479 u22 22),Z1746,Z1746⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3195,(R Z7629 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3496,Z7791,(R Z165 u20 20)⟩,⟨(R u90 Z1287 90),Z4568,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u70 Z1984 70),Z5669,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2734,Z6864,Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3713,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z4960 u22 22),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2216 43),Z5759,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2877,(R (R Z7326 u16 16) u40 40),Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3875,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1597 u15 15) u63 63),Z5047,(R (R Z1597 u15 15) u63 63),(R (R Z1597 u15 15) u63 63)⟩,⟨(R u109 Z2360 109),Z5863,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3045 107),Z7445,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4376 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1782,(R Z5504 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R Z6599 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u127 Z3252 127),Z7658,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3262 u111 111) 127),(R Z7667 u40 40),(R u1 Z4 1)⟩,⟨Z1125,(R Z4392 u87 87),Z1125,Z1125⟩,⟨(R u107 Z1815 107),(R Z5524 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2577 49),(R (R Z6669 u40 40) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3517,(R Z7797 u40 40),(R Z189 u72 72)⟩,⟨(R u90 Z1334 90),Z4575,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u70 Z1989 70),Z5676,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2746,(R Z6872 u40 40),Z2746,Z2746⟩⟩,⟨⟨(R u107 Z542 107),Z3724,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u84 Z1447 84),(R Z4967 u87 87),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2225 43),Z5765,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2882,(R Z7334 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z3881,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u79 Z1604 79),Z5054,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5966 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3074 u64 64),Z7458,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3308,(R Z7711 u64 64),(R u65 Z27 65)⟩,⟨Z1153,Z4476,Z1153,Z1153⟩,⟨Z1867,(R Z5545 u87 87),Z1867,Z1867⟩,⟨Z2633,(R Z6770 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3581,(R Z7833 u40 40),(R (R u70 Z296 70) u72 72)⟩,⟨(R u90 Z1350 90),Z4612,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2043 u111 111),Z5699,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2777,Z7141,Z2777,Z2777⟩⟩,⟨⟨Z589,Z3771,Z589,Z589⟩,⟨Z1473,Z4997,Z1473,Z1473⟩,⟨(R u43 Z2246 43),Z5786,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2934 113),(R Z7355 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z970 84),Z4086,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5448 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2485 u111 111),(R Z6246 u16 16),(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3105,(R Z7538 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R Z7748 u40 40),(R u65 Z64 65)⟩,⟨Z1169,Z4508,Z1169,Z1169⟩,⟨Z1890,(R Z5567 u87 87),Z1890,Z1890⟩,⟨Z2665,(R Z6812 u40 40),Z2665,Z2665⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3619,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1374,Z4666,Z1374,Z1374⟩,⟨(R Z2098 u72 72),Z5720,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2810,Z7229,Z2810,Z2810⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z3825,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R Z1518 u77 77),Z5015,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u107 Z2278 107),Z5811,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2976 90),(R Z7373 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4314 u22 22) u87 87),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1678,(R Z5467 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2514 113),Z6418,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3167,(R Z7596 u64 64),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,Z7779,(R u65 Z118 65)⟩,⟨Z1254,Z4548,Z1254,Z1254⟩,⟨(R (R Z1966 u6 6) u40 40),Z5657,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨(R u49 Z2700 49),Z6846,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3674,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,Z4712,Z1407,Z1407⟩,⟨Z2178,Z5744,Z2178,Z2178⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7308 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z809 79),Z3858,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5033,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨Z2329,Z5841,Z2329,Z2329⟩,⟨(R u43 Z3007 43),(R Z7393 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1056,(R Z4351 u22 22),Z1056,Z1056⟩,⟨Z1756,(R Z5488 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z6546 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3206,(R Z7646 u40 40),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3293 127),(R Z7674 u40 40),(R u1 Z11 1)⟩,⟨(R u70 Z1131 70),(R Z4404 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z1828 107),(R Z5529 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2590 49),Z6694,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3536,(R Z7806 u40 40),(R u1 Z213 1)⟩,⟨(R u90 Z1338 90),Z4579,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2015,Z5682,Z2015,Z2015⟩,⟨(R Z2757 u22 22),(R Z6883 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z3739,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u90 Z1452 90),(R Z4971 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2230 107),Z5770,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2886,(R Z7338 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z4068 u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u127 Z1611 127),(R (R Z5422 u22 22) u87 87),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5991,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3078 u64 64),(R Z7482 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R (R Z7722 u40 40) u64 64),(R u65 Z31 65)⟩,⟨Z1157,Z4484,Z1157,Z1157⟩,⟨Z1875,(R Z5549 u87 87),Z1875,Z1875⟩,⟨Z2649,(R Z6774 u16 16),Z2649,Z2649⟩⟩,⟨⟨(R u8 Z306 8),Z3598,(R Z7838 u40 40),(R u8 Z306 8)⟩,⟨(R u90 Z1355 90),Z4626,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2048 u111 111),Z5705,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2782,(R Z7158 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z611,Z3794,Z611,Z611⟩,⟨Z1489,Z5002,Z1489,Z1489⟩,⟨(R u43 Z2250 43),Z5796,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2947,(R Z7360 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z988 u87 87),Z4096,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1660,(R Z5452 u22 22),Z1660,Z1660⟩,⟨(R u49 Z2495 49),(R (R Z6270 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3124 45),(R Z7560 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,Z7760,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1174,Z4518,Z1174,Z1174⟩,⟨(R u45 Z1904 45),(R Z5574 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u84 Z2670 84),Z6821,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z411 1),Z3635,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1383,Z4680,Z1383,Z1383⟩,⟨Z2102,Z5726,Z2102,Z2102⟩,⟨Z2819,Z7261,Z2819,Z2819⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),Z3829,(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5019,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2303 45),Z5818,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2983,(R (R Z7377 u16 16) u40 40),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4324 u22 22),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5471 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z6434,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R Z7611 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,(R Z7783 u40 40),(R u65 Z128 65)⟩,⟨(R Z1276 u26 26),Z4556,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1973 70),Z5661,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3684,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1411,Z4724,Z1411,Z1411⟩,⟨Z2203,Z5750,Z2203,Z2203⟩,⟨Z2870,(R Z7318 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z816 78),Z3862,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5038,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2334 45),Z5850,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7398,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4356 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1772,(R Z5495 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z6570,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3210,(R Z7651 u64 64),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3297 127),(R Z7681 u64 64),(R u65 Z19 65)⟩,⟨(R u70 Z1137 70),(R Z4412 u87 87),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1841,(R Z5536 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2604 113),Z6738,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3550,(R Z7816 u64 64),(R u65 Z232 65)⟩,⟨(R u90 Z1342 90),Z4592,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2021 u40 40),Z5688,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2764,(R Z7065 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z558 107),Z3760,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u84 Z1459 84),(R Z4976 u87 87),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2238 107),Z5775,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2891,(R (R Z7342 u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u90 Z927 90),Z4076,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1626,(R (R Z5426 u22 22) u87 87),Z1626,Z1626⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6146 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3096,Z7489,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3323,Z7733,(R u1 Z37 1)⟩,⟨Z1161,Z4493,Z1161,Z1161⟩,⟨Z1881,(R Z5555 u87 87),Z1881,Z1881⟩,⟨(R Z2653 u20 20),Z6783,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3604,(R (R Z7842 u40 40) u64 64),(R u79 Z341 79)⟩,⟨Z1360,Z4636,Z1360,Z1360⟩,⟨Z2080,Z5711,Z2080,Z2080⟩,⟨Z2787,(R (R Z7162 u40 40) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z615,Z3800,Z615,Z615⟩,⟨Z1503,Z5006,Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z5800,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2958,(R (R Z7364 u16 16) u40 40),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z1019 84),Z4106,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1666,(R Z5458 u22 22),Z1666,Z1666⟩,⟨(R u113 Z2506 113),(R (R Z6291 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3139 109),Z7569,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R Z7767 u64 64),(R u1 Z89 1)⟩,⟨(R u8 Z1211 8),Z4528,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1930 109),(R Z5579 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2674 84),(R Z6833 u40 40),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3649,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z4696,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5730,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2836 u87 87),(R Z7286 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u79 Z767 79),Z3833,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1547,Z5024,Z1547,Z1547⟩,⟨(R u45 Z2312 45),Z5826,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2988 90),(R (R Z7384 u16 16) u40 40),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4330 u22 22),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1742,(R Z5476 u22 22),Z1742,Z1742⟩,⟨Z2522,Z6458,Z2522,Z2522⟩,⟨Z3185,(R Z7620 u40 40),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3491,Z7788,(R u8 Z146 8)⟩,⟨(R u90 Z1283 90),Z4562,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1980,Z5666,Z1980,Z1980⟩,⟨(R u113 Z2725 113),(R Z6857 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3708,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1420,(R Z4956 u22 22),Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z5756,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,(R Z7322 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3868,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1574,Z5043,Z1574,Z1574⟩,⟨(R u109 Z2357 109),Z5857,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3041 107),Z7432,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1078,(R Z4362 u22 22),Z1078,Z1078⟩,⟨Z1779,(R Z5500 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z6590,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u127 Z3244 127),Z7655,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R Z7687 u64 64),(R u65 Z23 65)⟩,⟨Z1149,Z4472,Z1149,Z1149⟩,⟨(R Z1859 u40 40),(R Z5540 u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2616 113),Z6754,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3559,(R (R Z7822 u40 40) u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1346 90),Z4602,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2032,Z5694,Z2032,Z2032⟩,⟨Z2773,Z7073,Z2773,Z2773⟩⟩,⟨⟨Z579,Z3764,Z579,Z579⟩,⟨Z1469,Z4993,Z1469,Z1469⟩,⟨Z2242,Z5780,Z2242,Z2242⟩,⟨Z2916,(R (R Z7347 u16 16) u40 40),Z2916,Z2916⟩⟩,⟨⟨(R Z958 u20 20),Z4080,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1646 u16 16),(R Z5443 u22 22),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2481,(R Z6230 u64 64),Z2481,Z2481⟩,⟨Z3101,(R Z7521 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R Z7740 u64 64),(R u1 Z44 1)⟩,⟨Z1165,Z4498,Z1165,Z1165⟩,⟨Z1886,(R Z5561 u87 87),Z1886,Z1886⟩,⟨(R u84 Z2661 84),(R Z6800 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z3615,(R Z7850 u64 64),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1365,Z4652,Z1365,Z1365⟩,⟨Z2087,Z5715,Z2087,Z2087⟩,⟨Z2803,(R (R Z7182 u16 16) u40 40),Z2803,Z2803⟩⟩,⟨⟨(R u45 Z638 45),Z3816,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1513 u77 77),Z5010,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u107 Z2274 107),Z5805,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2970 u26 26),(R Z7368 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u84 Z1023 84),Z4111,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1673,(R Z5462 u22 22),Z1673,Z1673⟩,⟨(R u113 Z2510 113),Z6402,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7577 u64 64),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,Z7772,(R u1 Z104 1)⟩,⟨(R u84 Z1240 84),Z4536,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1949,Z5653,Z1949,Z1949⟩,⟨(R u49 Z2686 49),(R Z6842 u40 40),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,⟨Z1397,Z4700,Z1397,Z1397⟩,⟨Z2174,Z5739,Z2174,Z2174⟩,⟨Z2847,(R Z7298 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3847,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5029,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2322 109),Z5832,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2992 90),(R Z7388 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4346 u22 22),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1748,(R Z5482 u22 22),Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R Z6490 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3196,(R Z7637 u40 40),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3498,Z7792,(R u84 Z177 84)⟩,⟨(R u90 Z1290 90),Z4570,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u70 Z1985 70),Z5670,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2736,(R Z6868 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u90 Z505 90),Z3715,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z4961 u22 22),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2219 43),Z5761,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2878,(R Z7329 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3876,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1598 u15 15) u63 63),Z5048,(R (R Z1598 u15 15) u63 63),(R (R Z1598 u15 15) u63 63)⟩,⟨(R u109 Z2361 109),Z5864,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3052,Z7448,Z3052,Z3052⟩⟩,⟨⟨Z1093,(R Z4378 u87 87),Z1093,Z1093⟩,⟨Z1784,(R Z5506 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z6606 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u127 Z3255 127),(R Z7659 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3263 u111 111) 127),Z7671,(R u1 Z5 1)⟩,⟨Z1126,(R Z4396 u87 87),Z1126,Z1126⟩,⟨(R u107 Z1818 107),(R Z5526 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2578 49),(R (R Z6670 u40 40) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3519,(R Z7803 u40 40),Z194⟩,⟨(R u90 Z1335 90),Z4576,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1990,Z5677,Z1990,Z1990⟩,⟨Z2748,(R (R Z6873 u40 40) u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z3733,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u84 Z1448 84),(R Z4968 u87 87),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2226 107),Z5766,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2883,(R Z7335 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z3962,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u127 Z1605 127),(R (R Z5419 u22 22) u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5978,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3075 u64 64),(R Z7460 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3309,(R Z7718 u40 40),(R u65 Z28 65)⟩,⟨Z1154,Z4478,Z1154,Z1154⟩,⟨Z1869,(R Z5546 u87 87),Z1869,Z1869⟩,⟨Z2634,(R Z6771 u16 16),Z2634,Z2634⟩⟩,⟨⟨Z300,Z3582,(R Z7834 u40 40),Z300⟩,⟨(R u90 Z1351 90),Z4614,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2044 u111 111),Z5700,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2778,Z7142,Z2778,Z2778⟩⟩,⟨⟨(R Z590 u16 16),Z3773,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1474,Z4998,Z1474,Z1474⟩,⟨(R u43 Z2247 43),Z5790,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2937 113),(R (R Z7356 u16 16) u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u84 Z971 84),Z4088,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5449 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2486 u111 111),(R Z6250 u16 16),(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨(R u45 Z3111 45),(R Z7546 u40 40),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R Z7753 u64 64),(R u65 Z65 65)⟩,⟨Z1170,Z4513,Z1170,Z1170⟩,⟨(R u45 Z1892 45),(R Z5568 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,Z6815,Z2666,Z2666⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),Z3620,(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨Z1377,Z4668,Z1377,Z1377⟩,⟨(R Z2099 u72 72),Z5721,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u127 Z2815 127),Z7230,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u78 Z713 78),Z3826,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1519,Z5016,Z1519,Z1519⟩,⟨Z2294,Z5812,Z2294,Z2294⟩,⟨Z2978,(R Z7374 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4315 u22 22) u87 87),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5468 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6422,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3176,Z7601,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,Z7780,(R u65 Z125 65)⟩,⟨Z1266,Z4553,Z1266,Z1266⟩,⟨(R (R Z1967 u6 6) u40 40),Z5658,(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨(R u113 Z2708 113),(R Z6847 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3675,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1408,Z4714,Z1408,Z1408⟩,⟨Z2195,Z5745,Z2195,Z2195⟩,⟨Z2867,(R Z7310 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u79 Z810 79),Z3859,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u78 Z1559 78),Z5034,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2330 45),Z5843,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3009 43),(R (R Z7394 u16 16) u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1057,(R Z4352 u22 22),Z1057,Z1057⟩,⟨Z1768,(R Z5489 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z6565 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3207,Z7647,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3294 127),(R Z7675 u40 40),(R u1 Z12 1)⟩,⟨(R u70 Z1133 70),(R Z4406 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1833,(R Z5530 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z6698 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3545,(R (R Z7807 u40 40) u64 64),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1339 90),Z4580,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2017 u40 40),Z5683,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2759 u22 22),(R (R Z7062 u16 16) u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u107 Z554 107),Z3756,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z4973 u87 87),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2232 107),Z5771,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2888,(R Z7339 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u84 Z922 84),Z4073,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u127 (R u79 Z1614 79) 127),(R (R Z5423 u22 22) u87 87),(R u127 (R u79 Z1614 79) 127),(R u127 (R u79 Z1614 79) 127)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6006 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3089,(R Z7485 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R Z7726 u64 64),(R u65 Z32 65)⟩,⟨Z1158,Z4488,Z1158,Z1158⟩,⟨Z1876,(R Z5552 u87 87),Z1876,Z1876⟩,⟨(R Z2650 u20 20),(R Z6775 u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z307 8),Z3599,(R (R Z7839 u40 40) u64 64),(R u8 Z307 8)⟩,⟨(R u90 Z1356 90),Z4628,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2076,Z5708,Z2076,Z2076⟩,⟨Z2783,(R Z7159 u40 40),Z2783,Z2783⟩⟩,⟨⟨Z612,Z3795,Z612,Z612⟩,⟨Z1493,Z5003,Z1493,Z1493⟩,⟨(R u43 Z2251 43),Z5797,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2949,(R (R Z7361 u16 16) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u84 Z1016 84),Z4100,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1661,(R Z5454 u22 22),Z1661,Z1661⟩,⟨(R u49 Z2496 49),(R Z6282 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3125 45),(R Z7563 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3392,(R Z7762 u64 64),(R u65 Z70 65)⟩,⟨Z1201,Z4520,Z1201,Z1201⟩,⟨(R u109 Z1918 109),(R Z5575 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,(R Z6823 u40 40),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z414 1),Z3637,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1384,Z4684,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5727,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 Z2821 127),(R Z7264 u64 64),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u79 Z755 79),Z3830,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5021,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2306 45),Z5823,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2984,(R Z7378 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4326 u22 22),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5473 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z6438,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R Z7612 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,(R Z7784 u40 40),(R u65 Z130 65)⟩,⟨(R Z1278 u26 26),Z4557,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1975,Z5663,Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z6852,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3686,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1412,(R (R Z4952 u22 22) u87 87),Z1412,Z1412⟩,⟨Z2204,Z5753,Z2204,Z2204⟩,⟨Z2871,(R (R Z7319 u16 16) u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z819 78),Z3863,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u78 Z1565 78),Z5039,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2335 45),Z5853,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3033 107),(R Z7422 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4358 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1773,(R Z5496 u22 22),Z1773,Z1773⟩,⟨(R u113 Z2551 113),(R Z6578 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u127 Z3238 127),Z7652,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3298 127),Z7683,(R u65 Z20 65)⟩,⟨(R u70 Z1138 70),(R Z4414 u87 87),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1847,(R Z5537 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6739,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3553,(R Z7818 u40 40),(R u65 Z233 65)⟩,⟨(R u90 Z1343 90),Z4594,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2025,Z5690,Z2025,Z2025⟩,⟨Z2768,(R (R Z7067 u16 16) u64 64),Z2768,Z2768⟩⟩,⟨⟨Z565,Z3761,Z565,Z565⟩,⟨Z1466,(R Z4977 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z5776,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2892,(R Z7343 u16 16),Z2892,Z2892⟩⟩,⟨⟨Z936,Z4077,Z936,Z936⟩,⟨Z1627,(R (R Z5427 u22 22) u87 87),Z1627,Z1627⟩,⟨Z2478,(R Z6166 u64 64),Z2478,Z2478⟩,⟨Z3097,Z7501,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,Z7734,(R u1 Z38 1)⟩,⟨Z1162,Z4494,Z1162,Z1162⟩,⟨Z1882,(R Z5556 u87 87),Z1882,Z1882⟩,⟨(R Z2654 u20 20),Z6784,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u79 Z344 79),Z3606,(R Z7845 u64 64),(R u79 Z344 79)⟩,⟨Z1361,Z4640,Z1361,Z1361⟩,⟨Z2081,Z5712,Z2081,Z2081⟩,⟨Z2791,(R Z7169 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z616,Z3810,Z616,Z616⟩,⟨Z1505,Z5007,Z1505,Z1505⟩,⟨(R u107 Z2271 107),Z5802,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2960,(R Z7365 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u84 Z1020 84),Z4108,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1668,(R Z5459 u22 22),Z1668,Z1668⟩,⟨(R u113 Z2507 113),Z6298,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3141 109),Z7571,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3397,(R Z7768 u64 64),(R u1 Z91 1)⟩,⟨(R u8 Z1221 8),Z4530,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z1931 109),(R Z5581 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,Z6839,Z2675,Z2675⟩⟩,⟨⟨(R Z455 u77 77),Z3652,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1390,Z4697,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5733,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z7289 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z3842,(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u78 Z1548 78),Z5025,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2314 109),Z5828,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R (R Z7385 u16 16) u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4331 u22 22),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1744,(R Z5477 u22 22),Z1744,Z1744⟩,⟨(R u49 Z2523 49),Z6462,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3186,(R (R Z7622 u40 40) u64 64),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3493,Z7789,(R u8 Z152 8)⟩,⟨(R u90 Z1284 90),Z4564,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1981,Z5667,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6860,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3710,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1423,(R Z4957 u22 22),Z1423,Z1423⟩,⟨(R u43 Z2213 43),Z5757,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2875,(R Z7323 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3873,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,Z5044,Z1577,Z1577⟩,⟨(R u109 Z2358 109),Z5858,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7433 u64 64),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4363 u22 22),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1780,(R Z5501 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z6597 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u127 Z3246 127),Z7656,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3302,Z7701,(R u65 Z24 65)⟩,⟨Z1150,Z4473,Z1150,Z1150⟩,⟨(R Z1862 u40 40),(R Z5542 u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2617 113),(R Z6758 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3561,(R Z7826 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1347 90),Z4604,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2035,Z5695,Z2035,Z2035⟩,⟨Z2774,(R Z7127 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R Z586 u16 16),Z3765,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1470,Z4994,Z1470,Z1470⟩,⟨(R u43 Z2243 43),Z5781,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z959 u20 20),Z4081,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1647 u64 64),(R Z5444 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2482 u111 111),(R Z6234 u16 16),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3102,(R Z7533 u40 40),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,Z7743,(R u1 Z45 1)⟩,⟨Z1166,Z4500,Z1166,Z1166⟩,⟨Z1887,(R Z5562 u87 87),Z1887,Z1887⟩,⟨Z2662,Z6806,Z2662,Z2662⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),Z3616,(R Z7851 u64 64),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨Z1368,Z4656,Z1368,Z1368⟩,⟨Z2089,Z5717,Z2089,Z2089⟩,⟨Z2806,(R Z7184 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3817,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R Z1515 u77 77),Z5012,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u107 Z2275 107),Z5807,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2971 u26 26),(R (R Z7369 u16 16) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u84 Z1024 84),Z4112,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1674,(R Z5464 u22 22),Z1674,Z1674⟩,⟨(R u113 Z2511 113),Z6406,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3150 109),Z7584,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R Z7775 u64 64),(R u65 Z115 65)⟩,⟨Z1242,Z4540,Z1242,Z1242⟩,⟨Z1960,Z5654,Z1960,Z1960⟩,⟨(R u49 Z2687 49),Z6843,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3658,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1400,Z4702,Z1400,Z1400⟩,⟨Z2175,Z5740,Z2175,Z2175⟩,⟨Z2853,(R (R Z7301 u16 16) u40 40),Z2853,Z2853⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z3848,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u90 Z1552 90),Z5030,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2323 109),Z5833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2993,(R Z7389 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4348 u22 22),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1749,(R Z5483 u22 22),Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R Z6510 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3198,(R Z7642 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3500,(R Z7793 u64 64),(R u84 Z181 84)⟩,⟨Z1292,Z4572,Z1292,Z1292⟩,⟨Z1986,Z5673,Z1986,Z1986⟩,⟨Z2737,(R Z6869 u40 40),Z2737,Z2737⟩⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z4962 u22 22),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2222 43),Z5762,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2879,(R Z7330 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3877,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,Z5049,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5866,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3056,(R Z7452 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4380 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5521 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2574,(R Z6630 u40 40),Z2574,Z2574⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7661 u40 40),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3291 127),(R Z7672 u64 64),(R u1 Z8 1)⟩,⟨(R u70 Z1127 70),(R Z4400 u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z1819 107),(R Z5527 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R (R Z6671 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,(R Z7804 u40 40),(R u1 Z206 1)⟩,⟨(R u90 Z1336 90),Z4577,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1996,Z5678,Z1996,Z1996⟩,⟨Z2755,(R Z6877 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u107 Z547 107),Z3735,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z4969 u87 87),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2228 107),Z5768,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2884,(R Z7336 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4062 u22 22),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z1608 79) 127),(R (R Z5420 u22 22) u87 87),(R u127 (R u79 Z1608 79) 127),(R u127 (R u79 Z1608 79) 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5989,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3076,(R Z7468 u40 40),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3316,(R Z7719 u40 40),(R u65 Z29 65)⟩,⟨Z1155,Z4480,Z1155,Z1155⟩,⟨Z1870,(R Z5547 u87 87),Z1870,Z1870⟩,⟨Z2639,(R Z6772 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z303 8),Z3585,(R (R Z7836 u40 40) u64 64),(R u8 Z303 8)⟩,⟨(R u90 Z1353 90),Z4616,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2046 u111 111),Z5702,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2780,(R Z7144 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R Z591 u16 16),Z3774,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1475,Z4999,Z1475,Z1475⟩,⟨(R u43 Z2248 43),Z5793,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2942,(R Z7358 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z972 84),Z4090,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1656,(R Z5450 u22 22),Z1656,Z1656⟩,⟨(R u49 Z2490 49),(R Z6254 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3113 45),(R Z7555 u40 40),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3352,(R (R Z7758 u40 40) u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1172,Z4514,Z1172,Z1172⟩,⟨(R u45 Z1898 45),(R Z5572 u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2667 84),Z6819,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z406,Z3632,Z406,Z406⟩,⟨Z1381,Z4676,Z1381,Z1381⟩,⟨(R Z2100 u72 72),Z5722,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2816,(R Z7237 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3827,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1523,Z5017,Z1523,Z1523⟩,⟨(R u45 Z2299 45),Z5814,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2979 90),(R Z7375 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4316 u22 22) u87 87),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5469 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6426 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3178,(R Z7604 u64 64),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,(R Z7781 u64 64),(R u65 Z126 65)⟩,⟨Z1267,Z4554,Z1267,Z1267⟩,⟨(R (R Z1969 u6 6) u40 40),Z5659,(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R u113 Z2712 113),Z6848,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3680,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1409,Z4716,Z1409,Z1409⟩,⟨Z2201,Z5747,Z2201,Z2201⟩,⟨Z2868,(R (R Z7314 u16 16) u40 40),Z2868,Z2868⟩⟩,⟨⟨(R u79 Z813 79),Z3860,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u78 Z1561 78),Z5036,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2331 45),Z5844,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3019 43),(R (R Z7396 u16 16) u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4354 u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1769,(R Z5492 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z6566 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3208,Z7648,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3295 127),(R Z7676 u40 40),(R u1 Z14 1)⟩,⟨Z1134,(R Z4408 u87 87),Z1134,Z1134⟩,⟨Z1837,(R Z5532 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6735,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3546,(R Z7811 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u90 Z1340 90),Z4582,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2018 u40 40),Z5684,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2760 u22 22),(R Z7063 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z3758,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z4974 u87 87),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2233 107),Z5772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,(R Z7340 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4074,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u127 (R u79 Z1617 79) 127),(R (R Z5424 u22 22) u87 87),(R u127 (R u79 Z1617 79) 127),(R u127 (R u79 Z1617 79) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6026 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3090,(R Z7487 u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,(R Z7729 u64 64),(R u65 Z34 65)⟩,⟨Z1159,Z4490,Z1159,Z1159⟩,⟨Z1879,(R Z5553 u87 87),Z1879,Z1879⟩,⟨(R Z2651 u20 20),(R (R Z6778 u16 16) u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z310 8),Z3601,(R Z7840 u40 40),(R u8 Z310 8)⟩,⟨(R u90 Z1358 90),Z4630,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2077,Z5709,Z2077,Z2077⟩,⟨Z2784,(R Z7160 u40 40),Z2784,Z2784⟩⟩,⟨⟨Z613,Z3797,Z613,Z613⟩,⟨Z1494,Z5004,Z1494,Z1494⟩,⟨(R u43 Z2252 43),Z5798,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2952,(R Z7362 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z1017 84),Z4102,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1664,(R Z5455 u22 22),Z1664,Z1664⟩,⟨(R u49 Z2499 49),(R Z6286 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7565 u64 64),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3393,Z7763,(R u65 Z71 65)⟩,⟨(R u8 Z1209 8),Z4522,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1924 109),(R Z5577 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2672 84),Z6826,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u1 Z420 1),Z3639,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1385,Z4688,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5728,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u127 Z2827 127),(R Z7277 u64 64),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u79 Z756 79),Z3831,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5022,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2309 45),Z5824,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2985 90),(R (R Z7382 u16 16) u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4328 u22 22),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5474 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),Z6442,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3182 u64 64),(R Z7618 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3488,(R (R Z7786 u40 40) u64 64),Z139⟩,⟨(R Z1279 u26 26),Z4558,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1976 70),Z5664,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3688,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1413,(R Z4954 u22 22),Z1413,Z1413⟩,⟨Z2205,Z5754,Z2205,Z2205⟩,⟨Z2872,(R Z7320 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3864,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,Z5040,Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z5854,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3035 107),Z7425,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1076,(R Z4360 u22 22),Z1076,Z1076⟩,⟨Z1774,(R Z5497 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2552 113),Z6582,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u127 Z3239 127),Z7653,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3299 127),(R Z7684 u64 64),(R u65 Z21 65)⟩,⟨(R u70 Z1140 70),(R Z4416 u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1853,(R Z5538 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6740,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3555,(R Z7819 u40 40),(R u65 Z239 65)⟩,⟨(R u90 Z1344 90),Z4598,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2026,Z5691,Z2026,Z2026⟩,⟨Z2769,Z7068,Z2769,Z2769⟩⟩,⟨⟨Z568,Z3762,Z568,Z568⟩,⟨Z1467,Z4991,Z1467,Z1467⟩,⟨(R u107 Z2240 107),Z5777,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,(R Z7344 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z954,Z4078,Z954,Z954⟩,⟨Z1630,(R (R Z5428 u22 22) u87 87),Z1630,Z1630⟩,⟨Z2479,Z6182,Z2479,Z2479⟩,⟨Z3099,Z7503,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R Z7735 u40 40),(R u1 Z39 1)⟩,⟨Z1163,Z4495,Z1163,Z1163⟩,⟨Z1884,(R Z5557 u87 87),Z1884,Z1884⟩,⟨Z2659,(R Z6787 u40 40),Z2659,Z2659⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3613,(R Z7847 u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,Z4642,Z1362,Z1362⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨Z2794,(R Z7176 u16 16),Z2794,Z2794⟩⟩,⟨⟨Z617,Z3811,Z617,Z617⟩,⟨Z1507,Z5008,Z1507,Z1507⟩,⟨(R u107 Z2272 107),Z5803,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2963,(R Z7366 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u84 Z1021 84),Z4109,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1671,(R Z5460 u22 22),Z1671,Z1671⟩,⟨(R u113 Z2508 113),(R Z6346 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7572 u40 40),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3399,(R Z7770 u40 40),(R u1 Z92 1)⟩,⟨(R (R Z1223 u20 20) u22 22),Z4532,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z1939,(R Z5582 u87 87),Z1939,Z1939⟩,⟨Z2681,Z6840,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3653,Z459,Z459⟩,⟨Z1391,Z4698,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5734,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z7291 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z3843,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1549,Z5026,Z1549,Z1549⟩,⟨(R u109 Z2315 109),Z5829,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u90 Z2990 90),(R (R Z7386 u16 16) u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4332 u22 22),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1745,(R Z5478 u22 22),Z1745,Z1745⟩,⟨(R u49 Z2524 49),(R Z6470 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3191,(R Z7626 u64 64),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3495,(R Z7790 u64 64),(R u8 Z159 8)⟩,⟨(R u90 Z1286 90),Z4566,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u70 Z1982 70),Z5668,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2731,(R Z6863 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z503 78),Z3712,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1432,(R Z4958 u22 22),Z1432,Z1432⟩,⟨(R u43 Z2214 43),Z5758,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2876,(R Z7324 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3874,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1583,Z5045,Z1583,Z1583⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5860,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7443 u64 64),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4364 u22 22),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1781,(R Z5503 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z6598 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u127 Z3250 127),Z7657,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,(R Z7704 u64 64),(R u65 Z25 65)⟩,⟨Z1151,Z4474,Z1151,Z1151⟩,⟨(R Z1863 u40 40),(R Z5543 u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2626,(R Z6767 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3572,(R Z7829 u64 64),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u90 Z1348 90),Z4608,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2038,Z5696,Z2038,Z2038⟩,⟨Z2775,(R Z7136 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R Z587 u16 16),Z3767,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,Z4995,Z1471,Z1471⟩,⟨(R u43 Z2244 43),Z5783,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2924 113),(R Z7353 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z960 u20 20),Z4082,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5445 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2483 u111 111),(R Z6238 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3103,Z7535,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,Z7746,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1167,Z4502,Z1167,Z1167⟩,⟨Z1888,(R Z5563 u87 87),Z1888,Z1888⟩,⟨(R u84 Z2663 84),Z6808,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R u8 (R Z376 u6 6) 8) u40 40),Z3617,(R Z7852 u64 64),(R (R u8 (R Z376 u6 6) 8) u40 40)⟩,⟨Z1369,Z4660,Z1369,Z1369⟩,⟨Z2092,Z5718,Z2092,Z2092⟩,⟨(R Z2808 u63 63),(R (R Z7187 u16 16) u64 64),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u78 Z709 78),Z3818,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1516 u77 77),Z5013,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u107 Z2276 107),Z5808,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2972 u26 26),(R (R Z7371 u16 16) u40 40),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u84 Z1025 84),Z4114,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1675,(R Z5465 u22 22),Z1675,Z1675⟩,⟨(R u113 Z2512 113),Z6410,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3151 109),(R Z7587 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,(R Z7776 u40 40),(R u65 Z116 65)⟩,⟨(R u84 Z1245 84),Z4542,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1964 u40 40),Z5655,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2688 49),Z6844,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3671,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1401,Z4704,Z1401,Z1401⟩,⟨Z2176,Z5741,Z2176,Z2176⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z3849,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u78 Z1553 78),Z5031,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2325 109),Z5835,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R (R Z7391 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4349 u22 22),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1754,(R Z5485 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6518,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3203,Z7643,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3501,(R Z7795 u64 64),(R u84 Z183 84)⟩,⟨Z1293,Z4573,Z1293,Z1293⟩,⟨(R u70 Z1987 70),Z5674,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2742,(R Z6870 u40 40),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z522 43),Z3718,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1442 90),(R Z4963 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2223 43),Z5763,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2880,(R (R Z7331 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨Z883,Z3878,Z883,Z883⟩,⟨(R u79 Z1601 79),Z5051,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u109 Z2363 109),Z5869,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,Z7456,Z3067,Z3067⟩⟩,⟨⟨Z1122,(R Z4384 u87 87),Z1122,Z1122⟩,⟨(R u43 Z1802 43),(R Z5522 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,Z6638,Z2575,Z2575⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7663,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42214 ok42214)
