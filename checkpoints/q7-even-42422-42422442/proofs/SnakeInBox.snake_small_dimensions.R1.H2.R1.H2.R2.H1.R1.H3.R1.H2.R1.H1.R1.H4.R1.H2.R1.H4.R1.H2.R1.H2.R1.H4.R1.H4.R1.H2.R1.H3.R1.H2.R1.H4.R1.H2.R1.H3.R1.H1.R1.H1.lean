import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s38693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 57349) (lf 57349)) (node (lf 15100813471) (lf 6862963498122637312024) (lf 15100813471) (lf 15100813471)) (node (lf 1423205656064114732) (lf 138553498501216) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2072797) (lf 936842191719497770) (lf 2072797) (lf 2072797))) (node (node (lf 92918464454791) (lf 3457353) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786647049) (lf 8264979101420431556638) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 116009885728810) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 6494019617145101828134) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600770206283894702214) (lf 10939924496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637904994347) (lf 1116987273641312300) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300559) (lf 7010501413119470108680) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 1044931877553012784) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893319) (lf 16643981379) (lf 10268893319) (lf 10268893319)) (node (lf 16443023509) (lf 123157516910646) (lf 16443023509) (lf 16443023509)) (node (lf 1777875) (lf 7010528438015769264142) (lf 1777875) (lf 1777875)) (lf 16980599019))) (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 9297978751853001097240) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 1098994316682887176) (lf 12953575611) (lf 12953575611)) (node (lf 942181) (lf 114359947362364) (lf 942181) (lf 942181))) (node (node (lf 7379454317793767399556) (lf 3539287) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289445) (lf 9298167906335885885470) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 116010422566962) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 855775192826740774) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456911) (lf 878301994170105896) (lf 11879456911) (lf 11879456911)) (node (lf 61027123585063) (lf 116559775957036) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523123217) (lf 792708305234821128) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936101522781798484) (lf 127550328635448) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88520954929289) (lf 7527028265980833103888) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 1062927584633225230) (lf 6510288969) (lf 6510288969)) (lf 1139548161054703836))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 15369314469) (lf 8265060162915189489688) (lf 15369314469) (lf 15369314469)) (node (lf 4362575929) (lf 950357387842568212) (lf 4362575929) (lf 4362575929)) (node (lf 1925283) (lf 765702100364902436) (lf 1925283) (lf 1925283))) (node (node (lf 1417355) (lf 3228009) (lf 1417355) (lf 1417355)) (node (lf 90068884532266470469812234) (lf 7084369471799921393704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 129756532932668) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 9002803834970951778346) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850312) (lf 138551552344110) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 91880723694654925561987088) (lf 927847081589604398) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085524113) (lf 1098953083654209544) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 1044942872669356092) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579283) (lf 9150422809263519252496) (lf 10671579283) (lf 10671579283)) (node (lf 11511056563710617518104) (lf 123158187999296) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9150593986187708924056) (lf 1044923084413141012) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 8389599297))) (node (node (node (lf 11208351879) (lf 3277117) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999074) (lf 7822176178857304195102) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 950356289404665892) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 855774093315112996) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3228021) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538393350181) (lf 113260972589096) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980293) (lf 639585917635510280) (lf 13758980293) (lf 13758980293)) (node (lf 139104127639757) (lf 8707718980185845383210) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295408787) (lf 13087801408) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 16643981358) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 87970460139534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121131065) (lf 8707908152260916215888) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551960982613777367054) (lf 136349106503696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138001528610995) (lf 136353133035596) (lf 138001528610995) (lf 138001528610995)) (node (lf 1126020867216195738) (lf 792723705108496420) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3383707)))) (node (node (node (node (lf 155655) (lf 3424537) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 819738698689396760) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244527) (lf 950350789967396872) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 96767761154096) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111943) (lf 3359055) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 105563719991326) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 1062965521945559082) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 792724797640802342) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394254614662) (lf 10939990040) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941189316623) (lf 7379517379178834346028) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717199) (lf 8707601867903835865096) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 8707718983484380266544) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 16912449603) (lf 10671546503) (lf 10671546503)) (node (lf 134152365310100) (lf 9298276005921082507318) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728711) (lf 792711603501269006) (lf 1728711) (lf 1728711)) (lf 2056379))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 102264782405656) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 950357387439915022) (lf 105015911309471) (lf 105015911309471)) (node (lf 106994141370981130044981282) (lf 134151156957244) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171595) (lf 3375457) (lf 1171595) (lf 1171595)) (node (lf 1044931881915957412) (lf 774711497971826728) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 1044951123972915250) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 1062940778772791334) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059465) (lf 94562496659500) (lf 114908697059465) (lf 114908697059465)) (node (lf 91277957943850287122137102) (lf 138550008840236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395921) (lf 7674647250169005228040) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114419) (lf 1044939574134423608) (lf 16712114419) (lf 16712114419))) (node (node (lf 972865490711134356) (lf 94567664025616) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 138550948364346) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973286937) (lf 1044913185855340558) (lf 5973286937) (lf 5973286937)) (lf 1139548161054703836))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8265096191712208519192) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 1062965520469164052) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 7674611236765148987428) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11611021445) (lf 3178861) (lf 11611021445) (lf 11611021445)) (node (lf 837764100167843978) (lf 7084387486198430908456) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772262603) (lf 1062965523690389572) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 936842186350592042) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681310224) (lf 1116998268757737518) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322190992) (lf 7674728314962298044424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 1062963868517138492) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 12550627467) (lf 12550627467)) (node (lf 11511308769138242289688) (lf 112163608428616) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 614427) (lf 765693304540315668) (lf 614427) (lf 614427)) (lf 211114554818624))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384489) (lf 819741997224280094) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 950352991003951142) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1062939679261163556) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723237347941498886) (lf 3424633) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318390292645) (lf 9298113868637915480104) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513101) (lf 7674512142180183867400) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 8560226092389193351210) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268876933) (lf 13423370312) (lf 10268876933) (lf 10268876933)) (node (lf 11289920813158002606098) (lf 8264979114614571089974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470204565) (lf 1062937482520002574) (lf 134704470204565) (lf 134704470204565)) (lf 113643491687329514818043960)) (node (node (lf 105014166282391) (lf 8264852997332330070040) (lf 105014166282391) (lf 105014166282391)) (node (lf 855786745484361882) (lf 9298113889528636407886) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820749) (lf 1044925284241702948) (lf 6241820749) (lf 6241820749)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 10200924184) (lf 12953329809) (lf 12953329809)) (node (lf 35738356146207) (lf 116007603994632) (lf 35738356146207) (lf 35738356146207)) (node (lf 123709622460577) (lf 1062947379332612146) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 110511187435657) (lf 3539279) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 112160789856286) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 116010288349232) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 8707655927592038826022) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44533509398543) (lf 878304192522305566) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026184060943) (lf 7822257251347178405932) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071971074416656526) (lf 7674593206973476683784) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9224480056519836713138) (lf 9003074054247129382960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 9150269686876188377104) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 9150449853951027707962) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 8707655914397899292686) (lf 1630359) (lf 1630359)) (lf 8389615725))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 105563317338136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 864796144299327646) (lf 950373880114577422) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876163) (lf 1099005863165591656) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 1044931881915941000) (lf 864783491727212584) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668971721) (lf 116012436029496) (lf 128107668971721) (lf 128107668971721)) (node (lf 1049465172316979368) (lf 9003074048749571244070) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456905) (lf 11544059948) (lf 11879456905) (lf 11879456905)) (node (lf 26941189365777) (lf 1008906378532012078) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573325) (lf 1044909887320424456) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104933028069) (lf 1062963868517138488) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 9664053264) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 9298059838636526469184) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 7674701296663068655630) (lf 16711885013) (lf 16711885013)) (lf 16846282943))) (node (node (node (lf 1006706695) (lf 3211577) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 123155503644696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115624206496) (lf 116010289201200) (lf 106115624206496) (lf 106115624206496)) (node (lf 7047258181) (lf 792723698397610020) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758734481) (lf 3309933) (lf 13758734481) (lf 13758734481)) (node (lf 1053944578863022218) (lf 105564391079976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 1099005866588143720) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 855777391849996330) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46730922074131) (lf 878307492936286266) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766673) (lf 13825065006) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 8707800026287440527368) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 1071984262045827132) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319061) (lf 112159850332176) (lf 1319061) (lf 1319061)) (node (lf 33539064487979) (lf 123158724870216) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056413) (lf 855765297222090772) (lf 2056413) (lf 2056413)) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 10603577374) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 116009617293350) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 8560145024297365651492) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125925) (lf 136350717116456) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 87970057519112) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 9003074050948594499626) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1745045) (lf 14228414548) (lf 1745045) (lf 1745045)) (node (lf 16308953267) (lf 9150449851752004452406) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 747675607227482126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905708437736)) (node (node (lf 720663361889681550) (lf 6715371531134182948888) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1126002723126591642) (lf 138552290541646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 91270203015206) (lf 15101305037) (lf 15101305037)) (lf 3375377)))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 123708011454617) (lf 7084369463003828371480) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638307647519) (lf 950373879711924232) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709823778976) (lf 127554087092280) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 116558836432926) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 1044951123838697520) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751456828358694338600) (lf 855775192826708006) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10035389090457605750792) (lf 10940039198) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34637770743823) (lf 109962706092076) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523156041) (lf 7231889363602151653384) (lf 44535523156041) (lf 44535523156041)) (node (lf 66528306045013) (lf 8707800049377184710706) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573028832560988180) (lf 8264852992934283558928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 112162668904506) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 78069352562702) (lf 6510288981) (lf 6510288981)) (lf 8389369917))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 7822320290746845429784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356228145) (lf 116009215361044) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 747687702123823140) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3228003) (lf 13624500363) (lf 13624500363)) (node (lf 58827831894059) (lf 1008898681950552104) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443769540) (lf 134154579509304) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 7231916403891613597738) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027202705) (lf 107214866432046) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605737) (lf 927843783054671918) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573265) (lf 936823494652952584) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114405) (lf 1044939574134423612) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302683) (lf 7084387473004291375120) (lf 1302683) (lf 1302683)) (node (lf 35737953443865) (lf 9298086860234290741312) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272217) (lf 8781587005880947834894) (lf 15101272217) (lf 15101272217)) (lf 16779165886))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 138548666662936) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 116012436684880) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 7010564478907416199204) (lf 7315693605) (lf 7315693605))) (node (node (lf 1679533) (lf 3342703) (lf 1679533) (lf 1679533)) (node (lf 59926672416811) (lf 109962437656616) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249052440094493458500) (lf 720654014831771656) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13429788191944845590572) (lf 1062942977796046890) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1243039678253408260) (lf 1135014320964337722) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 97318323159184) (lf 1135023662652096558) (lf 97318323159184) (lf 97318323159184)) (node (lf 1744981) (lf 9003074032256896827400) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 8560172060188781084734) (lf 2023607) (lf 2023607))) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 113263388508236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 1062930883168141332) (lf 1728667) (lf 1728667)) (lf 3326211))) (node (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 8264961087021922041886) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 1098994318696153126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 8707745998485074772004) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 878307490117713936) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906250925) (lf 837764092583591980) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929465358) (lf 6125057697579801018376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648378493627318350) (lf 1062946276330897456) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3691192343) (lf 15033983072) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 112162400469046) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680007) (lf 8560036925811680657422) (lf 680007) (lf 680007)) (lf 136905574121688)) (node (node (lf 855771350710796430) (lf 8264898033328603856920) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311917) (lf 136353669906516) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353237) (lf 801734202898137130) (lf 16980353237) (lf 16980353237)) (lf 3522833))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 90117) (lf 90117)) (node (lf 88521357598865) (lf 7822194189957278826520) (lf 88521357598865) (lf 88521357598865)) (node (lf 1423205656265465900) (lf 9298276029010826690656) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 794719) (lf 1044928582776586282) (lf 794719) (lf 794719))) (node (node (lf 110510650499207) (lf 3375437) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128485) (lf 102265185058846) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 950367284923760682) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 765703200144965670) (lf 15638257831) (lf 15638257831))) (node (node (lf 927820697673220230) (lf 13087408144) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 26941189349391) (lf 1135001672419229740) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 7231862342004387381256) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407344877774) (lf 1062946276330930224) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282175639) (lf 16644595832) (lf 12282175639) (lf 12282175639)) (node (lf 11946721428) (lf 9150593966940080570422) (lf 11946721428) (lf 11946721428)) (node (lf 1777863) (lf 7674611224670521081870) (lf 1777863) (lf 1777863)) (lf 16980598971))) (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 7084387477402337886232) (lf 352291) (lf 352291)) (node (lf 106115691372703) (lf 950340894765252622) (lf 106115691372703) (lf 106115691372703)) (node (lf 876647) (lf 127554087092284) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 136350046027806) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 116010422599730) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 882796790993616934) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940559) (lf 900827139132686376) (lf 14026940559) (lf 14026940559)) (node (lf 61026049777679) (lf 9298113870836938735660) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 7674638242969750470664) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250566740) (lf 129749620326456) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 119307817394313) (lf 8264898028930557345808) (lf 119307817394313) (lf 119307817394313)) (node (lf 855784546461073558) (lf 9150593969139103825978) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 855761998687207438) (lf 8120967257) (lf 8120967257)) (lf 139105000128748))) (node (node (node (lf 1220741) (lf 3326257) (lf 1220741) (lf 1220741)) (node (lf 11611185285) (lf 112160387203096) (lf 11611185285) (lf 11611185285)) (node (lf 4362575921) (lf 116008409301012) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 765702100633337892) (lf 1990851) (lf 1990851))) (node (node (lf 1679499) (lf 3260777) (lf 1679499) (lf 1679499)) (node (lf 90068884532267569981440010) (lf 100066832859176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443753096) (lf 130856044576828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 801734196187250730) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 837769597188259894) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 954868679756480558) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1008921229322191048) (lf 7231979435594699227144) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298276040563618513108) (lf 1062957271447273532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579275) (lf 7527136352371890192400) (lf 10671579275) (lf 10671579275)) (node (lf 11511308769138242404392) (lf 136352327729216) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 761931) (lf 1062937482922655764) (lf 761931) (lf 761931)) (lf 8389402689))) (node (node (node (lf 13355835527) (lf 3326269) (lf 13355835527) (lf 13355835527)) (node (lf 1035920284480454790) (lf 8264898036627138740254) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 116009483075620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 882795691481989156) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3277173) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926672416805) (lf 9298086847040151207976) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480331) (lf 639585917903945736) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639725) (lf 7674728333653995716650) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268876933) (lf 1135012670153392192) (lf 10268876933) (lf 10268876933)) (node (lf 63225878470707) (lf 16912449582) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 87970460172302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 9003074085033454960744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86441664369572064459407374) (lf 138548129792016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 138552156323916) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 90170691354660) (lf 6510321749) (lf 6510321749)) (lf 3178761)))) (node (node (node (node (lf 155659) (lf 3473689) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 864774695634190360) (lf 10805780625) (lf 10805780625)) (node (lf 35738356244511) (lf 950352988990685192) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321745) (lf 882802294725836848) (lf 6510321745) (lf 6510321745))) (node (node (lf 84122371432581) (lf 3408207) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 9298023791147809767454) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 1071972721200316458) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 792724797909237798) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 7822239236948668891180) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 6494001586253917896712) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 8707746005082144538672) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 16913031292) (lf 12282224791) (lf 12282224791)) (node (lf 16375906452) (lf 7379562422871689527354) (lf 16375906452) (lf 16375906452)) (node (lf 2023635) (lf 792711603769704462) (lf 2023635) (lf 2023635)) (lf 16846315707))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 9150422813661565763608) (lf 1400995) (lf 1400995)) (node (lf 12819325111) (lf 116008006647822) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 936856485370658884) (lf 1892581) (lf 1892581))) (node (node (lf 1269899) (lf 3408225) (lf 1269899) (lf 1269899)) (node (lf 8560081976655523119240) (lf 6862963506918730334248) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1062965522482430002) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 1071947978161750054) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97317584773263) (lf 837764099630121004) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450033) (lf 837769590141796398) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 74770817679368) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 1062953972912341048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972861642219094152) (lf 864770297587679248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 9298276008120105762874) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 1062927584633257998) (lf 8120901657) (lf 8120901657)) (lf 139104597410012))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 116558433779736) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624206496) (lf 1098994317488193556) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 8560054952304818077732) (lf 1876069) (lf 1876069))) (node (node (lf 13758505093) (lf 3195245) (lf 13758505093) (lf 13758505093)) (node (lf 1053944578930204834) (lf 102265856147496) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772278987) (lf 1098994320709419076) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1044928579018096682) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 1116992774085738550) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132547092496) (lf 1135012667535654958) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229322158224) (lf 8560172030501967134728) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130803) (lf 1071971067906097212) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805797013) (lf 8265042144118633463824) (lf 10805797013) (lf 10805797013)) (node (lf 1531963) (lf 9150503904843137646664) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 8707628896098669903892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3506497) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 837756396002197534) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 950356289538883622) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1071946878650122276) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723245044590043146) (lf 3449251) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (node (lf 15906480325) (lf 765699906710355976) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 8707800044979138199594) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295441557) (lf 13691543628) (lf 14295441557) (lf 14295441557)) (node (lf 11289920815357025861650) (lf 102266795671606) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406084) (lf 6272631653468280750094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775554793)) (node (node (lf 105014166282383) (lf 86871619387416) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998078634) (lf 123159127523406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 1062939682751217700) (lf 8389369941) (lf 8389369941)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 1116976278525034520) (lf 15100813457) (lf 15100813457)) (node (lf 34638576148527) (lf 116007604027400) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844560) (lf 10737909816) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 110512261177481) (lf 3244369) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824421) (lf 8265069173412979130398) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120437257) (lf 116010288382000) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 801731996895559718) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 44533509398537) (lf 878307491057238046) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637770743847) (lf 102266124582956) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071971074416623758) (lf 6494019600652427411464) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 1044932977064640562) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 711647909048991760) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 9298023806540972556346) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 801718803024461838) (lf 2023575) (lf 2023575)) (lf 8389566573))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923201055662114) (lf 9150449835259330035736) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581121) (lf 1044951121556996110) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1099008062188847212) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 900812289283047464) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 127557509644344) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117020816129196200) (lf 792726996664057898) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14026940553) (lf 13087637548) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622121) (lf 12214255662) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858316945) (lf 1071931485487300616) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104933028053) (lf 1062977062656868408) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080595987) (lf 1134986279256440848) (lf 2080595987) (lf 2080595987)) (node (lf 31339772715033) (lf 112163071557696) (lf 31339772715033) (lf 31339772715033)) (node (lf 14564368537) (lf 8707718964792682594318) (lf 14564368537) (lf 14564368537)) (lf 16577847487))) (node (node (node (lf 2617319431) (lf 3227961) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 9150593950447406153752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953452704) (lf 14161281080) (lf 12953452704) (lf 12953452704)) (node (lf 7047258149) (lf 7674638258362913259556) (lf 7047258149) (lf 7047258149))) (node (node (lf 1417349) (lf 3342701) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 9150449844055423057960) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1071986467847127148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 882798990016872490) (lf 1941613) (lf 1941613))) (node (node (lf 1243006692703223812) (lf 1008913531397734458) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106114751733905) (lf 1135020364117164078) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728707) (lf 8781587002582412951560) (lf 1728707) (lf 1728707)) (node (lf 2023667) (lf 1099005860212703292) (lf 2023667) (lf 2023667))) (node (node (lf 1810593) (lf 8265069165716397735952) (lf 1810593) (lf 1810593)) (node (lf 33539064422427) (lf 9298167929425630068808) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810587) (lf 882786895388966932) (lf 1810587) (lf 1810587)) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 1134993975837835294) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 950367284655325222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 8707718976887310499876) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 936836692550746120) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 801737494722134064) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408773) (lf 14228676692) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 9298023804341949300790) (lf 12550824083) (lf 12550824083)) (node (lf 729159) (lf 747675607495917582) (lf 729159) (lf 729159)) (lf 136905708437720)) (node (node (lf 855771900802187414) (lf 6862945483724127797272) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738222026797) (lf 123159530176596) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980386013) (lf 1044926383753330726) (lf 16980386013) (lf 16980386013)) (lf 3408145)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 7379517368183718068248) (lf 123708011454609) (lf 123708011454609)) (node (lf 11732417495893935570990) (lf 936823495659749384) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 123709555343520) (lf 129753110380600) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 7379454313395251101828) (lf 3539285) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 9298113863140357341214) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 1062965522348212272) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757367775272) (lf 936839987327336486) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1225023082331250696) (lf 13087522846) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 61027123585067) (lf 112161729380396) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412365) (lf 7674611221371986198536) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329300565) (lf 104457765879864) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573028832560988168) (lf 86871082516496) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 9150503897146556252218) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 855761998687174670) (lf 5973385289) (lf 5973385289)) (lf 68727329366077))) (node (node (node (lf 1122437) (lf 3457327) (lf 1122437) (lf 1122437)) (node (lf 11611218085) (lf 8265042148516679974936) (lf 11611218085) (lf 11611218085)) (node (lf 4362592313) (lf 950350790772703252) (lf 4362592313) (lf 4362592313)) (node (lf 1892515) (lf 7674593222366639472676) (lf 1892515) (lf 1892515))) (node (node (lf 1187979) (lf 3342691) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 11274666024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7969930299079227113608) (lf 116011630624828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 7674638261661448142890) (lf 7315742763) (lf 7315742763))) (node (node (lf 97317584773257) (lf 1335342) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941055115281) (lf 1008908577555300398) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 1044909887320457224) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114389) (lf 1062953972912341052) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269907) (lf 7527109330774125920272) (lf 1269907) (lf 1269907)) (node (lf 66524816023593) (lf 8265096213702441074752) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 8707908115977032499214) (lf 16711885001) (lf 16711885001)) (lf 16510730430))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 9298275989428408090648) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 129756533358700) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 90163980468260) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648376964) (lf 3482023) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 33538124898341) (lf 9150485872852442087464) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124504285802504266) (lf 6124958618387998687240) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429720636300764741676) (lf 1071950177185005610) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268876947) (lf 954870336271843392) (lf 10268876947) (lf 10268876947)) (node (lf 105564995944592) (lf 15033172014) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327672045589) (lf 666610814203101198) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 9003074061943710777406) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960965571011592206) (lf 123154966773776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550600218) (lf 116561923440716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 1071938082557100052) (lf 2056395) (lf 2056395)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 100066161770526) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 950356289807319082) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 8560226089090658467876) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955787) (lf 900827137522073616) (lf 113810124955787) (lf 113810124955787)) (node (lf 15906218149) (lf 864785690750468140) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929432590) (lf 6272631650169745866760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648378493627318318) (lf 855780690384879664) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3691241495) (lf 1117015863829921888) (lf 3691241495) (lf 3691241495)) (node (lf 12013838485) (lf 113261912113206) (lf 12013838485) (lf 12013838485)) (node (lf 679959) (lf 6494019603950962294798) (lf 679959) (lf 679959)) (lf 8389615675)) (node (node (lf 10805829785) (lf 92369177608216) (lf 10805829785) (lf 10805829785)) (node (lf 1423172670715281452) (lf 138552693194836) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810645) (lf 93469226237994) (lf 1810645) (lf 1810645)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 8264916047727113371672) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 138555109113976) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1062942981286101034) (lf 778319) (lf 778319))) (node (node (lf 92919001325703) (lf 3391821) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 9150422816960100646942) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 950373881993625642) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 7010528451209908797478) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764490) (lf 107212584632344) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 61026184060971) (lf 6863008545114027376684) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967695) (lf 7674584199774221926408) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 1071953475719888944) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 16912449571) (lf 10671546515) (lf 10671546515)) (node (lf 16376021156) (lf 136351656640566) (lf 16376021156) (lf 16376021156)) (node (lf 2023641) (lf 8560054940210190172174) (lf 2023641) (lf 2023641)) (lf 2056435))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 7379535382582227583000) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 950352989393338382) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 129753110380604) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3391835) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289417) (lf 138549069316126) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 950367285460631602) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 936839987327369254) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 88520417992841) (lf 11275624488) (lf 88520417992841) (lf 88520417992841)) (node (lf 61027123585039) (lf 123156845821996) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750395977) (lf 8707655911099364409352) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 130849266171960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720660063086346376) (lf 92368640737296) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161190) (lf 9298167921729048674362) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288921) (lf 882783596854083598) (lf 6510288921) (lf 6510288921)) (lf 139105000128732))) (node (node (node (lf 1351813) (lf 3162419) (lf 1351813) (lf 1351813)) (node (lf 15369347237) (lf 9150503878454858579992) (lf 15369347237) (lf 15369347237)) (node (lf 4362543153) (lf 116008409333780) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 7010528450110397169700) (lf 1990819) (lf 1990819))) (node (node (lf 13758734475) (lf 3309929) (lf 13758734475) (lf 13758734475)) (node (lf 102815948431499) (lf 9150404808059149271080) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302231115) (lf 134154579509308) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 8560090984400371990570) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 878304194132918326) (lf 3422724115) (lf 3422724115)) (node (lf 11215841098488869093392) (lf 1008911876090232878) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8265082710607389065360) (lf 7674701293364533772296) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 1071964470836232252) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 7600923328666862616592) (lf 12550660251) (lf 12550660251)) (node (lf 11511308765289750265880) (lf 138551351017536) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 761883) (lf 738671706776043540) (lf 761883) (lf 761883)) (lf 8120967233))) (node (node (node (lf 11208417415) (lf 3162431) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 92369580261406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 950373881590972452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 936838887815741476) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863553039) (lf 3309941) (lf 43433863553039) (lf 43433863553039)) (node (lf 59927477755949) (lf 116559507521576) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323589) (lf 7674485120582419595272) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 8560172049193664806954) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253525) (lf 1135014321366990912) (lf 1253525) (lf 1253525)) (node (lf 11289668611578869858322) (lf 1135043453861691438) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704738771141) (lf 936836692953399310) (lf 134704738771141) (lf 134704738771141)) (lf 8121032761)) (node (node (lf 88521357615247) (lf 9298275985030361579536) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001528610987) (lf 9298276018015710412876) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321741) (lf 90170691387428) (lf 6510321741) (lf 6510321741)) (lf 3211529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 927825091356901400) (lf 12953329817) (lf 12953329817)) (node (lf 35738356211759) (lf 950356287525617672) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288977) (lf 1062946279820984368) (lf 6510288977) (lf 6510288977))) (node (node (lf 92919001325701) (lf 3440975) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728186064937) (lf 8265042151815214858270) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 1098994318964588586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 7010555472807673069606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854089) (lf 1134990677303123992) (lf 26939175854089) (lf 26939175854089)) (node (lf 34637904994319) (lf 8264961094718503436332) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656582) (lf 747672308692598792) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577880243) (lf 8707800048277673082928) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 8264825971336519286800) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 7822284280641524072506) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 7010555459613533536270) (lf 1728663) (lf 1728663)) (lf 16846250171))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 7379562404179991855128) (lf 1466531) (lf 1466531)) (node (lf 12819325087) (lf 116008006680590) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 1044942876427747396) (lf 1925349) (lf 1925349))) (node (node (lf 1400971) (lf 3440993) (lf 1400971) (lf 1400971)) (node (lf 1044928033423917192) (lf 7084324435803647606824) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906181) (lf 14160461880) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 1098969576328626214) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114910844559503) (lf 878304193461829676) (lf 114910844559503) (lf 114910844559503)) (node (lf 26941189365801) (lf 864791188308672558) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396576851988690042896) (lf 855758700152291336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549875) (lf 936856480001851448) (lf 16980549875) (lf 16980549875))) (node (node (lf 972865490711134344) (lf 927820693310390288) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35737953558569) (lf 109964048269376) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 1071934784022216718) (lf 15101272277) (lf 15101272277)) (lf 16846348527))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 9150539907251877609496) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953567408) (lf 116009483894820) (lf 12953567408) (lf 12953567408)) (node (lf 7315726437) (lf 8707628904894762926116) (lf 7315726437) (lf 7315726437))) (node (node (lf 1417361) (lf 3244397) (lf 1417361) (lf 1417361)) (node (lf 1053936882281627786) (lf 9297996775047603634216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 1098994321514725456) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1062942977796014122) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 1116999922186387510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 13422362670) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229187940496) (lf 8707745983091911983112) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040055) (lf 1098992666072973372) (lf 2040055) (lf 2040055))) (node (node (lf 1319067) (lf 109960827043856) (lf 1319067) (lf 1319067)) (node (lf 34638710399027) (lf 9298077857433082495048) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 792714902304587796) (lf 1810643) (lf 1810643)) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174565) (lf 864777994169073694) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 950357389050527782) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1098968476816998436) (lf 15906676901) (lf 15906676901))) (node (node (lf 81605370723245044590043142) (lf 3187075) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304007577771) (lf 9150593959243499175976) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906611405) (lf 801728703729385480) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930598572) (lf 8707908131370195288106) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220741) (lf 13691805772) (lf 1220741) (lf 1220741)) (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 8117540287063797563540) (lf 738668408241160206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641238745)) (node (node (lf 105014032031887) (lf 9150296712871999160344) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 9150593980134220103758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369933) (lf 765703206855852070) (lf 8389369933) (lf 8389369933)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 1134990677302951960) (lf 15101075617) (lf 15101075617)) (node (lf 34638576148511) (lf 950367282642059272) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013430876934635680) (lf 107762877497400) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 110512261243017) (lf 3375445) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 113260301500446) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 950367285326413872) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004648) (lf 8560090982201348735014) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1225023080250851336) (lf 1008895937332641822) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 25841409253391) (lf 105564659515436) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071970524325265550) (lf 765686707202113544) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528306159701) (lf 1062947375842558002) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330428896601853558792) (lf 6715326490739862650896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 7822320309438543102010) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004269683425430) (lf 7010564466812788293646) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8389566525))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 9298023787849274884120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356260921) (lf 1062965520066510862) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925351) (lf 6494001601647080685604) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 32438747504683) (lf 918826688060964904) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 129756532932664) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 792726996932493354) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11879587985) (lf 107214597963822) (lf 11879587985) (lf 11879587985)) (node (lf 26941189333009) (lf 864793387331960878) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085573321) (lf 1098953083654176776) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980582645) (lf 1099008059235991608) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080595979) (lf 100065222246416) (lf 2080595979) (lf 2080595979)) (node (lf 66524279136297) (lf 9298077853035035983936) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 7674728318260832927758) (lf 15101272265) (lf 15101272265)) (lf 16779231470))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 9298167903037351002136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 14161281084) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 8707655926492527198244) (lf 7852630117) (lf 7852630117))) (node (node (lf 1679493) (lf 3162479) (lf 1679493) (lf 1679493)) (node (lf 26941055131685) (lf 9298023796645367906344) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 1099008065611399276) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 936842186350624810) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981044251920580612) (lf 12483584058) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864788446778294416) (lf 1008922871206674478) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1990867) (lf 9002947931467330224136) (lf 1990867) (lf 1990867)) (node (lf 16577880247) (lf 1071986461069115452) (lf 16577880247) (lf 16577880247))) (node (node (lf 1810581) (lf 113259361976336) (lf 1810581) (lf 1810581)) (node (lf 67624059232299) (lf 136352864600136) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728715) (lf 936830091722719252) (lf 1728715) (lf 1728715)) (lf 3293443))) (node (node (node (lf 40134926016521) (lf 3260741) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 6863008537417445982238) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 1044951123167608870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 7674728330355460833316) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 3342721) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686309) (lf 9298275998224501112872) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 1044923083607834632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 96761050234928) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 16308986035) (lf 109963377180726) (lf 16308986035) (lf 16308986035)) (node (lf 974937) (lf 7010510423617259749390) (lf 974937) (lf 974937)) (lf 1121531563521933528)) (node (node (lf 855771900802187406) (lf 7084306412609045069848) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723839311931) (lf 9150593983432754987092) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843421) (lf 1062940782262845478) (lf 1843421) (lf 1843421)) (lf 3440913)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 100065759117336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691405495) (lf 1044951121154342920) (lf 106115691405495) (lf 106115691405495)) (node (lf 843877) (lf 134151156957240) (lf 843877) (lf 843877))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 123155906297886) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 1071972721602969648) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757233557544) (lf 1044926379994841126) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9731956873) (lf 1135014319085289502) (lf 9731956873) (lf 9731956873)) (node (lf 61026049810447) (lf 113261241024556) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523155985) (lf 8560054936911655288840) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724936103172250681444) (lf 107756703416376) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330573028832560971784) (lf 9297870661063897497616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505322675) (lf 113262180548666) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 936826793187803150) (lf 8120901717) (lf 8120901717)) (lf 139105067245805))) (node (node (node (lf 10000343173) (lf 3178801) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592305) (lf 950352989795991572) (lf 4362592305) (lf 4362592305)) (node (lf 1990891) (lf 6494019616045590200356) (lf 1990891) (lf 1990891))) (node (node (lf 11611021451) (lf 3178857) (lf 11611021451) (lf 11611021451)) (node (lf 90068884532267570048622626) (lf 1116985074618056744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560226109437932765320) (lf 116012436029500) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 8560081977201117233194) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817673) (lf 1597486) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737416605713) (lf 12482723886) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 1062924286098374664) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549861) (lf 1071961172301299772) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 8264979093723850162192) (lf 1269899) (lf 1269899)) (node (lf 66524816023577) (lf 116561118134336) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270233) (lf 765699907515662356) (lf 14564270233) (lf 14564270233)) (lf 137455464202430))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 7379454321087469649950) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 134154579869812) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 936838887815708708) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 9298059825442386935848) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802504260) (lf 6272532570977943535624) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110016824868412175078228012) (lf 1098971775351881770) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268876947) (lf 1008913531800387648) (lf 10268876947) (lf 10268876947)) (node (lf 105564995911824) (lf 1117015860944044078) (lf 105564995911824) (lf 105564995911824)) (node (lf 64327135043605) (lf 7674512145478718750734) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 8707800059272789360708) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 9150593946049359642640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911276715) (lf 123158993305676) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 747687708834709540) (lf 1663131) (lf 1663131)) (lf 3416479))) (node (node (node (lf 79791760605869319544422404) (lf 3408201) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 9297978755151535980574) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 950357389318963242) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 8707800041680603316260) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 1008895936393117712) (lf 113810124955783) (lf 113810124955783)) (node (lf 1062946280693907620) (lf 954857684640055340) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644899552838074382) (lf 6493992579054663139336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503516619794991923246) (lf 882802288551755824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893331) (lf 1117015865977405536) (lf 10268893331) (lf 10268893331)) (node (lf 16443138213) (lf 9298086854736732602422) (lf 16443138213) (lf 16443138213)) (node (lf 581655) (lf 765690005736996878) (lf 581655) (lf 581655)) (lf 2072827)) (node (node (lf 10805829777) (lf 9150341748868272947224) (lf 10805829777) (lf 10805829777)) (node (lf 11658900736126696767532) (lf 9298276022413756923988) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16980353229) (lf 93469226270762) (lf 16980353229) (lf 16980353229)) (lf 3195157))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 90119) (lf 90119)) (node (lf 106113677910161) (lf 94568200896536) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356244535) (lf 950340894362599432) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 1098971778305130538) (lf 778271) (lf 778271))) (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 7600923336363444011038) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 1044951123436044330) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 7674611237864660615206) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764486) (lf 1008913529116033048) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34637904994343) (lf 7084369473998944649260) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532717255) (lf 8560027915313891016712) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 1098975073886765104) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 16376021140) (lf 138550679928886) (lf 16376021140) (lf 16376021140)) (node (lf 1777815) (lf 8707628892800135020558) (lf 1777815) (lf 1777815)) (lf 2056427))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 8264979098121896673304) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 950356287928270862) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 130852622024764) (lf 942187) (lf 942187))) (node (node (lf 5033517067) (lf 3318163) (lf 5033517067) (lf 5033517067)) (node (lf 792726454291169416) (lf 9298275992726942973982) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311039013061) (lf 950373882530496562) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835899561) (lf 1044926379994873894) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97316511015049) (lf 13087604776) (lf 97316511015049) (lf 97316511015049)) (node (lf 91277957943850287122169870) (lf 136350985551916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388905489) (lf 801715504489578504) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320661) (lf 134148203708472) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7969714099905612644488) (lf 7822194185559232315408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161174) (lf 136351925076026) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901705) (lf 936826793187835918) (lf 8120901705) (lf 8120901705)) (lf 139105000063196))) (node (node (node (lf 1613957) (lf 3195187) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 113259898847256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 1044951121959649300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1597603) (lf 7231889378995314442276) (lf 1597603) (lf 1597603))) (node (node (lf 1187973) (lf 3342697) (lf 1187973) (lf 1187973)) (node (lf 129205167038635) (lf 9297978760649094119464) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 1044951125180874820) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 93462515351594) (lf 16846282987) (lf 16846282987))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 12885426222) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 8560145008904202862600) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 1044949469739221052) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 105562780467216) (lf 12550627475) (lf 12550627475)) (node (lf 94300641436780481776779288) (lf 8265060189303468556360) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 680011) (lf 6494019607249497178132) (lf 680011) (lf 680011)) (lf 211114555015232))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981061849222) (lf 94568603549726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 1062965521542905892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1044925280483246116) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3252619) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477723173) (lf 9150539916047970631720) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432133) (lf 666607515668217864) (lf 14027432133) (lf 14027432133)) (node (lf 139104127590573) (lf 8707746001783609655338) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295441557) (lf 13423108168) (lf 14295441557) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 7084387493895012302902) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134705007206597) (lf 1044923084010487822) (lf 134705007206597) (lf 134705007206597)) (lf 8120901689)) (node (node (lf 88521357582479) (lf 6346391613663047041048) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001260109995) (lf 116562057658446) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 936838893184614436) (lf 8389402717) (lf 8389402717)) (lf 3227913)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 1008889885857529880) (lf 15100813465) (lf 15100813465)) (node (lf 35738356211743) (lf 950357387037261832) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 97867272781874) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 109961766567966) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 950357389721616432) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7674638259462424887334) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 1135014318682636312) (lf 44531361898505) (lf 44531361898505)) (node (lf 61027123601455) (lf 100067101294636) (lf 61027123601455) (lf 61027123601455)) (node (lf 936862535504150670) (lf 747672308961034248) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846315699) (lf 8707908134668730171440) (lf 16846315699) (lf 16846315699))) (node (node (lf 6715326495144419672198) (lf 83572547584016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 105565599039546) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 8560081961807954444302) (lf 2023623) (lf 2023623)) (lf 2072701))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 7822284261949826400280) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 950367283044712462) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1062963872007028816) (lf 1990885) (lf 1990885))) (node (node (lf 1663115) (lf 3473761) (lf 1663115) (lf 1663115)) (node (lf 1044931881915957384) (lf 94569274638376) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595131529) (lf 116011630624824) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425576) (lf 8707800042780114944038) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10805715081) (lf 878307491996762156) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 927841584031383598) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858317001) (lf 936823494652919816) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662549) (lf 1044942872669356088) (lf 16443662549) (lf 16443662549))) (node (node (lf 972865490711117960) (lf 1008885487811018768) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35737953558553) (lf 9150485886046581620800) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368585) (lf 1098956382189092878) (lf 14564368585) (lf 14564368585)) (lf 16846348479))) (node (node (node (lf 1105927) (lf 3178809) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 9298113859841822457880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953567392) (lf 116009886548010) (lf 12953567392) (lf 12953567392)) (node (lf 7852597349) (lf 792723698129174564) (lf 7852597349) (lf 7852597349))) (node (node (lf 1679505) (lf 3260781) (lf 1679505) (lf 1679505)) (node (lf 8633913990596238000266) (lf 7822284270745919422504) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 1062977069569114216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1098971775351849002) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 864793393975787578) (lf 1220629) (lf 1220629)) (node (lf 97318390276241) (lf 13690830894) (lf 97318390276241) (lf 97318390276241)) (node (lf 696403) (lf 8560226073697495678984) (lf 696403) (lf 696403)) (node (lf 16712130791) (lf 1062977062656868412) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269909) (lf 8265060158517142978576) (lf 1269909) (lf 1269909)) (node (lf 34638710399019) (lf 113263120072776) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 8707655917696434176020) (lf 1810635) (lf 1810635)) (lf 3219847))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 1008893184392413214) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 116009617260582) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 7674701308757696561188) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044522893318) (lf 3219847) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11611234469) (lf 9298167911833444024360) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 87970057486344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 9003056036550084984874) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295408773) (lf 13826023502) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 8707601871202370748430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521933528)) (node (node (lf 105014031999119) (lf 9297870665461944008728) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126004372998013082) (lf 136353267253326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 91270202982438) (lf 15101305045) (lf 15101305045)) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 6863008534118911098904) (lf 106113677861009) (lf 106113677861009)) (node (lf 34638576082975) (lf 936823494854443016) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709823844512) (lf 114359947362360) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 6198790635083801870468) (lf 3391829) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 9298086841542593069086) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 950373882396278832) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 91263492096038) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225023082331250702) (lf 1008913529518686238) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 61026049810471) (lf 7822320301741961707564) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 765686707470549000) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 8560145031993947045938) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573011789929414664) (lf 7084261372214724771856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 109963645616186) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 7674647253467540111374) (lf 1777753) (lf 1777753)) (lf 8389500989))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 7527172385566955733016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592317) (lf 1098994317085540366) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 6567788577942053109796) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3195235) (lf 11476885643) (lf 11476885643)) (node (lf 32438747488267) (lf 954855485616799784) (lf 32438747488267) (lf 32438747488267)) (node (lf 128107668906121) (lf 130856044576824) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 7010555475006696325162) (lf 1925227) (lf 1925227))) (node (node (lf 14027071633) (lf 102265520603182) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622097) (lf 900822184887795758) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858284177) (lf 882780298319200264) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905641205973) (lf 936853181466918972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959676955) (lf 9297978747454954586128) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136281) (lf 113262583201856) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 8707800029585975410702) (lf 16711950553) (lf 16711950553)) (lf 16779231422))) (node (node (node (lf 9597689991) (lf 3309881) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 136349643374616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 116011631378500) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 801730897652367396) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734469) (lf 3285391) (lf 13758734469) (lf 13758734469)) (node (lf 33538393350187) (lf 7527172394363048755240) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114947140) (lf 1099009165123027054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 1044928579018129450) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1243039678052057092) (lf 13087752250) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105564995944616) (lf 14227767342) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728659) (lf 8707908112678497615880) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 1099008059235991612) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735316) (lf 9298086833846011674640) (lf 120957017735316) (lf 120957017735316)) (node (lf 34638576115755) (lf 138551887888456) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 1044916484390223892) (lf 2056403) (lf 2056403)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 7084369466302363254814) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 1062965521677123622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 8560172045895129923620) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431687) (lf 107212047761424) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577765) (lf 819749693805674540) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 1062937482117349384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 936845484885475376) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 15033720928) (lf 2080579607) (lf 2080579607)) (node (lf 16308920467) (lf 9298059833138968330294) (lf 16308920467) (lf 16308920467)) (node (lf 729111) (lf 7674593210272011567118) (lf 729111) (lf 729111)) (lf 136905708339416)) (node (node (lf 855771900802154638) (lf 7822176175558769311768) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 9298167936022699835476) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832804045) (lf 792727003643379754) (lf 14832804045) (lf 14832804045)) (lf 3457297)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 9150404799263056248856) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 1062965519663857672) (lf 106115691405471) (lf 106115691405471)) (node (lf 876645) (lf 107762877497404) (lf 876645) (lf 876645))) (node (node (lf 7379454317793767399558) (lf 3473751) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 9150593953745941037086) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 1098994319367241776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 1062940778772758566) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715087) (lf 107213658374184) (lf 10805715087) (lf 10805715087)) (node (lf 34637770711055) (lf 8265096202707324796972) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412361) (lf 8707628889501600137224) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724918087124272316500) (lf 114354578489400) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 84122774184073) (lf 7379454313390888255504) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 116560715481146) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 1044913185855307790) (lf 5973385241) (lf 5973385241)) (lf 139104664527069))) (node (node (node (lf 11074084997) (lf 3211569) (lf 11074084997) (lf 11074084997)) (node (lf 11342749829) (lf 9150485864056349065240) (lf 11342749829) (lf 11342749829)) (node (lf 35738222010417) (lf 950356288330924052) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 6567806592340562624548) (lf 1925315) (lf 1925315))) (node (node (lf 13758505099) (lf 3211625) (lf 13758505099) (lf 13758505099)) (node (lf 90068884478223274941366282) (lf 1134999473395974184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 127557509644348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 8707655929791062081578) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559497) (lf 138549404860462) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416572945) (lf 1116994970222805038) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556881) (lf 1071931485487333384) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549845) (lf 936856480001851452) (lf 16980549845) (lf 16980549845))) (node (node (lf 1532059) (lf 102264245534736) (lf 1532059) (lf 1532059)) (node (lf 66524279021593) (lf 9298113881832055013440) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711884953) (lf 87970862825492) (lf 16711884953) (lf 16711884953)) (lf 8389599329))) (node (node (node (lf 10134610055) (lf 3244349) (lf 10134610055) (lf 10134610055)) (node (lf 819747502366670982) (lf 7527028273677414498334) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 950352990869733412) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1062939679261130788) (lf 6778560549) (lf 6778560549))) (node (node (lf 43431850270727) (lf 3195253) (lf 43431850270727) (lf 43431850270727)) (node (lf 59927477723179) (lf 112161460944936) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027432139) (lf 6567680476157833232392) (lf 14027432139) (lf 14027432139)) (node (lf 13429788191944442740780) (lf 8560145027595900534826) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1220755) (lf 12886237248) (lf 1220755) (lf 1220755)) (node (lf 864788446778294416) (lf 1135030259721961518) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762974726248130400632900) (lf 765699907113009166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131113) (lf 8707908145663846449220) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960982613777399822) (lf 9298167898639304491024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276699) (lf 9150593979034708475980) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056347) (lf 765702107344224292) (lf 2056347) (lf 2056347)) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3424585) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061861) (lf 7084387480700872769566) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 116009885696042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 8707908128071660404772) (lf 16577798375) (lf 16577798375))) (node (node (lf 711647915559436422) (lf 1008913528579162128) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189349415) (lf 11543101484) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967755) (lf 738665109706276872) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943823) (lf 936845484885508144) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671562903) (lf 16644333688) (lf 10671562903) (lf 10671562903)) (node (lf 16443138197) (lf 116560447045686) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038938879508502) (lf 765690006005432334) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599027)) (node (node (lf 12953329823) (lf 9297915701458217795608) (lf 12953329823) (lf 12953329823)) (node (lf 1423205656265465914) (lf 136354475212896) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810637) (lf 882798996190953514) (lf 1810637) (lf 1810637)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p38693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc22a822704c2098c027806119ca02941ff901f1a8a0e6469481450e0e003438f88e10f950ffe1c6900119d219c46aa82f509860a4c7f88667097a405c6978d4f0ec6192c81283ff1a8a0e648104ffb8526089c81182470c5618b47fd502585260bd41138223044a346c6949023048e18ac316826106da0b2a811c00f0022098c31a82cca03f0f3c69c43ffa0020bd426182931fe2352480f8d551a5e089c02282470cce19b46a78d510ec60ffc69c50219a521c1c7f7871f108a238647688dc87ff33a42ae865b1a5e10d43cd872311c21f4c42f83fea03f130c149901d85ea404e11386712019403e36282cc8987130c69c4fef828a0d927f0c3131fc2346a261cfef1a8a403c6aa84c3079a401e1be8d2889870bd47f790131a36403c6aa901d1a220bd46978fef1a8a0e448078d550ce208848008ce9044e0044059824719ca09a4150837d00aa353c69484c3028a401a80ec22705923e8c1be81bf07d93f86190831f1fc1406e16686cb1aa5404e17a8d2f1fde35146888391201e35543388221200233a41138313079e0114123826905420df46a78d290cf205141289007a00e0d92804d00b10b93fbe022900f1aaa402469c8d512026346c16f86bb0ce23444110900119d20bd46978227048e09a4150837d1a9e34a433c8145071e0f441b2884710921f3c3e98829106e09447f782c0a027403c6aa86711a22400417a8d2f044e0114123826905420df46a78d29071e02b46748d29028a19e41108c19059a0b2431f86cf0d960f2c1f18d5306ca211c3e7882904a2130c191804f19ca00ac0a6859103de143408450099a72403c6aa86711a2208848008ce905ea34bc1138c192026346c022824705420df46a78d290cf205141c783d106ca211c3e7882904d23f74804900f1aaa0bd41138671008a34bc12382a11a9e1d948078d551a2208848008ce91a5e0df46948145071e0f441b283c3108a23b442750138d8a1bb416582cd0f3e1e741f18fc6a01f344417a82272026353c150900ea02734e43ca8d2f0ec6193c13d867920261a5280cc459009a19cc23a50178ab215746a4901588b201343398476a02734bc3b1864f200233a445f87cf1196237c391871d0ab215743138d4908b20134339847909a213ac36b8d509007209c3e688bd0d291f5e3eb8802a023089c807c667201b0114123500b91da20ca804ccf308663394095835aa00f20a4802c8ef108d400e1128009009e0da41c682649fff089413d838f1ffd40060e88cf29fff130c7fec00906d13fee1318ff980320b327fbc58707553fd62d78ff38bf615ba439c8e710e53fc6113804d0ce6091a7f7c3131a8a0bd40528ce502423fb61ad8feb889233ca7f4c8cd1fcf239c40f4fe589e21be27f1c6cf01720b3a7f0cce51aa602cc7efc6cb05991bd62f785ad0c291bc6378862d0de93f761118055062a094a7dcc5850b063ee27e0c7f11f6f23cc40741078bea184c2d685b70b6a160c10a82130402083c0838fb701ba3e9c287845d0bb63f6c7e08a89138e03845a34fc18f823f7c7ee80e1151e2a645488fc115493f7e4e689d913c63f044e84fdd969a2d8c5ab8b4f1f8311847e04fdb954627840708b609f833524238866f0cd61e827dbc5f5041e080410a86130b6e3edc4f58a8915460ef46974fb78bea083c1008213042a184c2da85b7020e16142c18fd512be271c5188fb902ee2d1c7db8405082e1edc3c48b8e9f6f1bfc67285f50c26306c6a281e10f623edc4078fc3037e1f847e082d10fe201847d8832b0231041e2cb85851fb63394082c1050032041a7edcc1b1fb23f6c54a899b01ca29c27edcfdb139a271c4c789d50f820ef40bb847d13c6066c3be88050f6a1edc3f086f7080a203c44481dd0b9213d27edc0e301c22d427eccaa313c23f5e0718bee9fa73f5c7e989d10a3227527ebc9cd179214745e749f187760ec41de89f094330ed41df8a189fab34e42208d2e9fa7149c2908bd89f9f1d7c7e74fd180a619e41294fcf8f2630127e6c49717a93f2e15782a70cce1ab27e4c581037a3f1e05c85e09f8b1c2c33187429a6b1d943af8d349f87160405880b50bc13f062fa80ff02123efe10985390c313ef635f845d09c6192438084ce9f7702cc36282d09f7318443da85db0a193ede28285090f62184c7dac5810bc13ece16b83d115f1220646d88809f63344469182ff1a353ebe2da85410c291ad607a84ac8d671ad431586b29f5b0cdc5084fab86622c527d4c5b70c2d3e9e29884c70a1d12b60dc81f0894312b425085949f4b1b2c3814fa38d9a0b327d0c3f11f3f1e343c586489f3b070c01544c38cf2095225ec4c30b0612f27cdc4590ad219bc23c4f9988b2139c339817108f13e5e36486c70bc13e562de81aa9f2706ec0de802a9f2322ac34ec8f1112d1a6e34e861d0d35136626284d89f1f133428a4f8d844e08a415647af8b2a1ebc2f04f8b8902131c297850e9f1312042894f878f121ee27c2c53b1f0717c43094f818d960b427bfc6070b5605dc1de81e11efb066c1f5c80f11e620120d7c2c9059a06fc36686cf0bc106960d7858703490fa61f585df07d13dee35d86d89ef3198c3564f77819e03343774f758dc23dce37286489ee31b8c37386489edf07140f94f6d837207ca7b5c17b03b93da605580af0bc13d9e111831b079e0af27b2c21f0469) (ReplayFast.packedGroup 6 0x348c11383050606354c672868700c2099c589841d125e3e840e3c1c9038e00aa3e7c3050606354c3e6cce50d0e1c86030826686ef406c1ff8fb11a22346c1119009014e09a469783770e4234a41c7825110521f3c41a88471a720f44822862705791c8605382692036346c1118d1107fe3ec41bb8d2f0e4235141c88251104e1f3442e8d23087240241be901f20951c861ff8d2f1a46414c1bb901b07fe3ec46888d1b2012029c1348d3906fa35543908d510d761e6c42287cd10ba100a390c0a707fe0abc33387210d7e411c37687b118361bba390cd5307fe348c80d8fb11a5e029c390900904d2346c68883770d7a211445cc7cd107a0d0a422c223104e20cc1298007057d1c861ff84451a451c6e21f834286ef029c11d80a7047e34e41bb83ff0c4634bc80d8fb11a36088c8048d23087e1c6c15e901f1a8a2bec2128af68e370ffc6918d2f087e0ddc0538d1120363ec468d822304d220cc41a87cd0f9e213c41483c3049e001c7fe8d2906fa1d846aa4377844e029c1ff82af0cce344433d8d530cea188c30e8d2f20363ec480482691a460e3c694837d1a72355421f871b00520ddc32486bf1aa21e6c820471ba0360ffc7d88d2f014e0abc333861d0c4618946888227117233a41c78d291a720df46aa87210796348c21f838d0e36346c111900906f21c3c42287cd10660afc0528ce515f6114c3ca811f1606036c60dc5fd0f4921166978d11071e34a469c837d1aaa217460d472187fe348c21f901b1a36088c80482bd10661f3442e88dd07fa3ecc42287950e41306e1ff8d23087e402460d4ffda0360ffc7d88d111a36088c80480a704d2188c31282bf106a20dc3e787d31a5e20a4424838f1ffa093a82bc83710563f7238dc0a704761c6a82ac8330f9a24a642e83fa8e37028c012901b07fe3ec46888d1b044640240538d23044e090438d83cb057620cc41b87cd0fa6217442489290c4a19d433d8d531a5e4114694837d06ea34e46aa8649087e1afc1fe8fb38f363542494c0a32036346c111900907fe3ec438d83cb057620d43e788291a22029c1348fdd0152339245cc37b1a520e3c697471ba012406c1ff8fb11252028c0108d111a36088c05382691a46089c6978fb31aa61af433d82bf106620d441b87cd0f9e1f4c3fd885d105222e41288253071a0e3c00080091a520dec1be837919d234e46aa8705087e18a4201871b02ad3ece1ff901b1f6234e480d8d1b2012029c120801107fe348c60c8fb31a520dec1be8ce91aaa1e5458187a30d7e21143778afd09d613b42b847cb8f96003280dcd2f07fe348c80d9053887e34e2828c0ad0591406e056901b1a8a4144688904720120ffc691822705920b343658d53162a2bfc20e8311209a3392828d01b1a8a411c697822720a20e3c69483dd0592406c6a28d2f20a20e3c69483dd071a411c113802106f218f41655051815a406c6a2904720120ffc691822705920b343658d5306162bec20e8af6a03702b4823900907fe348c113901b15fd413e8078d50a09b0184166863504cd412e69c8d550f2a0ff280dc30f203541261878342a08f08ec053504584420e3c1b350438e163552811c66d0dd940360f58cf283df07bc07f500985a60ffc69182271a720b5c1728d1b1aa202b480750078d9a1782800c8df11de22fa422c5590aba3524406c45908f313ac23c446788aa196c2ae8466814f089c05382d3201a029c1ff8d230cda35441728d388fbf23b442247ab8fbe2032053c0a71a5d1e8e3d185d10f55306e3ca8402982f116423c49938f0a1c42469c67d0d611f863b0871c8fbb19f4357455b90ea0f4e46b88e2814f0ffc6918d39087e401c6aa804520460bbc17d8d1b11a63544111879b014e33a41bd8d2907a2400480483fc814f34e4022902305f6401c6aa8d510f36091432a82ef1a361aec11188d31836305c82185590aba156c6a4845908f2134406886dd11921f344199001057e0f3c1e983d5014e02946a285cb19ca33cc45188a503d61f843ee87f1102204540ef8992a0870ffc6918d39087e011481182fb048a0bbc68d88d320860a341398d4f1a221a0c8038d551a7235443cd86550d76088c11386af0eba1c8c46e87cd10660afc052903f19c9410e8038d551a7235443cd86550d760ffc69190418db20d0c81e88caa0470ffc6918227048e199c6a7828d155d401e69c900705de408a81fc06104c540f6477883ea077354c67280b31f0140e612f8261003218d4168503784c240d63418d4ea047401c33883ff1a46089c123838106fa00446748d2f1a5210fc112903507f621743e69023108a34441c78feea06b089c1e582c8a00f19c4113900d11a6346c11183ff1a4634e4803900110661f34697885d087e0fea803cd1b07a2401a469cd1b07fe348c7d8830311a6018467248d39a360ffc69182271f620c1413186871aa51f6e3ed88d2a06723b4413482b8fa620aa45dc6290fb622ea246c45b00c6142c342848ca0631aec15e502f8d8240b636185e0a0030b4c800502b9a36348c7d8830107323512814c343204f209c476883ca04b1924015825d0c9200ac3ad9021831a0eaa80bc83d0689400615e86bb05f63542470c829098723bc41a43ff85ea130c1498227201a400467486711aaa0bd426182931fe2199c25e90171a5e353c3b1864b0c563fec68d90251a92)) (q (ReplayFast.packedGroup 6 0x8b41cc868305360982077c0ef05d6346a077c0ef014e0b4c6888d2f1a0a09b469c802d1faa207c473885f05a60be46a887970805041e35e884481df34bc0538d051a720b4c116821f047203bc1438d4f0d063ff483e8ce51a8a029418c8435079e0aec41988ed10ba0ff417c87971aa103be077819105a600b440d881d11da23bc4198851020e0b0e11680a71a0a087c58182610036018431b868706f233946a983cb014a1af418e82c28473029c6828d3905a6087c134834f005a206c476883304721a1c81a8d5319ca0dde35e831d014a0afa11cc0ef032234e413482d3014e3414016881d11de2144083881b11da1fb4419829b1a9e0d34116821f04ce006c027806100ce339405282391a8a211c18e8d530e0a0f2c16086b70d761c0c6a8850f098e0dda382c0a7045a0de4385838b1a6a1c12423c0a5014e341410f82bb057e0f2c35b86bd086234a46a94239814a101418c8846820f34bc1c68399078210d46a240ef845a041c68880ef1ffa353c030823905d6346c1698d2f014e341469c8b03069e40d4133838d0732351421a907aa06b01845818239005a206c47688330c6e096c3438d530d7a23046a290350042403281ac22d014e341410f837907960b04051900c960708e4016881b11da20cc116826304be1a1c1cc8b029ffb1a0c14d903e847334bc11680a71a0a09a4143903504c503be0838d1104720bac68d822d19ca03bc18c831d1a8a354c1cc868720fa099c134834d00ce1c0c28787b10b9e131c69c8d2f08820ddc6a88feb8f4e35263cb8bc486ef0b4c697802d103e239c42f844120ba100a077c2eb1a3602940838d1104720b4c11680a71a0a087c69c8377108e0e64016881b11da20cc3f682bf05761af41e58d530d0e1c0c83e826709e20d3402780ef03b210c2016c0a71a0a087c016484785a6029c682821f1a8a0f3c15d883711ce207c119865905f235421bbcd2f014e341469c81071a2208e41758d1b05a608b410f8269050e353c341907d1a8a10d41e782bb106e20cc47388ed103e21741bb83fd00720be46a48d5108b219943cd90430c91041e1758d1b05a634bc0538d0504da211c0838ce5106b015418a821f106a094c30e86230466417c83f4835843e209c41488ed11de206c41a82330c3e41fa423c0a71a0a09b4169821f1a8a0e4469c906511da206c016c233108e08c432c8d55005a3542083cfeb19e604ac0f581070439218646b88608e0b052411680a71a0a0de4382870b1aaa34e432e8ffd108d41ee10f86530eca08cc1e1881d11de214211cc2eb1a360b4c69780a71a0a087c35b82f91aa234e432c82391a2209b4119881b11da209c41982571a8a21146a9907f19ca048483d8cf2a0ff029418a82bea0f707ac37f8104908b0c5c33d8844a0ab19ec37d42578722095a11ccd2f014e341469c82f91aa2196435b863505d6346c169821f20f608e4119800304d241f46a28435079e4154160507d845a0e64130507b9a721adc16980a71a0a087c40d88ed106641ec16083cb20e941ee40f88e710be34bc69c82f91aa218d4169822d014a339403082670732351421a9079879e41de3cb83fca0eb1adc0538d05043e0b041e78d45073233a21bbc2d31a5e029c682821f047208c4329826d1a9e0ddc68850738bde15ba838c5bb0d561dd236ec7970db941be10f826d06420942836c0b3059941ae33490698c021e92833c5f90f494196413883304ad418e007900da01a03fa830c12106b5417e805881a90ef229c43b505d8f1e1bac33487951aa9416e819881aa0b3087c11c50538c021782276c4e309da1782825c4e10bc1411e33c8698a08b0b6c1738d1b1aa202b4362901aa0830bac828425786260f3c15e82bb0c46001c12b501b85d60b3a804c48500553ff641088d711c61e5438e4f9b88aa15742324f67857a20dc473881f046534a638181d909e203ba674c22d0c6a18f4133801b06f12c0e6a98d4511831af47b348b9903a40f41a14479845a11e21ffc22d07fe11e600c802104ce18dc1bc43ff845a11e4133801b00c20de4672863d06060ffa23cc6350d0e0b446a983051a3500b633480a71a0a00b401c80351a9233a422c856908f1211e10f865d04651f4e3cd8f7a8f9f1ae436c47799066209c15e82bb0c46001c129470d903e239c42f83fa87ff0b4468d439f8cc61ac21bbc6830452029c682821f183208e4118864b0cba197c1348d551a921abc358876b09420e7c03282648573012c7cd40a7814e08ec3868d2f2036346c1ff8d2306ee0ae418087cf1a8a40ac69c843f108d0dde69c83ff1a4634bc21f83770e1a188c30f80a7052e353c697900904d20ffc691834310821f4c3b288c10d291c360538377052e353c7fe86771aa634e45818d2906fa3514386839907961f3c45c47718ee216143bc4ffd9a72029c1bb82971a9e34bc804826907fe348c21f8b0306fa355432787631a5235141cc87cf1f670d0c34a8b019082239c460470d86ee0e643e780a71a5e0a5c6a78d550ec6402411386871602099c00d83790e1a1dc23e7c3772036346c1ff8d23044e1f3a694d01b1a360ffc6918301203e22e2581c3ff1a4634bc21f901b1a3634a41e888b90602211c6a248b9814e0ffc6918d2f087e406c68d8223201209a415e88b9106524be35f86ec908f029c120823f06ee406c68d900907fe) (q (ReplayFast.packedGroup 6 0x2192435c8b110d52c0e2db82c295f70db41d34af981e2031c0154aad82ca075a555c16703ad225e214818b1edd0b0e10a889682c710ac161415b82c6056c0154aa98bea3ea2471c481098122e6303840b036e077244bc5f50c2d21f644b88f110f921962b18199112e23c440348478f121d34422c4210f6d20ce44b88f11021209e33e87b4903f060c0d447e18aa21cdc7cb86488e631c9439886488f9b22c440b47218be6185a386c80f11e621a2382c5b10ee51b762d2860e846b00e411a46758b5e17ec2b644698bee11a42b64439877a16ac0cd441b815a3f7a1f0c07b104e23b43f143018d161a242ca42c38f12095e3ac87b6820f193c3af869481df198435740a38cc21bba016c0a7058634441f0802d103623b441988271a5e341410f80ef1a36028c6a282571a71028e1618d1107c200b440d88ed1a5e029c68280a31a4609fc0778d1b020e354c1538fb1123e2aa4413822d043e0bf435f830104a619d433c8d4f0f66198432486af0d621c2c2dd877286030c046728d2f014e34140518d2304fe0b0c1f080ef1f6200b422280a9103a23bc41f83410216013c80643ff808600aa077c30119ca0b0c68880ef07c200b440d88ed11aa028c691822d01660b447c086b71aa60c36185905486030b0c68880ef07c200b440d88ed104e34bc0538d050146348c13f822d043e0c2441a80551a36094c33d8d53015a3e02161c0ef07c200b441088d711c6206c47688330146348c697822d014e341410f82c31a8a0e641ff8ce908f20c041688ce51a3602941bb82bf1aa6187c31386bb0d0e354413382610036019c158870306f21984287870b098e3554375878f0fc10c0603082390562097a161cd39061a346c0518d2301de0c041c683ff07c200b440d88ed106608b40538d05043e0f3c16182bb0562029411c8ce487c3028c69180a71a0a0b8469c43df8d8a02b417982ce8603028c691830d1a360c046978439014e341416a802d103623b4432901f08350c3669780a31a4610e418680ad01de34bc0538d050146348c13f822d05920b4c45c802c864b40f440e430d81de028c691822d061e0c3481d40ef9a5e029c68280a31a460f2c0778d45087234e4170870d00590af61c8867b20dd08e63418720805b34bc0538d050146348c13f802c81df0f2c69780a71a0a028c691827f043e0f741f083df1a360b54016881b11da20cc0778d53060a1af415e40ef9a5e029c6828d390146348c68d82d5087e09fc016881f11ce217c1fe881b11da20cc60c80ef0d6e1aec6a884ed20b903be0518d23014e341468d82d5045a087c16082bd014a3ec481587cc816f02dc2f040a3845a211405188471a71028e11680ef108a414468d8d390146048419280ef1fd9028e0518d5115f22114016881b11da20cc19280ef045a029c682821f19ca029441a8d11073241d41bb8d530d0e099c381801b00ce0de4287862f09c61bba051caf9005a206c4768833064a08b40538d05043e1aec11c8019014602a455682be847303bc36e832515f61aec57c8845005a206c4768833064a08b40538d05043e029441a82bf1a220c741cc82391aa6353c343826700361c1236ec6bb014e341432c8af9005a207c47388cd0db9211657c832501de029c682821f07960f7468d8d3905b600b440d881f11da239c41988cd108a354432c86bb0582028c0528ce515561b7626886dc908b0c941ee8d1b014e341469c82db07962be4016881b11da20cc1ef83e101de087c60c84ed108a0aec05180a515f72aac6724af9864a34bc0538d0504da0a1c68882391a9d211660c832507c20f7c27683dd1a3603bc1168845003202a4556cce5063a0c546a98d110d0e0e6413348459556339418e88450d7e354a555c12120c6036a422c6f120d61bba3bcc6690f490c9619280a71a0a34e416d8d1b064a03bc11680a71a0a02b469c82e7209d0c96422836d064a10cc42283cb155609a43bc4aab864a10cc42283cb15f21de669c870d005910d62dd8594864b35140778d2f045a029c68283250ef234e421a8b07155a0e445554af99a5e08b40538d0504da2aae14390371a211de61b68844864b21141e58d4501de08b40538d05043e09a41928d1b155634447f08d290ef12aae134829b014e34146a78653064a346c42280ef06da0f2c6a2822d014e341410f8aab04ce1a1c6a986bd06363d9a555cd451a5e0184672831915f610d469c4325908a35140778d2f045a0f9c69c843506da2c1c1c88d1115f623046a987bd064a1a2458148c18d0e1b2c7fc8266908b35144228d3904d208b4423802d103623b44198d2f086a029c55582ad1a9e03bc68290431aa234d468d83cf11822be46a983190d0e33940308267071a41ea821c269045a211c016881f11ce217c6978435208641e468d504381de08b416582c90d9602cc6a98ce5064a2bfa81ac6c109d934d636282ca955709a414d8d111a7208b40778fe11a5e0e440538d05043e211c016881b11da209c83282511a3619ec6a986cb059521166a280ef1a5e08b40538d05155609b414388451a22353c68d8ffd19ca0c6469c8847079e2be2555cd4501de08b469a8d1b1a72211c1e78aaa9a6b03bc11690509a5323b440d802c908b03bc697822d014e21146824b038e423392422c26d0596344431a8844908f029c8228d04908b0b2400c82628473) (ReplayFast.packedGroup 6 0x17cc30c51098b6e186a883c5f50c3144167b283250695440e26284f6a203172427b50ff830a053287ec68704cd43ee7cb8702a1f315c480c838aa1ef1df43dc50e7805a029c1c250918be6424283fc66508e9408612c9020a0f717bc2d68612a0eb1df43da44f5898a13d2831c37b052e0ea2826c36d074540e62c78776a0631994238501b8bde185a807c3b320c5400e01e80410ad93fbe0c68fd180ba1652237c46f0ad53ef62c784b89f57061c0154f9989ae13d444488828fc31c9c3f04d358c0a439a60cc6bf0ddd2866143907a91eb02bc7de48f38452400a0d7c22b035d23c62d28c1891df01147cc48ed8672403a475c60320e908d632f823491d308ac81c48e7845641323e7c64d0f9d237e1158d3491b708ac80d48d9844241fa460c22b11810eee1dd8a1891af0cdc7d548d5844a3fba465c27d1fa1231e111903083bf181c0ef424f8442093a1b4c22506d10d9e112836686d708941b54365844a0d92129c22104a509461108250857f088c15f42bb84460aea160c2230581118e22a846288cb11542324233843e08ca27bc60509ed158e2a785628abf153c2af41e38c0e078a0edc60703b5078630381e089fb181427e44fb8c0a13ea27ac60509e913e630284f8846f087c11b4231843e08c23e8c8e70fa11ffe47387fe8fcf239c3f3485391ce214a44fc8ef113d22de47788de90e323bc43847fd91de1ff240ec8ef103922d647788ca910f236c44347f791b61fda3ecc8eb0fb1227647588e8910b23c444e486791e222122e5c8f30b9511fe433847e914f219c47a48a590ce2362451c867118d21e643388788fdf229c3f747e9914e1fa242ac8d710a9200646b88008c5323b431447cb91da1f2a450c8ed11a91fb647687ec8c5322d4314489f916e18a22e5c8a30b95227645285ca8aff227c2bf487b914215fa3ecc89d0afd11fe43d847e801b1f6400647d18fa2003287ac67904ab088412a50f382f6077630381dca1e31694307c6030c1d43be0dc81fb02fe07ca861c5bf218519d62a8867488cf00dc2334239845208e21bbc22306ed41b6115906ca07f08a481f441b8456106a7ddc22b1f753e8e1158fa29f0308ac7c0447188b211c223bc45908ed1c462aa8710829b155c0a64247844e091a132c22904c9099e1148266859308ac16442638452098a130c22904c1097e114825e8ae315442b8456d8aa215b2267c45d099d11ce22c847288eb116423a42d184560b42165c22b05950b3e11582ce859b08ac1664d05814e34121bcc22d06f12c1e0ff8b06a1db1df485549938ea6264a1efc22b07bd3ff61148ffc9fc708ac7f14ffb85d23fea7c2c5b51f0943ae015815b02fa069a874c74d0eed15be2d885fb0aa205c42b750e783b6172427b50e5890214dc260456f8e7615ba831c1790dbb1694301819b20c61b72871c6011ff31cd47fc50e18076025a86fc13d013d43760bc8396904f1d5c41350db8efa095a853c5fb0aa205c485350d9a11a057c0b690d7817600aa86ac4810b29434e42c8810894b12942ca40f58aba327a078c0f101ea00aa868c5f10a6213ba867c60702ee0772866c7350ee5432e03b8f7ca19320240cd50c78f021dfc32450c58bbe1ea243fc8eb10fd21ae32487310e961dba40bc81710d6111a424c8e71091430e3a88776a1831d642184257885e095a065c0cb005515862a78560a17f1afc84a50bd8d222c6285dc74d0ee542c61c290b1070d42e6409884d072d1f5600688a70fa942de0bb8198a16b01c40cd50b38a9e053c2b150b18092091a7b5c60708323daa436c11b0ff321b43fc4195832a20243fa488991e62222857c7830e6a1e92807c33f13510676115900e832b06742bb819488d3154423450ad8b0e164c3b950ab8e9a1eda854c5fd0f4d20ee125839682e7236c41d416b8aa205aa0b0c17302c10e9626385e087470e8c2c983a4a14f1cfc2b750a5831610bc7b650a3830605940d450a18a0a0412045c08b00fe00aa84fc77d213b1d6421287b69feb15447fa485991e2216284dc54f08c2157a84cc03b01b5212e479884aa12f16e430b4aab8bf62aaa84ac7530eae1922691c1ff1a45424e3d287a70d7e19a43774d239a46109c2c987b69fe715447f950918b6a184a847c165211b18040eb488f91b6223a845c77d0f6d4226039819aa0cf1cfc8335087898e14327b7c42d1edd05ae0b5856e960f06e458350858aaa1782841cf69005542063bf87a4a0fb1d443b9507980e6065a83ac5a10a56183a839c55120e520664368818a0df177c3d2506590260e54426c8eb1099418e456880991d6202282fc74f0e9619220b0c1610055417630087830f49415621381f30bbe1eda827c179082a413a828c1ff1a45306630181b70c1e22a44798177082e3062691c4271ed9203e691880ea09f169430181b71fda0772822c7870f0a19224c9c5551325410e18e8f04a07b1e2421687bca07715442fb856ea06f15442b7502b8cc21bb22b5c5510ad5407e1098616a01b1afc0514ff98efa1e927f6c3eb03313f860bb88b8814312142ca409f813e003c0504fdf8efa3ec62f987a49ecf19f46aac6610d61126e039849a9aa71ca439c86489a9f18043d34d2f86da0fb2694c5bf0351348e47988a89833203c0ee4b078846062c0f946b583121ad20e1c1c301e207c2458c20f0bea075a432c59f0a9e)))) (q (q (ReplayFast.packedGroup 6 0x7de33082aa81e303c491181f703ea06247ce5239a12a1eea91bc0a902052be60dc86b524462be40fa51f58a5647d2422c789108948d634b923391462092918c1b90bfe075a917c5db09dd48b60e281f4a457122407b850ea43f0d4c90f52298daa3892913d0d307b1435e06390d6a44b07fc91250ffa35e118a0e0c1c121fd48963009220a44706147b652218372075a90fc21108a13dce35f8f72a43b17f437487a6a4371a5c03d92198fd2231290bc5050a91485626284f8a227062488952098be24822909d15d0c2e48462c2858720a945762e985d1084e4574907c4270f6d483601d9148893321fc3af8498a41716d42a0861a8aff181423e857ea41314fc30c52078b5601cc89652058c7a1bba901c0e70c07180c0f15201837e075a26ec5e908c213728ffc5eb10c947f63c387bca3f70b5417182e11db147e616d82dd1e0547de0a3818ea3e7168c8f94fed82ee3fb486751f580e61b728f9c59d0b562922251c4b1094616525fac6810cfe1652526ca4d0b4a2fd28f8c86709b5477633191dca3df05e40cc456188c215828f6c7830f4e47ac1f844d988c2136215dc0a506060aea8f5c2f30339130e261883e88db06fc8db416f88da05bc33a51e9901e47828f3c4c501ce450a8f2c68304cd478e0088098a237166c88d51df816600aa473c0b311cd477633087a2a1931aac2a650b58d960b32811c6c52045046e58a82150235180e8a084fa82372c5408d909f0c052c8e0358b1f84920aba58bc3bf21692c4605682cc961b016c8704b0b8c0242ba301ca07164a180c5904a038a5223c2301d0e314062c148df86010efa1e9c334821103fe1cb453381770bc6153c30189a9126224cc5878b2716262bfc3a3916d11e2204c28b85290a461f6458d8b1d08f6131c8d5850c960b46fc300877d0f4e19a40df84211f0e0fbc84586bf0456162c84a8afd88ba178257bc06b0979269e33887428237046c5928b290f7e2c9a08dca07162a07fc5018af7084a2c14533884702362c8c58f89a7162e2c442f3852b15f9046e10889a9164a046c2958b188237046c8f04b098e721dc208dc8b30ff22c64039811a960b16ec498893323a12bde58a81ff2192299c58a884715ee2c8c58f89a7162e2c2c58885e723ba45b257bcb15108e08444d491df161a2c2458285e30a562bda8f0c5e30c1d477e58a884716262ca45928b1922da17ac8eecfb7115223aa864c21103fe280c4d48a67161e05dc2dd88470e9a1ddc58986ab22da2abc4098071076643228edc6a1218d47663538770a3af038408c51d588c23cfa08dc11b08992bde4788af6a3a73edc8b651d18ea242ec21287770f6e1eec39c91cf8cfa41128e6c59303f1472e3db87bb21761ddc3c38785225f19f4331864886df0e1c1c5836f047e44ba8e4c5e311e1471e20c91c581c207828e1d0450f692bee2c38585083a2bea8e0c41703bd34be20e81bf0f0634ba354c6a30d52192285fd1bf0efa18043d38669211642fc3dc51bf8efa41a28dec66923771afc3244afd91e22bf281ac7590e0240d28dcc36d236f1e241f6516981c645a427c51b58d561dda8d9c5ff0bc140d621290450f6d28164398462899313242ff84ef039a40d2501ca051406169458f4a058b3e166450251b180e2403a8d7c879104946b603885e7201d269e10889a6a3571c0437f8648a3531ed43db86f7080a46a427d48878076457a26ec55f110e137226cc5e909b2221c2af45cb8ef6172a8d4c8911032077a8b8d17103b5469e7db81dea34b19bc23851a38f121ef28d0c4810a1945fe042818122fd467e3a58710a33b011c239519b8b2606a28ccc047232f19bc23b44f588fa13d28cac0f70055464e0308266a18b431484651918bfe3e4c0eb518f901e183a8c6c08f0349070e0bf81c30d6a056a8c5c77d23131d343da5187811e06b28c2c5830b2206aa8c1c6a70c9146062308f5ca2ff16fc0d5517d8ce6305a8bdc5290c1d45e606180fe9f8b0e0c7e2838aa2ef223c4575173a2e6158a8bac56122e71a74455860ea2e315f427b516f808e305a8b6c415036e43ca875c18121d545ae2c585e0a2d317240ed51678902152280dc5ad2035459602d82a8a2c7011c23a4d35901234d28b0c0fd0959457e05480daa2bb164c0f9515b8b7643a224ec47d01c634d443f849ca2b316d430b513b899244ea8abc25b0eb61a328aac77d0f4d454e0208098a2a3117c03584bea29f1aac3538474a29b06fc3c1913ea2971cd43b8514980ae02628a3c42d228b1e243db5119837e1e2488c51438f6e1ed420286f703c213e48a0c88f1029028602f80a0a27f1e9c3d285e10cd21b0c37750b389d2036a3aac71321650dc63aa83710e2144f67b480da8aff15fc440849ca21f22d445f487d893e21f42af4187830e443a69ac813111a34d2890c5f5224144ee84a87b4a27300ec06d8019013144de2d790a6a26b3e5c28484cea26712042875131a18e1e92897c0c3005544ae2d7912aa25b05e41db819aa2570744234512980e6045244fc695113e22fa08dc32b0235449e0208472a24b19a43765123899217827d5c18d1f5544862db8612a23f22a47db81daa23b024c2dd86ab21c9446e230856109ae221e4438898a2331ed427f85e0a22f05c43a151158b6e407e2fa901ea227061401551118b0e12b2887c36f029944363378474a217) (ReplayFast.packedGroup 6 0x18b412352ada53208da955c0ad05914aa60228246a54f04ac08252a58d060982951c1b7219d4a8633382a3253f00fc123529d90461fa403c529b8ffa1f9294cc7e910454a5e31a86eea52b0a941af529389e62752948c4b501354a3e3108368a51b016c132528b8d760afa944c68704c12d06030825e93572d0407189aaa50f1ae436d528580b6098a941c05b04bd4a0602d927f8d06098a93ec05100f549ee82d91e0a4f3197493bc7070e3949d642e8795080149ce02990bea4e3016c3438262a4df0e44128526b80a60952934c1330a91497e35e82bea4bb194c33b92350465491633b8696a3c3015419190bea393016c01550bf8cf6094a738c0a51ce12b862918ae093ff064c4ff50bd915241662cc91e0a04f17948c74ac7871e2b1a7b9c2531e531a5c78bc8a3106139be05283031cde0d02789c687207d3b7e2df87769d8b16ec2df809c833f067c8fb4e9580623d92749c06700c2143a742cfe90db539c635e8305068a39be26182be9cb30c241a2902704a5395e23e851f09ed0e862c987b50f6e1a1c1d082669c7f38fc5e4851f17b138fe28d8525179d38de35f86ea9c6b143428a81290a99348e2d885f90e6615aa685c4af0cca010423b44dd8b36137267cc6610cd21dba4a1c0ad05a124de0208665095e11d2492c6c50cda0bc437741c98c0207221e7c1670ad9072e3be906683931df40e490bf08ba422c2c589370bc107263be81c90396342c00a802301b6180427587a683970f3c845875721da0d3492a81ca879f07241158227002a18cc3be82fd20ce20320e4c227045218cc0e4908b0eae163c2c290ed19f2342c1a88451025e04dc25d86ad05560f3c4a189249a171904319877d0c021e9c06786ee99f3422c3ab90ed1a1649549338015004633e406d4d0b8396499c32086330efa33e43778d4e99f31df42fe87a72116162c2768937839a113a0e5c1c9045608b41f482270452249467c8e3f1cae396471b8313039624da67cc3cf045208b413882871d250f3e115822d07d208a474a8f131e2e3b141e78313126d252e2c7858512952536335866f0f45252e25f84b9027a15224a1c943050609dc1478cf89287250c14482711a15250e71a8cfc925717f437287a690bf2abc85e8b2687af143c38143cd871605241bc41cb9cb20f3c71f41c9a0b21df43dc8d010d7e07241158b05059e009485f41c986c20fa40e48957039646fa1c9c1210272143a0e5c36107d21df43dc908b1a021afc0e4873d12aa42520e4c77d0f72340435f81c920b2422c84f83cb072649b4691924503950e4e3188633217d072e42f8e85079a3a0a0e4c77d1a9e416484587570b161df43dc90ed0d7e07248ee86ad01de49b437785fd089e11341a98703098e3e2c0f285e083931df43dc86bf03960e4c82c836121161d5c3a990ed213e24ac8e481c90dde0fa44a183d7079a49747638765129625347b94943928625147b9492ba11641643be87b90d7e49a40e5839306c2427c0e483e9125649745b5492b87262dac1eb83cd1c8609c4561436b84e209dc72841cb889a072c680836b0efa1ee435f905906c2422c3ab858b21da427c0e4892b249e49b43778e710bfa0d4c2278703098e178473786ad1f1607960f2892c9cdf0d841f4925d1e520e3c5b5492ba3ba19b4737436b8efa1ee435f905906c21e3c219844d039224ac8ee866d0cd60dac76f492ba1161df43dc86bf24da0d841f490590eae1d4c2c590ed08661bbc2fe87a50e7e24ac92e80ef0d5a0d4c22787030236131c7c582050bc224b605880fe925724ac4968f729ce349541238e6f9dbe39c416d8f389a4708ac365925f059d34063be8d4e83971df46a7877d0f720d8482c844d0d7e072493583e90d1e422c3ab85850e06072c1a992691cc239141e88131027243946808e6f092e2e5a0e5d08b0eae1df43dc844d0d7e1c0c1b090590b0a0d6422791c90dde17f492c820d21161df43dc86bf20b20d8422781c907d2348c0e551c984821cf41c241cb8eae1afc38183610ea6163c2c585850efa46fc30090a70e7a1bbc93684c70bc2072c0de838301fe089c28791ab0a2e25e448d89731216255c8e4893c83930724929526d803a007c84a526b845e1df43dc86bf20b20d8484587570b161c0c1c18385089e1cf43cf86ef098e072c2f052698cda493c12352658cda091a82cc77d0c0249943d3436b86d639c242fc3d107ae3a821b5cf391eb2197c1e883fd06d6217c42e8fe72016416400182c086d7189c30f83d107fa217c7f3884920b200141b55267869a1132932c2f90899498e1e88aca8daf193436b526192f225a4292896ca4bf009484a51738b3245ca92ed25d07ae0f3476b525d9e720f4476f525b8ff222ca0f9c20503e547a62cc91e8a4b314c4309525785a644f292ad1dd0d5d494e36582caa4a30234042802a9c6b09f471a4027804e00a484a524f802a005c84a51938d0e464a926c98f0a52290a925c4f90b23170c30741858f721eec3ab904481f716440c2818901f6143a2e3c5c70fb103f607e80fb81f600aa924c6390c7e1c0a923c62d0e05491613387570d0e1ef2921c2b51db1490620286f71f0d47c68f888aa83930fa41f681c9059948fe40a888f1026181c071847d0fb2171c27b523d9ee21e9a266c4cd005511a62d78468a47705340154f9d884e1142078d22301e1)) (q (ReplayFast.packedGroup 6 0x3eaa9f5d1ab0f6915e63038578a7d31d643da4579898a038c28e914103b615e44428810a7cf14d43094fc79f8e06ba9f2c6610d594f8e262932aa7c32d6c1998aea8fab1f5441753df819a106a9eec09309814f6e4478898a7b3099c24386870a294f5e31886390d5d4e7e315939ea7ab18cc31d86aca7a718c431c86aca7a32fd435653cf854e08e415853cd8c6618ec35753cb81524f1a9e4c29f20394f1e02b80fea78b059c1e7820d034a0254020933ca7870d4c9dc53c1869a114a9dfc04d22f94ef636282d09a633cbc8938d30a777253423853b9842a114a9dbc82724a9436600c81bd21b14ed631686350d5d4ece25a86b2a763024c157538d84760e2a1e6c3cd07093fd605480fe8ae317ec2b88ff5271a458a9d7c6330c821bba9d6d16501120ac29d5c25f04c2019418053a98b5a41cc88692c2a74f073c2f053a581720b42902c62f24094e8e15882a70d063de29b3c42126ce185a83fc4a920fd4e860df878907dd4e7e31a86eaa73b16142c383a6890b121404484bea737015c04b4cf799ee386a9ccc2fb0de14e5e316863d0e85370e2ce85ab149533de6e1819319ed4e561759194a2df19bc8b7439b873a0e6c2ca53938eb21eea9c8c2f90de13f8e7f180ad0bc24e3e3c382cea71b19a43358570a71718bc31e86eaa71313148a145cb8c0e172a9c3c48509812c8e3478b22a32b02b406d40f381e64652162c2c507dd4e1628e9142a6ab17ec7fa9354a7073edc8dc53818bf6178226ec71709b94dfe2108f86a2cb45941584b77882e4a8a4dbcb7700e626da9becfab21a94dee212844ca2cb459404c41878376061a9bcc421089d4d069a08eeca6ef03841988116a6eb176c3da537380d61b729b8c6d509b547160bb91c4a6df146c5db536d88be1a3c57b414783723db40fa80a9028d4dae4a389490055459e25f916709794da689b880d09794d9e2c29144a6cb08340b281a4889716f401d844b075604c49b1c29926c3016c04d486d916614a4436535f8a221454240854ca3fb19a471b91fd0dd541968dc841920c94d763c48fc707dd4d6e4d2807315b14d661fb8a28a1f340dc2d790f8a6af46ac8d150b5884206fc3c483ef041a05948cd844b015a468c17590b4a6ab40642b853538f4e0be42295351844e0e0a9a7c52513994c5e2d99316a69b03840ef534b9f2643621edc2b507b54d26120838aa68f1b4c38987a8a68b003c00880fea62723b419e8aaea283131407181db228213da21cc40b02ee4a8c1f58438a14f17d42d693129d7f16b48534d879caa471c75f4d6f9b5635bc16d8d86a68708ec15353419d9a1d8c778533f88b6154c2ca40c98aa217e43be8f68817b02f4064802aa67b0f3c2d9910d262d43ae2c390eaa67716042c681a8a33716148cd5339845a08a41d453379dfa3c1c2ae8dcca66b12140345333898212ec3328c16a663015c01d809aa65f06ec11683790c863e4a996cc2b0b294cae2a785e91109172e0db85caa6530e2c1c1870b06f14c9e0c08087034d2ab60df8aaca62f059c7f943ffa11a057c1ff51338a6e44ca2b0c5e90ac1051e0c4814700554976141925c962f16ac58b41c383fa070a05ac5cf01694a562d59316a3f304fc94a51738bc645ca8e3c2d523f129368f98a4ca37305ec8e3512d885646e223fc5ab2259115e22b847e9f7f17d47df45698cde15a2586c29916194c9633e80eea4b317c492c41f382fe07ca1d0c0650741067e02c819ea64702cc16442358b6e42ea10fc21f046941061159040a6430bb446f51758b32178c8ba52c98bea4c62961c5ad2591484e10792c28413082490946b583fa1ad24c9c3751325133628985110912133298fc1b903f6075a98ec21920354c6e2a885fb226b178405ac0b522694c661098fae9f3313147cc53178e8e0edc3b4531588b217ec989c1710ad94c462a9845b0b7e1d342ca530f8e6a1e8a7bbc77d1eed3c367758f0d05ae3d227bbcf771a9d4c360c98e16a61708440b281a50262114a984c21106a6114a980c21126014c1e4c5930592da1b5449951b7837e10848db43cf8bf60f3a868c45908ba4342981c45908ba17c429f84eea6030d4422952ff8e9a3b7a862c60102e21cfc86252fd853e091a7bbc63f0c623dda97dc5df0f4d4be622c845b0b7a12fa97bc3e30bc14bd64a182fca5c31d6497052dd8c0211742a992dca5e73bf46d283031da50f3e2d983cea5e31df422e85530c024bbe0dc85e0a0a71df422e85530362414a8f8c5e50a3613148f89058a5db116422d80910b7a12ea975c51923a942c615090b0a5d30a8480852e7884a113a972c5fb0ad94b8e2df855308b61d44970c1830b2947a68f481dca5bf180496ec783037e178296dd1eb07e14b6611d834d05614b5e39a9068a5ab05fc2ca52d38e6a4b462df90baa59f211c212837891b702b446d52cd9f3e0fb2965ce370dd61b043da52c98bde15b22b4c56908ed460e3509182a58f19f43638648a58b16dc3a691caa58717d484b52c1801e006406d480d808e19ac4064acf95a62b3c38b8ad4927f24fc4a08648a57f1a0c1498667048e003c13152bd8d9641b254bc0e5152d47ae05691eaa57708b411583f0a5731c4432446d18da2192272cc0551cb1232e11088ca961b04c458652b780b6025a95ac63505994ace9198694a56308ac167863f005549960229264a55f) (q (ReplayFast.packedGroup 6 0x168c4b885170a52182c2958745249a2d3c5cc8b790b862f2495180e1036e5094409806b113a4a5434793688e8b1ba43a280dd01c21f667c58b4c8e8b07643ec8b6b167a2e5c3a291b88fb3237c0ec81510e8a1f6451e4745902a05cc408869d1f1612043a2855f08be030c0e684ed278e160425d4971801a427c582820d0b4628240708971163e2dac5cc902723712c7e0e48405213e168c0a88fb71152183c82c85e503962f6a504c1c9080a2c145088b3d02ee06dc8f481cb16ad25c600681c9080a427c582820d12e205440f08177145125c600681c9160a1df430087a70dd2237c2248405213e01b410687c5102620547db88090fee05cc45490590e8a28244b88b6b240e2e5a504c1cb149525c63ec807308fe0464587833116651f665ba8b4d16320edc19882b51d651d16263852f225646845cf8b5702361bdca2a406d841a00342b885a3160a427c8df81c90e261014224806d131e26c44ea89bf136a05dc95183b701ce06dc3a38813284a3dac44e884d00d6269458f929480db07642b8800d03920414224909f160a08342d1806d0a462e745238b7b16a206dc1db80e1284a044c6c4406d83b215c400681c9020a11243be86010f4e427c582820d0b4601b43748027148e2dec5a88b1d076e4db2013c77d0c021e9c071806f0b1613b43be86010f4e1b848df8669004e49b492781c9080a427c0d881bd26d605ec8f481cb12e625c484a406d83b20414304854900da2e745238bd916a21794478406d8efa168c071806f186236743a987570b8601b40d881b720a644fc4aa8f708b872de41db8a428b2320547db888f1152164427b4457a70622a21b7c41728a90c9e20b82b783be0c9c0b9881482a306dc8b692a303be0384504406f8f6a1edc37b8405289e077c2e285c90c1e45dc27c406d8a46179430788a91f6e22248b8400d8ae21f143df8bc513c6083452c8177001a2ea4422842102c61d142368b8706c20edc8328b62801b1efc3e28bc5041a29642b889e30b460adc7db88a9001a2f8c2f2917a801b1efc3e28bc5041a29642b889e3036e170c5f882b7102620240bb85a3001a01b40378bd717f601cc0a842b7a546105c5b141519316261c58b847f032e2bcc5c3814f0eb210943dd902106de1d0481a406f8bc623c45b1406d836e44ac5fd944d16c500363df857113c61f145e2820d14b206dc2e18bf1098e05dc4c2898903b2145c2958bd71f16468489580dd0dee2fec0ed8b631026202458b8af3001a2e1c3ac8425204245e2006c177036e076c40a81731026213440484170a9e14ac2d186070e8e0edc23f87d9209e0e5c036806f02260544126832708ae0adc00645c382ee1efc2d1852301c6076c40a8fb7111e22a482c860f17f6170c2f28e5717c611a45eb545b8c923e7c84252418a46038c920944f1152076ca2cc5c50c1d49060718fb7111207849209168a8af1d6421287baa2e313140719170a8ab0cc415a832688d305c4234545381c651460ed944f902a3edc44788a92495513620b91e8a89711ac277536d81c20cc46c451c181c247022b8c7bf0ae208443e28bc48ae308443e28571289d1da621887b88ae313442b8877d09a21804a25821104161f145de90690f4e1c4c39e86d30ed206fc09b80cd23e244fc3778bb70b12175435f850c8ed31f145b7874714620edc0bb8bbd0b46511c5c78811102606dc20a869d113a2024a2691e9281a1da40cd8bad0a2e4db2a25c21128961f14a27c0cf176515c639f81710ae21e8aa25c2110f8a1efc5e281630eb2084410587c50efa1ed4834872d0e7a512c518544d8bca168c292860f115222ac7db869d281e28bc9518b8ca89717944b0895f171e2d1c8d5936f11e1420e2c68181210551265fa86aea88f2dbc8b68b8e9f1b4f547c654458cd6305aa21c1bf2575510616e8dfc8f43209c9f28f790f414fe606793f88ad3012c2b4543f94220cbc5034b1f8d1e2c7c1cb543d914a20c281bc56d221a40daa1dcf750f5150e640792a2a86f01dc21c518d82ca4632a1ac17b081e0782a19c81d046d50c6170925ca85f1c842c2908aa85b09d4939534b818e4d2a99ac25926690fa6116822b07d143164a68c16a173033c0b8873f0ae24312132c06104c920ee0bd841910753dae0bd84191ed6092c85c542b912220640ed54298c6a1bb2a13cb970a3e2e72a12c1771efa076aa11c057005550860bb817b1441507e018823682d32d8c19b89e2811b02340b481a4a83b139c8ce52af808a02b417792af05992d4e7e0811893672d4c07189b2a83717fc5565313866e0462476c8ed26262692a0ccf69099d505e03080fea7b711849ed84f58a3213d27f6c3bd1fd9475e19b91d6a34f469c4345415947a291c290898ea82722248b451038a36440aa08c40f16d54f6e9ed940ca81f1184a06c59d0bd2157a9aed35d0bc1502e6588c91022230aaa04c33f15d5501e1779194a80b19ac23854038efa10c43db4a0d81c22832a00c73d0e5a1922506c0e314194ffe41386aca7f303349fc53e78b6a4f9a9aec78926ba0fbc9fec6cf099d4fee19b81168af7038c26285ed0c0e06dc205877b03be15e4408857b11094fe682e87890bea1e9c33486ef229a1afc9fbc58b0f694fd63158702a0e716b483953f3998a327c1728cd4a7e316d424085350975402622d9008a7df1fc408b53ed8182) (ReplayFast.packedGroup 6 0x74423487b5210e1e143c3858308df460c3bb446981c21bdc37f870106de354c9c6811a832f03840ec874d098e042ca2684330bfe1edc3dd87850dee46ac1b7819703b7036408d406d83b2042c3048191043a009c037874d098e05dc2ff81db036e01b42028425254647a47db88a921e2179c23487b50bae2fec2d881970eee2cbc34085150a1a16c43bb8bf528ca017c8fb446983b601b420292a31f6e22a487885e7102a05cc0bb81b723d218240ec810b03220874013806f086617fc37b86ff0e0211bc317819701b211a408d872781c20dba237cbfb1316261c39391aa80db0644013806f0e9a17fc3db87bb0e0201b487890590bce2cbc0cb8bfa88d324fc0cb8b5880db064403780270c120764085821d03b616943a288a9115a3edc4048b7700d9065e39b846880db1d343dd87010f6e1e1c0bb819102162d34036893d127601cc81a8197029e354c22680d926920d620edc1d9021618240c8821d0b4a1d140ed84251fee11bc3074ff78bce2ea2496c1910e8a11be4548fb700d9076e0ec810b0c12064410e802700de1d343db87bb0f0a1e1c38081da88d316c423740278322009c234877d0c120764085821d0bfe072449587a70dc2131c49687b50e021e94006872d12fe260c324492d8b0a164c2c5858f24da1ecc3d7892d0a29009e0068bef0a460644234860903b2042c10e85a5004d33a60df932e816b177405a4bfd8b3244fa2b0c59b0ac12fa608e933096fb16f49934af98d9e4e9223cc39907ba11e467482d095c718048a64ae183fa2be243ec521247d16462cd887c83b7042c3a2895712aa1924584918301b20d64226406f88d21d340ec8609021608742d2817703b6204c7db8809115216442dd806f17d210943bb86ab15c6179c8788ae128aa413a571cae328aa2df25f4c5bb0e9a1eec3db878728be1c0a037c5bb1f6e22a43a680e30a4601bc30785e70eee1a9434f8b2f930e262c822459183b63edc45484690b4a16447eb860f20b2179c2b78be88b233edc45485230b22183c2f38bd683b711a43a681770e8a2ff40db860b22da4a8c0ed840501c61eec3db8787165d3f5e2958bce965f2cbc381867d0d0e3fdc3bb4bfda5762e740bb80e303b607842e2840521e21eec45486f7282511a60bb800d285606dca2584691f1615c406e86f703b620540b98b6106de03645934469a89650ac0068fd708d2148c5f744699f6e22a4878846917f93f5e0bb8fd6a89750ac006944b28b63edc45490f10bce3012a2dc60b16c13f5e0db8fd703b5512e2958bd4a8571d140068ba68e4f16c4393874b0ee516862d085918a56038c2c852bb8a462e728bbc52b172d40e62c190388e8b00348bb820b28561d1496989e08e8b06fca158783257645dc2ff800d25ba24ac3d386e1212a1ed437b86030e8a4b4c5f750bd8a4651a485e542ba2ee082ca2d89e328b600348bb820d28da1d342df85ff037e1e2457e942b098e0e942a8855528e22fec0b18b87130e2d8c2f191ab237233e47db88a911d641645eb8517289550aea2d800d22ee0834a36874d0f1251c437b860317e113e6071942b09f151c63c49188a8b71f0ca2d9177041608344e3545b8f86516aa37c411066e0384194545b8bce00348bb820d28da1d342df85ff037e1e2457e816323122dbc5a3895f0dee46e43018fb7176e22a426386ff0e0223aca2d8bad19f214bca25546d980a1f0c5e146038f6e1014071852300de15dc2b991430b92180aa35c29b06b9164623e8590a8d3148c880546781ce01baa32c5ff09ce15b2a31c74f0eed51868c182b0a8bf1a7c3bb545d96f6039c599535181ce4d428bbc0cf28b913de8bb84f6a8bb18240ec92070439115e22b9058a40f1e2421092070f712ff62f385e317f951560389454a07716c481d54558766066aa26c01f004a116c07f850ea20322247db80e303c2077c2be9100a88f05dc0f053fb8cda08ec3775347a81a4d1c26b538381c24fea9b6c045280d4d4620881e0a69b105c5b351a38f1206fc1f78fc70836162c8d14afd8aa62bf2927c33d022d269e4d38382a48349045d64edd9eae3b7416c8f06a48314ac4e35207837e036420d83eea38308b49a8517b898e14428b8c6e90f51285e1de8a16a2d3200443a513f8bc6157a832c5570aaa0de2829c33d161d413e2918b7aa04f02547ca49d781ce275a810c14f22e5395e27484e30a1930c643888be9647074c2f04b1f81c625c2504c10d1b31061e0af818692e345a42be84fa8fb306dc0ed860b01ba1f62305c1b7238115c6263852f234101b60368b6b23722cf2036c15122da105c599400d8b461f142b8800d0c0201b44e3877d0c1606fc82e81630f4e19a45b7897117661794294860f11523edc8dc8b4692e3058c5b7817b0efa257c4b086e1212a1ed437b9241176e1d16263870128b5182e00687c500da1df42b889c70b462e3c0db860b17661794294860f11523edca2387590f6e10149a68b468c1715c43e2806d001a2e3c4e381b70efa257c4b086010f4e24ac06c86e1162a42543da87b70dee10145a380e111ae0ad415b45c380e60462036c20d001a15c4582909f237e07243898405089201b44c789b1137e26d40bb92a3036e1d1c1db88131ed62274404884d134a4a5423f8b23072d01b600681c9089210148df87130efa18043d3909f160a01b410685710f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x223c409860708fa039c2e384fca9d70cd48bc54e982fa057469454e797861efc5e2444b841a112a535cb61066e2782534c98b11db1f044c1440d867a240a19dc8ed162a2b4419d89c6881350442068a75081229a2206c407081a29aa0c0c1811fa150462059410a9cb50642f040b1816206e408054298c5650a2a0fc65d283d2cb659a8a6d082a2cb2841c17d2105538e7cb84ff099d3f1e0df83e51f8d47be2d491eea9c301cc21c54df82c63fdc92987b4886b1ac435787510869471ea6f91fb238e3ad2a6fce511cd20b647214f7d8b6217e4a5b444b8306428c9b2858508952aae038859f1efa4a8a0b7c16f1f262aaaa6ece1d0f2a384aa6dc41f08460de27a9c7651ea5536614282791c71535e752826d1cc94ede3be93b69ea71d847a942c585421ac20e3c02b038e0b12a6ac4250eb21654a69c5d70f6d164629384610b214b4676f866325a153462858104a33f19243578f9f0e520dd48cf52a783d64a9aa67c02f0c9e12542ae846518621a6243dc30b0df915fe23e85ab0afe21ec3b287ab211153363be86010372080439085810b0a161c3da913509594b360fe86b52695413636a8b2095f71074826875106da2bec83e87770e7206fc34192cca997107c0ff844ea40711f4901515d884e07fc0dc915d03ae051e0b6814687b71dec1fb83daa99308eca63d1830551448e8918648a98717d4a6154c58bea16dca61c2010c2d53061008720a97f15548d548f591ea1782a5ec17f2977059469454b58f0606fca5a54b9837213b2a5bc7a50ee21dcc33f90c6a96b13b45f354b382f20edc0cc52fb8c024beaa58c6e9261d52be3be8601295e1b843d352ef8efa180483a87b90b161d649778430a95f1df4495909520e940de2c685810355400e80190368bdf17bc80193a8a95b1ce4330877081af031406b802aa9570d0c420882b23c1415e82b88d8a9531d343dd54a78d0640fa368c5530aaa17542eb86d08ab7196c2ad54a589aa124c23154a3a016231a30dc5b90c35528616986ee8ab715747cd855b0e451c7e2ae8f9b0ab61c7aa4fc06704c514b6279852c96931e4c38e4b458d760b0255fc6670d5d2af655e8abf16ba1f045a24abf8f861efc5a44abd96ca2d7c3e28b4a95732af455c87bf157d49ee93d8236935b044427989aca93b0064008809aa93738241358df0a933006400880969ba7526401a80391ba552666e280371cc5525e0a28154a92b1c1c1b454938cba00d411b529980664a6403d54918ca608daa09c38f2825523e1368236a91b20c441c82bf84a6001c15f548b8bbe07e28f7c3af23dd42262d49088a913179429490f0a90f109c0e4548580ae48da9f7c1fd0959028607180a127dd425e10c9096a90705140a95167a8f2459c2a65481890612faa3fc025002e036aa3ec023002a036aa3dc66f22c551e62dd85b70a99132e2658514a8ef26c419f8b46a8eb006c0108102a8e7464c343810524921c0c12b862d208951c624b89cca8db516c5755465a73e03baa2dcaf10f7e2bca94cd299043d516605982d0a89f1efc5c0544b842e02440d2525ba4b6045aa19c2b10552016c133542b885a07148a28f870b264af40fc5413a0661f7c935862506d14156102817f0e9a41529d2c1b702f610540f1538d8426406a0a3c1d1028d4d763268679092e1a5a9a4c6511196118c4388828a663197ca19532f9bca0b546fe532780ae02640088102a5771e249ae51cda26a4732937c1ff24dd05ae2d9816aa46305fc9b28165095a047401d923122bd49be0dc85fb02e2075a920c27324dd48fe0708d5ea3ef083430087350f4a177c8474c5998b217827ebc5231fad0236106808d26160d6422951cb884a1d642d891caa2f3092c19451778bea184a8a6c50d0a22122407f513f8b7e1dca895c0550612094a04ec05b052a02720fac1b903e93fde36682ca97cf18045cac7830f4d170e29585c2967314a48c791b8965f1d1c1da883a963f1d643de49a782c61d6416886cd0f6925c6291946900de259e4548196927f08047b6492d8f121ed23ecc49508c51d161ee8f808d9f042c301d2411781171636782cc811b00348478165011a06940428f928aef269c1c343a7831a0e9a234c1b70816077a0edc6a50d3e41120cbc1e103be15dca2c40a191123edc58f406f902a513c447857309f501b60718fb71112440420287bb0dee25c2013c10b0e8a18240ec85ff032205dc10e80270e9a01b43be909f21da1e948c487a7080a1ccc37b86bf0c0601bc2638701032e028428b852b289a259c3984197898e3e2c297944d0e62054600e802301fd02860c8860903b2042c10e802700da1df48c487450bfe1e9439987a70dee10cc374811b014220547db87f702e622a482c8b5701c20cc41b7811900e62e52050c191004e18240ec810b043a01b484f90ed080a169486785c5125a183a037c7030cfa1ddc2dd8fd700de3edc454905917cd01be0f0815101c22ce2036c1910c120764085821d004e1d3421981770b4a1d14037806d1f1615c489585bb01ba1bdc05087b7080a10940f0877710262054355880902e6065c234836f03b511a65b594551595065e5999455157502862eb80a122f101b60ec810b0c12064410e802700de1d34263843302ee16943a2806d0a2e14ac8bb944d169a259c3ec8813102a20240b98197084a2dd4a2a8ad90ade) (ReplayFast.packedGroup 6 0x186c04c518f89ce463a9b5cddf1bd60b7c6f2465d8cba1254144941f104220941e988a30e3a189434c532fa65e4cf61739440a65f381416d8e24a5fb484c2a651f7a66222fa8edc6791005466e01f92fca31f125c70051698ca60a2433b84970d2e44a645f881d292143ae34c921900f938c678b86989c3b43ac70e87651c6143ae3b0875f1c3142e63af94ce9f8330c434d4faf9f5e3f04a7782d7265d414e8b48158a09f0b4c378502d8d2a22f4801c8a10df53f067d78df71bbe0b846fe4faf9f5e0b4c71680450cda036c62787818de21bbc30087811ed13ebe169804501b638b49328faf03aa400c16b8c511f81400e169926518aa3f067b486c127f53ebe169804501b606f4716908d0de138b67158e2d1c0a0b5c7124e2d85ca0b646fe4e2b9bee383416f8e088c374cf4239420f841e186a694c5bb0ea246d2629c03b01312e1e8898594970b102c1d8881722d92e062eb918896f713149b84b6f9922323c1c78c6a94f7324c3cd8c9e943b1dfc1b849b58106435a4a4c74d2289251e35594f291eb1d3483845c38e9a451a26cc1a5233612d476f436f8b4e1c5c26c40f78c1614a48c7408b86de1d345c2808b16de03dc9098b7a81ef0dbc2c280f7170e170c53d94c111e9170e0458b6f143a170c4da836f0e9a2e141de87530eae03dc5c3877d0b1618044a3894920d21e9ca008f7116fe2c3c8298b6b28220fcc386c4470e1a3f825bfc601037e40b45f345c386de161407b8b870b862e04109872096f71f145c04b7580e642242228118966707eca5e4ac38e6a1e8c83494ad23b61dc21b7c36f11eb2e042e1c5c3170a03dc8718b868b87022ca7a436f86de484c50e436f81ee2e1c1b78735170a022c5b783bd0b8623d453d8c53155318043be94cd29721e9a47ac5c301ee2e1c1b7872d0e7a1804045894703b250bc3be87210f4e1ed42c08431037e23d22e1c0f7170e0dbc39a8b850e5a1cf475f860101162dbc4a38949042608044da8a7b0efa422c3d384050f6a1afc8d5940128ba209c7bf806b00e62dd42da8f8522de52021b7c0f71fbe2e1a07bc0f70b8626d45548ac301162dbc4a3894906de28743e187c117022e1410091210e9a4b142db8a7b0a2e1014599877702ee038435581e116ea205403987f726250dbe07b808b16de083c1b74b798d92133a554caa90b8626d2554caa916d6022c5b787c30f8203dc5c08b850402083c890874d14f6287428b9145166605dc038840501c207847e09312955303dc0458b6f155208041b74aa981162dbc1e5894712921f0c3e08b81170a10c496248b382ee0ee455545c381ee022c5b7821306df1f0c5c040f781162dbc3e187c117022aa45c2408b81ee2e1c2d98a7b011628742e18b8106de26d410887bf170a211c980844f16d62c3c20281b725462ccc3f0d0d307b503de1b789b5042242e430085b314f6022c50e85c317020dbc4da8211128e25245bf85e30fc22de49a580c7237e2c143be87a7003619a43968b6b166623c428b851b16f603dc8d584cc8fc30dbc06789b48b870dbc4da8211160617d47d78b8516ea170c5c39209271a2de49dd8b7f2786118456186b30d2238b22e1c36f136a08442fa8faf16ea2c0c5c285b314f64d9c5be8b6b16fe48247df854f0bd61c5c5bc8b7b281e13142e5889486df022c50e85b314f605dc3f08b3301c210142108b6b254620543fb88b317023edc454948916f2009c2e18b75036e251c4a4836f170a15bc5bf91e9209e33ce2dd874d21761ddc39c872903b64faa1b7c8b3170216cc53d808b143a1f84202842116d64a8c7db88a929122de4013881502e6204c4048b3301c205dc4a389490f7e2c5c5c38ac3295e4f0437b836f161d170e2e1832b08a522ce0458a1d0b6629ec3f0840508422dac95188150fee2ccc07085f5042a18648ac851722522dd23f0c7e103922e1a3f0c7e116fe17ac4598b85289e280e10a844e916716cc53d808b143a2c0c4238b81089e2dac0138b3314062de23f0c5fb128e25245be944f170a16c43a694a911661edc38085df0fc241142b586650edd2df610a901a916716cc53d8b7b01c6022c50e81771606211ca548b8116d61bdc2d2904f036e51422d9c1ff02df109c22741678b764352045d4f702ce2dfc6948b7902de2dd4230808b0c1215344da8529041a4674715416fa9f205940b38b7f1a522de404589b50a52416445987f90b7a08345be816f0182034c9b5817d035105be04589b5161e4ddc59941679a522de404589b5041a251c4a481670bf64f142d98ac329ee18242948cf316fa05ba679c9b516ea1534801807519e534a606c85ff212e2e046948a7b23ee2e1c3df8b85108e4bfc4a389490b7e083406a80c321d64a84a748165265147de2ff90971702251c4a491f7170a0364046408b811653e653d8d2982fe4142045c08b019a53e2045c20d128e252403fc5bf0176031c875807f0116056c0be8d28a1d743ac0d654f9a9ee251c4a48b850f7e02345c354f7a4262e02a7ac7c516dd53ce2dd84c0a893199ca2454f1845a08a41d147d98ca21f6246cc1c50f1210b41f742bf8cf61af418b82be8c4740cc8058fdd0c462362771ced71d4e0c546d44db583f612b2401c80304a5339667284951b69346e77184951a3539d624a8e74a9df37dc70482db1bc153b633086ea8b8f149482c44fd902a)) (q (ReplayFast.packedGroup 6 0x2c3e58a874d0eee16c408d921114cd1c16592806f0e0a1f0c58a842529e224cc8e5811b089d1c169258b250f862c5442385e70e9a01bc93591790e0a42ec08d85bb140e2bfc5898b0f163223c4a6e852b076626a41a98aaea4d72bfc20c8b0ea2f32c943e18b15108e01bc503917925462c4a8bccb250bce20540b991790e7649aa8bcd24b06561d342dd8aff126224cc58787771a6633cc3559189163a2abc37b80e722f149ae7db88a916422c642e388eb1636033c4d4524ba4d61cec9255277803e00a40c7933ea49701bc59287c324962c52935cb250f862c54037874d0e0a492e08d8452a0ab10941d54d338e9a16ec0ed87769a2b34cc68a831d19c12ff6a6c8d0e80df2c94037904a92e317fc277406f926601bc306c165238101be3e18b1525fe1d3496891cf084a415489f88470f1e2bfc5898a67082e022c03791890ba2176c3c381db224a2c64533817b162606dc389916d0e7620447db8b210d3a22a48f48bfd0b8e145c22f84ef163501be3e18b1520aa299c97f874d25a2473c212808b108e2c4c57f8417227e1c4c2f386f70e5246ac58e80e712e24e944d488110d3a01bc39d860d0a3e2c8458c8563029e512a8e7c74d2952473c3db51a79d16362c18a8eb497034a245c093aaa31f1a1428587028097012c239517d82f25152886c1ff08a141ce13092890d121eea829c26125121d5c83a504b964e1efc592504788c2352a81dc529236116462f48590a003469c2234fff80e23e6a7eec1051b153e6e0db9424915f169403883350a46039408c87f10fee2224457924a9e532ca43e08b268aff181429080730afd3c5e0df92da9c53084c8834e0f8bca183a703c48f280a4baa701c051092a01ec90c869a8d271944248846318621a4a6ffc6bf224937e68a681049bdb2d1c5ad87c50f862d848c58b629b7f139c83f4005a67a0014369936a8e3f19948b1416b91461a6a055c67904f61c7a002c16b000a0b6416f82d31c3e382470986731fe2466c13482a1052633c47118df10cf2014c0558e21092e4d7445e88c520661fa412a838f1c1e0dec6df88ef832600bc03e40ab808a04e4273917d01b623bc2fd80ab03ad2d26239910d20e6153251fc6770d2e22f481983171195239633c827d0d2e3c5c7ee48dd808e412c89e48b787960de238fc31500aa200a38ec27d0e390f1e42a83c682d7195c00282d905be4cf436982d326d63824022816b04d20a7c15082931c2633c47118df10066125402986790e3a0c546b180a90242036c26887d910de21dc43c9033118a1fac9358699076e01f238ec679092a195c79488ca82d71b4c99e936b008a001416f82d91c120b4c808901d1c4605ac6df8e131c5215743b1871f091e125467881310e391c7e01b86571c621c7c43b8625118a1a4a38ece290ec6026c04f805900b652ec98b8df104f62b9a0b5c2df05b2382480e8e2905a60114123862b2022388c1bd8e131c1e05ac247849519e204c40b2809e82d71c1c3b182df02d633c438e869b04f64a146f8471d8e0e1d8c32b88bf116e2d220b5c7630cae00cc1488fc108c61b5438e90010d3500166fd933d1bbe05ac2478a3f1bfe195c7cd903b1c0e0b4c6fe804520220b943cd82471c0637dc3158763208e36f41bd8df90e0e1c7446e88e520661f7c43b8fff1bda414c231800500665254675838d2519414e99e8ddf02d6123c51f8dff0cae3e6c81d8e0705a6404470187631bfa1e6c02282e51bee411c6de837b1bf21c1c38e83d31186134426a8e010d3604e414880db19d60594a4c5047a022380c01b93eaa0770b4c8094f9b947e37fc0b5848f267a377c1348dfd05ca37dc14f829319d637b40198053283e4cf46ef8dfd05ca37dc1508e03052637b433c8a3f1bfe0a7c675826924ee381a718c0371f3528fe99e8ddf05a619cc51f8ceb23364f1251fcdfb267a377c1698ff104d205ac2478a3f1c0e0e041be8dbd1bfa37e4017819305ca05146fb82931bda014ca084a3fa67a377c1698ff1147e37b414993c4947f195499e8ddf05a63fc4134816b091e014c51f8dbd005e064c03e87eb114637f41728df70542380c3b1904695bb0514a094a3f8caa4cf46ef82d31fe209a40b5848f06f637f46fc82e5071e37dc1508e030ec619e471890f482d74cf46ef905319d64f1456e826905420a4c7018ded1bf6193433c94411bfe19cc02684770ab2513c703876302d60dec6fe8df90f360e3c391926b0bef40cc46e416b809a19cca278e070ec611dc80c85f702d636f481d8193231e28faa27c04d0ce611dc2ac856906fa36f46fc802f03260514a4b94130ff551069e2933d1bbe2b741508e03052637b433c905319d6014c6fd8269006612546fe92771c0e507e1c0837d1b7a37e40c98145282301f4a0987e2a4ef125432687630f36533c34c8dbd117e0dec45b92771bf12b7699e8ddf05a62b748088e0295bb414c675933d1bbe0b4c7f88dff0da61254a0883811c0e37f46fd879b05221e8c56e5411a0a633ac99e8ddf05a63fc46ff849500664f149f58dbca81f014c33c827d04a94fae7f88dff0cae4074703855d1f3621d41e98dfd0f361c8c3b18dfaa0a7414c9e2cdf705ca37f2829d33d1bbe0b4c01f919b053e19c43398e071bfe04c4a4e809f01b606440b284d11b7a119c01b855d20a53dce138867900aa3dca9ddc4ab26e3) (q (ReplayFast.packedGroup 6 0x15ec1e5863f004a18e4168890512420394133891e8b970f2c2bd83cf110623e44878175123a22bc3a6933f0216005c00f809912de148c31f86391242099c2a587030f76172c0858017003e02646f990e68b9716c4389876d055a0abc0538449261a172a490d24928ad247e012801f020618fc31c854b0e06360c6bb83171b7122be3a6810b002e007c04c896f004a248c0818639003e098c31f802505a2148c321802920aa0de448f80e519ba338466d8cdf071e0c5c4578920923f250448f91ad1269248e0398071124524761e7874d249224720bac74d079e16ec99f8175123b00a400f94570f76109c0c741758e9a16ec99f8883079e244c4b7890f11f21bdc4858175123a246c2d28523036e514a48ec523164e262c49391ad0115244e2dd91b4921f15ec4bc48f9a492462a441c90311063ddc980863f0796009416880cf042218fc31886f30e9a0f3c2bd8643005205bc2278425259e4c1c93b85bb24c2150c7758f4907a23c62441c51f12c1172e4bc917312e50f3e1e7888302ca08341e580290c860e341bc81a507060e1c9e48452879f220c2e5857b0a3e25bc012801f11f20f3c489817f1a610f3e4ae852308b206dc0bd841523d20f3c4ad4895812a1aac97c4883a5c6022a2e5c51f2616258226bc51909ad15e60bb85788af7147c58189608a3f15ec48592130a3d135e2f6854f08c2166c2e58883112a135c3c9855e8a3f25e44878f2f0f860f2c28f891d0b7e10cc2a9845b0e9a4b84a01451f921e3cbc3e1840b036e147c4ba91e902ea4c4228fc96f0a2e147c291896925da240a4bac45b0aa616fc970874d08660f2c22c9403079e25d2797c57b1215243e3e1857b25e2243c794c17f262115ee79487c30af64bc44c54f298af653144bc4b7588b225cc691898a8af7246c74e87c312de25e47f088150fee204c4048811036e1dec30285b72242407c28b8b75098a4cac2bd4b7592062dd44b68f8512d115ee2bd856f13b1383e28d8e0e9d3b438c4c54b7582ee038c5ba4df380e625a24b8c45908ba25c26dac5f5037e2bf26cfc1fd03ad35f622c8643079e05942bb4d35884a280a698c1031b6933b6997936a964f1d440c5933e9643175c2ca4b1d8d72196436c8fe91d29183e92d860e963700342274b199b0a1d946be4b138be6184a57fd02f20552abe32784951c612aa62268453024a299e0f593c6943b139c30d4a07819e1bc2500cceb19da0f4467848bb844219ec45d49e799fe09d471c49a9854e479415849338bfa0e923d0c77d0f41217e2f084df227916a63968a1c8b4f10943ac8d330f6d12762fa93668937082c8c6446988c2126a07cc0f927dd081e03985a702ee12743b2820680db16a483c404b80da11a40258f29162908662179392840f038c290847d02ee34d4844404b80da012c593406f8b0a0b0a025c06f15fe012c047c5b50585012e037820914ce012c4d480e112662c642d3808f140e01cc7cd85f5042a4d9c589408f963201bc4998219212e4c742f88b21163611844f3404b80da01bc10d92092416406c58d8b19164211845008a070b72425c2e8804b0d66209c1a9808f040e0e847e5404b80de086c904920b2036012c84b85d10b7224cc0368f2f10be0d4c047820707420aba025c04b224e0692500c06d00de086c9058b1920362c849048b1b08c224cc5008aaf0d66217c03b8d3094034f0c03749e79c2a469423886651c3924ce037821500da2c9c49992e7011524ce03783b72426281a498c5850f6920662f890968ed31d946b345918d7e4fd460c446980de11a458a877d0be60b0c10a91bf0b0a18643d390750cd213a460c44fb9d3a367c18a8eca88d31df403785f308d2407c10985852412424c83a446980de11a427cd4c30b022aa2234c06d164e01bc909846909f2169c50389a914ce0ef403981770872066c589880502c63edc04591b915fd13e603785f300de2c649f38b1c88d301bc2348a6709f62c647c289a9163613140379213140e05dc219877d0a3a450c2c5875915c62c4c0db84f90dee1da227dc0e3135111a623489a901c6299a234c9a90b4e11a40458a670e8e1644a1a44698a4211f403792130efa058c9f48aff0dee13ec44888190ff24c4c03989e708d2280243ec229044e0aa22c8c17b10f901b66f9806f0b6e530c5338b1500da01bc2db92591636448429a901f242608d43a687770d1e1c4c4d48a07163201cc2c8873b164101b6498806f242616dc80f91210a2e1d3449989a9140e2c740bb80e300da1fc44028b7516323e14699938916353a6e0f581049be72c0c0374ddd896a153260dc20524612ce614e928092cf37cc1438ddc8b43038c2d0946912cd2ca65948ef71d3609ac72e4b299652394c1398e3a965309b413f8e8e8e7f0844229411ba1620e12046c77f18364812037c06f16522c540e48405160a521c84f873f0ab2022c57f8a67162605ec8718b270e8e0234503811b16ee0edc409884d072a114c70983d1208237ea046cb2500de2ca48718b27162a521c533893312620232594cb2500de1f148718b26961f3fa410f406f80de2ca239fc06f165246fc39f8b20911b179459c4499893222323ecc0330fb11c161a993b0840f085c8c3406fa09601bc3a68b250f862c549258705161e299c90784270f0e1e14a54867d126224cc82291830cc60d6485d82072421) (ReplayFast.packedGroup 6 0x313c63d907788920d6c16982f920ee322288dd11b236948d62a9855721ad48c66408c4f2396208442a881b2066461c13684410782074461e91c10326302c0979185184a015487a824f190e0c2463d8449054a0d72908caab2369472e8e5855123cb197c32c8c83101a32228e5d48f006a46d661e91b383a2313a8d6cd0b1815463602a831f049d461e2c594d2a30b00ec2a985570152508a83bc44120ed45e68ab8c6705be317a8abc2e705b632228a0cc450326304a893cc3f0326303288dc26f0062064c94e948e8a5b043c26a852ca21b19ec8f08bbfa87a1bf2593cadd0fc51fbe27991e1105e1fbc0744b238cee00c41448497164d140e2958bc8825707ac224850302562efc8508431125a162c3c492a70a0206fc59150838aa24e02281c12b03d62efc85093e9089204ac1ae92a7177e140c0f5812b2142443c8419157221a089c1209044a21f007c01280fea21b443484181eb025643fc156510d977e07ac095934508924a9c02b910d034607ac09592a708924d145df8057221a175c28192e0a21b087429a8098a137166c84d50d18166505a7e1c58f0f6614327dcc7c117a92efe09581eb210611249538fb9043a3f0c2ed87b1177d3f0e886816302ca43441ad835d0476464c7e150d18f6a16142c990d09f873f0c1ae510d82ca10c41ad835d04760e0c1cc8fc39f360ab27dcd083254e112409581eb0bea0d6c1ae861304763ee43d88fc3278e505c15650ff8152505a868d3cb0355430605980fe977f02a48a64bb1976211845df40218036008407f508383a21124095835d054a07ac84185810b9a16342eb81ab043a43048868430a18307ac224812b210616041ae82a50b1a06ac10e858b0b9a43fc4965083a1a2420c224812b06ba07ac10e917f1fe9420e0f584490256434410e835d054a420c7ca805f1fe9420e8608789089204ac1ad80d9037e4344887812b08920d6c06c854d03d64d1410e878927aa4f4c1ae82a5230a4a9c28685cf210606ac2c2892ca183446c0f5812b0892434486092a701520d6c06c854d26ea453288dc44902560d6c3d880d9039a443e0e99134a1a304ac0f592a70bea02a488786111f721424868510f83d604ac2fa80a901fe017c0318449254e165486081bf0f5e1404309510da7d243fe8508612a1a3073486850e7a7d210c286cc81d006208c2470c21f12ba3d0a463c24f11c2231a868d14d0f6217821f2c3e525ed224e14c92708a5b3fb42498873112614b24ebcda71daa3a9441a8e64936726cc07089d6a16346ac8c54d51892a354284bc961127a0cdc4814465892a119245bc3c307fa0e3445b50938152048c2828061020541e632686770f9e443c34b455b806e156a596c409165926b618889aca097044ca38504980664d2281ec035266140ee114947292eb00e44ba50358b5652ca4a0c5ed128140960598a66a047179481d45ef883e44322d0c5210b4116b62d685ee9fff1d64a6f4fed8cae52927f4c74d25a135f60128d7c92b70b644ad4fc585e2408a7cec6bf20553e6e08e93ca9c63196c718409d807e0272698c45d1a6133860c68ce0816b175405a4f7785ea4ba2797c2fb24c902e605c93fc8b8b02e42e24f19a1a205d2740d03f0c6a41b270ec5e9268d36e6a7890249b6b16ac7f64d9b801e4eb26c1d03528ad35f601190d89aeb17a488d4d31a89a05d2670c0892669337e3a786831dbd33760db860b0fc3105c3f04cdb887a41225bdc653006a2c9e91a82309557064c03e4a698bfe17ec60b49758cbe43fc10f496f8a4e1b6a4aec6591ec9256e18180a52515254e28d89d492a3493452849458cb23a524a0c51d16f5248e7b785932079077e073841103bd244611d8fc48af718fc318894082eb24440ba895b124505d64bc857b02e924e62c2907482eb05d44ab456d8ad60e042b6491192a605d449c895d1221250647d9302927325042bd8939130625040ba8b0312a124e60ba895702c625040ba89390af6251249cc96f02ea257449c496f803e18e4133802512a60424207843312de190c01480e712ba0de42188d951aea0e3c6cd495d8af625064a0897892a725044c1817512ba53144a9495d8b86260a4a0c9831282256e0ba92dd12ad25064a089610f86262a4a0c175108e255a490c78908ba154c0df91b28af71e246da417582ea15ec4c149058436406a47dc0d10dd907ce21381f291ef05dc555457b91ee15ec49189788af723dc490890503b215ec4b78025003e25e4485800d213e022c084893d076e039c6b048f78af605d432186310bea085428f915927a623dc3a18e1c91ef15ec10a85f522b2241449088f70eca07644b78459002e009400f8f771c2a040404c8d6119de038c24a88fa91ef15ec0ba8905042a17d48ac93d303b225bc012801f1eee04046b380e301ce23da49ac9730e2e262a491c7bf131524862bd8175041a0f2c32180290c62112c1bc816526ca35f4300877d26a6114c8cd932888971094225491f84960cb474041f5884e07d248ec1ff1f39243e76a8ebb05c23922482c91b0af641442c9842724921eea47cc5f522b122be2de92e09107260c3e289788b970ebc844457b92c205d41e5845d0c7e18e438192ef14d10efe2d583bf1ffd147e2d69314879f06dc0bb9140831710bc12b818b291505d628f89610b96220c08583cf003e05d44b7890f0a46)))) (q (q (ReplayFast.packedGroup 6 0x46149508295184a321c6348763191617dc3914205987a08bc62f825506fa32342198c7f109e21441e08c830aba089c2eb85510b1a17342c087a9149e06ac99d8205042e461454d89d9184a03845ac43c1845e317c1be8c8d190227dc63d85550aa2155c9df880d09a2322417286550dbe2334467885310c20ff41e58379071a0f04146828b235a321a428cc8d18fe27dc63d822f18be089c2eb85510b1617342c081931816313c8c2812f184a21446419015101a342c25587a9190e1dd4642876302222792428cc4f0326302c0978191191a08bc62f8045190227dc63d85d70aa217342ae885119121ea4172804b0476025c574805b04e631a2428c9f718f608bc62f82270326302c8c28c25189e04bc2a8855d13b20444642819105f613a49509139190e123c3b1855a909f32343ebc7951901095661e8c7d13fe09541348c7f086627dc63d822f18be089c0c98c0b230a0a541518c2518d2321c1c78c8b105a21543b283c284ab27fc1348c3d18fa051463f84330fae31a41c783c1109e214481987df0ffa0da4a418625000209523ebc9ff04d231f461e8c7f13ee31ec1178c5f052a0a5c6058c87005e520c3eb885720ed27fe4ff8ac7990208bc62f8f2f0f2e32224ffc22f18be175c2e68f2f0f4e30f463f89f718f615542a8858b0b1a16042bb8777158e2ce460581ab051627fa563cc7d18fe27dc63d858b0b1a31a41d48273158d2bd611d804a95cf09cc1c78ac095b704949cd41ad8b1a16040d581d103592aae2a885890b0212fc26084e7277d27de1178c5f05ea08bc62f89f7203a2b9c605822f18be27dc1c08c3d005e09a414982a118d231fc64380530cf22b6c641849515561f8c8198255071e0df463e4adb80a608bc62f8381187a00bc2a89015091e0df45558b2718f927de573822f18be15442c48581191a27dc56d826905260a846348c7f190e193c3b18af5277e405427384c095eb321c33c8c0b00a608bc62f8c83092a1a6445e903304aa0e3c1bd8c7c95b708bc62f8049191a302c2c4858b0b023fc41238c8318fe199c6438775097e1d8c1488ada93ef31fc5738c0b187a00bc1178c5f0aa216342c08193035627dc1348293054231a464380530cf2193c3b194cf1906405424790ea93ef2b9c6058193045e317c2a88ff1190615744fb8279052231a495f8c8695cf31fc1178c5f053e175c2c585cd0b022b9c1c08c8d207e466c950862b0cda321c3ba8c810f5232243b1879b20922bd2573c22f18be0bd461e8c7f045e317c14f85510b1616048cd92a11fe218ac3388c87190632343ba855d0ec62b9c824c27b250a31a281fc22f05ea317a645c679225522de3298271116d2ee623385271c61238e24b9244916f19e434b465d861650b21fdc67d22350f4e2a891e486831254824422f98fe08bc1fd8c69045232041e98c7b087e0b8413f88b70d061974410881d10aa20fc5dc8341207e30941888c8b11c6446e2aa85530cc246ea81fc683190231ec21f8239207e0e3414e83c1236a302a5dccc4f18f63fac6128061190210fc5dc4feb821604340888c0b190a00ec02d829d25212ee6341826304ce0a741c68c0b0782064c88d465d87a631ec13f8c8105c208c4119865d0cb2322245bc3d318f63204170822f116e238e17e804a916f22dc627465d8aa200e432e48b78aa2203445b8c0b190e320c1fd8c6900b60f4c63d827f19020b8432982331042215401d812f03a230f4471848f01322ebe0c8907691c70f4c63d827f19020b843298233104621dc1fd8c69045215542a994311c62322c6468687237922de64383d318f63204170822f0aa201ac15891cb092a19764068c8287a732041fd8c69045215542a9923519161a1c4498c0b07a61afc32486610cd219ac6438c8d19061d8c3ca865c87a72ebc21983fb18d248d4645889318160a140188c8122ae08c4410885507a60a6c92492a487a70fec63492351916224c6058031050a2ebc6409157046220841e9886110aa32242198bb90aaa155c6438feb1906238c64687630f3649e445b8c7c91c715442c0916f008e139c47191969fd70fec63492351916224c6058031050a32048ab823110461fa443b8c89092a3fb46429093184a01449084baf990211041fd8c69246a322c4498c0b0d0e08a42aa85530b12162c2c08feb0d7e192433086690cd6321c6468775190612fc3b18495175d3fae6448c810bae17347f54bb987f631a491a8c8b1126302c14286871902175c2e684412076455c64487a700961e5c9258ad5069e2ee2925c5890b1a16041a694d5251140ee35f8702977332042eb85cd19121e9c3cb8b4b17722724072903b184949261c683c1236b064c8da52358dee48c62eb93f6a3cb123c24a84971906507464251cb806209fc11888230fd20fec634925d230e322c7898c24a30f0144086807aa237074461e4adb892a2b6a83bc765088a0f221fdc55123ca461c83b83fb0256313a1fdd1cb24620e3c63e8555071a155c1bc8c810796208443083faa0ef446c83b812f189d41de62791cb24620e3c63e8555071a155c1bc8c8107962084430907707f731ec21f82e107f541de8e5918724620e3c63e8555071a155c1bc8c81079620844309076a237472c6128055230e48c41c78c7d0aaa0e342ab837919020f2c116882110c209242c4858d181601a491a911b021a) (q (ReplayFast.packedGroup 6 0x11f429091a8a3e708449734ff98bfa3fe28f2c7310f4947362fe86e922a9472e33386710ee9471e28a8174819701840f240bf817e032a036c14f00d946f682f8594a37750ac46c51b597f61f0c5de51b385f20d628a3c1b7082e489c5bb4a778f1229da646c5f504021862103c521040d29de0e2842d228e32347c34091812229da8d6c0b907c93a2696184e720f5394e76383151b3137de6fb8d89062a3a226fbc2ff060635c2487c90f1ca60b6c6fb4e539ca639928cbc1371bc945d6018917180a619e490d51619a420b6c68951578c9e1d7c401512f9ada39441818e42a23f3b6c1888d7ea2371e0c1f84e038066380a30ec61d0c3e1bf2729c90f05ae394a6fbced505aa3bfa6efce551bbe0b6c1708df69bbf378416b8dde9cab37946fe82d51c11393622d845d0a1a05d271ec04b1b0f471c6c38e3d05ae0b947264e3d9caa0b7c71e4d87a38e47ec1738d86a1d70f7c9c787a6a1cb04f4157509b8bd2426a727c8df1fee1e9a70dc0391c33197c93d472b8e56396c76382d51de91cae3958eb305c23902395c2db05ae393a2fcc5f90efe1cac3d246058c0a4f8a702c3091d0537a60028e1a9bc7001470247218be63ed439043ab8ea242b41d54d7588c214948ba4aad898a35d24b3caad12ce37ba556caad1c3209b46f44aad84e209ec6f1493992721c82498c9312755287e875844f0842109c1a690e5155a2aec5328acb13f603840db80d9143e2b7a556caad069a2baa872d11b089e10842128351069a034c9b2816505ea439404d511b8b7a113c210842502ca0bd483bc1a902fa4ca2556c34d21d62ab41a889fb160641da556c44f084a2ab2875c351069a269283bd07715e133d62308ad8874f38640c98cf487470e8c34383a6a1cb006c994507d86024a1283bc5ab157608249bc92e714ca2b2c04580e1036e0edca1288f926b533a61c1932903ae006c6744aad8bea2ab40b282f5116241260dd9328a07f17f48b8502d934a14a456f43a784c2098c3ac83a69fd712fc2a34ecfa6b627ea765caeb0392516a596c5db0f62145253fc3750e2129de2de90e4834b49440d24a1fa91205dc88f4413960a0b2a204c409165a287c209841914fd287e9a68a7693e327f44f88a1e9a833b3c3af8eca943f0ee41d68a1e991b162c8e641f9a26a07e2645c1b9222645841ff4c89a802321e863906895a7162c7cb905e958b460c3b84ac18166040a4fecac113ea27c44fe4ac1958a2b041db8ad2958b0ebc4f88ac4990b19b417b919b09ca0bdc80a8ff105421302641c65305123d92640c62b252d1c96392871098ff048491b44a18cca12842ca86ad0b6211da63ec04714d131ee5d78b5a98d308ac3a292b8984b30945ad42c58cce0b1262fc59503df017c0f74c4f8e6241a261ec42508420f32612cb470f8a2d82605c5bb09752ebe5a387c316c5130e16c810d0606256c2618344949b29348f985990b3e294a5c5c41314dd2dce6a087931a792c9e0c9895093ff27fc68747378ce641122b5c5b10ad61cdc3b74b158f0a52a497f8fe9258d15ae33286630ad52ba6009809a95bb193435c902c9007015433c830910052b1e3a685b7046a198c3bb4a9b8ce241124ffc9ff1d4d28d618a831d1d5507de33681f6945f0bf48e3804a945b348413e8f0093ff0a2471c49f78b7e41f2121c30b0485272618883448fab01543ea486190c2333a467cc4919aa1574664486199aa1d8c65a42458616091242bc445011628c41db8bc290a70e3c045485185e2012a427c7930db11f5e631827f19591c8e3cd8cd08dbf08ac2aa85530d8a19b432445f784ee322a1fec30724810f4e2aa8553225d0f2e1cc90fc878319dc327828d0ec61a5212ac5550aa646f2128c29525090916139838f048719ec128422f848a012a10bc243009508163cd8c1283570c1492f4153a36632044fb8c7b02a610fc63f41539902054c102822f18be085c11d8b1507ee30f42ec85d70b1a160463f8255190e4a8460581ab03261f5c1e08a2284ab31fc2a889f718f63204102822f18be085c11d8b1505ca322440681530f1e16242c0868f04aa0f2c25c84e927310f2e10b826913ee31ec1178c5f044e4614612829518d2322c4168855105221c42a88c81040a08ec58a82e51912203464183cb0922321409984e9175e44e21e5c55113ee31ec6408205045e317c10b823b162a0b94644880d1906054c1fb8c3d0bb2175c5c58e3107830fc41be8c8c84ab1a3c63f8c3d045e317c2c68581181606ac555819307a628b210bcac702a7081464089f718f608bc62f85d70b9a054c64482e518fe10fc58a823b0f4e27dc63d822f18be089c2a9855715aa0a34139828b190e31a4605805b230a02f46128feb1391054e1178c5f1e5e0bec1028c8113ee31ec2c5858d18fe10fc10b837d18fa054c9508295190e31a41d4838f16e61cd43b28b7082a730f41178c5f042e0df463e8145040a32044fb8c7b18fe10fc2a8880d190600dc79782690b1a160460581ab032628d439a815314661fec3b28add190e0a5c6344217990227dc63d8c7f087e15444068c83045e317c79782fb040a30f42c68581191a21442ae865b145e085c0d54205987a08bc62f85d70aa216342e68581086631fc12a837d191a213c42883c11906157432d820505f63cbc10b81ab0f4a293a10bc26913ee31ec1178c5f044e) (ReplayFast.packedGroup 6 0x12c4a61854890f7012c51794411eaa21ec35b82cca8830b8c73586b910f502c62a28101016217d410081d6a847014c6df8a2f05a6508c7288c931e0a00c4470881b2066478485f8d8b06423beca268e08a8470b4ca209423289636b4735830928b200c419288e0a89719744149033103a20f44a289c91ad951067aa8e690cba00c482d88e0a847508ca18ce6b0df71ae433d865d06161beaa11c2d3145e00c4470881b103a40cc41f865d19864f0c79e944d1c4d4f0e21e8307068508e611c804b1e3a36fc5179461291a0d269e18e631cd635b472d803306914f0e025948128e13c76a348e3884730b4c11c945d1b7e28bca2586831b7e00c44708821104a20043ed8d931dfa362c7818f050cbe1ae4a18884f0db6198c0288ef51b7e3bf40189453091e1184356854d28f217d430b81d1278637326c9c03111c220844008f1d28823664a1184791b26358c3f3941f83a2356a3f3c193290508e651780ad02461f9c6318e511cd638e403082391cb603fc2228423168e0c3c730944d1bc91f9e1698dbf145e00c4470881d107e507c7458c7128a23aaa1a4c051021a0c4422287e70691525609b8e24a91f04dc704548d992602b4a45ce0903a606baa40c031009604341718f231eaa3d0c22283110cbe0d244208fe7046d51ce6ec81d11c4951c66c582e31b5551a674582e31d51518605689a711cd51767458e391d523aac6b98945064a2722a2cc10d0689515610f8f42a84736946c58dad1b46087c1928cda909f3c0c7828f070d72213a6d7cdab28461e4c6d75453843e208c3f48031230e50f6a1e807ca8a3336ca27cea11be251360918e9b0a02074c0e683e505f9512e7288e631cd6396c6b6810d0066272402887e790821f9c03c81931b8a07446f25431821604dc6b194311c1151060869430a84736b458e8daa9e3b00c47a18f1d1dfa369432c8445284550f677a81931c1207446e65431843e207441f865f00622724a16d105284f11147925423821a4412a0fca2f283b02b4a09c9a70471108e211844c831304842828f7d06b648dc0c49050a8231b2c588420b892e082aa04c29900ae31fc2b88be896230bac5885405917a22fc819887104a6000423152d58b7e3e6c3a692d4a80730c492253fd853a529a094c05702514fde02d829d25214fd60b19192a7df419c9df53eb895240628d7c6530cf222dc45e88bf2066207412980011ec92abea4991af155d48660198651230e486492253e3904a228c922413f896a04fa948c03b02664a424bac4d512e94d3e9a785038a52140a4a9c95313a14f8617f86790d2e228ca46487b8cba50f443d49c9821a27229eac2e9016606ba9e9c66d05ee466a9e5c6231036087a094c12901354d3e9a789d0827f04fc2a653c58cd6458a9e1c19302b14ec69d68a1713494eb6219833328ed1ee63c487b9228a13fc2c28612a7034f845e052f593b650245e05017a066405a543c2d301b529b601d939a938b0b4c1af49ab8be645524cbc9971356038407389c4932f265c54380e514d9489e4c6807514752be63628af9016e0b42803c5bf24692e463a69479244d0bf617e92f515f2401a592cc0127022c925c6c62f0c7a1bb238bcb8d17221c5c5c95399800a38929c4c03b22c94e0636a8bdca6bb0b4c9b5935ca6eb296436a8a42a6d72f1436a8bb2a6bb1bc46ec5353975a11845d9534d866a2baa9a4c3131d694d1e71383171bf948ae1be911a817f131c299922b017d4cfe0708b5aa67b1af4029867b062e094c37dd43d0df54cee2ef87b4a66b1d8c78044f58f82300224cd3db093213d2998c4a30d594cae3598f00942f0cdc55d43b18762285a45dc8bb10614c7632f8236943b011c50e40f78bca03da535ca6b178521ee33d887a9ee717547b944cd9c9a133282ac64d250d27c621989f08a5b00cc29644658ca21192641c12d242d29fe3ac90548f1700c4641474b8f1629fa392c74b0e49409609290249fdb00cc7f64dbf808e36fa7bec12d2141381e2688e068f0303043c047338e663df2953c3e9028d47de9539460955302cc5544a3f806a47da105c27d147d01fe105807ea62f0c24a554f738b9e538a1e7c51d079d2dfe3298f72811b02343d1478d8f1a2dfa1b7c51906dd22ce20588b2a62b4024260531189e60c8c886530d8f82278a981c45b08ba471a97ccf251d8e0c746cc418d831a09641d452f780e233ba3b7c5b10edd4bbe3e189e2a2473e7c89152ed97ba1f0c5f152eb886646d45f952e981162d6c1258aeaa5c3143c0ba506fa05e1bb22e9c5d320dd1d563aa83849e37111478d52db8cda50ca968c0d100954b3e00c8266a587132c2a347558eaa0e0a95fc531210d0c062ca8301293d4ae62958bd6873f1dcc1cf8776a54f08a411382a6a53b37c418a8dfc93271cb44c952978b2224e2945c78728b149e633e92470fb949c683a86e32129410e6c590431d693e1e2168f86a4d704dc25d5261a4c2384a932c3811c7b0bf471e5261888a3822349c6770d2525ae4b6896b2355497e4a18a2ea4bb41148c4525ba3560412928c16301154936a138ba0a49316ec3b751a9a4922a72302c4c501ce46a42be914283bf077c3028810a4971f0c52c52498f862a92920c7c3175106560ca8114a09b41345fd463b8c76190438152358e9a489e67c92caa4374d7c2a452118b9e176c3d251fb81c6))) (q (ReplayFast.packedGroup 6 0x8ac32c80d305a63f9410f895d006a186c1888ce31b4a356c02d84ab08b205848ce461b9576400c67384ab0c364592673cce703a233c27f2c6b91036209445088a31b260c446d48677248a123c7f285469b27207441f8b1d068619dc2228f208bdf36fc2f78d93207a36ac7a19197a3c2416c10f503d861619ec6df8b1d043e2574801cdd303a2387a6c9cea31ae6087c188881d107e0d0c2228e968bdf36fc9fb8d3719c6087c188881d107e0d0c2228d2a861b01ec517822b1b5e0c3469e90031d52040e185805701a602b411593c7020624f4280802b1b26488c2f784270bea37b2801c05705a628bc056941727ee040c7a785010ca6364c2f785f503aa15346ec848f095600d4922923311c10c3603d8a2f045636bc7c3865901a60b4c18681d30bea07542a6848f207a400c1858abb278237b2801cea72006461e9229129a466087a81ecdbf096a374c68788e1069319ec1858b1c861b28bc1158daf1f0e034c0568349061a400c1858abb05564f1c02b81030a02364c2f750039d46343c2558a778c364522186c6b9145e08ac6d782d3015a087c40d88a1061a343c9e381b914ee0bf21a4c6b901a60b4c6df8349043e206c450830d1a1e12d47f6c0571f3f4bf404c4f87815a505c03081030a02364c2f785d1134e3c763da8ead8d12099a2f7c1b904560bf40eb85ef07ca425c0a34dafa30a304a58ec6b92006206a1a4cd371d464f1c25a80570616452449e815b263d01ee03d8daf09a239447818f050d720d241698c9316393a1606c804a9b5f36bc6318a2f00f63a0606c8a3e9b5f01ec06c804b182f0b8c6608b1d945e28fe05688e38bfe06ba421c3e525551bee22d91c6869319647428944864b02b40d740b18cb24a1a03dc06b145e02c4192804b06921bec77f8e511e063c1478084970062196492288bf118a21c43f48fed1dfa011c8ca810b22e201ec78e80511086362a37dc06b04721bec7348e671cca1ae43268677092e491445e90331142197478e88431ada0c4427986fc8df700c41718f491e9e125c32986fa869328bc1a48e511e0a523c781865900623c048ca80471dfa125437dd12924890d260258a2f04720d2473388e31ada1bec7318047232e4652471ce691cce19340358123232a011c7318495248a22f4819865d1e3a210e1588e808693012c51782e31e9e0d246d586fb1e86011ca4a91948df7125490c43498ca60b8c09191950086011c6ec8f43092a28fc9224325816228bc1698daf06923e7c1698c17064a238c7348e671c7239943268497248a41e4451884319b61bea471c2d311c63d247a784970ca64f8c3c548e385a6196458e8945104a2074451883f19b6238c37dc2d3015a033437d941691c73a9c4718ea48df71bec0898f3703d638821a4c0b105a636bc0358a2f0692092415580cd134a04347568f551b5a39ac6618e27128a513440e8f3d107e4f0a756c30b157536be7288f031e0a3c0432c8b1d128a1e4c4128f0711464914247849528f63bf21a4c2d301620d241928f511b5a39ac3c58051021a00c44118e270fd204dc03d848f092a034c0e8854d1e8a4ea48ce43259b5e39a46d58f4f13920c943c54daf8d7236bc7338d6d0cee0c444e49003107936be32c8945104a2074451883f139236a46d79245091e1254a3d8da4869328bc056812306923aac6618061158203fc2808e271b2738647c3928a86930b4c0588d9306923d3c32986770f1620944519245020e123c24a8f5728f63d0a6c9c123145e02b471c806101fe37946318a2f289a08040ff8e61061e37b21a4c2d3145e251440e883f19b60d24638944e8693048c0358a2f015a018407f82b106911bee3c7834b25de1f044ed94c513c10d269d8825f160e2b42058ca2f015a02c41a48d930df6324ca4546fb81620d246c9804b00a608e432e882f0fd21bec7a48e69022600c403d848f09261c7c7a14d9380a60b4c6c98eff1ca23c0c7828031128a1ae432c867b1036208c41288a110ee1fa43ed8fed250e3bf438f848f00f6147437c4d9380a6305c7aa8f4b1cd6044c0188945104621dc3f48fed00f63d14247871e982f197418588292066207441e8345022639944a28f48869302c40358a2f06923bfc7288f031e0a3a2c3418d9305a63ab46c58c170a5a3bf26c9c0311dfe02b44a2882310ee1fa47f68efd0e3e123ca098d8b00a2043c03d4349816228bc6c9804b1e3a3ab4341806b145e0d2460bce4d015a1994023871f182e21ec8ca8f890aa2050405c8e189d5b239c0b193229b2702c41698ead28ba364c7aa903d1cd5364e16980cd1b25458e089810d1b4d364e0588a2f22c6364c81e871f1e9236ac7c481132525458e6b68e65021e0c444d8503d945e00c46c98659128a1c7c411848f0fd2461c6cc8da7088a044c8824ead85a602c47568f9f9eaa3d2c7358659022600c4a164ead816228bc1698e4d04560334a0e8e391d523a940188659163a044c3c9910513a23ab43e084d50cc627843b58ea322c6076c3da42399eaa0b8c73540b1847236fc51794230162394477e8f051f3e362c8f08829291e4654021903d1b993e7e5178123232a4aac7c39344977f19ec5df92729c33074c0e685e090f708ac7cf938e816336fc058887b1b563d547348f430062386243dc04b05c650c2058ca2f015a048c8ca800f008621ec27881010162) (q (ReplayFast.packedGroup 6 0x130e08880a6868b06fc7d0430d9a2e34f44ad8ce282c304340c98d5a81630114a03829701620584081823b00962ce478680a71b4e130c76a41618152036c16981611a563c847928f1f1e463b1c24b81130c9a0c149228b01068905862228161220e114c5e089c7176614a41868f4682c3111403080a903a205843b2830d06920d2e0ff80fe8693271c5d98bc30a5244845e0430d9e923d2c76a864d060a186a0b0cd3b1e8e375c0c98113138e08344c740b1852e0114a03823b01b602a405780b1020e11143b2921b02c217d430b93b928f22f0a0b0c0a9015e486c10a8bc328f21ddc2b7858f277e3e3c7f541079a56366479184c31d8d040e88f8305060636b2058ced71a763d3c2618da8800302c4728800102063a2c1368ef4820702c40838e510002040c78082871de9041e0588e51000234841428ef481630004058810702c238e41398e5a82c302c408380010206399c1468e5a820f000413f826b1d2e000413f82831e42040e0008269250103a60748cff051e399a074c283050234ea058c001016233fc1458e5a81630004140827f1a5501ee4f3828104d6343a000ca2f015a01ec0008c931a4202c416988e3007628bc8ca812f1c1102c6000807b1a42012c0588eff01b23c0c78286b91ca203a46c593111d16040c7808937053a3bf426a8ade82073c0c78286590cee22dc77e8103117e041c9228f07091e51ea081cf030cb2207445a895d109e00d415c8dcc81d300ec32c811d12ea3bf449b8a771e02123c83c92450f2622fc783881d0572257401a8dcc816301ec0008d2100763c0c78286b91ca204cc07480b11b16040c780816100b63a2c191910d235e13c417ec48f0a8d058632c93bb1f3e3bf42479186820736fc9fb8efd232e3a2a074c65909a2139c36d8b0f1df902c603d80011a42015c099803b1e063c14728865927763bf410f882511463fb424784b5248a3c02000ca2f000202c40818c6301d1040e0588a2f00020b8c66080e985a628fa058ce85000301ec517800105a60c340b0812f1bca0b8c7124001820601ec517804b000239a467f80cd007639ac35c8e65015a02c46b6811109e64c444e889d51c7213547c4805b26e2398a058ce65119a0c3c73090251bc90006081807b01d20bf40008f551e9636b4058812f1c4d02c6088865913a213547a289371ea23c943b2844513c244143b880350572376a000c07b020603a402580cd05fa0d2c0008f491d5236ac33d81111cb100067f286b90b5a02c449b8fb3163a25740008035182e0d14420883d1056228485f86fd09e635ca058c6b901620d243e7cea3262236922d6c6591fca3a946d3867b00aa2c7410f895d1e7e00d449b8cda86970bf41a58f491b560c4459c434b8cb216b449b8aa91b260c446d482330cee1ae4412881d0fb6228c41f87cf248a1a543e0896f0695364e59c8aa8982f0444a0f8d6296732d3c4d8851d0a4e2d447c48b4c955319647a38da70622186c78f45ad967216b455483111b5222dc6d24aa99b2626c410f81111b4916b67a38f3f1b4e19dc10f831116390bf601d8a2f015a08ac08e8daf05fa3d547a585ad1d5625d47a289371ea229dc24791af060e3cf48128e2694ef047401d8a7692eb13544ba89d1091e14ac8a4921317b916b67a59417191a3c9455485ac85fb00ec517811d015a0bf460b89371ba637447a78ea9235e123c53b4dd386160c3c75090251be1374632c89371f6604740568b1d12ba000401a8cdb119b4f1c4668b4e99b73d1c7528dd523b60ae43af8f4c982f305c7a1821f103a20fc66d8c319e7640947124c1781620d247518f3f06164f1c466cc8d11c10d2610f84d506923a9217ec11d1c9a28bc0569417191a23341878a2f015a0474a0b822b0076444c9fe805700563e4c0258c170cee30c48128479038207547b782fc986300ec8778147013237442478b7a982f3ce48128e22919b2aa46f645ad888a271c5d98529178103a6081807b1a7234f469f85ad19c60c4408884f3068a210441e8fe70fda2574000800301d116b603d85ad023e33c22d6c07b020634f469f85ad1a1e28bca0e80ad282e34e464682b1119923864d8852916b5233681689a5269a2aea45bc49112e916b632c867b06162c741194103820628bc05685ad05a622dc63188e2916f0b4c60b45ef8cbe00e42318c31116d16b67428102816302c446488cd20663f9c10f895d1d46000411cc30b217d040e03d81031eaa39ac11c8d3f007604cc2f78dad11c23d446e98eab0bee20a440e85ac9ba7016c9dd8f45043e20944518f9f091e1a6c5bfc7651e4923866df93f71e8a3aac10f8309103a20fca1383428bdf01ec0818d3f026628bc01d82390096330c7358f871d563fb424784b509563d447a29129116d040e03d8103026e04cc678410380f628bc081830d8096465401d816199fe0b8c69e410380f60b4c0b08e6919fe040c6b68311061a399c326861b1cb50c369fb8e39262e111472d410382c201ec67f8c63145e3e1c0818e3882c30b4c03d830d0bde05847f290031b563aa47a791e122ae2dfc4148e251eae123c40e81d128f6374c47050039fca3ecc58e85ac9fcb0c2c1888d728b5b087c4ae803519ce400c255919d0a9a16b40e8901a9f6719dc33d8ea682c328bc16985ef02c236ac7a783110ca63c8c30dc6770eca11147d94161815a) (ReplayFast.packedGroup 6 0x4ecc6908227008a40440608ef51f5609e44fe4a098102000414b8e8b054634843d782690bea3c14192cc93267a3ad4177832493cf2f845ee87bf17c51ebe04080010cce3c143d786af0d063a2c80882ef1d6a0c5c6f68453089a109c4b749759f560ea23d7c26905460a5c6908e8b1dea1ebc77f89750e7e114c0e8820d164e37324bacf030d721ebc77f93111b160114680933d06863ad4930811f280d1ebe0228f030d721ebc39f8549280e13c475a8317177d1ebe0228d01267a0d0c75a9261026e501a33fc0d9202113d695f858324b10276109920881030204000809d08a608540ff844d0e7e17fc02280d9018619fc27a87710ce21cec12391890e9a176c489877708ee160c277854b165a3e6c2d682ae89eb03640258453042a07fc39f84f48cff036402581ff044e199c808867f0d42462492e85db0f27443c37d467f842a07fc27acd01081b2334198896e813b020404e8000873715bc80a40b18f8a13d204ec39b0cfe0ce468080cf01b20cec120839b0cfe484c7c280cf01b2012c206833b0bfe089c04e901b0c2e49842c2894b138e2f145188bad0f6a0a5403987850e862dca04ed23124263e1406780d90096103402285ff044e07341008793013a02648a4894b00ba0164058861309be1eba3c9c1d1019e0364025840d06760abc2bb8793227638623c9c7890f0e411491c825b086119fe06780d9009610342ff82270cfe1dc41c0873b23121d34a5485db0bbe34cc3bb8edf03ae40542c184c309de2cb42a5467f9a0225d21cdcd01044e033c06c804b0676199c2068793073515de6568445228228c21cdc227019e0364025833b0cce279c7c28297254210340618fcb0c6a18dc340867f104e48e449685d70bb64e3c9cc8f850cce17fc0e88e89202a15dc277861127a20e6c0a5837893cf3404206879312e91036206896092eb233419e8342867316dc87440b1867202c45a3496f94e22d6c0068b6092bb0e043b8494b8b06161434691c28adb271c98689e08343016404b81a108a50ce67f28eab061236b2147c28b15a1068e0c98d748283160c28a40b1887a3c6a040c001016205040d18081026604bc02280cd220e012c12386710f461cfc3b88338810302c40d181331c9a04bc000822701021cfc93080cd26962ecc5e292290095068e0a080b100020a3c6808045280e068c421856d11e7210c02282270ee2114c338820d0ade025c9cd809f277e007c02e85bb09721ddc2a484cb20bd210e909808f013d15b622981ff0ad9068e421921325fe068a421d39b020651dc55d428f9a020114a03828f2772114c0ff820d0ada08ec2b780db22724efc05480af12264d7c4a5456d9f36040c2a2cb6116b61efc5b1428f808a501c11d804b01b602a40818b47067a26c20a0c0b100024a8406680b100024a841778667126e0a8c02282270182050414792fb0f4618049878d4f07021acc2eb81d7096e51240d08059012d0a3e1518227051e15b4581856f08a6113410681ff080a4e6c04f81031f1215144d8456d9c9a199c15182270d661abc25b808f0c6a19fc466915d24721ed420285d10bb64f1c8a6856d020615165a88b5714e242f45ad428f9c9a0a3c8c4874d0bae126e0ed81818136027c2df8180851f1acc25b9177034751b4466833f0685050694884b5003e017402b8059013e040c90981650a8a145426585cf0baa176c2ee81d71a9e08340d191bd157902c600080b102820114066828f048e19c43d1849a907f2b445e28a31175a01dc5b94339a8da0ce41a1449b907e1cfc3b8836f95e62b443e08af0851f1cfc680849b019a012c147926102c24dac5188771070233da147c0cd0096047c10981d3051e4624a5485d70bb6210c0818dec851f0d0c1978abc82c3114c930936b17863d3c3b28f22828302c40008667044e03348088297093634040a0901f1f7e4b249c68213277216dc9308bc317662f145db8bad06de2ef20a0c269019a012c0b0828f028208440e888f3088a28c49b5935d032634f2479cf251e463a5c6cc8f1f068f1ae49884343a9ce2f02147c0cd009604dc229926126d638920b0c123023e3934229926117821e4ca734107851e09d475340b1800202c408381611a1e09cc695416184ea0a2c74b4107808a501c1a38103020e11144d88b4708a608340e88a1102c2345c69e82d9068523364f189db0f7e2782407c1131c41130e0f5821c868f02a406e84c308a611340ff8215041a10141a38adf134a299457589fb288e203ca4448b7998a32ec2ae8c44868f011405483468f271a8492e43439a2e34fc68782ff0686210441e882b0c4b402c15f44c3808a501c31284c315a118962228d2b1e4a3a5c99e8ec6898701141a3c23b01b5037e32e830b205102c605880df00010c360868cf081bf0114a038793020609a441f9011119a0b4c219830d201620f41a388b701be338c83f84c2861b0c341458f251d8e0ddc6cc40df84d220fc80882d30d06040c45b8d171a7a34fc6738ce3061a34dc11186bb014a20dc41c84550cae00dc42487db114a1b645b9837d1a4e05143e880df11e6189437e48cd808a1e4ca03810328ed22de1458a08909f271c19a94768f271e4c41fc83f1a760a2c790483f851e0a34695479384d2529a058c001008a501c058879302062aea3c9c0a9134a16b436dca1715a116b6030834b08a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d43a6844d08a61ec4213820d03a6073456d81051f6a1d14380839e881b00040b086cb01960dbc423936d24bd0dbe97a8baf142e0cd41c440cb81960dbc51791151606425c2fa8fa903a2073458185b724261d3411a87770e5229da1b7c0cb224244542fa8fa91606484c84b86cb04564db405681cd0836497c7b980d312920f942ab85550056460c6cd40cb81961cfc065836f019a012c63d832f26d63b6417f8303056a3aa46d593f5171d0dbe06588b506dd0f265eb87c317a10dbe9ef8a2e81971d341b780cb108e244c22684530a9a109c10683c90f7213c422981cd03a6113421387b1081a0c9415780a90b591ee64d889db13c627444cd898f137e4d3c2f688f0881b34c411386a7052e08f419286af136108f608294bf2269032e1b7840d0712227c63d833711ae2f045d9823d0a5207e414a80ca83f31abc90b8ed505fe3a92065c7b90e9a1ddc76f85810b0e51e411382af064a0f0c34380cb03a6130c10e904503f11ee611386ab0d4e0a8c2a691cf064a0f0c05481eb01fe07448bf84c2881b4db41b7438993b64bbc4e3436f945e0dbc365884724bd0dbe51780ad0d96497c4a481630f120c3444f86cb04561d3433e86a71aa631a20b0c16100010b2e16982ca82c30584206804507120dbc7df80cd048e1146315924686df058420683890bea0114113936d06de085404782c31086114488385810b06161c3d884252512151c28284ff0bc21abc034893d1f250e26a368389019a012c1968544881b058451786cb081a1ee49ef836e8f7317d410a936724bd0dbe1b7856d067e0cd45a3440d945e4f7c0b08389a8da233419a854482c30e2420687b9042603340b0804a8f731ee420693b90ada29ac2bb823b11ad1ee61c48a2f0d96497c0b1830c8aef2d1c3e08b62881b0d0c554873f068611342298427081a2bd21c4c67d0712199c15182970d5a1ee42fa9213277223e49f381cd03a215dc38147b9808a0d0c22684530e7e1ec421381d3039a4db43a286af12dd1d1605a94d121424c6c7da933287132aa41a185f5145e02b4365867d1f4a497c9f381bf1ef21ee43d987450712074488386170b0244623dcc7890f7245ac8a24aa9945e1b2c20d925f0842499a4aec2270ee225743bb4a77844e0a8c8c185778aee3e5a51fc6670fb928262928f3e9303089c6a9495d8ce22b4a493c52723a923ce6608cbd09aa32ea460d113095922d6177841a901f0204861830c8daf074c36b4793819a012a3c8cfff11811b5ea0c8e188d73388c13b8df08d5f1abc6bf82ff1ae51abe1818e048d27338c1818d168d03330416c815289e308ec89c43c98476494a1e1c80f19e10c968b18d390222338a186c2a90d0e50ca112c30d1ac502069c482b080030894000808109e20c9488a92131f0a0f0c04f8d210d723b3a1e1c2250002020427883250b6e3c6411391890e9a1e1c3c2846e864b34047c283c327720c921e1ca3f26550c967818f05242613d47c285f104d2033c2b683251e02260433b8add17aa2fbc52b80e500e6362c9938d20864b09a41928f04844b13c40408001044a1a4c1e1867f25fe52a4213873f08a61abc57589fb134a009c53243c38d2610cc3ae8f031e0a09a477a873f08a608348c487870f0a1a04780877112ba193433b86951b9a230c42a826906fa0f241e18ef303260e3c69082951d151a4e98784d11e063c14113889f23121d3449687870f0a1a4c50b86b98cfe1abe780874d1dea3b7c06787928d271d7435c826923063c0432686770d2a2b7445f88b520aa1b5c1698ff71d6a0ad45d087c3171d08962788081000234043d785ff28ae022c112946d1dea114c1da83b3041a295a112cf050f5e4dfca2b82691e06022c3d786b91dea114c10681ff12de1a4c780864d0cee1d941128c05174e295c5518791228d1a4e134832585460a5c69083251d1513c600080810d5e13c42db91211606484c34991890e9a089c77a90bb0eee0e049f592e51dfa23cc49383b912c22ef46999352924f242c5218a4b1a66118451e48f3924e2b7c5728d3319e91a4e27885b7222a484c8c4874d0f0e1e143bb8681844e1aac15191831a42240c6f9890a89e33c0c98786930d0213c47808ef50e7e114c3b8820d070237343c989fb032623cc6904793852209ec6908e8b0df300fc95b44f19e0a1a0478086770c9a1d7435c82690d2a22f445091890df2282427881748d031a4c39f845303fe46242ed87930d011a4e7829189113e282450b86811e0246242ed874d1e0a089c77a8d330eee1a4c14885831c6a3482340c5db044e199c0ed904520321a0477e8a770a1a1454091854c94ef150c77f8e3f09aa2f7250bcad115d61f0c5794a098f0a1e1c3ae86b9044e09a48c18f010c9a19dc34a88bd11421be427886939e021d741138d3312ba40642a18dcd1dfa3bfc01b84d50d25227e4b0898b0f8625e2357c08100021abc780889f1412484c77a93b90eca285c5784a3fa4264ee41b78ef5142f1d945e183b914ad28263d7937f06c5227e7808f031a02227c4c0c7651de9227e5f08c050daa2bd21b1cef50e7e114c226876513c208340ff840517c22ffc5d3852914ae2a8c2f2943921e108961128981113e0d8c5d347af9a020d0e1a180b117fe1f0c60246af8102324c00086670f5e484c2fa8a090d664f5c357808f0b6a1a0c30994491d16) (ReplayFast.packedGroup 6 0x2302695c357019a0d725fecd2b17fa3a5a695cd2b04de536472d4d2b99fe09b4695488780a601546d18887178d396692e8e53930e25dc3e1895e958301845604e359bae0c7a702c4c71d2537ce3dc831e9bb70c6c6ebc44919d9366e224831a99eb33d414f8947a072251a67ac5bb1fe23ef43bb4b7f9bae366a34dcbcd091a36bc24a87d910ee231434b869b0cee2dfa54dc22715350c861908cf51e4209b47334dd38c56098a69bcd0f1a7a34ec69b8ce31a56345c32b8c7f8eca02aa472c49511c92ae60308c7e891b12347a14a779bae376a427c4bd109e3b4c7518a771b4a0c5455c484f9bae213c6e984d51db236ac75488e51a79376e7a08d9b892e34da18fc31f1b35375e24884931a75374e7a784d51e8136b67298e9695a70e6c5e68daf178e36b45694dd1a512098c00c81631f0136be32686531cd12f365e68f4e9b5b0e6c5e38ee31b260c543298d17021e125c8ba4d73a53a358a138cde51be209c471149d782a630b418a8c7082d7194c11989d7104a149c0b5431f863e35cc1898d7e863f0c7c18c8e829b4733fc69e82dd1a2d366e6d18ea1062a3b426ccc7510bae025c04f85bb1fdd364e7218e39062a35b267accf5064135d62278285041a2c321cfd2c101523fd406d804324490a461cf8f48850b0a147338cff0522396a142cd75050a0a1c69d4d759e420a246954d5b9ea23b5c18e8da89a4f3b4473082dd1e7533d613d82711cb5097e130825f0c56003c1234ce78f720c6a66dc4f116030c6c0958a3495371d348c4877120721a3454d49ff960227fa634c25f04c2006495a4c178f6a24b47fb439b87363aa25e6ce6705ba3b5a580cb0104e209f467f4a73936629ca5e5c1ff03e92f1e58e8daa975f04ac0eb4b39a7b2099c2ed86890f692c766b682dd1afd2c3e329828925661e2a584cd171a7e0c746714b019cce34ec1378ea694ef3d0469b827d1d4528d69a38df0863728d418d8eab06263b6a51aced11e7a0c5c750496fa4624e4c3dd858527550c867538e39050e3a5a18dc32106363a0a41fd45725491ee622493988d9f4dfc9554681997a19fe70c8e2089e313c47558e83063a35ca278c4f1146a0c5c6d644f19db60c8c6bf448d9cc60b74769439f9daa0b74732439b9c720b7474143638efe477496341a3839a3e5c36b40b58d9e3f5c1e4852117d5000600080b506c61a040d18d0107360e7c423874d15ba011439f85a10eee03642c385bb09e2414404f8eff0f7234844a880711d9d0e7e780874d0eba09a44898ef50ee211343bb8427084a16c4045901506fa3bf4779838f1d160a548c98d211b1612547018b4d01c22a3a1cdc1a3000202d41b18681192619f4333839b0d6216ec4b7839e873729dc34041a3800202d41b186811a021d340d1867f1e06285c3ae80450eee16ec2df85b107363bf424680cf01b20e2404f82470e72348441f80750791123645a848d019a012c826936b0e8b11841e4467f83460d8c00080b50d021d346808f030e8a19f433386b1202219fc2dd80cd0ade1dcc9df87291dfa299c2a48eff09aa22d2533c89f2355068e1b18001016a1a046808f030e8a068a45ad2ed1765068e3a688b51d6a068c63d8a67019a033c0258b2526d60ad492081bf0f120fc41be877094cf31ec45a8eb50e9a324c1c48a670bfe036402582b5160206fc46c8789081a0e940708fdc96032e849208b8e94cf1d742468a3f8b761dda246d019147d068e45a80450d560a5c1518ef51a42123406680cf00964c1c592936b00fe1f0c925856f25da4bac0d18bd6891b3a2c3558eb51926299c0618c7b0626469c77d848d03de16542df84c31c112b76106845295a701548ed4a2f82c60b42340ca2f1e061a0420d8be7019a211c2e1816315a631ec206838901c2362c8688f9b1d160aac5544ad38836036406680d314ce4a247458aa9942e31ec125808a94cf1d74355914f147f153477e8eff06921354976480f901e34a41864363816a00046808a670f5e3c0c5548a3f1e023f3c783837d0ce246dc022824701b20d8a554cf0314ce1ebc53b8f011f9e3c1c1be91b7089a109c3d88ef50e7e2aa43b281051fb2362a554cc9308a60d8c2638e1894ef324c33e82a31dea1cfc22684531a421ec410681cd03a6074470c8f971b9a1c0c0c983a509fe254477f4a6b84de3482533c7af0d0210842264981821e362a4b7c4530d921b1c70c484f978e2f2c3df8bcc8e8b089c1158a2e8db7389470f84d51c411a0651786cb24bd02d668080b48adb0abc2268a6708a505860b0826b04ee399a0b0ce3905063a9a05ac001016a033c0b0440da3522a220b0c5ff081a05842db86172242036426f81cd00963c6420d8a2f0d02089c2f087b12589103606c804b01aa058420d8a2f0d0210342b685a1a0222c24123456d8e9a036420d85ff1226113422984050f62109c0e68f97074a1c0c08286870d5e2d345ad8b5113621684538440d8712235c63d4161819e058406c93b914d615b446b857682c3036402580cb919a0cc42a240b58002058405a80cb222a2c0c1b7c36f275a213a1b7c6db134902d60b08001016a1cfc0659381175e285c1968792816b00040b0840d145e032c1b780b5089a114c2129289041a022c35789b114222aec5ad9023169d13c6a3c85490dfe1c041cfc44d08a642ec3d881d3039a2bf44c040b5808a)) (q (ReplayFast.packedGroup 6 0x419094110736033c1ac82691a0202d41528da3147e014c02f875d0d56249c10681d108922b4c0b5831f0326062451e898f14a214ac148405f809650441ac8a3f054a0e6c2a288cd1c6a06241a5805f19da29fc224808b0722349a190c0af01b202d4367832086930e3c6514321800202bc06780d906b209a468080b50096030c1cd8321179a36bc33c83490eba1a5415688bd206652a406780d906b209a406180d50e9a4bfc2138913278e0264278804f04a50d262a284f10636109c9e382ac864302bc06c804b07360004067835904d202d41528da300a60c843ae8349063605aa1a4c0af01b2012c0008dd701690c8605780d90096000468080b51bb6151213dd141195907ce6098e1882d7349c2198a3f089e0e440e8824f15a620b40c983c6816b02bc06c80cf06b60002057c001016a0bd4057829306ae0d6412f813525cd02be05a800105ea3ddc0b580af027204d41a987af19ea1dc480c87350db622d2057c001016a05ac14f82f5009601147bb822706b64db4a3f92c101b63e4c05480af1a0209ec90d81f328f2459c4ae867314d109ee000835b009607cc67a90392032143c69b8fd31d4a3d2479f8f471daa369c32688e483e700046f9854482d702d4022800105ea3ddc80e83591fe2091c3d185a1024204e4098862d0c962c44a368545109e36b4771827b1d4904fea2b8930816b00041a481390a9a04fc05a816b1906504434381f3069a0a6c02592c1179a28fc5e382670eca34a45838fda83e702d40b586871a0200041a481390a921534240813f04524a24131801f0b4e0194000946d084a53542588d7482d700041a481390a92153409f80b502d60d3414d81f300964b045e68a3f0eca0c842838d291d5a244a283cb6117c230149bf86d524862e9a190c6010f4e0e7c2ed921a82d700041a481390a92153409f80b504520d6406080d30642486c98185d502d651e49d5875126f90d2600080b5027e0d24066804b06a604d48f98c6919d90d2600080b5027e0d24a0888930a0e12341a6829b128e012c9608bca8a0f000405a813f069234044499411119a12341a6804b25820d2a246c6871e264a2413184250eb2019c3db85db0d8e0f5a1a4c001016a04fc1148e4d069212341a6829b0532251c02592c117962c44955863515f6099a246c349000202d409f835901a61234586805b25063b1410690a2891b00041ac883f29521124142c285143d0d267268001016a04fc0b5834d0532012c9608d01119a4dfc955834a82d708a400083590182034c0b58b0d00b64a0c04d85bd041a056c7d581a882d734040b5432196822c1ca0b416ba8da515c9528284827f02d400087af027e04e4a3c946b21d104fe3d7875d016a0004695826905360a644a3877128f604fc085812101760334025867f178e12345e68e031b4504fe0008d2b05361ebc3b88299128e51ec3ae8d01116a0e243a687770b62141c5de834926a63cfa05ac16b016a000409f82eb01a6033447086a70a9a12d419048e1869a287c55d820d08922b6c18f46a782d602d4000813f069a0bac06980c1019a238435388f3063d1a9e44386a691c30bac06080cd08921a9c44388e11b27109c9e348e19b5a364c1368df0910f23845a746a7a9ae3c7a0b5c0b5000204fc17586a700020d340b58c8317fa287c55d8449063d1a9e05a8001027e0d340668bfd143e2bac10681d1205a27ec6ea8d3903263c7a0b5c00117fa0d3450f8d9b157504fe09f800100961a9c098803b06b24e5406d82a5073602a4057888702d62f346d79039073609a43ae82910a1e3f4c8ed891309e21ecc18f4927a82233b2353c001016a1a9c09a804b124e33b2353d47f28fa00041ac813f016a0ab435086ab0d4e4b040258bcb282249725e5c54d05220d2c5c3d34f13b52b4e6e48dc505ba376251fcec71e460b7472d41f3869a120458893952556132ca659344827f340405a800103e604fc1a689271a0207cc0008139016a151409f834d25820d1490b8ff5084e0c6a1a2c34d1c6a012a09fc545027251b41a2813f17f907ce68080b50002151451f88cd03e60d141a6804b124e4b041a5803b01b602a471a434586b20bac1a24a3f82620d4c5fe946c83e7340405a8001119a07cc1a682a500964b041a58927a8221b3a1a5c2911b46043c5e38ced01520d2a0f9c54506b251b49e693d70d66030406982eb124e49e451f8bfd00ae4e6c9e38f9303e528fe24089d717960c7c287842508921ecc2e785dd17fa075c25b819f21a9249e18d84f1084e4f1c5fe434586b2030406983451d960c7c4ff88f380ae025c87793c6868b11241908a1e816b000469580b5027215343d786ab02d751e487440b5800234ac13480b50f5e1d740b58121017604c4066804b068a19fea088fa323110d16569829082d702d43d7874d147e000405a87af06b60bac6808389116a31ec3a680d305a634ac3ae8269068a3b8c0b58d92868b3b7c8a482ac816b000469587af0d421a9c05a8135019a012c6808e591bca504499740b58f5e000469586a10d4e340472c874d06b60bac06980c10d561c7c44f8e53116a473c82288f3016a299c1a28e610e21141e975892707910d163b6870b12ea0d1421881b922262e1c28585071c3207c205ac38916f202d433f4e599c9a3962730c555045a0e2c1b8837503aa073c0e88431226a) (q (ReplayFast.packedGroup 6 0x1149e982f70cda089c98184f106b61514918818520ea11242c9858f0ea61d5c0348f750f023e4c1ff406380c604ec08087dd10ae1b3a3eec7dd054d2ae606686f08ef303443bc4887823e114a42bc11f019a1de672a804a820304ec031800102024624360878510ae0aa4a5687790d4224f449d864890af04048c4878500021b048c5813b00c61b3c729831b09d23934a63431b8e9a48d480392cb0b7648340fb410182760004080885709c613a444386af063602a42138df8910f00042748e4d0a8a41d437086e51276425242bc13b0202018c42b87790a89215e0808001290e215c054934502a2443c4c080da90af04ec03182a705521abc1348886820348c409d80010d9e0d0c05490f70efa41d42c788570dc21b942768e5724da07b408048578276018c154834320ea1d5c3be93e921ee04ec367806300024f9455c80950986384c42b8e08957300041a1877d02761b3c918806304d22ae42a485011c32389c6f88dfd267a33c255cd0750eae4f942c785850efa12ec833880c926f3ad4782933d1a410f0e26183c31c11221e49b8ddd110e2ae23bcc6af063606862138f9b054d04ee031813b06a61de209dc00105f204ec8c59189295a1b04376413b80020be41ad813b01522b4c27184e91bf2109ca43831b0a8904ee00082f906b613c40d084e9027643dc2a2413b80c609a409d41a180020be41ad806304d24e440d090f70277112409d4ad3873e4e4255ccea51cca3d2c6d38e1b1e7d1de666d8dec86d752a487b834286ab13a40d0d21b034218042ed87788277389c6f88dfd027638820d0c6ef0d86486a064c9c713c21f144ed407b901a13ac02380c901b5018e03d81a100c60dac55d4063834201ec1aa800115761abc18d80a900c6462c8c484270bb604148a68a9b89d22e42031c427221e3fd40a8810500c6395c960898128d929ae3778601039a40ba51acc6319260b540a9449b8ae204020d0c07b19b62aea09dc6bd2622358a03dc13b00f628d41aa813b00f6058401d81a10002113454d8a6b084e3e6c24d4a6b81de1acc25b8bf4827729ac5fe813b0cfd2a6e6388c6304da32b2535d1b3000129a639894b682b7030c0ad9190946b04bca4d8de486ab0d5450b918b12e10d561aa86cf0152000403d81610cc200ec51a92911c9a04745f4939b096e29a47299185005605f45fa925d01dd29a60b0918b276d28d602b86cf8d5e37b21b5c6af023e28d20b0c1611d160dac780407b8d9e01ec7454a2d960237b24c0c6e724e10d56000898105f204841aa49ff8e6244c24c0c4f11bd925c65688aeb0f8a2bc2427c84f19e1257625a90de83d7047c0f543c7878e305a4a3c2ef255525165ea8bd70f7e2f42498c68324a9249e1cd937f28ae23a2081c103208523ce341868919be244c04041eb80c207ac7fa47d7a50603a60748e511a420a24780430186021f5c64947b99dfa125478046938d263482192c3250f723482472c297096a00fc9b044358d0649fc033843491c33b143bb48d38eb2414a0c0c18113ed213e6b1810f1c4120fe8618cdf04cd1cde16e8736905b36ac16c8d7e8fbb04bc22947b993023bfa112c2251c111ebe24a8fc10fb11dae189812b1e751cde311881b12891bee6d383151da9016602c8fd08d5f1abc8d344a58eca2c3a0c0c76b0eda12940c046db945a09dc13a8d3a8d9f01ec5358e508d4f199c3ee86b3063613c42b8842702091a6e8cd92a10ce21dc233fcde51be209b470945078b6216ec80a427193fe04ec138449b8e9a4c0c2789189246224ec24d443580ca10d21e3c689259e0b221cdc6871ba10d7e4498189a8ae4a0a05ac6670ee102be33388d280bf11243db40018002017c05780cf01b202d41498358816b000402f8189282202d41a5d41126fe41020c4c00100be3ddc11380af01b2012c06785ff06960d6c1ac835f0ee219c439d87290e9a244c80a939908921edc2ed84ef0312152c18f893d23550d7e000805f015e033c06c8359053e0d2c1ad82270bfe34042a2835f063e113c0c4820d03a207340ff8971064209ec08284c70e020e9439b84ee86bf03643dc804a8697000402f8f77015e033c05a834b153652a400f845d0df6109c7fa434b8002017c05780d9016a012c6808ce70a890c8652b8a590f7e294205acf770f5e1dc439a889f1535017e05780cf01b2000402f941125564dfc1ad405f80be02bc06c804b0186033c00080b51126368c1ad8a3f02d62f1c493820d03a207fc56981931422263c07089ea82d7505c5839192816b017c11480af0186033c06a80d90bfe000405a8b0d2812016c14c93031f260d7c0ad820d03ad02d602f80af01b2012c06784d10002368c05a835904d20a6c34d8bcd2072139c843829129e62ae424b8bcf178e2d3407289cc816b02bc06c804b1b4602d402f80cf09a2000468088cd06b209a414d869b09ce0a441a5810f00c22f1a02fc001015e033c06c835904d202d402580c3064250441cd805f179a36bc33c816b0eba1a5451f82ad117a40cc1e38d27089e0e440ff918d278e2f1a1e3c0cf01b20d643b8804b282228fc3ae8bcd1b5e09a406180d50bfe11241e38d93178d0f1e33c8695117a40cc02a80ab21ea0e341c78ec306fe0d169008ce882d700041909411015e036402f80cf06b2340405a80c30a8a0d1415685b3278d017e05780d90096) (ReplayFast.packedGroup 6 0x1afc27493fb060e19f4380926905550c1e00084e900f6018c35f8307242e15348f586af184a24f43a694790d5633e449d886a860f000403186bf09d24fec0998b01055508f671f8bd117ba14645f541e58c0206ec2f041a190ae3dc2084c96d16ea25a44bc8461141102565bf894480f701ec000809505f22e3403186bf0dda18c46ff810906b218cc56285450cda3e74a0882ad0342113c18f81ff1f350686376866d171a30f203dc109012a00040e4844900f60d6417b867f143d01ee04a800103922c14990909f290e1df40848063069a068403d81e5055a3e6c0fc81f709a208f44eb84ed039e412211ec44913622d6c7118e211be2379470f852b0bdd07e627481f791c230620f2c1e5012a0d340008063290e1df408486bf0cfa403481d93e50bfa13a47c587a51a620544a0041e5800202541a68063295a3fe460c41a1812a0d3400081c9160a4c8422494870efa042403182270cda4f4c60c85fd0f4a13a43968d31235604146b984e90892213c4d8413d8df63a92084c001012a0d44503800100c60254286835106a61afc0e48413089204840988bfd1ae62aea04ac06300020254084813d0342079435f819fa95a067a0f2d32502c251b20d0c00102123cba09ec109012a000403186bf0efa1ba443e804b1e5e28d42718e191ca90426031800103ca04242a28afb027a0684226413d80021afc33682fb0dd9042604a800100c61afc3be86e910fa012c0848a3509da07342294109827a521c39f8d310efa02542fe87a500c6000435f887d03ca089ca00867d02121abc5b08b5b14e2003422941e5812a000403186bf295a3fe40cfc0d90dd9063e11d86ec8297138c70c40958002018c35f81f9012a4c940a586eb28da19b40b0414b800207e40318095264a1cfca43909f0116052c0b08abb134a2bc45758adf14ca168c446414b80023cbc04ac1f90002018c35f80950dd615140fb8afb123a3e6a04ac063213e2c3c186800100c61afc33e870303f24f943308b0f03921ecc09e873f290e34c484f877d08a60a9c25b8089012a18040a5815103ca08f20a5c4810a1e175486a819f031e052c1c141f9827a018c000874d108e29ac3ee8ad309664bfc0b08abb15d627ec5658adf134a40b42d280f71dfe3a9453281f9060e0c24213920f251636c2259c74d0d7e53b42598f668fbb29ac3a6813d0002018c35f8913089a109c6988b0f05520a9c33e87dc961f000403186bf27f529ae00080630d7e29ac580c0cd20192b4e35f866d0dd6452c3a680af096716ec86644b18a1e1e7c2c190ba827b00042748063027a485c259800109622b4c58084b309e121f63748412896712cc2748000896704f4000806309622b4c2a484ff0e02153435f844d055e0aa443e84270f661ec4212803f0966022404a866d24ee1bac32486011f26421209ec00109d20004031813d15b703342c8413d8002018c2588ad30a0a2b6c09e8b0182c22aec57dd1eb0d5d04f6000806309622b4c56d8505124a1abc55d8107027a114a56dc2a90cda306487293c095a71afc33e80ef27ca1c0c25a85051f164fec15344b1800213a4258800100c61afc535d14b145b52b437548e18cd246fa258c74d0002018c35f86610cfa1c0c28288e11aaa3e2c25890cd0dd5238647080010e9a244c49bc4e90a99238603180010d7e19f4381853326024032441c74d24911f76a5686eb15ba15b23abc2ab21920c922b6c03b0132007408041098ada047408482aa8adb02a42b64711a8020232382cf471a72125479f46b9a18e1c447b84125824a1ae470446a79ea63b1a02ec09f21c216ec02e84b885e7116c22e92e080c7000403182f30002018c056819c8b2704446b141f38032478a05cc501017104ee0569098819713a40e681f30d4e044c65e84ec80c7032c00080630cda04ec2c946db807e2382367c2fb015242ca2c9d231231217442ef82fb20dd041e36d81071d1504ee8c580ca82031cc464340cb80c6089c00081010196164c09d86cf0fba1c142298125027a1abc98185450efa41d42c787530eae144c7ba906716a22d3c5ab8e0716991f760008063019604ec01f866d019a091a367c13b0196040408e86ce827704043ee80cb00c60004229844d084e3e6c3579303027615123eec063019600fc08080010d9e0d0c83a87530eae1f7242bc88312c11f7611382fb0152036c2748e4d1ee9164e0658063000204b61518f2e82130abc79740cb8196040408441078db6041a065c10101961cfc03181010196164c00086cf068625c43be88271f96048c0964593800209a407793b70c6a4e7c068902a825b41d43a9858f0b0a1df41138e4d09763dd49f740cba462018c2c982690202000433682fb00961f74229812d019629ac09d84e91c9904ee17d92310cda089c83a813b14d51f76000806305f6011408086cf068602a483a807b01b618042c2858f09d212ec3d046a7992613b22c9c00100c64edc1a194650d4e1512084c2af0211041e0838d0e89e33cbc000412d926e3a2a084c0011e5e018a080c00100c619b411382f7020213c40968e4d0b260d4c123800f002206142138109090e1b0c26386ee8b2728b4278c00100c604042788ded0a1b0d4c79744878a1a3f0c24391c282771b8484a41018002018c17b8227008a040405480db09c613a4726835b22ba37e2080c00100c6)))) (q (q (ReplayFast.packedGroup 6 0xbe41ad86bf0d0e1c0c84f81f903ee381487e4161800247ac03d806500c608a405f86bf0d0e1c0c0b080c90efa0894192830909fe0d540258a351c310d563be81a10aaa386205fc00123d6019403182292606040c05f89b082c300048f5807b00ca018c35f86870e06427c0e4877d074243f40b08355258213a4702435585f60ac20b0d0fd00ce003c35f86870f661c0c114866127ca0a5c1fd8f8b09461284377832505a626c40b092f2869f11240e4412f825e3c020f7c68708c901ee031800100f608a4876846520a61df435f86870e060e6413194ad0e4a007c858407b80f60bcc03182290002462c3be86010d7e1a1c8f2407b80f601940318229000213a48b3854908b219ac40685f9216101ee03280630452000434186610d5601ec49b86bf0e0607bc17989fe860319b417d86f284c33cbc074413f80ca00041c4810195360c92068c95313b502fe192898106a901ee981806300021984341822924b9019600080630202019417c8357082604fa032c00102023cbc03191eb00f6040c2328ded15761514a2b80650fad01ee00081011e5e018c11486bf0d0e1c0c94282630036007c05f80d101d201ec4b8834f1d9501ee35f8a2d0d0e08a403d40d18d7e198413080d080cb1a0c330927f254a1ac403287510b760c021a8c2290d0619840ed86b084c31a1c114932507ae3d9a09fd23106a2515c09f846504c217442ef862b20dd1196469907488271a1c944903b06a2427c24685330de10f5e29b91330b760bcc2e78a68869f1094944410180c60004134810105360a641a991eb07ae37b45848d5b25f21d941a7831b89a213ac3d7831a869f018c080813907ae00041a982f3026a0d3c114939124620dac3be80c701762b8c46090e686370c6c7a243d782020d3c067800103ee4e4218dcda5063a3b4a178c03308c904be6d483031dad0406097810100021cfc63d8271a3d6040a00cd45726fe4c0c03182290002067c133854500324ef4081419fa95a4972097c1012606018c114800123161df483a898127d21a2439f8107984a099c081801903390406031800102021afc0838343295a23ec71b41078d0e1afc114844d084a1c0c87e801b003e02fc37594ed25b50406000873f0202215c8f580cd0202000435f80630d0e1c0c3be8107033e17f47c587a5025e4e8a083c6870d7e08a40834161a25e1a1c13490fd061a013c02d93e5091e0582080c0630d0e000435f822921da52b4080879108f204f400f8025145e099a080c001295a1afc03186870e0644743c781010c861164179893d0a664bcc4b58b7508c225a2080c001295a1afc03186870201058694c8692820308a4080413da0be1cc435c412583ca435a083c66d0e22192203dc7310ee1018e03d813d02c2018c1ae810680c7018c09284b1000105861788107027a01ec0928a1700020d5c17b8270820f01ec09283430e9a04f450b800102c2041c7e286db00ae1abc63d42f180c600040688125827a01ec092835d000201ec09e812505e2438c9db827112e10bc617b8356824b1df409e807b0002018c35f812521c64edc4b88161020e19b401f824720ce1ba417893bf0636485c02b939b013616f48c784b8824b04f403d90e3276e25c40838125027a01ec87193b712e20584000866d020e00fc12382f106371abc612419fa0d6306209ec07b0002018c35f813d0686067c0f6c2f903d9067e03d813d0686000403186bf08260f5c0cf831a87af000409e807b0686104c54d874d00c61afc25b84e301b21bb43158cf90b060f5a25bc13d00f600041a1889f1ca6018c35f86f127165322258c6bf29da03647ce4413827a00041e1c0cf1571034635f94ed01a23e7219bce5314cd07b6a5686ec827b01ec00081ed05f24184000807b03da0be409e813106b504f6000807b03da0be41ad800100c607b4a088135027a134427583c30efa07b409e85fd0f4a0004031867d066e40ea09ec00100c601ec25882f9282230642c8900d0cd619a490883930b06163c67c8c251dc6104c09e44b185f2120609c835a882712f45bf8bad17aa1f145e843c39ac6388c6fe8df119e2387c183c315068107be2e784b083db01ec000806303da19f438091eb03de1abc15782a7823a52120f7d14b184907b6183877d00f6000403186bf06120a9c374804b23d628d427681ed055612040dc8f9a83db0a9c2fe877d00021ba402580630d7e01ec18491eb146a3da427683070e061e94209850b096e14349f28c250192235c7458eb506263bec3d981ef03da43549e385bd078514363a690ed0eda317a25bc11f0ef1104e00080630d7e1c0c3be85fd0f4a0cde7c5873527c904be0978778854f000403186bf00f61df41848307082647ac15382ab09023e6c0dc8601226a4614649893b12020cdc4af44818efa01ec00080630d7e0bcc3578480854f000403186bf0e0647ac209807b0efa0c2425b850b0a1a30941538f9b0c0206e489a8c7119260bfc0a9450d8d560a9c01d8f9b229207ec62a92d4896f000433091eb0826018c35f807b0efa0c2418382f30d5e30943a686ab096e15b489f893b0e6112de03d800123d61abc6128757136112ce71085931c11104e00080630d7e01ec3be8309060e104c155811d15f60bcc240cc251276313a209c06316020002184c22727f617f43d294010e6a215a183c00100c6) (q (ReplayFast.packedGroup 6 0x12c65508a5523720fac81a41c787d2071a251c6091289128600d8ae8893317f4a1d448d954a1efc551447d8b8e3e4484d44798e720e2a232c0e50c1d108e2918bb6882708b4113838487b72e9c3df8ba887af08b431982270c8a1d0c1c240bf924602fc46c418f8a32063a0c1c51d0305037e13a80de879701049dd43b9808a1682058d0db0161060628c8180812b0edc04a40cb8772032a1e3c26f0e6d0eee09186ce83cb155c0f243a58c9a49121d0c27722ad0e6614a86f886bf207c83b435584fa45c21a8c0c30f010cde64293be864f09dc401431b8e72476218ccdcf1e161574788430da36a2eea184d0cb22d90c0639d876e856341cc74c41f9836e07e2142c957208909c62ff83a521f5099619e8b8484c7153c2f5888484c30384193421984963a3a0f6c415036e03840f683da83f3105c1ed41f7836e1f845bb41f3884a53c48e841ef8b0206bc7fb8fc883db434c9d241a1898a4e120cfc40b0e19063e230859b08fa12620c0c4610bd206020c5c83321350466072851d076e11fc402880b109622243fb8095242a0c2c08c4189805e1f9a0c1c0e322021fc4927418188fa3e620b5c4c509ad05862be9088829b1f045d3413fa67247244ba413d81022962097c0db227a02a42c684ac801f003c00f8c52801f314c0f9800f003a015c46041258bda06dc2bc41099462041e1db808a819706441dd83b316e102fe95e922c812b1d1c86e40818f82295a032c3bb13f9018e2fa82012222185200cc4111efd000603180190002019417c906080c7018c00c80cb0102018c00c806500c200041a9834d2852099ca2b80a902d5020684f806300320184040406580c600640328107017e02541a1811d14da08a48c2803b0212060c0c090c2821304745368cdf04c9041e031801900ca0184083927f012a04240748a1682130194278410780c6006403280cb9e26515c5a0409580c600640328f1308c90196031801900ca025405f806106861df47cd82570103464c040409580ca018c00c806101963fd404a83430efa095c084409580c60064030809501963fd421193ce819701940658107068504268c98f1c820f018c03280cb0efa0064000809500c208a415893cf0d064fa435f870307f6142442b81248197221c00c4095808a000400c80a905f6018c0328061045202547fa923701b616b4271834301924bc4645877d01950256031801900c208a408f845324c20d0c4b0934a81033ab483a407b94ee1c12032c06300320184032829d052a20fc03d915b010101ee032811d00310196031801900c20004a56807b017e01949e78095246e3fd410c82570f0a0cda04ad0ed003201949e7807b00c600041cc918b0efa10bc35f8725221e47da032c00100c6006403d8061052e1dc403280950e9a099c3bb837d273a10bc7fa40bf889a07ac229407b800252b400c8063045201ec9e782b104b61d4469481631f76048c08f8779278a4b2c3c790ed23160e6435f900d021204f203dc06500f50256a568635031d01ee3a68001295a033c965406580c60a5c8a5401980c6019403d801905320d7403d806300320a641af4019812a01ec032806300324a1494186870d16041c05f8abd020648c44d39499115e527205fc06300f6006402d927f2506019405f410780c601ec00c92850d0e0622080c0c11f26074491d401980f6018c04a80650002040400c82710a890066000806300ca01ec04a8101053a016c41f801918f61d348c4915b020624b436081f305a10066031807b00ca0254080829511e60062080c295053a0c34407937b06850256031807b012a0a644498464812b018c03d809503de4a1204ac09500c608a40008101260604bc3be898120ea4fa43448106825f040403d8063052a0a7483a94570d1250ca080c07b00c60a5414e809500b6019411480010d0e0c343ac909f0efa0e843db81630316032461283cb23d604bc080804b11ae1cac6c58eb50eca038415a8a84820300ec42b80c90dd21b9c0d086b90aaa1e7c7b4802b1f2607940a68f7303a212ca04ac06300f6016c0328095250649fc05fd0c321c10256031807b053a452a03dc065000202548d98101017e025403d80630a8a0d0c49381028203040405f9303012a0194031800106ba0d6417b896f231211241a88284820302fc981809500f6018c000813f124e4624081835104c22aea05fc09500f601940318001251202fc8d99325068609842128eca817f0254031868704c6007c944800100ca08a405f903b06ba52b46c1409582c202540318101053609a403d80010a8a0d0c1a6945726fe1bc41e38b091ab64be43b2831a82c3018c0808001295a0254981807b0452067c31a8160812b018c080829b00f6019400086bf0d0e40ec0f68545119a0d0c1a686ed0de21e4433584c71f1624dc74993d9084a07dc04a8ed51b4e0c6479b41f79b5234ec0878f4683db000435f810100f607b20b0c2f90dd9040603d800123d605840818545000247ac0b0810300f6019408089b082c3000403d80650d7e02fc466832509d20c04a7682b0817f018c000807b027e1a1c35f8229295a113422987b1084a43f400f86490aaa0734276938a80f7019400081612366000403d816100c624c405f82612512427c4b8416180ca018c114800102c20be41ad81f72606427c83a86890ea6099c7ba92c083ef) (ReplayFast.packedGroup 6 0x151a0f9cb050025078e9db81c7a0a6259a0c5d0c7247901d684083cc80db140c036401b82a2443c92d4013802634d400d402d96a6511a00dc07500262c1c54e801300ea006c5838425213a2a8c48d899b12322c544f580d9005901d6169843300ea00042018863114e006c3e34077804e2f9203ac1c700ee004c03a875100021e543cb8b07084a211ca5480d929e211342b786f70656062c5ad8ba101c2182c20b881502e60ca41248a7f0756161c8fe81f3221e36ca0c5c84711fe26bc4de89cf13b2169c20b92a30316272a0e3c07700ea004c21288470896036485594f124ce289c507890712a234cc4fc809f082e15349138d4480ef01dc03a80010f32004c58381c7108e03640f1802d8322004c21294a9215653c493383a301a636642d3934f0a9a146401641e39a6224f44ab851711e1071e03b807500021e640098903120226c442380d90b4e26fc9a788f080ef01d403b856f108e071c5258a291422166406c80f7148501de009844b131d01d600d8bff00264b9c106816306421694466854507b6009c07b89e680db2f442938bdc8043034c9f6401b80262c1c00d8aa500264b9c106801b02c600344ef8a55174a2d7c07083bf15de0d349bd401b80262c1c3df8a9d0f7e004c3ae8163084a113c2268ba116b62334106834d036e105c19083eb1d95004e0458013042a006c010856d2782210c1d992f68043006c00980d9160608549098b7d11f215b49e08843233a1acc03a8a568037004c00d8021131e085447c856d136201dc4e64021a426004a00dc013042a4de2009c08b0042211c2d9801b0a16071c2b781e313be2a8452a8bf702f6167c29b8813101245f45778309069a08ec5e9801300d9078e42385b3038e078c53789e905622a3403b8a6306e615b2158c917122a29bc4cc874d0b76244c6798b8114c6041454983b3049603946b841e3908e16cc28581c70ade05ec0f182b10a6e204c404884d058e15b41848aeb06e70d341b943098e9a244c57542c7876645f42ba859f10762d52158c1e302f6211c2d9850b038e15bc4d789d90bd60ac44e580010f2a01dc4d1834d0476004c29b93291022053c34e84d680ef09a41d980770496027c68688e925122d0468a42b1935e23f447f874d0b76244c6798b81134604144e983b30496039c6b841e382f6211c2d9850b038e15bc513898d141e29240db80e103c6204440a869d02e600043ca82b11476426c06c8a408037022c010875d05a610cc00d80010806218c45387c680db01b4994401b8042211c0e3856f0b66179c16380010f2e1e5400d8309095212c42508a5d14c211f406c8a5e896305e41d991f5151d12a63a685bb122649dc5328919236233cc2918a94861316942b78847061212a42b680270962128455b8ab308fa2ad2258d1b9111a3edc45484a111d62b5a254c1790b4a0ecc8be84b723ea20148e98b3686131d344238913061215b455d8acb004e40b447843098b4a45f425b880523a62cf200dc847038e16cc00d899b108e0c24250c1c7069a4f041b9c23b0026074499443098ade2764184899f08fa03644d043098b4a0ecc0bc89bf0612273200dc74d0b76244c2c8915b24ee1dcc5c086a5120226c44d2925d1aa60ecc12586bf1d3d004e00d8013013226a2163c5e7108e071c2b785b3131e27ac50885b3083203848dc88151f6e05cc45488eb056228e42cc888d01b228da158c74d0b76244c2c8915b24ee27ec35289090b2653aa0e3c20d0b7e059422982f506bd0086158926f094212c415885fb0002071c1638ba313ba25f45c18c0314a62a7c4bd8b5d036e45b43bd8799102620240b880d917be43e42bc872f0e822fb48d5802115da0ecc284402182e20d3411d93290036004c01089a916720264154867509523e22163c08b09622a8c25884a114ae143c2d285ce838f05c48e085fb0aa206fc8db878908424e8406c80d306ea0dcc57e82c721f24aec0e3874124da4d5a258c2b124de022c2588a9d0a1a0ac40b888cd02f20edc3a38545083246e44098809109a2c5c1ca8361070608eca36450d89420c82258c4a101161efc1908aa5001a114c466850d0a890ac604585b305622a8c2d982b117fe1284258850f149a173e4f08b61004e22345f0450f8b66114c4f08aa316c2143625b8a1e896329344c889ed1426223406c8a4485630ac4045448d801a29f2158c4a1149a143419082b113be2a845af84b12372053c409880908fe45f403585cf15dd0ac6250850d064205e41db8a4d0562142c00087950f32143c54e8b5b13b62fcc0db88f701c22194a1285e928d90ac6210848d16b6499c20c92e90561143625087bf06420edc2f7850d001a2a92286d3c10a1917be2108b1b091914de951853703c117a60a7806b0b9f244496c44a1a6ca059410690b508a60d3417a835f265216f425045c78d42518a2d6c45b08b212e22d0c089270d166e1c581490709164e37b925c8b231d3c2dd945e8a17142c540850b167610645b4456d943e114a29bcb3b137a038454045338bca178c5ed40759486292c51e80750d22411a1f5c177162e0fac0ee451980e24d6a287c7bf17411436304945b0f7e0f6c0458321119a2a945fd841511ed142e2858a79082e2cc2285c415171514268be85751ed513c63cb8d5889af167c2b144b78b4a12ce8dc83eb22f91236423848d1539))) (q (ReplayFast.packedGroup 6 0x3acc3b18ebc81b704cca4c80da8c4b40cc3124689815a238c960467f84760e0a0eac1d5274d19d6956807c83e707cc7128de505c63822010c6cb0a09005e00b80208317005c0c540d7802e035a24cc017093103f600b80fc827f005c09f4101802e04021b1c01706c5121e00b848682b7005c0ad4649802e252a0c2c0170309191e00b887a8c87005c460463f802e497231cc017224518c600b89808c5f005c6444615802e2b120d2c017034917e600b8d328bdf005c8e745e9802e2b0a079c01701e5179e00b94008b9f005c4da407f802e01fa2d9c017259916b600b919e8b4f005c95341db802e076a2cec01721ad051e00b8146817b005c05e43ff802e0ffa2c9c0171f55164600b92c68af7005c8c140fb802e03ea2bcc01715c103c600b80f08aeb005c35441c3802e070a2b6c0172321154e00b91aa8a6f005c8634527802e354a28fc0172129146600b90448a1f005c6dc450d802e3e4a285c0171f41142600b8f748a0b005c324402b802e00aa281c3f70001135e602869117ad12de10d845288df0b5c9a041f59e1e07d477c446988d239fc16d8eec88d30b9c16f8e4a88bb030c06a845c81eb325407a8c3e88bb005c8898f6c88b71a1c81d445985ea0a4c95443a3802e50a437686410d7e4972158c3db1741034615880d10a3a148c5ee42b197d6254c2948bd882830b0c10a814105610d7e0df8ba685e716142c784bf09ca1302031c1210272018a060c0c1009505d62fa82012441058600b846e81ff1744917402d802e08ac8ef40258f063fda00fd329048e18bc39e84d6802f007c00b81cb1315007e00f87bf12f2147c00b401f805a260a00bc02d002e23b400f898a802f05840ba8fbf002e007c4b2801302c218fc31886ed1e3251fa00bc2f3002e25b40b0801f02ea15ec07f85311919005e4b08631003e134431f86eb0c8600b43a18175002e117422d80250026012c9828f57059a3bc416b8f110726036a179c01f005a24d44c141f58ec63c420b7c5252301058600f8979131600b43df898281ff05d4321845b0c624afc00d8fa6805317cc9f3401f805a005c31f80290c8e009431c8631003e03fc4c1896d019e4b7406c890312ae4ac4025816112f24bc449e83a3221e038415a800d1abd058696e895702ea033c481802d130614c47c2921302c232344b4890b12c2538448d416182ea3efc00b802500260854883853101b5047e00980da81ff134407f817512f225cc2f993e712d211843188639005a1ab44c1859d02ea116400b801f1f7e484c48180991216149c0398d4b0ebe1d94a068899113622043d5816108d103fe016863f0c62182442b80130dde3402016c0ff005a25e43e18e9c805b2584016873f005a05d422e845b072503fe01681750a720bcc08f9108805b00b41af890a805b240c22c817502de07d49f8896900e603fc4b085f5127a12dc7d482012242246c28b80e1082200b2142c4911a8d07d62db835f02ea005c00f8097013214d435585ac82df240c0b7897903ea14a406c896c83eb25e407f896103ea1f0c5ba41f592f203fc4b0905911523edc0fa898b25ba255c7f092f1123507d64bc80ff0f8625820b7c63f0c6205bc87186ec82df51fc2ff915528fe03fc02581f502de24844b0939907f20fcc4ac41f5a8fe3c6422e863f0aa6009470c82cd06be03fc10e804b11b207d20b7c0170052009400f8921256103fe009804b1606438c07f884702de112485581f58002191c31c8631050a0fdc4c5416f803e00a40098025002e211c95890e3009618fc31c863102de0014973893d221e099c3768d691bea0c546f140ff8026005c01280db108e17fc22c845d0a0613bc0fa801f0052004c0128017256205d4025855308b612dc07f844d165a386471541f582ea07fc0fa84270a0a52a2281d0e3002618fc31886ec89b3110c00044d786f20e1a1afc17508b6117400f80251e5203fc25b8d3125c6154c0b2921306be03642a6889509ae2cb470c84d889af004c695874d228a18e400f8267127a18fc01282d108123adc74683151b190d7e79484b7003e009407f92d30c724b8c133893d0c7e18c402582cd0dda51fc1af892106b610c420486af1d6e0b7c78444b7927a425c009804b0662240a258c4e91f0512a639c91cb071511b63c481bf08da3f1c1f844a18372367a23cd3bf22de0e2a225c24108f110ce96e843283f706e40fd908e8867107c953922486bf211c0b2820d26ca16fc7f4845323360d7a1dfc459129a1cca1d5c201085a02fa1b9c2e505b21a9a1a6c3d124990c2616f8d6a858f37ec6de819319d507ce0f982e105ce38320f9cde105ca37aa0e3c0b30b8a3e8c2f04013a602004c87181c680db01b45c341e39b3a365c1c78d76838f004c0f1821511f215b49dc834d0d6617cc84f81c722a9078e169843300261e3c000840310c6229c3e38013213e1df430087a703c6085447c93b90ada4f0435981c785ee071a0f1c0130efa18043d386e320d21cf439681c9290e07cc1b9899b03c6112419483a30c72209c18489810d0e1c0454a82c714e10e8e48d8c8886e70b4c21980130f1e00042018863114e078c00687c8865307448e0430982a2006c4c041e380261df430087a7213e114c2b693c105ee078a163c0e5058e1d946198d791b1e2be417f8b18858f30ac6fb8af916310ac62f9910b22b2) (q (ReplayFast.packedGroup 6 0x295a169cbb308fa2eb2046c2d301191b3e16986ce8d5b0b4c35646a985a61aa2345c2d30d151a2616990ea81b70b4c06d467f85a61a22025c67f00950096169802489030b4c240412f85a604ba3b6c2d3125d0e8e16983a288db0b4c23641c785a6071a00bc01700950eae16983aa81af035c02540138026012a3abc2d322bd02fe16980be83df0b4c0f741018202012a34dc2d30d351d4e16992c08ea30b4c60b474f85a64a7a3a0c2d32551097e169825e8e6f4734025473385a62e32398c2d311c50ee616983b88c8f0b4c323472fa43a012a395c2d320dd1c96a58804a8c6318c4025419d85a60672388c2d31c9d1c361698c808e0b0b4c955433b85a60cea381c2d315fd1bee169885e81470b4c05146f985a63e72379c2d318311bc6169919a8ddf0b4c6ff46ed85a6237208dc2d302351b9e169942a8dc70b4c7fb46db85a64c8a2e2c2d30b891a86169947c8b4f0b4c892457f85a650fa2a7c2d311bd140e16993ae899b0b4c8ca44b385a63f8a230d343009502f605e804a88970b4c950443385a647e220dc2d320211056169925287ab0b4c89c439f85a6239a1bac2d320d90d6e169841a86b30b4c7f8435785a63e8a17dc6e300950be617d804a85ef0bdc02542ef85de012a17ac2f500950bb617c804a81a7034c02542e985d2012a175c2ed00950b3e175804a818b0314025424785a6091a166c2d306ad0b261698358856f0b4c164423b85a60d6a0efc2d30de506be16982ce83370b4c166418b8dce012a09dc2d30dd9046616981ae81e740fc02540d98316012a066c4611c3e145c0eb814f019a04e4556804b05ca382a058c0f309990236a5a8ae2803f0234045801f180202c4009804b02c6066a046c08d003e30040588013009625dc06c8a5102322a7409d819b8a062e8209dc1ff0026107c91685a708ba457c3788b25007633da08cc11916b602344ed801f180202c4009804b03da2e840e980130842468a08ccb5b011a276c00f8c010162004c02581ed26f22e8206cc0b10026012c04689db16b60cc400f8c01041a4d9460d8f9b153a07b40708ba128361bc4592813b1ade364414f8358811b02c4009801f1802012c00083f71742033c59286f1011a2a749858a5116b6106406c8bff076e108479540d9811a2a745ad841901b202c4009801f009600040678b250de2031c9858a51071a1ce439f835315d64ba412383b31d3e397c63482db1d99036605880010026012c00f8c0107ee2e8406786f1164a1e542108f5a811b00040588211003e3004009804b12ee0fdc5d080c7083e03c200fc0b1011a2c145d0801300962d6c15a9487153a25dc6808c81237e19a43008e4f02a64814282902f039a073c00f89db073e48fa00fc0b1018e4c240588013160a427c4bb808d1a0232048df86690efa481428286c303ca007a046c0b101b2023456e40d98162521c5288a9d02ee03645d081b7011a17f405880130096113439f840513b6077440a817316b6393c15a833101c21c9c6bd86f7268a04142b88bd1229201cc68940d994a202342fe80b10026012c3c190af086606fc69780cf17fe2a7404589db076e2d6c19880e1192236244998104811b02c40098977011a4c2c106936502b602141ac408d81b22e842fe80b10026294408c81df02f202340e59225018642345f98a9d21d606c42e9859f082a43cc39a881317fe20244268747076e066c1ca800107a21a82046c0b10026012c06c8ba116b60ad42fe8e4f03be2944046823b000102361c680b1002625dc04683cd0d260a842f48bff076e350211dc1530bfa02c4009804b0e6a0e045ff83b71c820b9c766879d019e1aa20efc0b1213e022a08cc34f0161036658280b184762ffc377804b01b2077c54e80cd13b600043be8bc112ee07ec0698a51086e02c46809069243a419c318808b0dce1b8ca22872d17ba2fcc2a9874702f2179c5ad854f17d615242bf867d02322bdc5e8423ba1c603620efc3750476000406c877d0dde012c5e0897709b21b6c680921d17421b9c3188bdd036e1bdc833872d17e6154c5ad8beb01ce077c1ea82b686eb46fc06c423b978210445ad40d998021bbc0258bc104762944066816513b600043cb834307ea11042df8b330e9a2e8454e84a90ee6036449692cb0e524cfc00d8da0847730045e086f90df6022c60086ef00962e845ad8705153a0d0c2b78bf30b3e08ec57584b3019a276a11dca9d0dde012c5ad8789011605e4381819104761c341ba8711089603344ed821d01c2358400d91888e2315bc5f9859f0116053c1bf90b711ea20144038bd11f6e1a742b091b917ba033c4ed470d87060e140a781710e2647fc5f947058d722e8237dcc010df62f02381cbc1075e022c37dc16317421be61fa80008ddf2f043778c0107f20002377c6ef05a62f0436d91bb15391bbe5e08ba107e60002374c40b102e22e236dc001088210dc82e8be70f061cd45ff816301162d6c3a3817b0db6276c8dc8813109a0e541b08f168db7033406786cfa0ba2f9c3348c1924622b8a35cc5c30685056e06a815a85ab054c35c82d705aa318a35ccc9305b63182358ca2b07ee296a356cfbf252e0f0a354c043039e13b489e46a78d062afa349c01320261a4a350cdbd032637ea349cf2f0f451a4679187631e9d1a2e7c286ee83eb07d434582df1dba4cd477a468b9d82) (ReplayFast.packedGroup 6 0x1f5c30082b903ae06ec0de85dd238247ac33480130de60d4c09881390242031c35686930a221f7431a80ef0b5e16ec40693b5097903be804931526660eec07742b98fae47ac33480130de61e743008043039e0e0415c86e30d8640bc3908fb50b1200040a982db0fbe04c409c8393097608f463247df8eae1e7c90d8c648dc71b8c00947dd847a1e423ebd04f00250cbe19789c68b5308f4148454b8a92152a0adc60d02b5143e2d4850e8c4f189c4d9899c8f9b355c69d82df1a391f260028cf68f57315c61c855d18b91e7e28b80d11f1201b23ccd02d003d1e467008e2105b6379a304c58d0b12155c30447818b06161c03444f789ee349a184cd6f163a0b9c184454b81a20a46148854b05be0b9c724454b9dd60b6c73e40ff8a9603fa3bcccfb05be3422184c3091add1d2616d8c4c8e5f19b402482468e4733b40094147828e05d2373d04f0d864844371c669294119163348fde88d317141f280b683df004c10a85f5058607bc22743e388d22f320f7c42307c607ba302c5f31f6a2c4a15bcf531e421d7c79340b78b8a1b8c05b82b68afb4d2477d44f789ee0b7c16d8e7289ef39141738ee08847075c02184cc832f131428d841101ce108c0f081970afa13da28cc441000112b63a990e086cb19141b2441f845218121dfc787083d0eee1df8d228773250c71e408f8066023a101c3b90025070e1148518804308ac01041a7808a0eea0bfc22d0e16141208ec1c302fe080c256811d034d18ce04e8be28347074c0d1427784ee4f82080c0d30201121e24381848237104c08d41df8c66089c32081df1b0d065603983bd0329032e8b08cfc80cb01944f880cb13f91a2e0a986478c8e0b5c16f8c9a8c8f324c16c8cc08197032c5194627821629cc4d98a968c1301a40154605a8ea1462301c491092e346416d8d028b8728fc2e18e4105ce3b322e1c2db05be397a2c7c2e118c20b8e63382e518c50b8617182e105ce326a171ccc105c6324a2b9d17902a6330416e8c628a47191c37644f198ee31e43cd8c7088bb175c2ea845d0e4632fa1b3cb730f2a13c21b2c5270e9505b60b6815f00550b061b28367058233f21b3c2e305ca33fa1b2cd251a120b8469e42c185ce3482093c2a5024e0d72005d00b0fbe0d941b3800b0c4e0b0228cc0a900c200aa24ec05307c21972169c2d31779117666785e0804319f4010444789fe2de2211cfb7115220544478e0f0ae6440a20fcf972311101e2dd854286430fe4190860287f3007c29489c68643007c190857117650c8621189c683f32fc429189e283db007c9b78bb283932a8c3e28a9c827b1d2433c8396817f1b2c0d740a18cda1db2047c651092a0d52040c0bf010217d400f813d014102060f6813d14b202fc0098a31011e27ac1008fa90101028600980a0827b04f405fc08f13d602fc3be860103da53343d384e9191902fe0d8808f13d6072451880bf085a28442bf8a29056a07b43828eb500c608ea0f6c1b1000102fe04789eb036202fc1008000817f072451881b1011e27ac48490a5017e11740458a29209e4dd42038f3a839306c404789eb041200020d8c08f13d606c40e48a5907ee0fe45148a31083e07fc05f41c98362023c4f5948714620fcc51486e711b106c60098a31011e27ac09e8a5907ea1f0451485c314ad04f60098a31011e27ac3be86010e6e1e94a66801f0f8a1de2047c08f039228c409e924b003d04f60e48a310362263c04782130bea3ea409e41c983da28a40478a5900260fdc0d8898f0392022c50881f910b61f349d280e7148e3efc00041ed8362263c108808f108e127419041c9836247cc4c741b18392007c0d881ed1a6a022a0f6c1c9003e06c4009808f14b217d410a9367145207b450841b18392007c0478a59146228440d883f51452058c04591b9102a1fdc3e08a57224210d628b9382836328440708a3108223eb40478a59086a06c40404435888e400443481b71f6e28a4a1a92508363072400f91210b6e17d47d4874d14623eb40858ac70eee06c44fd835d12ba0eb46498d21011610d4132c2791d1506c60e4801f046a1ca42db874d0eee2b1c8908a1101c2042c0ec89090b8e1aac2bd85190c7e28f437f90a1148e151c61691fb036209c20e4c609011e29640e480130642000442393588393023c050d24b1461023e3be8601011e1cf43d2408f811e438c52b8a3103921bdc050898f0f02438c52b86011fbe3afc98c8fbf013a1c4c5258a3d148e4f6c52140a19212072468086bf0a3e1bdc0478a310efa099400f862f0e0228447d68a47141a02843978a43098a14748a1860502f606c40db808b225a28a2050c10b0d1650540504265811e438c52b87c51461072604790e314ae28c43be890927d2340483a9231011618c42c2851f0f1a28a41f987c5003e407c132898e811f427c045817b160a28a40db81c9080a284448491bf1a0219a4396858f003e023c10a8a3d221624e428b86f70aa6480c523458f8396438c52b8dc3237e1cb46808669160a004c30087111452284415a909f011605ec0db8a4b039210140ec8909001a163c4c790bd111a03848f48d5f148e290c28b801b098e121a2c7cd01237e19a48718a571422427c0458b051452004c06786f3294241d4361858f0f224e94409884d165e4c244fd479181ba039c28a8a468f031f1400f47798e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f4c25f403780121cbc1bd8381044e155401b8cbb198a324c65184550cb61c1c027844b07f615d414b8c1319861adc63888bb0cb9013e0048037195a0e04662858b0e5e41c43368049025a089c2eb85d50b1217342c084bf097232fc0e8918502661bcc3b1812f185a14547ec4037801204b42c48581006e12fc25c81d102664db47d7403780121cbc1bd812d044e17642eb85890b1616342c0844b20c60fec14b84bb124a069c0a983f105ae323c64e8c6b16de309c1e883231655002609685d90bae16242c5858d0b020024338837d017a00dc25f8f95009e040c2428f770e82054c1f8868b1922323c14b86ab01de449c1e883a914560ec45114103801200dc2c08589097e02f464982a12039013e05e810315ea004c004858d006e3e5405e837d0bb2175c242901d02a60fc46488c3f191e303489383d1144627cc1d68157031100de01b82f900120df405e803727a6323c6498671025a089c2ec85890b1616343a7844b052a31ac1d48b6f0de6327434686df0a16054c1e88317165500de0048671006e1bc4242868a806f00dc2428152806f002405e8af5020600fc1be82270aae088c80e9185187e32546478c9b184e051401b845507a202945a288370fa2013c13a415780161fea081c2f5192502f6004837d091e089c2ec85d70aae0cac081848502a60fc48c281570c8e2bd405e8217096a0a3c6228cbb185a330465e80370cae256c26a8a05106d0a3e0a9832b0c8e004c1be812d051e0f446528cab1852329c65084d5022210fc4e1428f82a60cac3238af50026175c2ec837d07e204b4147843f195e32c4a058cb509aa26ea147cac913720cd459a42178656055c3238013044e461410b828f188e310c62083d104a50a3e1139185051e0aec6528ca9195631b432886bb04ed0aee00985890b1616342c083d1057630cc129932c85770f4400982bb106e212441588d505fe094c2fb8c6e85ff32cc1c78c74851f089c01f855700b609d6060802a84a710fc1468ac8842f0cac3238c45197632fc6518c2d198200dc326895b0d7609dc41b8c710ffe0e640c8948282af089c8c2822305f23cbc16b844b052a311465d8cbf194630b4638803708aa051405287d50bed040e242858d1f2a16042c484bb097e0cac096822702ae09ec10b868b01de0fec0d381030afe282a10bcc13195a0a2c13d858d1f2a004c57a844513e9055e0a982d7042e2bd400985d70bb200241be83f1044e155c17c81570152070c015804f051e094c6378ca104ea498a147c2d7181e307c6088c0907a20bfc139838f118d055e00485810b1212fc0a982d7044e19c417c8793042e2bd40098555018218243418505157e1adc39a828f02ae307a147c2d700260a3c61a8cb5021a0a2c21f8e6e851f0a3c086879713c50a3e2c4858b0b1a1604996825388820a3a0abcc110882352207ac5d90b9a075a004c0f5001212140a98c9f198a0b5c57a8013189616340ab8c211f2a32e41458193087e27d20abc0f50012332c2428153193e331416b82f919aa195c6258037091e089c8c28c370606256c41b900b10e620f423184d5199a12d46688cb9051a1c6a07ac48502a60114096848f0bb216242c08f7705ea12fc25c93d3053e036c458800105be1b8a004c48502a604b4247833f01ea30fc64a8e31006e21bc43a8879206620043f5834b0d160024797810b0aba09a40498123181a49f46134009987e054c022868b0eae3cbc613826902b2055c0048c91224e112c14a8c9918d619e418a8252869730fc718887711a2196c64982f90fa6326a19fc48502a6011411385d70b9a0cfc65d82d705f22bd43d48cc90caa1e6c7bd88c92016256c6178557230a070c60a86ad18e50cfe1a588b7067e157409b8c548abb089c2ab85890b0212ec25c844b01790cfe2a889d9090a04b419f868b067a0cc40778b42867f15440098af5067d0d2e32d848502a6011411385d70b9a0b5c17c8af506961ea4467855d0f361aec2e78721230a308c4ad88390db31f6c36c47218aae301c4f1810d1846070c61d86ad84ea2bca2e7c5570b12160405e84bb026e1eaa242c12d044e17642ab85890b9a16049b681d70b9e49aa1a5caf5069502f604180bc8697004c2a8833f0f26276219fcae5067e2ef2096c6ad1d0a04b429d852f0a7a089c2ec85d70b9a0114274834b0896106c14b82a10d561a2c05681d70c123a6c6a784848dcf40dc13d8080890b11341a1434b825a13a402286ad1d0a14ec29e848f044e155c2c48581097e0d2c34580ad090a00aa1a5d3c9053e271400086e305be0d2c0a946e3999233544308c490f2a156a356ce85070204b429d82270bae17342c086ad0f520744061816d0dc61b9c390841b0d56114c1a147218b021ab40e88227018605b424286e28dcf3ddc242c485255d1b8e742812d0a76054c00082df18b51ab6274812d8baa16242e6858109de12ec09684b88b5f0a843bb43bb8e9231521c9c21500010ae668382db1a3903be0778013237e413a0dec7611ddd03be00986690fae18043ce80ef08a61cfc9dc81cd23d61bcca5086e7037a1d5c02282d50bc106f6373921b0f3e00040a0d02f02a60b5c64b40ef8fae19a400986f301de112487b40ef8cd2004ca5087d70c020ae40eb85dd0bb248948f5866900261bcc3ce80ef0ea6495c7fa80450282486c3cf879081df) (ReplayFast.packedGroup 6 0x35c02740db8b1616341d485d70b9a1ea42ec845d183a32a417f89b71441035e06b80db092a1f6443b88c5074a335c3b18cb681b730443b18c2081af162c2c683a90f5e30446078c09040a040a062ccad197632fc6628c130ec61eba01bc2f50092054c01b8381010e0b7c12940878b1616047bb87750bae17343d4804902a632ac4308cc119aa0f443ca8baa806f01240a98f770aa2002480a8065206e021c6648cb5189232ac6678c1f092a064c01b83d11449021e17a82df006d01969e4838680930bd402282271ff602b446d86db0c5a1bc430440379eee154400490150b16163465688b71976328c65f86712792116481b8c1304f60ea46388495071e286a005c5d90bae2c441f84009801600241ac8048801700242a893bf006e002c150815704762bd2005c08700120134113855701e609340628009006e002c3c78551277e1aac13a403780161e3c004801301ae09347e28009002600dc06b824d042e1634813800b009a15449df82270aae160427380ad00561684044806527e61b9c3cd8c49183e064c04040d7801201342a893bf044e0a8409640378012004c339838106f6046c0098009010e01341138557049a00dc062c2af011202b401540378012085c2c5858d010e0dec1d48381001608849f984f1006e1e6c1a4808a806f00dc64d4087852e0a54555405b82d22f12005c55100124efc005805b1d0a019600485511a160e041ac822106fa0a84373806501b6326a032c2e5006d016e0058009009a15449df82270bb2175c2ab85890b1616342c0825109820a3c117801305ea461417780d7018a054c02d85a1010e0e041be873507e204fc0328cad1886328415d8c90851f160400580090aa219cc2aa858b051d09460058551001219cc2aa858b0b020944147c7770e8509462a88009277e13942eb90a880931544024400b80160942117c009009a15449df8227045d09d67c2834280171544004880d001508862c485510b02002419b8359049a1a8c36f400b801608841b6894700123ddc2a893bf0d163a12110c0f300160dec2c680090aa209446858f950aae15541bc93bf091e089c2eb858b06b209a483882970aea1a8c15086b70932085c110824d07ba1b9c226843f178909362a8880d0d1508862a88c3f193e31ac60691270442014c017807d14b628844868a4f0fc61c6438a8629049a285210bc21719210946004804d0aa24efc11380f3045f04b41ac4217995a1544172880d1969055e2c485810a7a4f72096c5570b02030c27385a1005503ce2a8800900933a149df400b8aa200249df8e8500160cac004804d0aa24efc11385570b1616041ac80490d1600dc1728cad1946139c056802b031a168414b808b071e31c2024c0090aa2203201bc00906b20cac0268551277e089c2ab858b0b0232d4655868b09ce02b4015818d0b420a5c4298c76801700242eb85510b12162c2c685cd0b0200dc005835920e203cc19b804905261ea465a8cab10c20ea40818c7681e7002401b8551101a326a005c551277e17642eb801301e60bd46488c93191e326c428815307e20f445c9840115ea217456683ad001500de01b8c9105ea0024339811a806f0024339803701b6046e02486f11555040e1c78b8881b700241ac86d3009a15449df82270aae162c2c0868b09ce02b4015818d0b420a5c5b7808a806f1b4c01b80130bae17343d485d905ea324c64782ef02a60fc41e88b92806f0bd42208c92801317642eb800907020dec01b801315ea036c08d8103045e04b46498c8f14f60bbc0a983f107a22e4c5668401075a002c42e412d80120e041bd803715ea036c08d8103045e1b4c2ec85cd025a055c146828b04e61174278868304a208161028c2082af00dc57a801315a200241c0837b006e2bd406d811b020609d4117412d825a00241c0837b006e2bd406d811b020608bc00982ef02a6055c13a8ad482af004c146828b04ea2ed40ab8217194a32a460784d5096a329a0abccbb02ae304c26a84b5197909d621f825383a23152117ccad192232e4650879b042e0bbc0a94217802617642eb82b307a20fc45c98acd08020ccca51885c823700dc00483810bae173417c87a88207036c01b811b02a6214464d8009196a330421f838119aa162c2c6837b02060ea457a80130aa20e6c6698217159e0a343538cce842f036c01b811b02a6214464d8009196a330421f837b0206162c2c683a915ea004c1c085810eea1a7ca538251186a307c188828b1561046e004837b02060e3406d80370702085c08d82f91969085e64f8c93191e0f440059274823700241bd8103006e046c17c8cc082af33142a8858b0b021dd40ab8cbe82370e3408d82f91955055e1468ace823710fc1e8800b1251040e06d8037045e2bd4009800906f60e0411385d90bae1544081815307e20be46608cd5193632d4655843f07a2094c38b8b9316ce333c34f838f0da24a24278410381b600dc57a801300120dec4288cc1193632d4655843f02062b9c63b41038b1216049529283097d036e01b82f4809f162c2c683a90b021dd46658caf194a31cc663879b071e1d8c5c440498cce046a01bc009009204b411385890b0200dc027868b26da02b42ae81230266182425f80bd852e106a027c009009204b42c485811eee12fc25c829f02ca036a01bc0090b12160439780370542)) (q (ReplayFast.packedGroup 6 0x52a4363874d1292032c3e180f1154a0004083851907e6185450b8793071223dc89f924a81e343b402789490196394c00083f301a603ec0fe80f081f7013c87690ab0f0a52a43638e5300b625240008615142e007c06583f301a6146408390ef24961f0c07a91b50bc6176c2eb874d071201c4104808b02f2403c8fa851703f20f2407d816684133664696405b8e7652a48558785009e43b47298713003e25248da87390aa6000402d8b8f178a2edc1fb87971d0a47c445a405b800231ec00f859901961f0c1f98bf10412016c5528e85032e22d2104c01f17e2146c0fc92d11169016e63d85e30ba245cc0a784a10712016c23241e38cc6164207ad0ab0ba21d342b585ef0edd029e33880ff00260e0411385df0ba2075c1018045042207fc180826902c2244c3ab844d08f21a6c03685490c4e14cc2cb832b014e03d40f18d771aba3394307802f0411077e11390ab0f0a52a43638615040503fe1138013008a091c0b08913243e141c07f40cba4822e8202ec0cb05f2013c87680cb002642aca5486c700ba28b2065d0ed019504eea548949082a013c00090ed129238f427b84370276077c1268b8f21da0fdc5458417169509362bc823a83bf253c1fb8962827742ac3c294a9027638f4027844f026a0744350838b0e72154c2a5413b819e42ac3c2804f295215bc22781d123820e2c2fc87392332154c07f40cba95a0e8a02ece8512920f7c27494a90d7e1d3409d86f919f2033c2df831b071200044e2833b00ba285c06580710361056e0ad8d43092e3d620adc493050903b611581de81d7163c398400781d6001c0764085810a056a11fc0130db610741cf42359d760b7c77f422185ca0b7c6e3421b8442086a0face3d0e82106c33881f4845f372c16b8dce83eb07d4110837308de1a4210dcedd04363c42110cedd05ca0b5c778421b85be3b0210bcdd30e81082602983e1281d0236195808d1c7a02b4102c3570b8a3862046c2e105c5003e04e8f850bea05d41008c8d2986003c74280c309d2160404686890f460e0408d41e9880a2c7c20441bd844e08ac71e41ad852a4a320b4c6bf0a3d055e3ae80c8827f2bd4156412d808a1d5a08fc1d3205e13b436b411b9b461de417382db1a3d041e21b800081573aa476c8dab01563d3a082c48d171103ce71d82e71d5d017625684eb00b901be3008be70d11017e7a783411e85007600e80ee802b01bc00a821b096e04e4883401594064ee400a862d00be008c2248723002a03cc9dc40f59b7636a416f8d8481e7004c12082c8815f0adc08182df037a350202fc8450596004a011c0ef042a00762749106802b004c027805f003a008c00a80af023e20647c280991f1a0b249dc40af809e086c482920907ae17d4077915480bf4ee402f85f1015e03cc3dd844908b23ddc324861681e703cc07a410382063cd43af8f3282071d943b08f6281eb017c05780130de2002c2f882090f6e112430b92090c320b247be82930f02011428686fa81e71ec450140c582761db43c387b4815f017c2f88819015e0824009804f1406112421292090c3214c427481050b860c247ec81070101017e16185810b0e16d42dc805f140603bc0628013009e112421291070272151c3a983d505921c0413393310559031605780131bae1eea02fc05f058502be4228013082a1d4202fc581002611647bb80450e8219241a98a870bea08547b487b1089d013e58185f51f5244842db94c300be445411a804f0e7202bc29385b700be44542e3835c815f1d3431a87870c7e0d747be86c90476021c3bb80c101a63864a358608810f0a943bb405f8bea031411a804f0b6e184c057805f01e6021c71e87290e72154c1dc8949235a137c1f240f3818a017c71e80ad0e9a24b48c4878705a1017e2db874d0eee08d402786710e5216dc58180c51f5202bc0798505104e1e242f7867d00be2fd42bd8741002e10c2079c787077e177470c40af818a08d4027855524620ce433183d30042021c3458af5001202ba062c2350b6e12c406240db9a42099477a40d7810205dc0bc8994818b1cd491a40878d961afc71e405f83d20ee45fa86670c7d013e2fa83291f51012602b802a806f1cd420985e8801700dc2eb858b00be17642e681d707020dec027803700260e042c082c30002002c043804905be054a01bc2f5006e0a7c032c131138900de0d680c505ea3ddc02282270bae162c0e880d7006e0b7c0a98ffb015a5044304812b0f7900de06281d11eee019401b8551001240546648cb5199e307c6248495032628e206bc0370aa2002480a8cbb182609ec65f84951471031617a806501ea0e041bd800b010e0124002406985260d72032d3d305ee19b411385552462154c379845b04760b34090823f0186182201bc0650bb2175c2c585cd006e017c0eb403780ca17642e681d7006e0bdc09a823a80cb00dc1c0804f8b160bdc2eb85cd0f4a02843da4037806e0dec2a88009202a00dc1be88b70bae013c2c582f505be054ca08804907ba1ef2027c0370aa2002480a837b06fa233a01bc2270bb2175c2e68045006e002c03283f107da3fec0568baf0c11002e17a8f77008a002411385d90bae155c2c4858d0b9a0e043d483f107da002c7fd80ad282218b401592af0de201a413481210eae04ac0b284d101b6316c2c585810eea15440049015018a) (q (ReplayFast.packedGroup 6 0x3aa40298e6904de00c463e8f430cbe124c791809f0ce9059e73480071ffa3aa413780311db2076c03c407d823a271203cc31724e620bc3f486bd00a601f403c8521177d04be73480311e9245a47a7406580d63d240038e690dee069c1958113050238f4032812f1e9e269482582ab158217148d0412f80ca001c19580a91c7a069c660812f1d52434436d839f0b8a0d5c70c8896825f39a41408f49022600c424e848f09263d0c332804702ce11da032ce6905023d240898007025e3d240898055061e3cec0f58e2480ab069c4d840079cd236ac0328f031c7a0c4402a8d3d00620a040ef8f4909e6001c4e48841107a3f9c450861d1d29001e7818dab015a076c7a484f3021a014418886f7034e01e43f187ed000e07644d685c52299077e6d580651e06015469e810d1cd20a0401880511c7a069c0ef819100f21f9440e808d01e24c747a141df80aa077c69e409f832651ca046c78b043e3d3c6df8f4280ab00ec0328f031b561bdc0d380551e92044427989d51f12144c8bd806d0912083c04c4055807601946d58f03062239a4046826900aa0a747a78f230ca6186c71e80ad034e03ac5434055811a09a40328e3d1e0636ac73481a71d52015411c8829103a078c781821f1e8636fc27384ab28f63d3c1d08f56811b01947818dab1cd2069c0468ea900aa09ac11c8829103a07e410f8f430956287404f41f99cd201947818ea904d636ac71e81a703c703c470d8f42811b00ec0328f031cd2069c9fb93611e9e123c2558653050649147a188bf0072389440e808d1ec901966d58e69034e078c69e803b00ca0b3c76c8377106e3f9c41581f91e9207f475493f726c63d3c2558f230ca63d0c14380391ec907f68f0826d1e4507e60f18d3d00ca36ac27982cf1db20ddc41c88a5063a1af437b81a70dfa19ec7548e85161a484c3cf406583c634f408e8dab00ca07e413482991e923aa498886b70d7a2c4476c41f983c634f46d58e69034e10cc0328f4f04d20a643298ea903fa1d4c1e581f883fb09a46d58ea91cd2139c0fccf43007249ea0f1c0012426077e04081db9c4a07446ec81931e45075600082151c4906b602a83230fdd069e712816f842600020b3d07b0001050634b864f1ead04ce247849508ea3d0a097cea90616405c32e411f807e06b414a862b048d047600a800081a317cc8f5915481630b5470c8dde81270bec370806701de08ec362809305f61b847d780678d8a0bec04980110272377c32080b1037616740088123026606fc0dc80930dc203bc35f86c11e5e034408e806704b2132c218942f0a85047637086010f02047c244811c823f1afc37086010996047630b854281a315040b340b18c0240bc00880b1024604e4300809303ae1b8417d86bf0d8a162416a84cb00120e047ef85428163180404981d700861b043618fb500221b8417d86bf0eae185c90d409380221b8407782fb0d8a180409b81cd205e024c24082d48127162435f81a700124b0a008c6c30d820044041c6010c32073430240118d861afc05891a10dc203bc17d86c50d82180489b880d0022073408f8fb50b12002416a84b9097604d415289c480231b8417d86c10c82180404180930b6606e43a9812f00220ffa041c0b1226e203436086c30dc203bc0f286bf23420bec36286410c5a1d0406880c701761674804808318164ed49b440d181a2271448740938d861afc05891a10dc20bec36286c10c821804049875301a231643c880450a19024e0589137101a1b0436186e101de079435f8641018e02ec04990090976160496f816681631b8436186bf0d8219040f280b10d02190436086bf0dc203bc08e860105f61b0c0f280b1028206e40df8167a1ce0daa0a0c6c5205e002c0a0411d8dc2190435f86c10d860bec36281e5016248c470c8790816302c4063806c816308f4058806c820720b46c540af815e040c3b282df1a8103ee576945b00260b2468080cf01dd02de33c94050d2d02d605a80b70f460d0c3a6811c816f1e8c00080fb04361e5405b813b178902de07d87a306861d343da800101fe31ec215808b016e4a2450b891f065a092c16f8e90816f1e8c1a180fb0d161d343da8e530e961dc430a867d0d9202dc70c81bf04e23eba07dc0b7047502d600087a3068603fc72985d10bae176c2ef80fb0f621e243c38785096604ec30a8167138a031c06781390242144405a85a882cf086c3ca8bc4827700041f980ca823b0d6c3da40b5816a091a05bc7a30686047409a8d2b016e33b208ec7a3019e22d40008e3d04361e54716813703a24d549df8bc525d6110c18c82df046a135475c41078d9a4e5c0ea838a80ff183403f4049807602a402440ff80b60d0a00bc017164103c62738047099902de1508770814f39d4682405d823a10c202dc05d00b6004c05382270275029ea5490ab0f0a03c40f190ed1292013c00f805b002601742eb85d10d8e1d34000813b06fa19c41808527016e154c07f85f90d0e150c23880a707ee1e5c5cc8b9702de2e7a078c05b002601740ef813a80b7016c078804f21da2f144a48b8f000203d61fb879280b742ac02790ed1ca6016c07d80f1178a01743c294a90d8e1d341c480f50c2a000450b90ef036201c404f836681f7076c44140f5978a00043cb87951c6644fc10e40f1a1da013c00f8e5300b603d48da90ab0f0a) (ReplayFast.packedGroup 6 0x3a140e890ef04022c9c6ec4003834e001c01f8003006200b414980388063000c01f8007034e00c4149807c8063000c01f81a71e0601541888305061e0cbc6d58ed9047e3cea001cea900063c0c016830b00a900b6781803f005a3d2400386f7034e0444089833d008a36ac69e8e25015204b402b80310642083c100849b2291000e01f81a700fa017c0248d3d005a3d2401a800705423d3c24b80611b564c440d6861f00060d52030c00700be012469e802d1e920a847a7808f1e8619cc7918035198231f49ea809f1db2020403c8165005e376202fc0491a7a00b47a48035000e33040878dab1c4a074c0e893d51bb23b640178f23009b064c03c4049807e001c0d3811d053e271201fc02d1e9200d400382f505de3c0c76c803f1b560444738403f800e00b47a48045006a069c01f8d3d15ea4e6c742820f0f3100fe00382f51e060bbc76c8305005a3d240898054805b001c0248af5000e012402f8ea9052e3d3c0168d3d009a3c0c01f810d1b5600d40d3812d007a13447a187d90ca21254a01405f805a34f40268f03007e04346d580071c4a069c32e88290ffa21c402f812d007a07442688f431bb2119c7ab8f2306fa062478a405f805a34f400382ef1db200d499e4049805a34f40248ea9006a001c957933d1db10126003802d1a7a0134781803f008a04346d581c3030e2d0201fc1d5007e069c4e3403f9e4601342228f02805b07540164031802600fc1138049025a00c42b8947480632fa48a4820d010900b60038061034e00fc0168031229100b60268007011a0a8c7a7805f1d520184781802d1db20c1435e8035034e123c2558064811b017c754806100ae0134781802d1db20c1435e8007007e00d40d381292522123c2558f4f00cb3d0c32880b704ee1344096405f800e089c0308049007e069c660829507324d842de805e80c301340168ed9000e00fc7818035034e36ac05280611d520a541cc936111ca064424784ab1e9e3c8c7a18651248a22f4461900b10aa06ac08f81f5071a0f12030cdab1e063b6435e8035000e092433d912b20ae20a4418844b200a228c7a78f2307823d5c1c0837d1bb23c541c7814506d218843b280aa805b001c01682ee80bf05f483e402d800e0134781844b1e9e19dc02f82951e463aa40308dab005a3d5c1e088bd20660ff41228f3b1e2a0f7436d402d800e00fc2258f4f1e460a5475480611b56015c01681a707020df40e090c080c3001c2fb88291062401445183c11eae0e046ec837d1e2a0e3c0a283690c421d94193405f809a069c19d8f02809b3894003804d05d2069c1c9823a809b00d40038ed900c20a7c15082931e4634f47a78ea91f66014c18b9273105e20c43f488a300be01347a18651092a1a6447786911bb20e047ab404d806a001c0268673026623bc6ec83810281017e0038ed900c20a7c69e82931d520c5c15084d109ce017a01ac03504d2018600381a705ea00e60ea89c4806b3c8c7818269051a0a2c1398f4f1a7a4a047544031a4260002003ce69000e00c401c80351a7a015c13492911e9e0a1c791403585120a0413780348073018475480391c7a001c0d38cc1011a3e6c7fa8d3d0cfe0192046c0611d5238940038039015238f40de80311982079c0e981191d0a019405c8d3d00ae0232030ce25000e00e40548e3d037a00c40d38cc100c243fc56081e70a02023670c835725160f9c080406580723c0c0188e690cba416c0464039807234f401880071cd2010404682cf10363b643128ea91ffa3d3c33b84a51e4501060d3811d047500f627380470ead00e6003811d024e3d3c0d3823b1cd2194c0038f23023a069c119881b20660d7414c8ea90c4a0af46188ed88063001c7348f23006209fc143826d006b3c0c7a78ffd1d5100c600380311a7a3c8c02b8e69034e330401c8dd9006a00f405980970136524c03282371eae192c32f8f43095e342c02091530ace1594016817d17ea06a40e68522813700c469e800727fa3aa4734881b20660af46184097807a39a401c8dd9006a001c0188d3d00ae3d240d38f4f0ca619dca488821104a0e2c40088a30d2e123c2488f43008219bc23b9153005a15640c8814302a900f673480391bb200d48e08007006234f47a481a7007601240a1803d1e9e194c33b9491104220941c5880111461a5c247849122923d0c0c8866f08ee15640aa403d9c7a04740d381c5054a206c4e2806480733c8c00380311a7a015c73481a7007a04bc7a78167103600e471e811d054a026c4e284af28a900e60188d3d007a001c02b86f727fa00b4754814302923c541c780971e06090c4148039200a4a3a04bc057007a00b40d382a502ba025a0b3c12f1e9e00c469e803d000e015c81981c527fa00b4754803d1e46001c0d3816706fe3c540ae824527360a9478141c5a01640cc00381a71db238f408e8ffd054a3aa44e282be82cf104c2cd8048825f001c0188d3d1e9239a437b868f0ca619dc01c882511461a5434b8691025e3d5a01cc03d1cd2069c119823700723d0c0548a8702ca138490691a1054d04be24784910ad23d0a032c2311cd100c6734812f00623d247a78653164500c609780651e06001c7348ffd1d5200c41678ed8806309bc0188625103608c2097cf4900ca3c0c0978167000e330436d86f7034e02cc2e28df9038a071c1ba862d1ffa)))) (q (q (ReplayFast.packedGroup 6 0x17e2c0861680b7004c226858f08d1008e01180ef0083481c0024007889e074400281bf07de006c226800d00260e2c58885c5000d00ae05680130b1e081422940278d4a16b200ac015089d006e00d8015802a1084002401b8036089c009802b008202b40df85ff0336009c2264041a742006a015c0130036011426693a0804f18b431a863d001618e200dca030009003642380058026001407785ff001a19b400d800b00561cac0dc8077154a0034002866d0056004c03a802b001a0014336801b00b64f4c9b28013001603bc2ff805f0e56010415080a11f8a177c00f8081004e06ec009873301de515c8c480c506f20bcc5008073094501de0098005001a19b4000802b07ee01d61d182b080bf0034002866d0e82004a02dc013018e0d4c123404180560014006801b001619b407785ff00261cac05085df23122332015c01b000a0104077401b8036001402d802a8037001400684530cda03bc2ff8013039a0284918872a801b016c0068013000a03bc16a801d0036114a02dc0130a9e0012006c0050026153c006401b89d213ac0e884c90b4e0e2a006c00501de006c009805b00be1124006405f800a004c02f831b0745017e00280130e6603bc2ff92e7079a19a488b80d50689016e009800501de033c164400d83a247041c586690dde0612002c01f1a02003402f800500ea004c22484f7000207fc224801300b615141ed841707ee2a9203ac00d000a07448e081ff0422112402f832b1a02007c009800100ea090402d818507b623342a286f707ee0ad455281b704c101d60008f7703fe0844106832b0026407410180af01f61ac403a83f707b501d64f28aa700e201d403b4005889e0034041805f1a02007c0098089084a021403e82c9000a0a4c6fa80051bd2020404587c9071e0dec708407d802602140008f7706a6048409c83590406097c25e83db0a8a01f4a2d83f709ae13ea044c01326ca0216098829f0591020e02f8722801b004c382800c80d301a40018dc905b23732006c45303fe0034000403b9d8e0b6477a400d802600ec71e8d01003e113439f8453041a00342b78203084a1d34489808301162a0c4df8b3d173e2e5c2958456810710141fb8aa5036e50844f181dd102a1fdc95c91e926ee2d62034c221045d003600081ff041a004c212800d0f7e0fdc3588b3f138201a454285a5004e22345cd400d820a020c00683b713dd020e3588b6513ca2a9c2d28027111a2f9203ec0010026516c212808b07660ed4358407590da5222034cb6d001a29d2032c189253623ba01dc03b05be0b5c77c405f8e0a004a020c0130bfa1c4400d403b9d660b94766402b88a603bc00e82270dca0004009803b0c6e017c02082d7213e00ac0049065246213a46478553069a325a02fd05d037e48aa01dc5fd0a6e00ec39687a48083006c0a9802b08a500ee29b8509215100ae2fe877d0296455200dc34f003a1a4c14f9365089e0a848a583530482089c2fe84d10efa455421391bf0dc21cb41c0851f0f6a13a427593690036154c1508293053e00ac01d8081058e01041d38dc080831d946778e15060e37ba01dc7691ac100ae7ec8d6719b23f346b2401d8bfa455400e81d107060e2c0e680d50186015c74286e109c61e7427681e505aa2c14224803a803b007406a80c3019e015c74285fd08a6072c02086e10dca13a41648037005617642e981cf03761cb48e083450ada18bc0d285930eb6122c2ca85c10aea02249b4402b80ae010422980cf1d0a0b2427184e90dca1b84582801d01aa030c2fe805f211a057c01b844f0efe1e74209838500ea00ac31783ff29b609749e38df906c60ab202fc05f09d9007602b8e85042a007467640619e8e3ba416d8e7a80af033c02b8e8509c61df411d80b080bf0eec0a9402b830e143c0e5906908260e2c1c2862f0056164c0b2839d19c2122c2e08b2080b3015c27484e3007d015e2fe9154801f02047c28bc3176e2eb40398207001d015602a8ee705b639e202ac2e705be391a024c4e909c6020a007c00f151101066768e84807f1df4041403b8e160de439e850e80730f1c6ce40358452096c2f3402d8afa3a2a003d083272d000e00380010006069c00a89c6800f00b43e080070006069c4f0402d800217d400181a722aa278a003c04f0001000e00080031eaa33042fa80071e0600d46d58e25039a00b4308810d1a7a00ec90981a7007213fc9f385e101321eb402c4039800e3c0c01a8dab1c4a080401681d500063d540d38cc1132e0cf421e8e8501823cec22387b11c3100d601a82011c4900d601680031eaa069c850402d800e3c0c7a48111022636ac69e8e25000208047cd400783aa069c712802d1a7a08ec0038ea91e4609e402980031eaa504476c82f51cd200d47a780391b5604ac79d83130722093c86c882880734f2c0878f431b7e3d2201ac27d0f16206c819862311961dac6d54031a4260202016ce25000e3aa40d3823b00063d54a088ed905ea39a479180311e7610ec01683911b56049c50c8f4e8063069c095835d1b560a947a7865318fd00b67348f2304da20d2003c1d50082001c71280031eaa224c69e81a700d2424c6d580511cd251ac7a7878b10461fa41ae8f2304d23a1406981d11bb223bc247849516923d0a003c04100063d544498d3d034e3d240878dab1c4a43fc0f58f23034e) (q (ReplayFast.packedGroup 6 0x17fc0df8789125a209c01086390a160df42b94039800a2e3a01bc00500262f12015c00500560034009874d1dbe005400080cf043a1ae409d8bc507ee2e3a015c005002600543b8800d1ca6030c067802b0e720e8c01c86350c7e02fc01b4039800a06bc11d8e2c806f001411d87710dde38b2015c0050026003406783890bfe00543a68c7b0f1224b4900833106b608ec7158c510d510056742800c80270034392800d261e2c2c01b86e50bfa035412387110039003600f80050056146400a800d00021f1402d804100262f844bf82570c0200e468085e501161e943c986310d7e062c064852903961cb406985e703f6154c862867d0102152425e817926e5016e3be800c8083010496b800c808300ac00681c90c021e94002802b0f8a25fc0068d01000200e4318866917c21cb42a98c25032e2fba01cc6cf07e62e9a015c00d0c021df468087a50cd200ac04994a08057001400686010efa1e946808669003e004c4af82fb0a3e1e3c000840310c6229c3188c250e5a154c01587c703da2edc54485a328cd00ae002800d0c021df43d2872d0396257c6808669002a06e42d980230de61afc2a980d901a61524241867d218a12e42c094e4804748c43da902f0a3d0056002800d0efa18043d28713003e008c00a82d28047072c006401b800a2f0a00ac00d21c6007c3e2800d0efa2f845ea86010f4a1c4c23e906717f1004e871800d800a22d4009801b06861d34006801f0a361f0c5f880150ee5004e00283430036003426c8519005601fc009802306ba3bda015c005001a136400d834301fe00ac216842f0276022c63d8039002a1e4c2a48023142e2e041ae82188073001400d90bb0685005600283430e721ca400d8e530082154c00a80128057001445a801b068648d4006801f000a14641a1874d01fe101472980010bca1f0c0d88989130a10342d290f102ee22a445686dd1f6e20240f081dd2546066402881b3036a032c0178c7b125a1f2c0cb885d17e21bfc38084010a4e02d2013c0050861008e002834300361d34729802323121e1c3c28160804700141a1874d0036008c013829b0eed008e00282690686006c91a874d000200ac757879700463a3c2d7808701e6016c71d8d111d0e196474a86bb0db22092015c02b00b6001400d83430e9a48d471e808701fe003428c8e5d1e623f5470b8ec9025600e202dd411004d00ae002834300361d342d78027801a136428c8ef680471364006401b800a0d0c3a6858100461e24496801b034600141a185bb003608f42a1800d0a32385a00dc00506861d34011892d02c616ec72986ff0e020d9429385050c2a285c9448027295a1dc400d86670a9a0d745944027800a0d0c2dd806d0786006e00283430046394c3a6892d0dfe1c04293801a804700141a185bb1ca6008c013806d047a00ac00d80418e721ca42a991890bb6121a015c00506861d340154027800a0d0c3a68027008200aea5692ca804f00141a185bb0b62009c01188b500021e5c015800d0a323cb2020c02300023cc4220800c805700141a185b10b762ec43a292ea804f46948188770804700141a19479002a00141a185bb0a86394c37f87010a4e51e42c380ff0f6203e421883710ee2154c330801b816a1e4a00ac005068603fc8c480150b06101c0918b2c802b00141a191890bbe174491a80bb0f2604e409b80b506ae49940eb4013800a0d0c72985490a9a004c2fc9188802700141a1874d1ca61bfc38085270ee5003600283430e9a22d407f8013002a1ec400d8023171e058c2168c7b01162a240bd800c8047001400080f51789006e0028015002607b45db8001178a1e5c1a1874d01fe0e242a48b4708a203949658db71d3638ba00ac005002607b45db8001178a1e5c3ca88b5003e17941a1874d01fe10148c4892d0ba2177c3c38b8f07ee15bc18687930712152485e8a89166610bc0408015011637b48d880e5142e36dc18d86ea802700145e283430e9a0004009892d171e0fdc3c9800500020d0c3a680130ade0c348c485df0bb617445e2879501fe394c190935f002a16fc0b284a90bf215342434015800a007c261902103ad004e0028001178a1e5445a801f0bca0d0c3a680ff1ca61ec437f8701168e00541c483f900262e3c293856f061a166407b8a89166610bc040808b236211f450b90711759005600287010dfe03fc3d8801f068622d472980150036008c0098525175a44740138090804700141a185bf01fe394c02e401b8a4e27da00ac005168e1c0437f80ff0f6222d400f85e50686394c040801502c6095c5c78a890a4e23c485d85250b762eb200ac0050e021bfc07f87b100022f143cb8795003e22d41a18e53002a004c2928bad223a16ec9448aa9246a149c7584015800a1c0437f80ff0686394c2188527215a03e2009c00500022f143cb88b5003e179407f8405085a2a24009808121e222a44558fb710ce433c2e484da802700141a191890e021bfc72985bf0a4e42ea006c005176e07b48f34005800a084400a400796c22a8c0738bee800b001c02d800508424e82003c05b002601d400680ad06ae001a006c0130036008c02d802b0b8a01d40068b11008217342fd81068083006c011805b000a00ac22481bf00260104211407580b62c14002405b842a008c00d872303de008c00d85f100b6280c009844908d2) (ReplayFast.packedGroup 6 0x2cc01f803d002a01e49b6403d81ae02dc017802d017a00ec059803f0012031c03c812c802b035c01d80b7005e00b405e80b3007e002403c80d71d6a040c0528d2100a2031c0118225044600ec05b802f005a02f43a981d1002a00f41348216807b035c690805100763bf401980b7005e00b405e80b3287900566908efd0066115478087e30fca1f2c438801505e100ee06b8d21016e00240638023007a139c0788359044a040c80c93bf04d20744028848f094e3fcc1be8064805f031c01180b9192500b606a8e2d01aa02dc0228009018e07440e981cd0df6035c017802d055e0d62016cf011d16000c06480b70012031c77e80b30e3a00fc357802d025a14bc74d402f8006032406b8e8b00a63ad4034802f016e00240de8dbf0cce021c01d80590b223c1418b807a81af031c05c802281ab02dc06380ad0e624db205bce3d015a163c10281f280f314ec0004009818e008c19280a901aa036c0e980090b1e046471e4009818e008c06a80db039a074c0e880b7091e000c0de800901ae03240348113005e3ad4073841b052e021c77a803b1d16014c03c806511de3c141be87e51f2e3c1c4388575177201643768efc81cf031c01180d501b6074c192812d03a202dc00481cd037a017423583590dda039c7cb82af0d0e016428240e78006031c01180d5008a0c9409680d70192044c780864d1d6a02dc2b88f050416107c74540db99e2044c70440d7816e031c0118325025a17fc00480a9023103560638023064a02a40018eff197a388416c80d4816f031c01183250152000c01f80d105b202dc65e8e2101ab081476a40b78006031c06882d900460c940548113182602dc3988d1681a3008c77f8d210a5601cc0409213003d031e0638e29000100ee00180c900d2064c01d40cba5920002064cd2105b2345a063c0cf026e000c68092610121031676984931da902fe89b93be8177027400040659b9a3bcc0328ef481730cc419e807e816f000c16082d926da345a05ad3e7007d02ce3dc8d20815716d48bb409f9a1e34fc69c834719c5021e06d8f7717f9019e3c980672941004633584eb0f260f0c00894a080f73a2c78290bf10521ff4a4181591de60df499b405d897a01ec01f4041a212482c3594023810e017402089010045021e02e809f13c1017687180408047008c058404180ba27849868086806b16d401f4023810e3f7c4d5866909f21df490985f513c200d40df81630046035c3d9899b136202d4059403589f2266c020832b1fbe26ac33484f9242602044f089bf087201ac05b80270d7e26c404a80ab006a1182020cfdf135619a427c80b70082021a05bc77d0f6a48c4047878d0a3d0106909808109f2266c0bb89b10efa17d43d98041016b16d49f38f85162627544e8851723cd01064d586bf136213e44cd9213010227841de8fdf007e010405989bf004e10e40cf943700d60fcc4d28035027d02ce01f86f72426020427c899b02ee3f7c4d586690b56058c0458747016a02cc4ea40b589fa4d42059c9930aa500ae4d5863105f6062c7ef8737037e030406882ed00561c0464886eb099e4b7a058c9ab1fbe19a4845816921ed003e0988e3c800b001400740af800a07a2055c005065d02860028a30813f00140ab409b800a120204cc0050211025e0028576812b00141b74091800a4daa047c00521cd0236002895e8113001411d4087800a271a042c005176d020e0028bc480ff00145a3407d800a2a2203bc005177901d62a8800920290166384870f070d015e0028bb280831df48ee93fe807f01745ea8057007e2a3c00684f900b100fe006803f17ae015c0278fb8807f001401f8b97036e015c20581d90c02003402792131fbe26ac5ea80810e261e841de84391b6a05dc7f0806b10262274426804101161d1c04a9295072a092409e827d15b20abc19586e907e60f445bd8af505d610c47224041807e2e5c02b800d242602047f0881502e6102c0db804f17aa10e403586010f4226ac3be93e9169a1bdc02089cd07d61c9ca378ad9049204fa020c09d1f7e2b6a01fc00d00ee01045e7804f17aa015c03a87c117ae00fc367407780ae013c5ea93f900b31f045eb404180ae01d41d58a8f009e2f544e6804117921f0402c8bd68083015c020818280eb003403a8063037e015c2fa8793151e27340278177169a2f54208806d077a1f04409816317ae21340458747072a0d8406091ec80eb00c40064063885a0fa40a3800c8043008400680cf00c61e4ca6680ec80430034010817480db10448e2405d809e003201fc531098e00fa02dc3f70005015e0028bac8083102c2079251172d00de0bc85ca805705fc28540218d6a02ec0b640159b9a4cdc0a2837d1de5004e0bb9088801b0014009800d0686008402b877d0bfa1e941be802b0e6e11b40028013001a0d0c01080570efa17f43d2837d006e24ac85486e1002a147c84581b901aa3cbc286818d086100de002802b00260d0c006877d09da42a2015c005001a004c1a1802100ae1df449590a90dc2005428f90750bfa1e9439b80010b1a176412a815300160df488d868705ae30941d48b6f056a2daa010c00500260d0c006877d23d642a200ac005044e08ac02b4013800a005401580130e72198405a4013800a00ac00a80130e9a394c0068001074602d43948021027600dc1fb80388043))) (q (ReplayFast.packedGroup 6 0x5c0018083000a058c01c80250052484c05040258bea008430b8619203600d4012802300ee02140b580568053005c0b180390006020c027801b000a00a40428207006a00ac02b800b1f0500ae3bd8124805300140278017003616ac0b18039036e000c04b80e1284a17d403980b4802f1d640278003000a001c0078c05130e484c2fa808102ee058c5d48439081601cc01a86130a2e00ec0058bf117c6038c26283cf0306450c23d8016804f042c17e40238a7e008a012c539004500861098022803f0084011401d833a03aa004c5cd00110056000809080230004827400f801e058c3e0808b009e0014003801123722d82008d213010217d40278005000e204c40a88090fee00dc01f85b50c26145c9c18b60801f0014027800f08160532007c0052426020402787c1174e06dc1fa877b1fc2204442c83d906c2484c04080051fc220543fb804f000e003c5fc817120f6145c5b091d703ee01c40258af0801f00147f088110d3a001c2cf85eb11662bc43aa8b6103ee2bd2003c023000a000c006901f1f7e4e342fa804f2592084c04e8585233a186401f8007180a18cc5f88bfb031e033437b933a800f003401192c9007e084c2fa8619013a4e348ce8fbf0f822fbc5fc8be1019a05ac1af400580fa000c55287c11546013c3e1801e8007000c00080328007000c002808d001a02c420280110102001c40a888f011a17cc00786f7000226ac0c5873700ae01fc00e80e10aa6021428e9214800f511c070807e800b0044003808b081e00140068001004e1e4c0588023045a08a4115893b12aa0544070831f1b020f446ca4007801a013c3be80112426020400285f300024fa43c986f7004600947f08007102625fc31d8809077a0052012c04f00021cdc5cc8ba7167a038400c806d00e6205401f888f0b6a00a45898b9d0a2e4852003c00d00021e4c011877d27d234040c5804f0022484c04085f3003a03642a98025162616d400394e1007d00963be93e90d0a209c008800d242602040008793003a34040c5804f0e6e151c2da9067000e10e4035880d097d00763968fde802b4f9c00a4005801a484c0278163000a00042f98b950f06510c007879305f63ec42f388270d0e00741be82ed00560aa404a401d8f063c5a00ac013007d001e00089ab05f617cc39b877d002225fc5f0800f0a3e484c2a980810f262fbc00381770342008a008c00d03962a6448c8601001e1bdc00089ab05f6062c36987371522013c5518fdf0efa01f4538879300461cb43178553104e1a1454a80e50302131428e9215007e222c44885b510ce1a743fc8e1d22a24c4a007c0010c624552005c53b007d00160458081075e0edc00d4003a4260032000c005000200f400187a7004a38f2001c00d000a00f40018711003a19140164003801a00f43c187a50cd2000a004c5d500ea13ba002cd011e5e0034120803d0efa1e9c001c0490059000600080ad00de47ac000c0030136022409880cf000a024c0518067002219b400040058112033c098809b00060a440028009001500060008061097a00fc68d82db014d0026022803f20320024000400b9dd23d8416f8f46800b3ddc14840038112000c00286c5026a35f40cd4005800a000c020803f0016198433581310002003c00a84931cee0b6c772401585720002007c6030001002e00a8002800b000c023866d29421b0c281870d0a6e1bcc02082c527a6002c80c803f00424b7c057808f02b5000e0238041007e00bc0079019000a106c0988002801f00fc00780010236124c24b83e30e3e0152002c2a1053e000e00080030f9a001424982df1dc9011e04e800c808b3ddc05f84bc8083003428b9090807b17cc006403b8a6a00fa019c793004500be056806e8013346c16f8d511eb900166ab84931ebd000e24b84911a9a0b7c68c40018002001401d8f77005d00060028001282200cc0019399026a022400240038cc200f2000c033000a02240028135024204e4004800104d20a6c8f58003013e00240028139026a000458886b723d60a6c13481210076010402287cf1e7d01160018135024204e4710852d1ac5010600281351c4d00260048045000a022401d805d0cc20052000c0410001011604d80048013002401d80050006046c16e800101360314055803e801300ec0028cff1cc639ac004804501360a42022c0030a5a35b40908088806700ec002802f81360172004c03b1cc633fc002800900ba399c09c84e90cee0b2401682690cd239b46f281d121723712004c009005e3992004c661006601146b681211ffa0b241348de51cb607440044045821e005401140438216022201ec6f3003a1db201dc0050112011c01d80cb017611ca01dc005027205bc37a800080133714721804d1c71001600480050cd613ac01640058002002400280150cd23f7c1e14015819e019c1e14005802a017400486610046000490985f52242441c30981cd0b0216d4381902f007e4f94a5080d10cfa13d419e8004802b008c0048015005e02e40598efd001200bc7808e511a4203a4274904f012652843348f0700762a1c0218aaf1b9900ee00484e9209e024ca5086691e0e1e3c0178f01004602a411281d10ebe156c6e6402f89d21984016d4a10126413a00ac00909d20114543866d004602e464983508013031c00480b7005e00b405e80d70076) (q (ReplayFast.packedGroup 4 0x2fe434e88090ac247bc5f0808b1d0a13a421486db008638b2000c003001a000410085cd00bd0006004800100060234003800d040205d406980c10c86057c07e94c3191a009c01a4001800a00e40008011002a016c04140099d023a1400280390002020c1fb800700fe010c19882b51d69001e00f8002800b018c001c00d0bea000c0278009001e30149098081000e00145b180e100da006440a80730fee00d421a86128013013c001801b0106002402b800b0bea008480d8617220e00cc03b80350a2e1b5426e400b80fe002402b80170116013c00d87470006020c002817b01c2106490985f5013202048dc8811102620544338809109a223c3fb801308fe0e5c01a86130a2e00ec0428941242a037c08b4009802e022c027801b0e8e00140bd85f1004601fc20c92130132020401291b90072204c3c481bf10122134009839500160d8474280c308da0fc402191eb00120072011c5f10046008430c40258be24a8c4098809002600d40058612802f005c03f8005002e000c04181630072009490980810052013c3bd81b700361d9c3b087650c0e038430588111026205443f87f7005a015c0158085005e01dc853907b08be145c01d8073093d00be2f6869d04c6158c2af819309a60452016c005002e000c04181630072009466e8e848053) (ReplayFast.packedGroup 1 0x340188001000e000c0dc820102ea530c64694c52036053c2c380350a2e24fc0f8807301ba04540ca87f30fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38693 : (runProg 6 (evenMask 217) (s38693,get4 s38693 0) p38693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h92 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z807 78),Z4955,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5864 u56 56) u120 120),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7326 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨Z173,Z3656,Z173,Z173⟩,⟨Z1001,Z5263,Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R Z6414 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),Z7489,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z348,(R (R Z4034 u56 56) u120 120),Z348,Z348⟩,⟨Z1150,(R Z5428 u87 87),Z1150,Z1150⟩,⟨Z2026,Z6785,Z2026,Z2026⟩,⟨(R u127 Z2830 127),(R Z7655 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4711 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1353 90),(R (R Z5698 u56 56) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2226 107),Z7099,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5000,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1602 127),Z6022,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2492 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z193,Z3724,Z193,Z193⟩,⟨Z1028,Z5305,Z1028,Z1028⟩,⟨Z1866,(R Z6494 u92 92),Z1866,Z1866⟩,⟨Z2663,(R Z7531 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u70 Z382 70),Z4268,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1166,(R (R Z5495 u56 56) u120 120),Z1166,Z1166⟩,⟨Z2056,(R Z6820 u94 94),Z2056,Z2056⟩,⟨(R Z2971 u26 26),(R (R Z7736 u92 92) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z596,Z4791,Z596,Z596⟩,⟨Z1403,(R (R Z5743 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u43 Z2247 43),(R Z7133 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z924 90),Z5031,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u64 Z1638 64),Z6190,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2517 113),(R Z7413 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3795,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1067,Z5353,Z1067,Z1067⟩,⟨Z1888,(R Z6586 u94 94),Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7576,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z404,(R Z4416 u87 87),Z404,Z404⟩,⟨Z1222,(R Z5544 u87 87),Z1222,Z1222⟩,⟨Z2093,(R Z6854 u94 94),Z2093,Z2093⟩,⟨(R u90 Z2992 90),(R Z7777 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4856,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1434 u26 26),(R (R Z5779 u56 56) u120 120),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2294,(R Z7183 u16 16),Z2294,Z2294⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z984 u87 87),Z5202,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1742,Z6302,Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z7453 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3845,Z308,Z308⟩,⟨Z1106,(R (R Z5399 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u70 Z1976 70),(R Z6738 u92 92),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2768,Z7608,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4576 u56 56) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1254,(R (R (R Z5581 u56 56) u87 87) u120 120),Z1254,Z1254⟩,⟨Z2177,(R (R Z7058 u16 16) u92 92),Z2177,Z2177⟩,⟨(R u64 Z3065 64),Z7833,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4898 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1505,(R (R Z5832 u56 56) u120 120),Z1505,Z1505⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7295 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z813,(R Z4967 u87 87),Z813,Z813⟩,⟨Z1574,Z5974,Z1574,Z1574⟩,⟨Z2435,(R (R Z7334 u16 16) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z177,Z3680,Z177,Z177⟩,⟨Z1005,(R (R Z5273 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z6434,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z7502 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4106 u56 56) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1154,Z5445,Z1154,Z1154⟩,⟨Z2038,Z6789,Z2038,Z2038⟩,⟨(R u113 Z2924 113),Z7663,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4715 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5705,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z7108 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5008 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z6126,Z1610,Z1610⟩,⟨(R u49 Z2505 49),(R (R Z7368 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3758,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1037 u92 92),(R Z5313 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1875,Z6514,Z1875,Z1875⟩,⟨Z2670,(R Z7535 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z386,(R Z4315 u87 87),Z386,Z386⟩,⟨Z1173,(R (R Z5504 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2064,Z6833,Z2064,Z2064⟩,⟨(R u90 Z2976 90),(R Z7743 u92 92),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4809 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1410 u92 92),(R (R Z5748 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2251 43),(R Z7140 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z5042,Z936,Z936⟩,⟨Z1659,Z6218,Z1659,Z1659⟩,⟨(R u113 Z2521 113),Z7417,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3810,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1089 u87 87),Z5363,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1924 109),Z6638,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7591 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4500 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1226 u56 56),(R Z5548 u87 87),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z2099 u120 120),Z6863,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3019 43),(R Z7783 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4866,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1439 u26 26),(R (R Z5792 u56 56) u120 120),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2310 45),(R Z7218 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨Z989,(R Z5223 u87 87),Z989,Z989⟩,⟨Z1768,Z6350,Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R Z7457 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z323,Z3860,Z323,Z323⟩,⟨Z1122,Z5406,Z1122,Z1122⟩,⟨(R u70 Z1985 70),Z6758,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2780,Z7618,Z2780,Z2780⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4608 u56 56) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1278 u26 26),Z5658,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2201,(R Z7064 u16 16),Z2201,Z2201⟩,Z3076⟩,⟨⟨Z756,Z4932,Z756,Z756⟩,⟨(R Z1513 u94 94),Z5841,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2334 45),(R Z7302 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z817 78),(R (R (R Z4975 u56 56) u87 87) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1580,(R Z5990 u92 92),Z1580,Z1580⟩,⟨Z2479,(R Z7349 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z185,Z3688,Z185,Z185⟩,⟨Z1009,(R (R Z5288 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1849,(R Z6454 u92 92),Z1849,Z1849⟩,⟨Z2648,Z7508,Z2648,Z2648⟩⟩,⟨⟨Z363,Z4212,Z363,Z363⟩,⟨Z1158,Z5458,Z1158,Z1158⟩,⟨(R Z2046 u111 111),Z6800,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2942,Z7683,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4748,Z565,Z565⟩,⟨Z1365,Z5714,Z1365,Z1365⟩,⟨(R u107 Z2239 107),Z7114,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u26 26),(R (R Z5017 u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1619 u87 87),Z6146,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2509 113),(R Z7390 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1041 u92 92),(R Z5330 u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1880,(R Z6546 u92 92),Z1880,Z1880⟩,⟨(R Z2677 u120 120),Z7562,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z4354 u56 56) u120 120),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1204,(R Z5527 u87 87),Z1204,Z1204⟩,⟨Z2077,(R Z6843 u92 92),Z2077,Z2077⟩,⟨Z2983,(R Z7755 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z618,(R (R (R Z4822 u56 56) u87 87) u120 120),Z618,Z618⟩,⟨Z1420,Z5759,Z1420,Z1420⟩,⟨(R u107 Z2271 107),Z7146,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z958,(R (R Z5047 u56 56) u120 120),Z958,Z958⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z6246 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2525 49),(R Z7425 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3816,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1094 u87 87),(R (R Z5378 u56 56) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1943,Z6682,Z1943,Z1943⟩,⟨Z2731,(R Z7597 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z463,Z4516,Z463,Z463⟩,⟨Z1241,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6870,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3035 107),(R Z7788 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4879 u56 56) u120 120),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1471,(R (R Z5807 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u109 Z2316 109),(R Z7257 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3321⟩⟩,⟨⟨⟨Z158,Z3633,Z158,Z158⟩,⟨Z993,(R (R (R Z5231 u56 56) u87 87) u120 120),Z993,Z993⟩,⟨Z1778,(R Z6366 u94 94),Z1778,Z1778⟩,⟨(R u113 Z2557 113),Z7463,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨Z1128,(R (R Z5412 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1996,(R (R Z6770 u16 16) u94 94),Z1996,Z1996⟩,⟨(R Z2784 u120 120),Z7628,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4678 u56 56) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1284 90),Z5669,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2206,(R Z7085 u92 92),Z2206,Z2206⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z772 u111 111),Z4940,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1517 u94 94),(R (R Z5848 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z7311 u16 16) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z822,Z4992,Z822,Z822⟩,⟨Z1589,Z6006,Z1589,Z1589⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R Z7357 u16 16) u92 92),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z189,Z3712,Z189,Z189⟩,⟨Z1021,(R (R Z5299 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1858,Z6474,Z1858,Z1858⟩,⟨Z2652,(R Z7523 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4238 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1162,(R (R Z5477 u56 56) u120 120),Z1162,Z1162⟩,⟨Z2050,Z6811,Z2050,Z2050⟩,⟨Z2960,Z7719,Z2960,Z2960⟩⟩,⟨⟨(R Z588 u16 16),Z4779,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1397,(R (R Z5728 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u43 Z2243 43),(R (R Z7128 u92 92) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z908 u26 26),Z5023,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1630,(R Z6170 u16 16),Z1630,Z1630⟩,⟨(R u113 Z2513 113),(R Z7402 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1057,(R Z5335 u87 87),Z1057,Z1057⟩,⟨Z1884,(R Z6562 u92 92),Z1884,Z1884⟩,⟨(R u49 Z2682 49),Z7571,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4380 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1212,(R Z5535 u87 87),Z1212,Z1212⟩,⟨Z2084,(R Z6850 u94 94),Z2084,Z2084⟩,⟨(R u90 Z2987 90),(R Z7771 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4849,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1430,Z5772,Z1430,Z1430⟩,⟨(R u107 Z2275 107),Z7160,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R (R Z5052 u56 56) u120 120),Z970,Z970⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6270 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z7436,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3825,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1099,(R (R Z5386 u56 56) u120 120),Z1099,Z1099⟩,⟨(R Z1965 u6 6),(R Z6732 u16 16),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2756 u56 56),(R Z7601 u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4548,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5575 u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2155,Z6879,Z2155,Z2155⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7798,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z724,(R (R Z4890 u56 56) u120 120),Z724,Z724⟩,⟨Z1489,(R (R Z5819 u56 56) u120 120),Z1489,Z1489⟩,⟨(R u109 Z2324 109),(R Z7261 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3327⟩⟩,⟨⟨⟨Z162,Z3641,Z162,Z162⟩,⟨Z997,Z5253,Z997,Z997⟩,⟨Z1782,Z6394,Z1782,Z1782⟩,⟨(R u49 Z2579 49),Z7470,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z4012,Z335,Z335⟩,⟨(R u70 Z1137 70),(R Z5420 u87 87),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2020,Z6779,Z2020,Z2020⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7648 u92 92),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4696 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1306,(R (R Z5683 u56 56) u120 120),Z1306,Z1306⟩,⟨(R u43 Z2216 43),Z7090,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z776 u111 111),Z4947,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1534,(R (R Z5857 u56 56) u120 120),Z1534,Z1534⟩,⟨(R u109 Z2361 109),(R Z7321 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,Z4960,Z808,Z808⟩,⟨(R (R Z1545 u14 14) u26 26),Z5866,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7327 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z174,Z3671,Z174,Z174⟩,⟨Z1002,(R (R Z5264 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u107 Z1818 107),Z6422,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7492 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4036 u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1151,(R Z5429 u87 87),Z1151,Z1151⟩,⟨Z2029,Z6786,Z2029,Z2029⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7656 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4712 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5699,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2228 107),Z7101,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5002,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z6102,Z1604,Z1604⟩,⟨(R u49 Z2495 49),(R (R Z7365 u16 16) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3733,Z194,Z194⟩,⟨Z1031,(R (R Z5307 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1869,(R Z6498 u94 94),Z1869,Z1869⟩,⟨Z2664,(R Z7532 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u70 Z383 70),Z4280,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1167,Z5497,Z1167,Z1167⟩,⟨Z2058,Z6823,Z2058,Z2058⟩,⟨(R Z2972 u26 26),(R (R Z7737 u92 92) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z609,Z4794,Z609,Z609⟩,⟨(R Z1407 u92 92),Z5744,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2248 43),(R Z7137 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3551,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u90 Z926 90),(R (R Z5032 u56 56) u120 120),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1640 64),(R Z6194 u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2518 113),(R Z7414 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3797,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1068,(R (R Z5359 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1889,(R Z6590 u94 94),Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z7579 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨(R Z1223 u56 56),(R Z5545 u87 87),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2096 u120 120),Z6856,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2993,(R Z7778 u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u109 Z659 109),Z4860,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1435 u26 26),(R (R Z5783 u56 56) u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2299 45),(R Z7184 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3604,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u87 87),Z5203,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,(R Z6314 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z7454 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3847,Z309,Z309⟩,⟨Z1108,Z5401,Z1108,Z1108⟩,⟨(R u70 Z1979 70),(R Z6739 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2769,Z7612,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z496 78),Z4582,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1267,(R (R (R Z5582 u56 56) u87 87) u120 120),Z1267,Z1267⟩,⟨Z2178,(R (R Z7059 u16 16) u94 94),Z2178,Z2178⟩,⟨Z3067,Z7844,Z3067,Z3067⟩⟩,⟨⟨Z750,(R (R Z4899 u56 56) u120 120),Z750,Z750⟩,⟨Z1506,(R (R Z5833 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u45 Z2330 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z814 78),(R Z4969 u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1575,Z5978,Z1575,Z1575⟩,⟨(R u64 Z2449 64),(R Z7336 u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z178,Z3682,Z178,Z178⟩,⟨Z1006,Z5275,Z1006,Z1006⟩,⟨(R u107 Z1830 107),Z6438,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R Z7503 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,(R (R Z4108 u56 56) u120 120),Z353,Z353⟩,⟨Z1155,Z5448,Z1155,Z1155⟩,⟨Z2041,Z6794,Z2041,Z2041⟩,⟨(R u113 Z2928 113),Z7669,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4716 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5708,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2233 107),(R Z7109 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5009,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1611 127),(R Z6130 u92 92),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2506 113),(R Z7377 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3759,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1038,Z5316,Z1038,Z1038⟩,⟨Z1876,Z6518,Z1876,Z1876⟩,⟨Z2674,(R Z7536 u94 94),Z2674,Z2674⟩⟩,⟨⟨Z387,Z4326,Z387,Z387⟩,⟨Z1201,(R Z5521 u87 87),Z1201,Z1201⟩,⟨Z2067,(R (R Z6839 u92 92) u94 94),Z2067,Z2067⟩,⟨Z2978,(R Z7744 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z615 u92 92),(R Z4816 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1411 u92 92),Z5750,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2252 43),(R Z7141 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,(R (R Z5043 u56 56) u120 120),Z941,Z941⟩,⟨(R (R Z1672 u92 92) u94 94),Z6226,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨Z2522,Z7418,Z2522,Z2522⟩⟩,⟨⟨(R u70 Z286 70),Z3811,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R Z1090 u87 87),(R (R Z5369 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),Z6646,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7592 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4502,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1227 u56 56),(R Z5549 u87 87),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2100 u120 120),Z6864,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3028 107),(R Z7784 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z698 78),Z4871,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1466,Z5793,Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z7223,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3618,Z141,Z141⟩,⟨Z990,(R Z5224 u87 87),Z990,Z990⟩,⟨Z1769,Z6354,Z1769,Z1769⟩,⟨(R u113 Z2554 113),(R Z7458 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z324,Z3861,Z324,Z324⟩,⟨(R u70 Z1124 70),(R (R Z5408 u56 56) u120 120),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1988 70),(R Z6766 u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2781 u120 120),Z7619,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4634 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1279 u26 26),(R (R Z5659 u56 56) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2202,Z7069,Z2202,Z2202⟩,Z3080⟩,⟨⟨Z758,(R (R Z4933 u56 56) u120 120),Z758,Z758⟩,⟨(R Z1514 u94 94),(R (R Z5843 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2335 45),(R Z7303 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z818 78),(R Z4976 u87 87),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1583,(R Z5994 u94 94),Z1583,Z1583⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R (R Z7353 u16 16) u92 92) u94 94),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z186,Z3691,Z186,Z186⟩,⟨Z1016,Z5293,Z1016,Z1016⟩,⟨Z1850,(R Z6458 u94 94),Z1850,Z1850⟩,⟨(R Z2649 u56 56),(R Z7512 u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z372,Z4216,Z372,Z372⟩,⟨Z1159,(R (R Z5460 u56 56) u120 120),Z1159,Z1159⟩,⟨(R Z2047 u111 111),Z6806,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2946,(R Z7700 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z579,(R Z4770 u87 87),Z579,Z579⟩,⟨Z1371,Z5715,Z1371,Z1371⟩,⟨(R u107 Z2240 107),(R Z7119 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z905 u26 26),Z5018,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1625,Z6150,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z7393 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,(R Z5331 u87 87),Z1042,Z1042⟩,⟨Z1881,(R Z6550 u92 92),Z1881,Z1881⟩,⟨(R Z2679 u120 120),(R Z7568 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4356 u56 56) u120 120),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1206,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1206,Z1206⟩,⟨Z2079,(R Z6845 u92 92),Z2079,Z2079⟩,⟨Z2984,(R Z7759 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u45 Z631 45),(R Z4824 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1421,(R (R Z5764 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u107 Z2272 107),Z7148,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3583,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,Z5048,Z959,Z959⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z6254 u16 16) u92 92),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2526 49),Z7428,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3817,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1095,Z5379,Z1095,Z1095⟩,⟨Z1944,Z6690,Z1944,Z1944⟩,⟨Z2734,(R Z7598 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4536,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1244,(R Z5570 u87 87),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6871,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7789 u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4884,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1474,Z5809,Z1474,Z1474⟩,⟨(R u109 Z2317 109),(R Z7258 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3322⟩⟩,⟨⟨⟨Z159,Z3635,Z159,Z159⟩,⟨Z994,(R Z5233 u87 87),Z994,Z994⟩,⟨Z1779,Z6374,Z1779,Z1779⟩,⟨(R u113 Z2558 113),Z7464,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨(R u70 Z1131 70),(R (R Z5413 u56 56) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2006,(R Z6773 u16 16),Z2006,Z2006⟩,⟨Z2785,(R Z7634 u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4680 u56 56) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1286 90),Z5670,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2212 43),(R Z7086 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z773 u111 111),Z4941,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1521,(R (R Z5853 u56 56) u120 120),Z1521,Z1521⟩,⟨(R u109 Z2358 109),(R Z7315 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z823,Z4993,Z823,Z823⟩,⟨(R Z1594 u63 63),Z6007,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R Z7358 u16 16) u92 92),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z190,Z3715,Z190,Z190⟩,⟨Z1022,Z5301,Z1022,Z1022⟩,⟨Z1859,Z6478,Z1859,Z1859⟩,⟨(R Z2653 u56 56),(R Z7525 u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4240 u56 56) u120 120),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1163,(R (R Z5484 u56 56) u120 120),Z1163,Z1163⟩,⟨Z2051,Z6812,Z2051,Z2051⟩,⟨Z2963,(R (R Z7733 u92 92) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4780 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1398,Z5729,Z1398,Z1398⟩,⟨(R u43 Z2244 43),(R Z7129 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3176⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3540,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u90 Z920 90),Z5024,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u64 Z1632 64),Z6178,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2514 113),Z7405,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3774,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1063,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1063,Z1063⟩,⟨Z1885,(R Z6574 u94 94),Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z7572,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z396,(R (R (R Z4406 u56 56) u87 87) u120 120),Z396,Z396⟩,⟨Z1213,(R Z5537 u87 87),Z1213,Z1213⟩,⟨Z2086,(R Z6851 u94 94),Z2086,Z2086⟩,⟨(R u90 Z2988 90),(R Z7772 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4851,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1431,Z5774,Z1431,Z1431⟩,⟨(R u107 Z2276 107),Z7163,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,Z5054,Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6278 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7444 u92 92) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3830,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1100,Z5387,Z1100,Z1100⟩,⟨(R Z1967 u6 6),Z6734,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2757 u56 56),(R Z7602 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4568,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z5577 u56 56) u87 87) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2174,(R Z7044 u94 94),Z2174,Z2174⟩,⟨(R u107 Z3045 107),Z7813,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4894 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1490,(R (R Z5824 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u109 Z2325 109),(R Z7262 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩⟩,⟨⟨⟨Z164,Z3651,Z164,Z164⟩,⟨Z998,(R (R Z5254 u56 56) u120 120),Z998,Z998⟩,⟨Z1784,Z6402,Z1784,Z1784⟩,⟨(R u49 Z2588 49),Z7474,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z341,Z4016,Z341,Z341⟩,⟨(R u70 Z1140 70),(R Z5421 u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2021,Z6780,Z2021,Z2021⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7652 u94 94),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u43 Z531 43),Z4698,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1341 90),(R (R Z5689 u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2218 43),Z7095,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 Z804 78),(R (R Z4948 u56 56) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5858 u56 56) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7322 u16 16) u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,Z4961,Z809,Z809⟩,⟨Z1572,(R (R Z5869 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7328 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z175,Z3672,Z175,Z175⟩,⟨Z1003,Z5265,Z1003,Z1003⟩,⟨(R u107 Z1819 107),Z6426,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z7493,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4068 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1152,Z5443,Z1152,Z1152⟩,⟨Z2032,Z6787,Z2032,Z2032⟩,⟨Z2893,(R Z7657 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4713 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z5702 u56 56) u120 120),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2229 107),Z7102,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5003,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1605 127),Z6118,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2496 49),(R (R Z7366 u16 16) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1034,(R (R Z5308 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1873,Z6506,Z1873,Z1873⟩,⟨Z2668,(R Z7533 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z384,(R (R Z4298 u56 56) u120 120),Z384,Z384⟩,⟨Z1168,(R (R Z5499 u56 56) u120 120),Z1168,Z1168⟩,⟨Z2060,Z6825,Z2060,Z2060⟩,⟨Z2973,(R (R Z7738 u92 92) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4795 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1408 u92 92),Z5745,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2249 43),(R Z7138 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3553,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z927 90),Z5033,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u64 Z1643 64),(R Z6198 u94 94),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2519 113),Z7415,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 Z283 70),Z3799,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1076,Z5360,Z1076,Z1076⟩,⟨(R u45 Z1892 45),(R Z6594 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z7583,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4472,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1224 u56 56),(R Z5546 u87 87),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2097,Z6857,Z2097,Z2097⟩,⟨Z2999,(R Z7779 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),Z4861,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1437 u26 26),(R (R Z5784 u56 56) u120 120),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2301 45),(R Z7193 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3606,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R (R Z5204 u56 56) u120 120),Z986,Z986⟩,⟨Z1755,Z6326,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7455 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z310,Z3848,Z310,Z310⟩,⟨Z1110,(R (R Z5404 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1981,Z6742,Z1981,Z1981⟩,⟨Z2777,Z7613,Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4584,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1275 u26 26),(R Z5584 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2195,(R Z7062 u16 16),Z2195,Z2195⟩,(R u64 Z3070 64)⟩,⟨⟨Z752,Z4901,Z752,Z752⟩,⟨Z1507,Z5835,Z1507,Z1507⟩,⟨(R u45 Z2331 45),(R (R Z7298 u16 16) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z815 78),(R Z4972 u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1577,Z5982,Z1577,Z1577⟩,⟨(R u64 Z2452 64),(R Z7339 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z181,Z3683,Z181,Z181⟩,⟨Z1007,Z5280,Z1007,Z1007⟩,⟨Z1833,Z6442,Z1833,Z1833⟩,⟨Z2626,Z7504,Z2626,Z2626⟩⟩,⟨⟨Z359,Z4115,Z359,Z359⟩,⟨Z1156,Z5449,Z1156,Z1156⟩,⟨(R Z2043 u111 111),(R Z6796 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2934 113),Z7674,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4746,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,Z5711,Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z7110,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z5012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1614 127),(R Z6134 u94 94),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2507 113),(R Z7378 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3760,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1039 u92 92),Z5317,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1877,(R (R Z6534 u92 92) u94 94),Z1877,Z1877⟩,⟨(R Z2675 u120 120),(R Z7537 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z389,Z4328,Z389,Z389⟩,⟨Z1202,(R Z5522 u87 87),Z1202,Z1202⟩,⟨(R Z2072 u56 56),(R Z6840 u92 92),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u90 Z2979 90),(R Z7748 u92 92),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4819 u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1418,(R (R Z5757 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u107 Z2269 107),(R Z7142 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,Z5044,Z954,Z954⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z6234 u16 16),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2523 49),Z7419,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3813,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1091 u87 87),Z5371,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),Z6666,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7593 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z4504,Z455,Z455⟩,⟨Z1238,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1238,Z1238⟩,⟨(R Z2101 u120 120),Z6865,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7785 u94 94),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z4872 u56 56) u120 120),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1467,Z5794,Z1467,Z1467⟩,⟨(R u109 Z2314 109),(R Z7229 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩⟩,⟨⟨⟨Z146,Z3620,Z146,Z146⟩,⟨Z991,(R Z5225 u87 87),Z991,Z991⟩,⟨Z1772,Z6358,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7459 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z325,Z3866,Z325,Z325⟩,⟨Z1125,Z5409,Z1125,Z1125⟩,⟨(R u70 Z1989 70),(R Z6768 u16 16),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2782 u120 120),Z7623,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4636 u56 56) u120 120),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1281 90),Z5660,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2203,(R Z7073 u94 94),Z2203,Z2203⟩,Z3092⟩,⟨⟨Z764,Z4934,Z764,Z764⟩,⟨(R Z1515 u94 94),Z5844,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2337 45),(R Z7307 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z819 78),(R Z4977 u87 87),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1584,Z6002,Z1584,Z1584⟩,⟨(R Z2483 u111 111),(R (R Z7355 u16 16) u92 92),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z187,Z3707,Z187,Z187⟩,⟨Z1018,(R (R Z5294 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1853,Z6466,Z1853,Z1853⟩,⟨(R Z2650 u56 56),Z7517,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4234,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1160,(R (R Z5469 u56 56) u120 120),Z1160,Z1160⟩,⟨(R Z2048 u111 111),(R Z6808 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2949,(R Z7701 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z586 u16 16),Z4772,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,Z5719,Z1383,Z1383⟩,⟨(R (R u107 Z2241 107) u111 111),Z7120,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u64 Z3171 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,Z5019,Z906,Z906⟩,⟨Z1626,Z6154,Z1626,Z1626⟩,⟨(R u113 Z2511 113),Z7399,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1044,(R Z5332 u87 87),Z1044,Z1044⟩,⟨Z1882,(R Z6554 u92 92),Z1882,Z1882⟩,⟨(R Z2680 u120 120),(R Z7569 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u70 Z393 70),(R Z4376 u87 87),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1207,(R Z5532 u87 87),Z1207,Z1207⟩,⟨Z2080,(R Z6846 u92 92),Z2080,Z2080⟩,⟨(R u90 Z2985 90),(R Z7764 u92 92),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4845 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1422,Z5766,Z1422,Z1422⟩,⟨(R u107 Z2273 107),Z7152,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,Z5049,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6258 u16 16) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),Z7430,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3818,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1096,Z5380,Z1096,Z1096⟩,⟨Z1955,Z6694,Z1955,Z1955⟩,⟨Z2754,(R Z7599 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4538 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1248 u87 87),(R Z5572 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6872,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7791 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4885 u56 56) u120 120),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1475,(R (R Z5811 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u109 Z2322 109),(R Z7259 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩⟩,⟨⟨⟨Z160,Z3637,Z160,Z160⟩,⟨Z995,Z5247,Z995,Z995⟩,⟨Z1780,Z6382,Z1780,Z1780⟩,⟨Z2575,Z7468,Z2575,Z2575⟩⟩,⟨⟨Z331,Z3892,Z331,Z331⟩,⟨(R u70 Z1133 70),Z5415,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2017,(R Z6774 u16 16),Z2017,Z2017⟩,⟨(R Z2786 u120 120),(R (R Z7643 u92 92) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z512,Z4688,Z512,Z512⟩,⟨(R u90 Z1287 90),(R (R Z5676 u56 56) u120 120),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2213 43),Z7087,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z774 u111 111),Z4942,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1523,Z5854,Z1523,Z1523⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7316 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z828,(R (R Z4998 u56 56) u120 120),Z828,Z828⟩,⟨Z1599,Z6010,Z1599,Z1599⟩,⟨(R u49 Z2490 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z191,Z3719,Z191,Z191⟩,⟨Z1025,(R (R Z5303 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1862,Z6482,Z1862,Z1862⟩,⟨(R Z2654 u56 56),(R Z7526 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u70 Z380 70),Z4248,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1164,(R (R Z5490 u56 56) u120 120),Z1164,Z1164⟩,⟨Z2053,Z6813,Z2053,Z2053⟩,⟨(R Z2968 u26 26),(R (R Z7734 u92 92) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),Z4782,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1399,(R (R Z5734 u56 56) u120 120),Z1399,Z1399⟩,⟨(R u43 Z2245 43),(R Z7131 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R (R Z5025 u56 56) u120 120),Z922,Z922⟩,⟨(R u64 Z1634 64),Z6182,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2515 113),Z7411,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3793,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1064,(R Z5337 u87 87),Z1064,Z1064⟩,⟨Z1886,(R Z6578 u94 94),Z1886,Z1886⟩,⟨(R u49 Z2694 49),Z7573,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z397,(R (R (R Z4408 u56 56) u87 87) u120 120),Z397,Z397⟩,⟨Z1215,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1215,Z1215⟩,⟨Z2088,(R Z6852 u94 94),Z2088,Z2088⟩,⟨(R u90 Z2990 90),(R Z7773 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4854,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1432,(R (R Z5775 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2277 107),(R Z7175 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,Z5199,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6286 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7447 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨Z1102,Z5388,Z1102,Z1102⟩,⟨(R Z1969 u6 6),Z6735,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2759,(R Z7603 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u90 Z488 90),Z4572,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5578 u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2175,Z7047,Z2175,Z2175⟩,⟨Z3052,Z7819,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),Z4895,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1503,(R (R Z5828 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u109 Z2326 109),(R Z7293 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3331⟩⟩,⟨⟨⟨Z165,Z3653,Z165,Z165⟩,⟨Z999,Z5256,Z999,Z999⟩,⟨(R u43 Z1789 43),Z6406,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),Z7475,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z4030,Z344,Z344⟩,⟨(R Z1143 u94 94),(R Z5425 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2022,Z6781,Z2022,Z2022⟩,⟨(R Z2810 u56 56),(R Z7653 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4700,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1342 90),Z5691,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2223 43),(R Z7097 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u78 Z805 78),Z4949,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1541 u26 26),Z5860,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2363 109),(R (R Z7323 u16 16) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,(R (R Z4962 u56 56) u120 120),Z811,Z811⟩,⟨Z1573,Z5962,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7330 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z176,Z3675,Z176,Z176⟩,⟨Z1004,Z5270,Z1004,Z1004⟩,⟨(R u107 Z1827 107),Z6430,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z7495,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4104,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1153,Z5444,Z1153,Z1153⟩,⟨Z2034,Z6788,Z2034,Z2034⟩,⟨(R u49 Z2902 49),(R Z7658 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4714 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z5703 u56 56) u120 120),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2230 107),Z7103,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1608 127),Z6122,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u49 Z2499 49),(R (R Z7367 u16 16) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1036 u92 92),Z5310,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1874,Z6510,Z1874,Z1874⟩,⟨Z2669,(R Z7534 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z385,(R (R Z4300 u56 56) u120 120),Z385,Z385⟩,⟨Z1172,(R (R Z5503 u56 56) u120 120),Z1172,Z1172⟩,⟨Z2062,(R Z6830 u94 94),Z2062,Z2062⟩,⟨Z2975,(R (R Z7739 u92 92) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z613,Z4807,Z613,Z613⟩,⟨(R Z1409 u92 92),(R (R Z5747 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2250 43),(R Z7139 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3555,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z932,(R (R Z5038 u56 56) u120 120),Z932,Z932⟩,⟨(R Z1646 u16 16),Z6214,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2520 113),Z7416,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3800,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1077,Z5361,Z1077,Z1077⟩,⟨(R u109 Z1918 109),Z6634,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R (R Z7588 u92 92) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4498 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1225 u56 56),(R (R (R Z5547 u56 56) u87 87) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2098 u120 120),Z6858,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u43 Z3009 43),(R Z7782 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4864 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1438,Z5791,Z1438,Z1438⟩,⟨(R u45 Z2306 45),Z7215,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u87 87),(R (R Z5218 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1756,Z6334,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z7456 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3854,Z320,Z320⟩,⟨Z1113,Z5405,Z1113,Z1113⟩,⟨(R u70 Z1982 70),(R Z6755 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2778,Z7614,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4606 u56 56) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1276 u26 26),Z5653,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2198,(R Z7063 u16 16),Z2198,Z2198⟩,(R u64 Z3071 64)⟩,⟨⟨Z755,Z4922,Z755,Z755⟩,⟨Z1510,(R (R Z5839 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 Z2332 45),(R Z7301 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z816 78),(R Z4974 u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1578,Z5986,Z1578,Z1578⟩,⟨(R Z2457 u16 16),(R (R Z7344 u16 16) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z184,Z3684,Z184,Z184⟩,⟨Z1008,(R (R Z5281 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1837,Z6450,Z1837,Z1837⟩,⟨Z2628,Z7506,Z2628,Z2628⟩⟩,⟨⟨Z360,Z4116,Z360,Z360⟩,⟨Z1157,(R (R Z5450 u56 56) u120 120),Z1157,Z1157⟩,⟨(R Z2044 u111 111),(R Z6797 u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2937 113),Z7678,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z559,(R (R Z4747 u56 56) u120 120),Z559,Z559⟩,⟨Z1362,(R (R Z5713 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z7113,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z5015,Z883,Z883⟩,⟨(R u127 Z1617 127),Z6142,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2508 113),(R Z7384 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3761,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1040 u92 92),(R (R Z5323 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1879,(R Z6542 u92 92),Z1879,Z1879⟩,⟨(R Z2676 u120 120),Z7553,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u70 Z390 70),Z4332,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1203,(R Z5525 u87 87),Z1203,Z1203⟩,⟨Z2076,(R Z6842 u92 92),Z2076,Z2076⟩,⟨(R u90 Z2982 90),(R Z7749 u92 92),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4821 u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1419,Z5758,Z1419,Z1419⟩,⟨(R u107 Z2270 107),(R Z7143 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨Z88,Z3581,Z88,Z88⟩,⟨Z957,Z5045,Z957,Z957⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z6242 u16 16),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2524 49),(R Z7424 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3814,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1093,Z5376,Z1093,Z1093⟩,⟨Z1939,Z6674,Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7595 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z4514,Z459,Z459⟩,⟨Z1239,(R (R (R Z5562 u56 56) u87 87) u120 120),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6869,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3033 107),(R Z7787 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4878,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1468,(R (R Z5798 u56 56) u120 120),Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z7234,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩⟩,⟨⟨⟨Z152,Z3632,Z152,Z152⟩,⟨Z992,(R Z5230 u87 87),Z992,Z992⟩,⟨Z1774,(R Z6362 u92 92),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z7462,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z326,Z3868,Z326,Z326⟩,⟨(R u70 Z1127 70),Z5410,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1990,(R (R Z6769 u16 16) u92 92),Z1990,Z1990⟩,⟨(R Z2783 u120 120),Z7625,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4660 u56 56) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1283 90),(R (R Z5668 u56 56) u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2204,Z7078,Z2204,Z2204⟩,(R Z3099 u128 128)⟩,⟨⟨Z767,Z4935,Z767,Z767⟩,⟨(R Z1516 u94 94),(R (R Z5847 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z7310 u16 16) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z820,Z4991,Z820,Z820⟩,⟨Z1586,Z6005,Z1586,Z1586⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z7356 u16 16) u92 92),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z188,Z3708,Z188,Z188⟩,⟨Z1019,Z5296,Z1019,Z1019⟩,⟨Z1856,Z6470,Z1856,Z1856⟩,⟨(R Z2651 u56 56),(R (R Z7522 u92 92) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4236,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1161,Z5475,Z1161,Z1161⟩,⟨Z2049,(R Z6809 u94 94),Z2049,Z2049⟩,⟨Z2958,Z7707,Z2958,Z2958⟩⟩,⟨⟨(R Z587 u16 16),Z4774,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R (R Z5721 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2242,Z7122,Z2242,Z2242⟩,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z907 u26 26),Z5021,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1629 64),Z6162,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2512 113),Z7400,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1056,(R Z5334 u87 87),Z1056,Z1056⟩,⟨Z1883,(R Z6558 u92 92),Z1883,Z1883⟩,⟨Z2681,Z7570,Z2681,Z2681⟩⟩,⟨⟨(R u70 Z394 70),(R Z4378 u87 87),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1209,(R Z5533 u87 87),Z1209,Z1209⟩,⟨Z2082,(R Z6849 u94 94),Z2082,Z2082⟩,⟨Z2986,(R Z7770 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u45 Z634 45),Z4847,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1423,(R (R Z5770 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2274 107),Z7159,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3586,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z962,(R (R Z5051 u56 56) u120 120),Z962,Z962⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6266 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7435 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3823,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1097,Z5382,Z1097,Z1097⟩,⟨Z1964,Z6702,Z1964,Z1964⟩,⟨(R Z2755 u56 56),(R Z7600 u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4540 u56 56) u120 120),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z5573 u56 56) u87 87) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6874,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7792 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4887,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1477,(R (R Z5812 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2323 109),(R Z7260 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3326⟩⟩,⟨⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z996,Z5248,Z996,Z996⟩,⟨Z1781,Z6386,Z1781,Z1781⟩,⟨(R u49 Z2576 49),Z7469,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z333,(R Z3996 u87 87),Z333,Z333⟩,⟨Z1134,(R Z5419 u87 87),Z1134,Z1134⟩,⟨Z2018,(R Z6775 u16 16),Z2018,Z2018⟩,⟨Z2787,(R Z7646 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4694 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1290 90),Z5678,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2214 43),Z7089,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z775 u111 111),Z4946,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1528,Z5855,Z1528,Z1528⟩,⟨(R u109 Z2360 109),(R Z7320 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4999,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,Z6014,Z1601,Z1601⟩,⟨(R u49 Z2491 49),(R (R Z7363 u16 16) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z192,Z3721,Z192,Z192⟩,⟨Z1027,Z5304,Z1027,Z1027⟩,⟨Z1863,Z6486,Z1863,Z1863⟩,⟨Z2662,(R Z7527 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u70 Z381 70),(R Z4260 u87 87),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1165,Z5494,Z1165,Z1165⟩,⟨Z2054,Z6814,Z2054,Z2054⟩,⟨(R Z2970 u26 26),(R (R Z7735 u92 92) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z593,Z4790,Z593,Z593⟩,⟨Z1400,(R (R Z5739 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u43 Z2246 43),(R Z7132 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z923 90),Z5026,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1636,Z6186,Z1636,Z1636⟩,⟨(R u113 Z2516 113),Z7412,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3794,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1065,(R Z5338 u87 87),Z1065,Z1065⟩,⟨Z1887,(R Z6582 u94 94),Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z7574,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z398,(R Z4414 u87 87),Z398,Z398⟩,⟨Z1218,(R Z5539 u87 87),Z1218,Z1218⟩,⟨Z2090,(R Z6853 u94 94),Z2090,Z2090⟩,⟨(R u90 Z2991 90),(R Z7776 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4855 u56 56) u120 120),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1433,Z5777,Z1433,Z1433⟩,⟨(R u107 Z2278 107),(R (R Z7179 u16 16) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z983 u87 87),Z5200,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1731,Z6298,Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z7449 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z307,Z3843,Z307,Z307⟩,⟨Z1104,(R (R Z5393 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u70 Z1973 70),Z6737,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2760 u56 56),Z7607,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4574 u56 56) u120 120),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1253 u120 120),(R Z5579 u87 87),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2176,(R Z7055 u16 16),Z2176,Z2176⟩,⟨(R u64 Z3063 64),Z7823,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4896,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1504,Z5829,Z1504,Z1504⟩,⟨(R u109 Z2327 109),(R Z7294 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3339⟩⟩,⟨⟨⟨Z172,Z3654,Z172,Z172⟩,⟨Z1000,Z5258,Z1000,Z1000⟩,⟨Z1807,(R Z6410 u92 92),Z1807,Z1807⟩,⟨(R u113 Z2603 113),Z7479,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4032,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1149,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1149,Z1149⟩,⟨Z2025,(R Z6784 u94 94),Z2025,Z2025⟩,⟨(R u127 Z2827 127),(R Z7654 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4710 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1343 90),(R (R Z5694 u56 56) u120 120),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),(R Z7098 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u78 Z806 78),Z4950,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5863 u56 56) u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7325 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38693 ok38693)
