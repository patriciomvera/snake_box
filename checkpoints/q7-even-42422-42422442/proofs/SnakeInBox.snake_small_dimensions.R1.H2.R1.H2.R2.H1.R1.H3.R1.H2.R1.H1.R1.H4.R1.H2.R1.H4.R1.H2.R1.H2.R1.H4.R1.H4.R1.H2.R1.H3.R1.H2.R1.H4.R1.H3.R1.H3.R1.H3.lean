import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s31564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 1071986464424575084) (lf 57349)) (node (lf 12550774955) (lf 1080980471888609364) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125265038) (lf 1080973869248479272) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 1062965523287736382) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 8560226090190170095654) (lf 79791760605864921497911300)) (node (lf 26941055115281) (lf 1134986279256506384) (lf 26941055115281) (lf 26941055115281)) (node (lf 9002984002601856041108) (lf 116553870213174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 792708305234821128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88520417992841) (lf 139648916504600) (lf 1044949469739221052) (lf 88520417992841)) (node (lf 11658900736126696767532) (lf 94562295316504) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15101305045) (lf 1135030259721961536) (lf 15101305045) (lf 15101305045)) (node (lf 16846250171) (lf 1044925280483049484) (lf 16846250171) (lf 16846250171))) (node (node (lf 14765211796) (lf 1008908582051905594) (lf 14765211796) (lf 14765211796)) (node (lf 99135754527527676485861384) (lf 1144001175226859550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1004417075240370184) (lf 15906676933) (lf 15906676933)) (node (lf 3326223) (lf 7231916388498450808846) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3457359) (lf 8707628904894762926116) (lf 1597575)) (node (lf 59926403964941) (lf 1144052856904466556) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192781) (lf 94562295398444) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 1098953083653816328) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 909820593553129611) (lf 711647910458277904) (lf 1062942977796046890) (lf 909820593553129611)) (node (lf 16174686353) (lf 1143993478645547024) (lf 16174686353) (lf 16174686353)) (node (lf 2023635) (lf 918836583665762362) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 1098953083654209544) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 8707800059272789360708) (lf 10134659219)) (node (lf 140200551866527) (lf 1135009369000722456) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 8855392028460266979400) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703836) (lf 1098971775351734284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805829777) (lf 113262784528448) (lf 10805829777) (lf 10805829777)) (node (lf 8560262142083443769480) (lf 9298059819944828796958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 950352989795991572) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 792721505279934484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 1098968476816998436) (lf 4630683653)) (node (lf 1062946280693907620) (lf 711647909585862672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573265) (lf 1008900880973955116) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718443) (lf 792721504474628104) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961376916589078724614) (lf 927820693310562320) (lf 1044931877553012784) (lf 9961376916589078724614)) (node (lf 1351829) (lf 8855364976076177129488) (lf 1351829) (lf 1351829)) (node (lf 15101272277) (lf 9371873833230728282170) (lf 15101272277) (lf 15101272277)) (node (lf 2007269) (lf 8781695088973470040072) (lf 2007269) (lf 2007269))) (node (node (lf 2080579607) (lf 139651063988264) (lf 2080579607) (lf 2080579607)) (node (lf 97926681079912863791333380) (lf 1080976068271767576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 9298113888429124780108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523849793) (lf 882809985133166604) (lf 8523849793) (lf 8523849793))) (node (node (lf 88255274378863047984037892) (lf 927851485340483656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 9372080983420424912926) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 950352991003951142) (lf 16175145161) (lf 16175145161)) (node (lf 3326247) (lf 792723705108496420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 792724797909237798) (lf 13355786375)) (node (lf 11476983951) (lf 1080943082922639376) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609906933904) (lf 8265096202707324796972) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856716849) (lf 6494001586253917896712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600770206283894702214) (lf 89620801110040) (lf 8781695110963702595632) (lf 7600770206283894702214)) (node (lf 67624059232299) (lf 86865713807384) (lf 67624059232299) (lf 67624059232299)) (node (lf 2056415) (lf 927853678659469376) (lf 2056415) (lf 2056415)) (node (lf 1908953) (lf 90170691190796) (lf 1908953) (lf 1908953))) (node (node (lf 3959676955) (lf 112163272884278) (lf 3959676955) (lf 3959676955)) (node (lf 98531217785703672605851654) (lf 86865713889310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 8855446078252865290324) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 87970460172302) (lf 3285391) (lf 3285391))) (node (node (lf 22542605918217) (lf 1135019269370642508) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298815690) (lf 900822184887795752) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930637) (lf 116010288382000) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277107) (lf 1098975076840013872) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155655) (lf 3408201) (lf 747687702123823140) (lf 155655)) (node (lf 15772115115) (lf 1080987068958376032) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412365) (lf 1144026463994478632) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 639585914816921608) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 900799099506311300) (lf 3506557) (lf 792726996932493354) (lf 900799099506311300)) (node (lf 62125695672337) (lf 7822257235954015617040) (lf 62125695672337) (lf 62125695672337)) (node (lf 680007) (lf 139646432968758) (lf 680007) (lf 680007)) (node (lf 132506789224625) (lf 8560081958509419560968) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114909770817679) (lf 878304192522305566) (lf 1062977062656868412) (lf 114909770817679)) (node (lf 35738356244535) (lf 1008900880973791256) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1144052852273938496) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 765703198936973324) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613777399830) (lf 1135014320964337722) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147913) (lf 8855274911780210950174) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 116009885581324) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 882783596854083598) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7231916400593078714404) (lf 1335443)) (node (lf 33538393350157) (lf 79168461275152) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750363153) (lf 837764092986343468) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541540430) (lf 6272532570977943535624) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 9887652990688889487364) (lf 107212047826960) (lf 8560145027595900534826) (lf 9887652990688889487364)) (node (lf 11289668611578869858322) (lf 8265042144118633463824) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1826967) (lf 1080966172667019322) (lf 1826967) (lf 1826967)) (node (lf 68727329300565) (lf 8707718961494147710984) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7748434236364146507923) (lf 1144021518340046878) (lf 8707908152260916215888) (lf 7748434236364146507923)) (node (lf 4362592317) (lf 113254932676632) (lf 4362592317) (lf 4362592317)) (node (lf 123709622460577) (lf 9298167929425630068808) (lf 123709622460577) (lf 123709622460577)) (node (lf 8523735103) (lf 936845484885409804) (lf 8523735103) (lf 8523735103))) (node (node (lf 303139) (lf 123158389325888) (lf 303139) (lf 303139)) (node (lf 7181279307) (lf 9298077834343338311710) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 122606687879206) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 6125057704176870785044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 8707718976887310499876) (lf 13221568645)) (node (lf 129754184655012) (lf 7526983229984559317008) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912724066449) (lf 7600959372857044434988) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718415) (lf 1044923083607834632) (lf 17114718415) (lf 17114718415))) (node (node (lf 113809185431691) (lf 1008895936393117712) (lf 7231979457584931782704) (lf 113809185431691)) (node (lf 134152365310100) (lf 8855391997673941401616) (lf 134152365310100) (lf 134152365310100)) (node (lf 1843417) (lf 9298167921729048674362) (lf 1843417) (lf 1843417)) (node (lf 16980549845) (lf 738668406630367244) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 927836092177694764) (lf 10671546515) (lf 10671546515)) (node (lf 125907840344261) (lf 1144027563506122776) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 9371954907919625748556) (lf 1876163) (lf 1876163)) (node (lf 8389533793) (lf 1071961172301299724) (lf 8389533793) (lf 8389533793))) (node (node (lf 15369347237) (lf 1008916280780783688) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947140) (lf 900814488306286632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 1004399485335765034) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 1062939682751217700) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3211631) (lf 855775192826740774) (lf 11208417415)) (node (lf 16040419471) (lf 6862963493724590800912) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 9298167914032467279916) (lf 1728707) (lf 1728707)) (node (lf 7584194641) (lf 7674593206973476683784) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361898509) (lf 10939269144) (lf 8707718984583891894322) (lf 44531361898509)) (node (lf 138001528610987) (lf 1144001175226662936) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 1135019264605519936) (lf 1728667) (lf 1728667)) (node (lf 8389615675) (lf 10737909772) (lf 8389615675) (lf 8389615675))) (node (node (lf 1532059) (lf 131954482479158) (lf 1532059) (lf 1532059)) (node (lf 15503843527) (lf 6862963501421172195358) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 9372026969911710318676) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 6272631653468280750094) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 954876383787122766) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 109955995140136) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 936845485086998576) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244349) (lf 107762877497404) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 8707610890496253411364) (lf 1106053)) (node (lf 33538393350187) (lf 1144037463741677664) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434569) (lf 1080980466318344232) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 765686706262343688) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739467) (lf 3178881) (lf 8560081977201117233194) (lf 1006739467)) (node (lf 62126769446929) (lf 9371783738148436525072) (lf 62126769446929) (lf 62126769446929)) (node (lf 974871) (lf 1080980466318344246) (lf 974871) (lf 974871)) (node (lf 1085498367919390896) (lf 7674647250169005228040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114910844559497) (lf 900827138461597726) (lf 1099009158747635772) (lf 114910844559497)) (node (lf 69823350956087) (lf 4295409688) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810637) (lf 8855355999663247949896) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 792726996127137804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521357615247) (lf 1144021520219095098) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107668906181) (lf 927828389891932190) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 14160461836) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 1071934784022216718) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3359063) (lf 9002803831672416895012) (lf 872488965)) (node (lf 59927477723173) (lf 927820693310210064) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858317001) (lf 8264979109117012951084) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 7231763262812585050120) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797121270128132100) (lf 89619861864464) (lf 8560226092389193351210) (lf 9887797121270128132100)) (node (lf 16308986035) (lf 7600977371862391160848) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002143725928598) (lf 8855337977568157040698) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549875) (lf 8560172030501967134728) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981044251920580612) (lf 10939269160) (lf 9003074071839315427408) (lf 10182981044251920580612)) (node (lf 1597507) (lf 138546787123224) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 9372081006510169096264) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140204310388927) (lf 936846584397053964) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351843) (lf 138549404860480) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 8855392005370522796062) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960348811304) (lf 122608298491966) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260709) (lf 792714902304587796) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3228003) (lf 8707800041680603316260) (lf 1105927)) (node (lf 16040468651) (lf 9297870661063897497616) (lf 16040468651) (lf 16040468651)) (node (lf 132506252353737) (lf 9298059827641410191404) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 738665109706276872) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671497359) (lf 1080943082922860560) (lf 7674728336952530599984) (lf 10671497359)) (node (lf 11437512784544503578646) (lf 9298167898639304491024) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679963) (lf 9372080998813587701818) (lf 679963) (lf 679963)) (node (lf 2089207) (lf 855761998686830604) (lf 2089207) (lf 2089207))) (node (node (lf 1261021641035644936) (lf 1135001675037114412) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7822338331541218279556) (lf 1080987063388209176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 9298113889528636407886) (lf 1892547) (lf 1892547)) (node (lf 1729451534465105984) (lf 1098986069003108364) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 1008900880973791272) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 950363986388828202) (lf 15906726091) (lf 15906726091)) (node (lf 3178801) (lf 93469226270762) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 1062940778772791334) (lf 13745036271623)) (node (lf 16040583311) (lf 7600833256674315042832) (lf 16040583311) (lf 16040583311)) (node (lf 64327135043605) (lf 9372080991117006307372) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 6494019600652427411464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175837705) (lf 113260637044760) (lf 1062953972912341052) (lf 26939175837705)) (node (lf 1126004372998078618) (lf 109955994943512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 1080977167783411776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833147) (lf 129753110380556) (lf 17114833147) (lf 17114833147))) (node (node (lf 12550627475) (lf 107214866481210) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 8855211861385427648542) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 9372081019704308629600) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 8707601871202370748430) (lf 3195149) (lf 3195149))) (node (node (lf 57727649128457) (lf 1080977173353726030) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 123151745286184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623227781164) (lf 116011630624828) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375425) (lf 130852622024764) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 7010528450110397169700) (lf 1597573)) (node (lf 24741897609229) (lf 1144046259834699888) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 1144037459110920232) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368015970476) (lf 855758700151930888) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476787339) (lf 139651063988259) (lf 855777391849996330) (lf 11476787339)) (node (lf 11216124835161333661712) (lf 954842291477413904) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777863) (lf 1135039055815114806) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 936823494652952584) (lf 7852679219) (lf 7852679219))) (node (node (lf 936845490254913678) (lf 954852741804097566) (lf 8707908142365311565886) (lf 936845490254913678)) (node (lf 69823216705567) (lf 102258876825624) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 8265069196502723313736) (lf 1040479) (lf 1040479)) (node (lf 1139548161054703836) (lf 936842186350477324) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191075032088930599054) (lf 112163272884288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769540) (lf 1134993975837982750) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 122606285078542) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 8707718964792682594318) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 936838887815741476) (lf 1409392645)) (node (lf 130304007577771) (lf 1134986279256260624) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 900814488306450476) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 8781289765007005958152) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 17043571204103) (lf 918823943845543952) (lf 7674647272159237783600) (lf 17043571204103)) (node (lf 2007219) (lf 9298077826646756917264) (lf 2007219) (lf 2007219)) (node (lf 5973385241) (lf 9298077849736501100602) (lf 5973385241) (lf 5973385241)) (node (lf 16980549875) (lf 8707800026287440527368) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220741) (lf 131952334995496) (lf 1220741) (lf 1220741)) (node (lf 1630403) (lf 1080973869248479256) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 9298086866831360507980) (lf 942181) (lf 942181)) (node (lf 1148553160883421374) (lf 127550328635404) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1351717) (lf 139648916504640) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 9298167906335885885470) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 116009483075620) (lf 15638257865) (lf 15638257865)) (node (lf 3211559) (lf 882786895388966932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 8781713118765142343716) (lf 4765048839)) (node (lf 12819243151) (lf 79169132494864) (lf 12819243151) (lf 12819243151)) (node (lf 8855446076609906966728) (lf 9371864818334892130348) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913489) (lf 8560027915313891016712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 8560226095687728234544) (lf 13892706443)) (node (lf 34638710399019) (lf 9372080975723843518480) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 1008916274136809536) (lf 1810643) (lf 1810643)) (node (lf 2023669) (lf 765693303332175884) (lf 2023669) (lf 2023669))) (node (node (lf 1261056275853262856) (lf 107214866432054) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1630279) (lf 1144046255204073496) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 9371954909019137376334) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 1071986461069115404) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192639614982) (lf 927853686511222860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306960629957) (lf 4295409704) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 1062965521945559082) (lf 16040943787) (lf 16040943787)) (node (lf 3326257) (lf 882802294725836848) (lf 3326257) (lf 3326257)))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 8560145025396877279270) (lf 40133852274697)) (node (lf 1071961176731336846) (lf 9371720687753653223440) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 134704470204565) (lf 1135009369000722486) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 7674611221371986198536) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389073414974177288) (lf 131952334995480) (lf 1044942872669356092) (lf 10035389073414974177288)) (node (lf 68723839311931) (lf 138546786926616) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402717) (lf 1080980466318344256) (lf 8389402717) (lf 8389402717)) (node (lf 17114816755) (lf 90163980304396) (lf 17114816755) (lf 17114816755))) (node (node (lf 10738679956) (lf 918841538850160698) (lf 10738679956) (lf 10738679956)) (node (lf 57729796874249) (lf 86865714003998) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 950356287525617672) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 7674611224670521081870) (lf 3162383) (lf 3162383))) (node (node (lf 10994736881380184383522) (lf 1135020368882270286) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 131405666967695) (lf 918844280247222312) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639757) (lf 134154579509308) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178821) (lf 1098982773421408318) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 1099008062188847212) (lf 90117)) (node (lf 11611234443) (lf 1144030864524427348) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 1135017065582231592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 1071972722542493758) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110510650499207) (lf 3219847) (lf 9002947947960004640806) (lf 110510650499207)) (node (lf 62125695672361) (lf 837748699823554576) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 123151745286198) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 7010555456314998652936) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 97316511015049) (lf 139651063988248) (lf 1062963868517138492) (lf 97316511015049)) (node (lf 1423205656064114732) (lf 900814488306286616) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101305037) (lf 1144037459110920256) (lf 15101305037) (lf 15101305037)) (node (lf 9372081034555501134010) (lf 1062939679260966924) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14765260948) (lf 1008913531397734458) (lf 14765260948) (lf 14765260948)) (node (lf 114912455614661) (lf 837756396404949022) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 14966587404) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 7674638246268285353998) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204363) (lf 3539279) (lf 8781415881189735350308) (lf 1204363)) (node (lf 33538393350181) (lf 711647907975200784) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750395921) (lf 1008900880973873196) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541573222) (lf 720654014831771656) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 42332338626571) (lf 878288798419763216) (lf 1071950177185005610) (lf 42332338626571)) (node (lf 132503030833297) (lf 7527172381168909221904) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728663) (lf 927843783054721082) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 7231979435594699227144) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 1134996726899245086) (lf 8781587035567761784900) (lf 10403094675)) (node (lf 17114325151) (lf 1144016568389681176) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 9298113886230101524552) (lf 1826975) (lf 1826975)) (node (lf 139104597410012) (lf 96761050169356) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 15100813471) (lf 116559171977280) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443753096) (lf 9371846796239801221150) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 116008409333780) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 87970862825492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7231979450987862016036) (lf 4630814725)) (node (lf 1062946280693907620) (lf 6862900443329807499280) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595473) (lf 1080958476085624876) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 87970057519112) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9961593089371192508422) (lf 927848735286345744) (lf 1062946276330930224) (lf 9961593089371192508422)) (node (lf 2007205) (lf 9298086833846011674640) (lf 2007205) (lf 2007205)) (node (lf 14564368585) (lf 8855392020763685584954) (lf 14564368585) (lf 14564368585)) (node (lf 2007253) (lf 8781713103371979554824) (lf 2007253) (lf 2007253))) (node (node (lf 3691192343) (lf 878304193461829676) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115941660810297348) (lf 1135019264605519896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 9371900864724097204300) (lf 1892581) (lf 1892581)) (node (lf 8523751521) (lf 936853181466918924) (lf 8523751521) (lf 8523751521))) (node (node (lf 10773348921001831055364) (lf 927851487487967304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162573) (lf 94561624227880) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 122606687060006) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457321) (lf 90170691387428) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134610055) (lf 3309933) (lf 7010555472807673069606) (lf 10134610055)) (node (lf 16040419495) (lf 1134986279256391696) (lf 16040419495) (lf 16040419495)) (node (lf 8855446076609772716176) (lf 9298113870836938735660) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194665) (lf 747672308961034248) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 107212987154456) (lf 8781713125362212110384) (lf 1187857)) (node (lf 34638576115755) (lf 900806791724777496) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 954875276826345536) (lf 1826971) (lf 1826971)) (node (lf 135256306680024) (lf 91270202834956) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1302683) (lf 123156241842230) (lf 1302683) (lf 1302683)) (node (lf 13893181639) (lf 900806791724859422) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 9298167936022699835476) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 936836692953399310) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241189) (lf 1144026466477916236) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464516) (lf 1008908577555300392) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930605) (lf 122607358148656) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 97867272781874) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 7010510435711887654948) (lf 155659)) (node (lf 8633913990596238000266) (lf 1135030262339436640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434573) (lf 1008919572671741992) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 666607512983797768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 109960357789828) (lf 3383707) (lf 7010555475006696325162) (lf 109960357789828)) (node (lf 35737416572945) (lf 8264979093723850162192) (lf 35737416572945) (lf 35737416572945)) (node (lf 679959) (lf 1144024264971190326) (lf 679959) (lf 679959)) (node (lf 1085498367919587536) (lf 8707655911099364409352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114910844559503) (lf 89620801388574) (lf 1071984262045827132) (lf 114910844559503)) (node (lf 35738356244511) (lf 1080958476085461016) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353237) (lf 7600977402648716738632) (lf 16980353237) (lf 16980353237)) (node (lf 8389566525) (lf 91263491948556) (lf 8389566525) (lf 8389566525))) (node (node (lf 10551960982613777399822) (lf 1144016568389681187) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 119311039013061) (lf 9371783745845017919518) (lf 119311039013061) (lf 119311039013061)) (node (lf 9003074085041038983332) (lf 122606955347980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522833) (lf 936826793187835918) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3424597) (lf 7674638258362913259556) (lf 1597587)) (node (lf 59927477755949) (lf 837748699420622864) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843385361) (lf 7379535393577343860780) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584176538450182222) (lf 6493893499862860808200) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9887797105876965343236) (lf 837759150552727568) (lf 8707718980185845383210) (lf 9887797105876965343236)) (node (lf 11289920815357227327522) (lf 8855337954478412857360) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023623) (lf 1135009369000771642) (lf 2023623) (lf 2023623)) (node (lf 1675407238955417700) (lf 8781505937789120135176) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1220629) (lf 94568939094056) (lf 8781695128555888640080) (lf 1220629)) (node (lf 4362592305) (lf 116553870213144) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764496) (lf 9371954905720602493000) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 115457101795695841518534718) (lf 1044931877552914444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 131952334995520) (lf 319523) (lf 319523)) (node (lf 5167996939) (lf 9371864810638310735902) (lf 5167996939) (lf 5167996939)) (node (lf 62129453998121) (lf 116009886548010) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 747678906030800916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 11879669927) (lf 7600770206279531741200) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353741) (lf 7822320301741961707564) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 6125057697579801018376) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87420906365063) (lf 1008885487811190800) (lf 7674701315354766327856) (lf 87420906365063)) (node (lf 34638307680295) (lf 9298113855443775946768) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777865) (lf 9371954898024021098554) (lf 1777865) (lf 1777865)) (node (lf 7986896951) (lf 765690004797243404) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671546503) (lf 927848737165393964) (lf 10671546503) (lf 10671546503)) (node (lf 125908377215173) (lf 1080980466318344216) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 9298239989218691383372) (lf 1876131) (lf 1876131)) (node (lf 8389533761) (lf 936856480001851404) (lf 8389533761) (lf 8389533761))) (node (node (lf 125905692565637) (lf 1080973872671359048) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344237589254090412032012) (lf 918828887084204072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 950357389318963242) (lf 7449960491) (lf 7449960491)) (node (lf 3260715) (lf 91270203015206) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3244399) (lf 882796790993616934) (lf 13356032135)) (node (lf 12819161231) (lf 774698305040252944) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 9371954890327439704108) (lf 1990867) (lf 1990867)) (node (lf 7584194609) (lf 8560036922513145774088) (lf 7584194609) (lf 7584194609))) (node (node (lf 26939175854089) (lf 13086752792) (lf 882809985133166652) (lf 26939175854089)) (node (lf 138001260109995) (lf 94560953106456) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 1144026463994478656) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 104464342564876) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579283) (lf 139648916504630) (lf 10671579283) (lf 10671579283)) (node (lf 13893165191) (lf 774706001621647390) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 9372081013107238862932) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 6493992582353198022670) (lf 3178761) (lf 3178761))) (node (node (lf 26940786647049) (lf 1008919577168183374) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556239) (lf 112155286831144) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824881924623630630956) (lf 1044951123838697520) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277117) (lf 114359947362364) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 8781397866791225835556) (lf 1138821)) (node (lf 26941055131661) (lf 1135039058432458864) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523123217) (lf 1135023662652096552) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167116) (lf 792708304429219848) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2885787659) (lf 3211649) (lf 8707655929791062081578) (lf 2885787659)) (node (lf 11215908654132547092496) (lf 900799095143661584) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038938879508502) (lf 1080987063388209206) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367650955440) (lf 8707664918298619166728) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114910844690577) (lf 918823944785068062) (lf 7674728344649111994430) (lf 114910844690577)) (node (lf 69823350956063) (lf 131948911968280) (lf 69823350956063) (lf 69823350956063)) (node (lf 2072797) (lf 9298077857433082495048) (lf 2072797) (lf 2072797)) (node (lf 114852565098911132447113276) (lf 93462515236876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521357582479) (lf 109962102112320) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595131529) (lf 954849988058808350) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 14965768204) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 1098956382189092878) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 801730897652367396) (lf 1409359877)) (node (lf 59926403915789) (lf 954842291477086224) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573325) (lf 8855274919476792344620) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 7674485120582419595272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797121270329483268) (lf 79169334018064) (lf 8707800044979138199594) (lf 9887797121270329483268)) (node (lf 1089973376418857106) (lf 7822338300747308433424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 9298059835337991585850) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 8707745983091911983112) (lf 16443662549) (lf 16443662549))) (node (node (lf 1243039678052057092) (lf 13086752808) (lf 8781713156148537688168) (lf 1243039678052057092)) (node (lf 565315) (lf 139646432968728) (lf 565315) (lf 565315)) (node (lf 1013431976446263456) (lf 7822347340931912024140) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678942) (lf 104457765879820) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368227) (lf 138546787147840) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 9298113863140357341214) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960214593576) (lf 950352990869733412) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309861) (lf 7674638249566820237332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 9002947946860493013028) (lf 1006706695)) (node (lf 12819243175) (lf 9371657637358869921808) (lf 12819243175) (lf 12819243175)) (node (lf 123709085524113) (lf 9371846803936382615596) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 7010501413119470108680) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892722831) (lf 1080971122617221136) (lf 8560172052492199690288) (lf 13892722831)) (node (lf 11437512784544503480342) (lf 9371954874934276915216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 614427) (lf 918844280247222336) (lf 614427) (lf 614427)) (node (lf 2023655) (lf 936826793187459084) (lf 2023655) (lf 2023655))) (node (node (lf 10330573011789929414664) (lf 1135014320024813612) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412634141899923931268) (lf 1135030259721961496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 9371900865823608832078) (lf 1892515) (lf 1892515)) (node (lf 1729450434148171840) (lf 1062963868517138444) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 10846928731713944436742) (lf 1144024267454660680) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 130305886871749) (lf 1080958476085461032) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 950367284923760682) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 1062942981286101034) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133315338247) (lf 3482023) (lf 1071947978161750054) (lf 40133315338247)) (node (lf 855780697633505422) (lf 8264916043329066860560) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762974726248130400632900) (lf 102258876825654) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 765686707470549000) (lf 7583965233) (lf 7583965233))) (node (node (lf 44531361882121) (lf 113262784528408) (lf 1071961172301299772) (lf 44531361882121)) (node (lf 1126004372998013082) (lf 112155286634520) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 1135020364117164096) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 747687700647411724) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 900822190994817082) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874309) (lf 9297933719155262193694) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 9372081028500401651824) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 747675607495917582) (lf 3244301) (lf 3244301))) (node (node (lf 10920688686960707141640) (lf 1135020364117164067) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 100949364644900102929432590) (lf 131948912050216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 122608700391484) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 134151156957244) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 7231889378995314442276) (lf 1138823)) (node (lf 59926403964965) (lf 1144052852273938467) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 1135039055815114792) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 882780298318807048) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 89619861536784) (lf 882798990016872490) (lf 13624270987)) (node (lf 11216124835161333628944) (lf 1008885487811166224) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023641) (lf 1144046255204073526) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 1044909887320457224) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845490254913672) (lf 954870333990141982) (lf 8781695118660283990078) (lf 936845490254913672)) (node (lf 69823216672799) (lf 900822184887795736) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 8855365006862502707272) (lf 778271) (lf 778271)) (node (lf 139105000128748) (lf 1044928579017981964) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8191210140627843104918) (lf 113254932676643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7969930299079227113608) (lf 1144001175226941470) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 950352989393338382) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 8781505941087655018510) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1044925280483246116) (lf 2483134469)) (node (lf 130303739125925) (lf 1143993478645219344) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595529) (lf 918828887084367916) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 666607515668217864) (lf 17114734831) (lf 17114734831))) (node (node (lf 43432789811215) (lf 918813493921603600) (lf 855780690384879664) (lf 43432789811215)) (node (lf 12013838485) (lf 9371864802941729341456) (lf 12013838485) (lf 12013838485)) (node (lf 6510288969) (lf 9371864826031473524794) (lf 6510288969) (lf 6510288969)) (node (lf 16980549861) (lf 8781587002582412951560) (lf 16980549861) (lf 16980549861))) (node (node (lf 1745045) (lf 131954482479144) (lf 1745045) (lf 1745045)) (node (lf 1663171) (lf 1135017065582231576) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 9371873843126332932172) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 129749620326412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528088969221) (lf 139646432993344) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535388921869) (lf 9371954882630858309662) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145189) (lf 122606552842276) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 936830091722719252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 765703200144965670) (lf 9597689991)) (node (lf 16040583345) (lf 927820693310341136) (lf 16040583345) (lf 16040583345)) (node (lf 8265082710607389065360) (lf 8855364991469339918380) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856913457) (lf 8707601867903835865096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480967) (lf 1144003925214478352) (lf 8707800048277673082928) (lf 10671480967)) (node (lf 33539064487979) (lf 86864103194648) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810635) (lf 1080973869248479296) (lf 1810635) (lf 1810635)) (node (lf 2023657) (lf 792714901499052044) (lf 2023657) (lf 2023657))) (node (node (lf 1261056275853246472) (lf 10939269174) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5302198343) (lf 1144052852273938456) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 9298239990318203011150) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 1099008059235991564) (lf 3227907) (lf 3227907))) (node (node (lf 15503515783) (lf 954875284275494988) (lf 15503515783) (lf 15503515783)) (node (lf 8707854109071898132676) (lf 131948911968296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 1071972721200316458) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 936845490254381104) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 8707718977986822127654) (lf 40134926016521)) (node (lf 1071961176328683662) (lf 79169132609552) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9003002018649834406084) (lf 1144016568389681206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 8560054936911655288840) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389090457605750796) (lf 131954482479128) (lf 1062957271447273532) (lf 10035389090457605750796)) (node (lf 68723570860077) (lf 139646432772120) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820749) (lf 1135023662652096576) (lf 6241820749) (lf 6241820749)) (node (lf 17114816747) (lf 855774093314916364) (lf 17114816747) (lf 17114816747))) (node (node (lf 120957017735316) (lf 927843788759089210) (lf 120957017735316) (lf 120957017735316)) (node (lf 99135754527527676485877828) (lf 1008893184392478750) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 116007604027400) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 8707628892800135020558) (lf 3211535) (lf 3211535))) (node (node (lf 10994736873683535806474) (lf 1144027568137027662) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297862) (lf 927851479636181032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 134155384815676) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195205) (lf 936856485370658884) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 6272640672762163413028) (lf 155653)) (node (lf 15772000427) (lf 1144030866671910996) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 1144024264971190312) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 1099000917376532542) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79174032212100) (lf 3391869) (lf 8707908129171172032550) (lf 79174032212100)) (node (lf 35737416605713) (lf 7379535378184181071888) (lf 35737416605713) (lf 35737416605713)) (node (lf 729159) (lf 131948912050230) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 7231916385199915925512) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114908697059465) (lf 774708756708950046) (lf 1071971067906097212) (lf 114908697059465)) (node (lf 1423205656265465900) (lf 927836086473162776) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16980386013) (lf 1135039055815114816) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1071946878649925644) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1080966176089964602) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 7379535385880762466334) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 116009482878988) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 7674647253467540111374) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3211601) (lf 792723698397610020) (lf 1335435)) (node (lf 26941055082509) (lf 79167521751056) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1135001672419295276) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666995278) (lf 6051171642093026263048) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 42332338626565) (lf 89619861667856) (lf 1098971775351881770) (lf 42332338626565)) (node (lf 131953275011216) (lf 7600959357463881646096) (lf 131953275011216) (lf 131953275011216)) (node (lf 1827015) (lf 954865381221597242) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 7674701293364533772296) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1135014319085289502) (lf 9002947964452679057476) (lf 12013707411)) (node (lf 139650796044446) (lf 109955995140120) (lf 139650796044446) (lf 139650796044446)) (node (lf 1843297) (lf 9371900862525073948744) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 855780690384781324) (lf 2089087) (lf 2089087))) (node (node (lf 15100813457) (lf 116561319460928) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7822338308443889827870) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 122605479100436) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 855771900063236116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 7674701308757696561188) (lf 10000343173)) (node (lf 129754184655018) (lf 711647910256951312) (lf 129754184655018) (lf 129754184655018)) (node (lf 123709085556937) (lf 1135001672419377196) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 855771899257929736) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593097067773902854) (lf 954852740864573456) (lf 1071953475719888944) (lf 9961593097067773902854)) (node (lf 2007189) (lf 9371873810140984098832) (lf 2007189) (lf 2007189)) (node (lf 1777877) (lf 9371900854828492554298) (lf 1777877) (lf 1777877)) (node (lf 139104664461525) (lf 9003074032256896827400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080563219) (lf 94568939257900) (lf 2080563219) (lf 2080563219)) (node (lf 97926681115943859833552900) (lf 1144026463994478616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8855446073854818779212) (lf 1925349) (lf 1925349)) (node (lf 8523751489) (lf 1044939574134423564) (lf 8523751489) (lf 8523751489))) (node (node (lf 10773348923200854310916) (lf 954873085252239432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458639373) (lf 837764092583575592) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 1004407181648838694) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 936838893184614436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 7674638259462424887334) (lf 11208351879)) (node (lf 12819193999) (lf 1143993478645350416) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 9371900847131911159852) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 7010510420318724866056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9346855575561) (lf 13086670872) (lf 9003074054247129382960) (lf 9346855575561)) (node (lf 105015911276715) (lf 1080950779503951896) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 1008918473160097856) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 93469226123276) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 123158389325878) (lf 1269907) (lf 1269907)) (node (lf 15503794375) (lf 1144001175226744862) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 9371954912317672259668) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 1062937482520002574) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 1144026468625399884) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472298815684) (lf 1135009369000722472) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129722466349) (lf 855780692599488560) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424567) (lf 1062947379332612146) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 7674593222366639472676) (lf 548883)) (node (lf 1417261) (lf 1135030264486920288) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 1135020364117164072) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590573) (lf 87970057125896) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109960827576454) (lf 3441023) (lf 7231916403891613597738) (lf 109960827576454)) (node (lf 62126769446953) (lf 8855274904083629555728) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 954875276826345526) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 8781442887394336833544) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97317584773257) (lf 107212987432990) (lf 1071986461069115452) (lf 97317584773257)) (node (lf 69823350956091) (lf 1135001672419213336) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 7822338331533634011208) (lf 1810645) (lf 1810645)) (node (lf 8389500989) (lf 936839987327189004) (lf 8389500989) (lf 8389500989))) (node (node (lf 10551960982613777367054) (lf 1144016570873266234) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 900806791725056030) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 116010288283660) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1044913185855340558) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 8560081973902582349860) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 79169132363792) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192721) (lf 7527109346167288709164) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 639585917903945736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017446539126980612) (lf 878304191582781456) (lf 7674728333653995716650) (lf 81000834017446539126980612)) (node (lf 11289920815357025861650) (lf 9298059812248247402512) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1630359) (lf 1144016568389730362) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 9002866866674037407752) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46730922074131) (lf 107213926793256) (lf 9003056057440805912656) (lf 46730922074131)) (node (lf 4362575921) (lf 123151745286168) (lf 4362575921) (lf 4362575921)) (node (lf 8302034753247350751392) (lf 9298239987019668127816) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204578889967) (lf 1062946276330831884) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 352291) (lf 131954482479168) (lf 352291) (lf 352291)) (node (lf 13893214411) (lf 9298086841542593069086) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040680) (lf 122606956314666) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 6494019607249497178132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 8560172045895129923620) (lf 13221666949)) (node (lf 12819243179) (lf 7822131135164449013776) (lf 12819243179) (lf 12819243179)) (node (lf 123709085556881) (lf 8265042159511796252716) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 6272631650169745866760) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 8560145030894435418160) (lf 9731956871)) (node (lf 11437260579116744491030) (lf 9371900831738748370960) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761931) (lf 9298239979323086733370) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 792711602964119564) (lf 8523800631) (lf 8523800631))) (node (node (lf 86871553228934) (lf 1008900885470511148) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377247941) (lf 1135023662652096536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 9372026965513663807564) (lf 1925351) (lf 1925351)) (node (lf 8389402689) (lf 1044942872669356044) (lf 8389402689) (lf 8389402689))) (node (node (lf 15369281669) (lf 1080973874818842696) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 927836086473162792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 116009885728810) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 936839992696242214) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 936839987327369254) (lf 7305658333200028598407)) (node (lf 16040583335) (lf 7379472327789397770256) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 9298239971626505338924) (lf 1728659) (lf 1728659)) (node (lf 7584161873) (lf 8707610875103090622472) (lf 7584161873) (lf 7584161873))) (node (node (lf 44531361898505) (lf 112161125400600) (lf 936853181466918972) (lf 44531361898505)) (node (lf 855786745484361882) (lf 102258474024984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 954876376337989696) (lf 1663131) (lf 1663131)) (node (lf 8255332411) (lf 114359947362316) (lf 8255332411) (lf 8255332411))) (node (node (lf 10671579275) (lf 139651063988278) (lf 10671579275) (lf 10671579275)) (node (lf 15503777927) (lf 7822194193255813709854) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 9298240000213807661152) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 738668408241160206) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128485) (lf 1008919579315667022) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 113254932676648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 1099000916437008432) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326269) (lf 127554087092284) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 6494019616045590200356) (lf 1204357)) (node (lf 59926672416811) (lf 1135039060579942512) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192783) (lf 1080987063388209192) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 801715503818178568) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2885804043) (lf 89619861889040) (lf 9002803834970951778346) (lf 2885804043)) (node (lf 11216124835161333661736) (lf 918813493921579024) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777875) (lf 1135030259721961526) (lf 1777875) (lf 1777875)) (node (lf 1085497268139327664) (lf 855758700152324104) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 792721505079378056) (lf 918841536971112478) (lf 8560226103384309628990) (lf 792721505079378056)) (node (lf 34638576148511) (lf 138546787041304) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 9371864833728054919240) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 855777391849848844) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014166282391) (lf 109964249595968) (lf 105014166282391) (lf 105014166282391)) (node (lf 128107132035209) (lf 1008893184392560670) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 116011227922444) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 7674701296663068655630) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 855774093315112996) (lf 2483101701)) (node (lf 59927477723149) (lf 1008885487810838544) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595533) (lf 9297996777246626889772) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 8559928836122088685576) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1171471) (lf 107212047908880) (lf 8707908131370195288106) (lf 1171471)) (node (lf 1466533) (lf 8265060158517142978576) (lf 1466533) (lf 1466533)) (node (lf 6510288981) (lf 9371846811632964010042) (lf 6510288981) (lf 6510288981)) (node (lf 2007283) (lf 8781532959386884407304) (lf 2007283) (lf 2007283))) (node (node (lf 1220755) (lf 113262784528424) (lf 1220755) (lf 1220755)) (node (lf 581699) (lf 954873077803057176) (lf 581699) (lf 581699)) (node (lf 843877) (lf 8265069198701746569292) (lf 843877) (lf 843877)) (node (lf 1148555360443547838) (lf 107756703416332) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1400995) (lf 138551552344128) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 9371900839435329765406) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 950356289404665892) (lf 16175145191) (lf 16175145191)) (node (lf 3326245) (lf 8707655917696434176020) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 8707908128071660404772) (lf 2617319431)) (node (lf 11879637135) (lf 774698303698042896) (lf 11879637135) (lf 11879637135)) (node (lf 132505178546321) (lf 8265060173910305767468) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 7231862342004387381256) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480971) (lf 1134996725959720976) (lf 8707746005082144538672) (lf 10671480971)) (node (lf 1531963) (lf 9298239956233342550032) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 927851479636181056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 1062927584632881164) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056275853262868) (lf 1144008874291871788) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8412670170696942895236) (lf 1144037459110920216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 8855446074954330406990) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1071971067906097164) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912192706764834) (lf 1144024269602144328) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130306155323589) (lf 1135001672419213352) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 950373881993625642) (lf 16846282987) (lf 16846282987)) (node (lf 3244337) (lf 96767761154096) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852209157) (lf 3178869) (lf 1098969576328626214) (lf 40133852209157)) (node (lf 1071953479747289230) (lf 8855211853688846254096) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762089264516544363790356) (lf 1008908577555300406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225344864161882050265136) (lf 7010528434717234380808) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44533509398541) (lf 116561319460888) (lf 1098982770468175932) (lf 44533509398541)) (node (lf 1126002723126591642) (lf 116553870016536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 1144027563506122816) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 765702099425329164) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805797013) (lf 900827140340645946) (lf 10805797013) (lf 10805797013)) (node (lf 44535120437257) (lf 9371720695450234617886) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 122606285029384) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 7674593210272011567118) (lf 3293453) (lf 3293453))) (node (node (lf 1400875) (lf 1135020366734786638) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 138546787123240) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 116012436029500) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506497) (lf 882809991307231294) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 7674611236765148987428) (lf 1204359)) (node (lf 33538124898317) (lf 1144052854756982908) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418185) (lf 1144046255204073512) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 936823494652559368) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476885643) (lf 79169333690384) (lf 936842186350624810) (lf 11476885643)) (node (lf 11879686289) (lf 1080943082922835984) (lf 11879686289) (lf 11879686289)) (node (lf 1777815) (lf 1144052852273938486) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 1062924286098374664) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 9003056047545201262654) (lf 1204243)) (node (lf 12819325087) (lf 927843783054671896) (lf 12819325087) (lf 12819325087)) (node (lf 1843423) (lf 9298086864632337252424) (lf 1843423) (lf 1843423)) (node (lf 139105000128732) (lf 1062942977795899404) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 8191210140627843104910) (lf 113260637044800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560226109437932765320) (lf 7600959365160463040542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1004407180038225934) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 7674728318260832927758) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 1062939679261163556) (lf 4630618117)) (node (lf 130304007577765) (lf 711647908646338576) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858284177) (lf 927836086473326636) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194319) (lf 7010429355525432049672) (lf 16175194319) (lf 16175194319))) (node (node (lf 43432789794827) (lf 918841536031588368) (lf 882802288551755824) (lf 43432789794827)) (node (lf 16443138213) (lf 7822347307946563190800) (lf 16443138213) (lf 16443138213)) (node (lf 6510288921) (lf 8855364999165921312826) (lf 6510288921) (lf 6510288921)) (node (lf 16980549845) (lf 9002947931467330224136) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295408773) (lf 138549404860456) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 1144024264971190296) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 8265096220299510841420) (lf 942183) (lf 942183)) (node (lf 8523849841) (lf 130849266171916) (lf 8523849841) (lf 8523849841))) (node (node (lf 10773096719422698307588) (lf 139651063988288) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 42336231399437) (lf 9298239963929923944478) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 1004407181514620964) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260711) (lf 1062930883168141332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 8560054953404329705510) (lf 10134560903)) (node (lf 16040468623) (lf 954842291477217296) (lf 16040468623) (lf 16040468623)) (node (lf 8855378520966094717072) (lf 9298086849239174463532) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211025) (lf 8781388844198808289288) (lf 7584211025) (lf 7584211025))) (node (node (lf 13892706439) (lf 1143993478645571600) (lf 9002947953457562779696) (lf 13892706439)) (node (lf 33539064487963) (lf 774706000279355416) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056413) (lf 1135017065582231616) (lf 2056413) (lf 2056413)) (node (lf 2007273) (lf 81367887151116) (lf 2007273) (lf 2007273))) (node (node (lf 1269787) (lf 13086752822) (lf 1269787) (lf 1269787)) (node (lf 6912811079) (lf 774706000279437342) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 9372026966613175435342) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 738678309348737038) (lf 3252619) (lf 3252619))) (node (node (lf 126455045701766) (lf 1008918479804039244) (lf 126455045701766) (lf 126455045701766)) (node (lf 990906280989769924) (lf 139646432886824) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15772246187) (lf 1098994318964588586) (lf 15772246187) (lf 15772246187)) (node (lf 3195187) (lf 1044931881311469616) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 9002866883166711824422) (lf 40134926082057)) (node (lf 1450033) (lf 954842291477331984) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 109955995140150) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 8707628889501600137224) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389090457605750792) (lf 138549404860440) (lf 1071964470836232252) (lf 10035389090457605750792)) (node (lf 68723839311917) (lf 94561624227864) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369941) (lf 1144030862041055296) (lf 8389369941) (lf 8389369941)) (node (lf 17114816699) (lf 882795691481792524) (lf 17114816699) (lf 17114816699))) (node (node (lf 120957017735316) (lf 927848738104918074) (lf 120957017735316) (lf 120957017735316)) (node (lf 99135164195684672269221896) (lf 1080950779504148510) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 122604673794056) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 792711603769704462) (lf 3244303) (lf 3244303))) (node (node (lf 90068884532266470469812234) (lf 1008922877850550356) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 954873077803057192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 936853181668393022) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227973) (lf 1044949473497514064) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 6494001601647080685604) (lf 90119)) (node (lf 12550758539) (lf 1080987066810892384) (lf 12550758539) (lf 12550758539)) (node (lf 44535523156041) (lf 1008918473160097832) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 1004417079266902084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900799099506311300) (lf 3416479) (lf 8781695105466144456742) (lf 900799099506311300)) (node (lf 62126769446957) (lf 7600896307069098344464) (lf 62126769446957) (lf 62126769446957)) (node (lf 729111) (lf 138546787123254) (lf 729111) (lf 729111)) (node (lf 132507057660081) (lf 7674638242969750470664) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97317584773263) (lf 878296495940796446) (lf 1098992666072973372) (lf 97317584773263)) (node (lf 1564735) (lf 954857684640038936) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1144046255204073536) (lf 1843421) (lf 1843421)) (node (lf 8389615677) (lf 1098968476816801804) (lf 8389615677) (lf 8389615677))) (node (node (lf 10551960965571011592206) (lf 1080971125435793466) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455614601) (lf 8264979101420431556638) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 122606552645644) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 855761998687207438) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597579) (lf 3375445) (lf 7010555471708161441828) (lf 1597579)) (node (lf 59926672416805) (lf 774698303697911824) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192777) (lf 1144008871808253996) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573198) (lf 6124958618387998687240) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 42334217707533) (lf 79169333821456) (lf 7674701312056231444522) (lf 42334217707533)) (node (lf 1466419) (lf 7822320286348798918672) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 1008908577555349562) (lf 2023647) (lf 2023647)) (node (lf 68727329415253) (lf 8560145008904202862600) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 1144003926154002462) (lf 9003074065242245660740) (lf 12013723795)) (node (lf 35738356260913) (lf 112155286831128) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 8855446071655795523656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523800687) (lf 882802288551657484) (lf 8523800687) (lf 8523800687))) (node (node (lf 123156108132496) (lf 123156241842240) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302231115) (lf 8855355976573503766558) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 122606553661476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 1062937482922655764) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 8560145024297365651492) (lf 11074084997)) (node (lf 129753983303844) (lf 7379409277394614468624) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178579145) (lf 1144008871808335916) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 882793497022201864) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 954870333050617872) (lf 1098975073886765104) (lf 9731956875)) (node (lf 16443023509) (lf 8265096187314162008080) (lf 16443023509) (lf 16443023509)) (node (lf 15101272265) (lf 8855446063959214129210) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 87970459795468) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691241495) (lf 107213926957100) (lf 3691241495) (lf 3691241495)) (node (lf 117111747322053) (lf 1135020364117164056) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 9298167931624653324364) (lf 1990885) (lf 1990885)) (node (lf 8523620417) (lf 1062953972912341004) (lf 8523620417) (lf 8523620417))) (node (node (lf 11611185285) (lf 1008916278633300040) (lf 11611185285) (lf 11611185285)) (node (lf 59928551661581) (lf 94562295316520) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 950356289807319082) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 1044925284241702948) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3162479) (lf 8560081975002093977638) (lf 13355835527)) (node (lf 16040583339) (lf 774698304369164304) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 8855446056262632734764) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 7231871349203642138632) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854093) (lf 107214866432024) (lf 1062947375842558002) (lf 26939175854093)) (node (lf 105015911211163) (lf 1134993975837704216) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 1080976068271767616) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 96767761055756) (lf 8523849851) (lf 8523849851))) (node (node (lf 1269899) (lf 131952334995510) (lf 1269899) (lf 1269899)) (node (lf 13490512007) (lf 774706000950558750) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 9298239993616737894484) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 6125057700878335901710) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128487) (lf 954876381639639118) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1144016568389681192) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 1004407182319927344) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178813) (lf 104464342564924) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1144037461594194016) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 1144027563506122792) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 738665108095467528) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 109960827576452) (lf 3539327) (lf 7674638261661448142890) (lf 109960827576452)) (node (lf 62125695639569) (lf 9297996761853464100880) (lf 62125695639569) (lf 62125695639569)) (node (lf 581655) (lf 1135020364117164086) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 7010564463514253410312) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114909770817673) (lf 900809546275553310) (lf 1099008059235991612) (lf 114909770817673)) (node (lf 35738356211743) (lf 1144008871808172056) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 8265060189303468556360) (lf 16980353229) (lf 16980353229)) (node (lf 8389369917) (lf 1062940778772611084) (lf 8389369917) (lf 8389369917))) (node (node (lf 86441664369572064459407374) (lf 1144016568389754938) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455598217) (lf 918821190502973470) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 122607358050316) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 1062927584633257998) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8707655926492527198244) (lf 1089541)) (node (lf 33538124849165) (lf 918813493921251344) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901283135817486237712) (lf 7600896322462261133356) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090831) (lf 7010402333927667777544) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887797121270329483274) (lf 79169132453904) (lf 8560172049193664806954) (lf 9887797121270329483274)) (node (lf 12550824083) (lf 9371846788543219826704) (lf 12550824083) (lf 12550824083)) (node (lf 2023575) (lf 8265042167208377647162) (lf 2023575) (lf 2023575)) (node (lf 1675407238955302996) (lf 7674728314962298044424) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 46730922074117) (lf 102265520603176) (lf 8781713142954398154832) (lf 46730922074117)) (node (lf 1441187619047702576) (lf 131948912050200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976714764448) (lf 9372026963314640552008) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140204578824383) (lf 1098975073886666764) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 417827) (lf 138546787123235) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 9371873817837565493278) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 14966587452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 765693304540315668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 8560226089090658467876) (lf 13221798021)) (node (lf 11879669903) (lf 8855148803294062952464) (lf 11879669903) (lf 11879669903)) (node (lf 132505178579089) (lf 8855337969871575646252) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946281) (lf 6493992579054663139336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113809185431687) (lf 1080953530431176720) (lf 8781505959779352690736) (lf 113809185431687)) (node (lf 11437512784544503578662) (lf 8855446040869469945872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761883) (lf 9372026955618059157562) (lf 761883) (lf 761883)) (node (lf 2023667) (lf 78069352218636) (lf 2023667) (lf 2023667))) (node (node (lf 13745439023113) (lf 1008913530458210348) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172896167502018) (lf 1144030862041055256) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 9372081008709192351820) (lf 1990887) (lf 1990887)) (node (lf 7584096321) (lf 1062957271447273484) (lf 7584096321) (lf 7584096321))) (node (node (lf 1026915284114751620) (lf 1135017068199903304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114897932) (lf 954857684640038952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 122606955495466) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 792727003643379754) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1044926379994873894) (lf 1122313)) (node (lf 16040386703) (lf 7527046280379342618640) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 9372026947921477763116) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 8781397851398063046664) (lf 7584161841) (lf 7584161841))) (node (node (lf 44533509398543) (lf 112163272884248) (lf 1044939574134423612) (lf 44533509398543)) (node (lf 1126004372998078634) (lf 4295295000) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 1008919572671742016) (lf 2056347) (lf 2056347)) (node (lf 8255266875) (lf 127554087092236) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550660251) (lf 102265520652346) (lf 12550660251) (lf 12550660251)) (node (lf 8486430125394151096454) (lf 8264916051025648255006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 9372026976508780085344) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 7010501416418004992014) (lf 3178765) (lf 3178765))) (node (node (lf 57727112224777) (lf 1080977171206242382) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 116553870213160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 122608297689148) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3350935) (lf 129753110380604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 765702100633337892) (lf 1335429)) (node (lf 33538124898341) (lf 1144046257687216240) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412305) (lf 1135030259721961512) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855504637150434525356) (lf 74770817318920) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403045515) (lf 131954482479139) (lf 8707664936990316838954) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 927820693310537744) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1827033) (lf 1144037459110920246) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 882780298319200264) (lf 1990771) (lf 1990771))) (node (node (lf 936845489248256136) (lf 927848736225869854) (lf 8707800055974254477374) (lf 936845489248256136)) (node (lf 69823216705591) (lf 139646432886808) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 7822347338732888768584) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 882798990016725004) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282383) (lf 112161125400640) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107668906121) (lf 1080950779504230430) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 122608297689100) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 8560145012202737745934) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3473751) (lf 882795691481989156) (lf 4630585349)) (node (lf 97318390292645) (lf 1080943082922508304) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858316945) (lf 9371783753541599313964) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 8707502788712033533960) (lf 16175194343) (lf 16175194343))) (node (node (lf 17043571204107) (lf 900799095143686160) (lf 8781695107665167712298) (lf 17043571204107)) (node (lf 1466517) (lf 8855355968876922372112) (lf 1466517) (lf 1466517)) (node (lf 5973385289) (lf 8855355991966666555450) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 8560226073697495678984) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 123156241842216) (lf 14295408787) (lf 14295408787)) (node (lf 1614019) (lf 1008916274136809496) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 8855365009061525962828) (lf 876645) (lf 876645)) (node (lf 1148555359906676926) (lf 114354578489356) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1466531) (lf 139646432968739) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 8855446048566051340318) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 1004399484933111844) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 855765297222090772) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 8781695104366632828964) (lf 2617368583)) (node (lf 16040468647) (lf 837748699420753936) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353681) (lf 9298077842039919706156) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211049) (lf 7674584199774221926408) (lf 7584211049) (lf 7584211049))) (node (node (lf 113810124955787) (lf 1134986279256612880) (lf 9002893910262034235440) (lf 113810124955787)) (node (lf 34638710399027) (lf 9372026932528314974224) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827037) (lf 954873077803057216) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 1071934784021839884) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573011789929414664) (lf 1144021519279570988) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 1135039055815114776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 9298167932724164952142) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 1062977062656868364) (lf 3187075) (lf 3187075))) (node (node (lf 10847144904496058220550) (lf 927853684363739212) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960662733) (lf 1144008871808172072) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 1044951123436044330) (lf 16040943819) (lf 16040943819)) (node (lf 3309873) (lf 855780696961564720) (lf 3309873) (lf 3309873)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 7674701309857208188966) (lf 22541666230281)) (node (lf 1071961176731369614) (lf 9297933711458680799248) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 102762974726248130400632852) (lf 1080966172666970166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 7231889363602151653384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398537) (lf 123158389325848) (lf 936856480001851452) (lf 44533509398537)) (node (lf 35738222026797) (lf 131948911853592) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321741) (lf 1008922871206674496) (lf 6510321741) (lf 6510321741)) (node (lf 16980598971) (lf 792723697592205324) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832378005) (lf 918836589504331834) (lf 14832378005) (lf 14832378005)) (node (lf 57729259970569) (lf 837756396002263070) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 950352988990685192) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 765690006005432334) (lf 3326221) (lf 3326221))) (node (node (lf 10994520700901422022666) (lf 1135020364117164099) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405666967751) (lf 139646432968744) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 122609505796156) (lf 132507057873069) (lf 132507057873069)) (node (lf 3547567) (lf 1062953976402378814) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 8560054952304818077732) (lf 1335431)) (node (lf 59927477723179) (lf 1144052852273938499) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388905489) (lf 1144052852273938472) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 1062924286097981448) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 734173610343907344) (lf 1044928579018129450) (lf 13624500363)) (node (lf 16174686381) (lf 1134986279256588304) (lf 16174686381) (lf 16174686381)) (node (lf 1728711) (lf 900822184887844922) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 1071931485487333384) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 1080953531370700830) (lf 8560226106682844512324) (lf 3422724115)) (node (lf 17114325179) (lf 1080966172666970136) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 9371873840927309676616) (lf 1827023) (lf 1827023)) (node (lf 139105000063196) (lf 1071950177184858124) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 8191210140077751713934) (lf 113254932701248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262138234951729288) (lf 8855337962174994251806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 1004417075643023374) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 8781587005880947834894) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1071946878650122276) (lf 2483200005)) (node (lf 96768634470564) (lf 6346391609265000529936) (lf 96768634470564) (lf 96768634470564)) (node (lf 132506252353743) (lf 954857684640202796) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485263) (lf 7674512142180183867400) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789794823) (lf 927831143100301328) (lf 936845484885508144) (lf 43432789794823)) (node (lf 16443138197) (lf 8265069165716397735952) (lf 16443138197) (lf 16443138197)) (node (lf 5973286937) (lf 9298086856935755857978) (lf 5973286937) (lf 5973286937)) (node (lf 2072821) (lf 8707908112678497615880) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 139648916504616) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 954875276826345496) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 8855392030659290234956) (lf 942187) (lf 942187)) (node (lf 8523849825) (lf 134148203708428) (lf 8523849825) (lf 8523849825))) (node (node (lf 10773348923201055662114) (lf 918844288233209928) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59928820162629) (lf 9372026940224896368670) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 1062965521542905892) (lf 15638241481) (lf 15638241481)) (node (lf 3309863) (lf 765702107344224292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 8707628905994274553894) (lf 11208302727)) (node (lf 12819194023) (lf 1008885487810969616) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906966672) (lf 9371873825534146887724) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584210993) (lf 6272640657369000624136) (lf 7584210993) (lf 7584210993))) (node (node (lf 13892837519) (lf 1144021517400522768) (lf 8707908134668730171440) (lf 13892837519)) (node (lf 67624059232307) (lf 837756396002066456) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810587) (lf 1144024264971190336) (lf 1810587) (lf 1810587)) (node (lf 2007257) (lf 1062930883167813644) (lf 2007257) (lf 2007257))) (node (node (lf 2080595987) (lf 109964249595958) (lf 2080595987) (lf 2080595987)) (node (lf 4899528711) (lf 837756396002148382) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 9372081009808703979598) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 792721504877281294) (lf 3260675) (lf 3260675))) (node (node (lf 26940786663461) (lf 1080976073842098252) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697860) (lf 102258876825640) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 1004400585250062384) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 1062946279820984368) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 7674728331454972461094) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 1080943082922754064) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 112155286831158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 8781415865796572561416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035389090457605734408) (lf 138551552344088) (lf 1098986069003108412) (lf 10035389090457605734408)) (node (lf 1423172670715281452) (lf 837764092583575576) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8389369933) (lf 1080987063388209216) (lf 8389369933) (lf 8389369933)) (node (lf 16846315707) (lf 936838887815544844) (lf 16846315707) (lf 16846315707))) (node (node (lf 14765260954) (lf 954870335869190202) (lf 14765260954) (lf 14765260954)) (node (lf 99135754527527676485877768) (lf 1134993975837900830) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 950373879711924232) (lf 16443613413) (lf 16443613413)) (node (lf 3293455) (lf 7010555459613533536270) (lf 3293455) (lf 3293455))) (node (node (lf 10994736881380117200906) (lf 1080980469741125716) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 1008916274136809512) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 1044951124778221630) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260741) (lf 1099005863165591656) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p31564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa528d4c02f1cae088c0d481fb2376172c16c91a91d7517c674385f111021eac3ab8e98a373089470e4757805e395c111875705723af289cc02f1cae1da601d8e1c8eaf06a42b981be8be339a474381b7005e395c3db87c5056e0ae471f8e991d7a088c8e187571cf21c2c0178e57035200fc0de87b110da21dc2b987690be207ea3b4c0931c391d5e0178e5703523a1c74c8223007e06f43d7887d10c215cc3ab85d90ba61da489c4757805e395c0d48e871d32088c01f81bd0f5e21f43f487730f5a220c3e98e1d238e38cc04c820b0eae09241348ea51d760c9c2c9829503ae196c0038eb70aee46e289cceb91d7644e42e385ea8eaf00bc72b8e871d32088c01f8757238f024407380a8a38700bc72b81a91d0e088c71f803f037a1ebc43e87e91cd20b548e291c31cf147163e287b703f207dc29d800703ad470e16a82e51d4a0c9c17f51c185aa00bc72b81a9233a39e41728ea51d320c9c3888300a37f1ebc8dec87d0fd20bfa8ddc1a9041e07da8dcc02f1cae00fc132820b1d4a083470e8e99064e0c1405882950e0a0ee48dbc64d0c2546d633b85c2a36701ac0ee487b809a45723b3c76710f546c63ea885790fa215a0b9c5cd0c2905c60b981710059465e0d682d9064e463a43cc1ad0f6e1f140eb800703f51dc6441877090eb143c38e45ef9d721c442f7485d85b63a623f6c7c90eba45ca3cec5cb1d751da63888eb88eab1d5400747598eb2003a3b2c5830c2907560d581d503ae0b2c02b8ea50eaf099471946ad90fa21821c2c4c308fd0af61ec83d309e100be15e8e87005e38741148e98805f3a641618ebd070a00bc0278eaf009638fc38584710ae21d94356811f0ead1d9634c8757856a3a422e4c1590ad71da43ce43859d320b0c75e82bd1d0e0b0471f91971d7215ac388871b0cd60cb415a8e91035e1a6408f85c90eae1f6c15682db1cf21d9470e8039060a1ab43f6886507091d962be81c90d2a31b2356c6ad02661d9443c4385a32e0b0471f82c31d7a11bc2388eaf066e0d5c1dc83848b930b0c75e8e99232e3ae4388856b058238fc42e88750d5a11bc2388eaf066e16241ab83b9070a17bc2e48e78a32f0b0471f8e9905863af40d88583039e08ec15a8e791d2206b416d8699023e0ab48cb87df10fa1f2238dc71b09ba1c8a333c33706ad17c629f86aa870b0cdc1618ebd1d323ae4388856b057a3a1c0d88d7f1b0217bc2f885c50c9a199c89c8eb70b2e157c2e186cf070a1a8c27586f90c9609a41fe51af8b2e170a8d6c333068a1ab43ffc7ff235721b443b51a984da3a928d3c5eb052a468c42f461d8b9206b404983c70c3946963b891a391061f4a30ec61d03f545d68ba81fa90cb1d9c43251a191021eda8cfc1d700ae38ca3aec75d0f7546762e481f8a337173c2e884f0a32f0af48cb8e86a3331edc44087d0a32f3874049821303ed46563dc919391061f1a3b0c7610fc146460b482f0a31f024c10e82ff03ee45fc3f3518984b238ca8c3c337009e16241a94791866e013c2c483548ecb1d943c851858a1a120a8bfc8810f890f963dc88830fb90af615e917e87bf0f9426d83de90c7456c0c042bda30a3abc2c4823d1d723a6470e82371cf2071c04985c9041a461c71f91891d220af475e856b1d7a1c4471f8039012617241068d7f231e17bc05888630eeb20fc3ba518f866e0ee41a98357231b130c8c5c50d08fd462601c8337012606b416d811f03fa1f143ab876f0f1a02c409983b908de0d5a8c3c5c9035a0aec1638e911d7a0b6c2b587110d3207f43e2875710ea1aaa8c2ce1d046e39e4049823d1d7217240d68e99041a15b41e3803d230a3a4416d81fd22eb45d43e25185807a0ccc15d82bd1c7e3af423880b1068a460e3b9918190fa1ff28bac75722e945fe8be8eaf230200bc0258e3f056a0b0c7488ebd1d3206bc08f869908e204cc8bf878ca30345f475781b1039e0b0415a82c30ac2160c71f8e911d7a3a6475c811f08e206bc34c87110d5a21d48bfc7570fb60ab416d82d71cf20934752517d8362013c2c481cea2f721848bcc87d0f5d45de2ee809f041545d63b780b08c3b17b43e2888110b9186630c85450c3945ce0d6805703ad45c63c1916f91161e7a558d11506524402552caa522de2ac420e840715812a968b88ab11556102c5525171a2e234442068d1aa2e3109420c8d0aa2df10ac20f84131a6d2ac65588ab708222a8a8b6c0550b22075a8b5c51d0a521ccc27583faa2d321cc40651678a3a131c229852c8197032c0cc516583ce077c72c51638a3a4586264852e8333058c0cc515f8a3e453a6cbc1ab035206b4802439187220e142584d959b2a365c25847018bae192a1d1c7010dfe157a1cec3a309320e728aec33708f216141ab45d78bae1754278515b82ca059c0165159908616ce44388288b6316cc29a85b082db05b405043cb874e0f2a8abc3b508054536263851d0872453426d852aa2ab147c1b183ad08620ff28a9c6f722a30804179514f86c610028a6c3630a3a10e41fe514b8dfa1cda8a4c51d088a140c2955147875a0f6a8a2c159104b1e7c445879285df1fec441882485db0bbc27782eca287163c2e58624a28317e4305855ea27f17ec306855ea27b0c3c89d46538cb2194c884419b82c6066a89dc147031144e675d8eb90caa3a1a89bc1ad05b207e289ac1a90381) (ReplayFast.packedGroup 6 0x35fc6c083011cf2075473481b304ae09541ab8ebb1c6602540ff87c910fa1f7c42882ad001a15042c6858f03ba3adc035806903fb1b6c8e141d5860239e408e8e91024e3af434c802f1cae06ec75281a905960aac3f0886d0f7a1f2c0fe8e3304ba3aec2e5859303a907f604a805703fa07fa180c11d1d22049c75e8699005e395c0dd8ea50352093c12582511c6639a475d82cb00ae164c15583e503b104ce29c81a90265049e0178e570602049c2b48768860306ec752811d1d2200bc72b81a90a760d5c73482cb0f3a3aec128825d1cf238cc171805703b21ee444187c706023a623cec11d1d2206ec752879d0fbb0b5c74c479d805e395c0d483571cd214ec08e8e9103763a9416585cb1cf2093c719805703b21ee444187dd0a7e0aaa1abc24b04ae1e7473c412783763a9408e8e91024e0d5c1658e6904ae3aec2c7876886af0d5c75d82571cd216443b4c6dd1d6d0d5e29e81bb1d4a0474748802f1cae06a42c98e690496095473c8e3305c602540ff87c910fa04ce3ef82aa824f44e40178e571d3204cc08e8e91005e395c0dd8ea505ae06a40e287ab11021edc3e281f9234639e4734824f0596049c71941d583b2001c0ff41bb805e395c0ea8e7906ae06ea0eac1d5005e395c126825f1d0e077c73441bb83aa00bc72b81a9037621f43e4919f1d0e077c734826d04d646220ddc1bb0f5e00bc72b81a90ed106ee3ef811d1d2200bc72b81a90a7206ec71f811f10ba0ab20ddc02f1cae15cc75e85751d5e07540dd8537035201348ae83b91c3a024c8ba41d5805e395c0d481d51cd2094c12f826d04d63a1c73c8ebb1c66083c8b987c910fa1ebc8b547bb83521ebc3dd81c10002074a0ead1cd03aa39e40178e5722d606fc3d58e33110209c443c8ebaa39b075473c802f06ae395a0eac11d1d2200bc72b824d04ce3a1c75d859303aa1edc44087ab237245aa8e5ce3301ce38728e2c09d09e1467e12d879d005e395c0d48259233d468e12583011cf11da63b481c4a33f3ae471948798b9621e28c4cebb1c6645ce2e58eb8a2d700bc72b81a922d506fe02b81a922e6075c29a853b037e17c475c517383521edc3dc888111061eac3e381bf0a6e3ae28b5d139037944de24c849b22d51fae43687ea9d7302540fd48798b2621e23abc50108fd1c46289871c860300bc72b8217035244dc0fb8ebb012a097471941fd8a76076208ec02f1cae07f475c811d04623a6208ec02f1cae45cc0fe8eb9005e395c15c8ebd0ae6047416a81a9038a1ebc43e87e90eae39e41728e991d4a1c4419483008eaf1eac44087c503fa3ae40178e57023a0b540d4919c8be345fc3d541fd823a17c40b481fc8be3047416a85f1005e395c0d482eb1d3239e415b82b9042e38fc75e803f0ae607143d588810f8a38748c481f683fb17c40178e571afe36040fe83b9057a3abc70e8575008646248cf8756900320fc400519f805e395c1178e988eaf00bc72b81a901621d5c3b951898126024473c824f1c6507f608e82d50be207f4106823905e639e470e919f005e395c01d81a90f9221f43d782b9231107f60fe811d1d32174c17285f1005e395c0d4824b04a2093c7348ebb1c66164c02b91a30c2e15842c085771d5e3adc02181e30386075c8d4d1a10f55468e75d8ea5005e395c6c086851d6e452c0f183290e522fda8cfc02f1cae06a412d879d03f1462675e8573038945ce01f82b71c7d1e3e0d481c483fb39e470e802f1cae3a6410b811d05aa17c40d4803b01261e3c30c86850cf63adc75d856903f91e3e0178e5700763a6410b811d05aa17c46bf8d810e0a1e3c8b986170ba2144c2785173823a0b540178e57035215840e288618f5e21f43f483028f1f024c0178e5700763a6410b81a90cf617fc2f98ebb0f1e07f62e591a303f91e3e0178e571afe36042ba85691d5e3adc15e86850c2d1a5e1b283a08bdf078c73445c58e5234221abc2191c3904760178e571d320474099c22f1c39049e02b81d8823b1a5c0178e5703520ae475e8573056e38fc01f81c50f6221b43c787af10fa1dcc43087ab11021f1474c81b71afe360470e91731cd217bc0f18eb705660054015811d024e04cc23784711d5e0d5c2bd8355072216642af43578a8a17141dc8356a2e717c412b825304963aec75291371cf117be15b8e3f005e395c0d482b91d7a15cc01f81c50f5622043db85f10bde45cc2c982511d7545ce0178e570352093c8cf45ef9c3a1f143db8e99005e395c0d48e79012607ec8e2853b05b245cc8c48ea48b8b17140178e570ae602c40498e790ba617ba34bc2b91d7a0adc71f86971d3121de1b3802c8d2f1a5c0178e57035215cc01f81c50f6221b443b91a8a393024c05851a98e161aaa2f8c1b7005e395c6bf8d811d0e17c40ef81ed1cd23adc2ce81dd003a01ac03491a905661a7c8e1c6e1096147061998471068546a6743802f1cae17c40ef8e69036e07b475b859d03ba0194719802103520b5415882b7057238fc74c8ebd007e15cc8d482231cf2071410487ab0f5e157c440887d0aee1f143f491c11d7146a60d4820f012a07dc8d1c7c90eaf21f43d781c48be33a1c2f887571d0e17c40178e5704c6097c75d8ea51d32088c32f91a28eaf39e474c802f1cae083c3ab87ab11021f148d480951c6609bc1358ebb1d4a44de2e59136a3471d5c19387ad2346)) (q (ReplayFast.packedGroup 6 0xc6c89d47f7a2d21e623c5c7f70f1547463d787869cdf3b0472e81e31cdd473e445881aa39b1bdc8e5c6bf0e39470e146828b14e9056e03b807b160505460ad848702a146f629091bca37f1ebc3f94bc388ce2f0a1a3c467068d0476233811ca37b18ec39b51bb8a1e181438c51b98da616d437151b589621b8c2e0836ea36714843688734870b119c28586c907092f0e35e8bc2a3471afc371519f8876457a09bc13d026d463626e84df05e1462e364847ea313119c8c6518588ca0cfc23947e391161f8a8bac64122b945ae162817ca2c30d6c418c88b1062124a8aec6d50dae157a89cc46723153af628e8451098e14aa75dc51302f9208643988209d2301e40ac4bd788ae14c25eac46b09e12f4e2ce85c297a3110c2004bcd8a06112c2954bcb891e054a5e3c07902a52f162f986f50e312f0e285847e96bb034c8aa475788ce1d5a3d4c7f70f512956277871c8fcb21fc3f247cb908a1ebe43f87968a7b1b4c29ac6cf0abd07065e3853516ba2f0c0e08bd70a7a1d0452a8bd510422f244398bc50f4a1eba29ac535178e07043e58bd6826f04dc0164bc98a263a1a52ac1c117ae14643a087470e8a2f545e88bd30a0a1474264852b080a115c225843f08a229545e58bcd17920e9c05d835b07dd3a1e37b871c8a6b2f1c0e0853517ad07060e08bc69cd30eb431c83fa9c7f050c18a8e328f7b1ef43cf4e33897a14540b088250311387637d86f90abd360623586f90d4535fe2bb85c2925b119c8c2492b88ce11fa1a3c34708f51f1e2888437075a0f723d7c1470f3514ce2bb861486cf119c23d41c18a7a1f1c1b381c10e222f521b3c6d10a7a1ebc37185210f8e1ccc1b386770cfa24ac5ea874d17a20694299492b8a261c623e3c6d10a7a1ebc371892b125a1be415586f10f8d2f3e0d2852e8f5f14f42648bd10f5e1d345ea8aeb8de21c72412c82502a91fd60a0879a8f5f2f4428987ae86cf1fd45ae86d106ce221629083230c761ce21b3c7f5110a2d72047c367096102360468011011d22165e986d10a421d2c5ea86f106461cd2436c6f110bb141438e47f594aa1b4429e892b125a2bac0a087f50dfa1bc437c8bc517aa0be4185879b0f3e222c3f8832f05222f4c3a68bd109921b8c155c5bb05551fd652a8aeb10da2f540a086d10a421cd4399830710ba1fd43cf888b0fe20cbc17c831f178921b60a0851b0da2148429e8735060e1fd43cf888b108221b438e48798b2e15dc8da486d89e614142878bd11796108c0dd485d852218ec5e947f58a361e6c0c68bc50a4202ec5e6831f0c921cea3e3c1c117a91ede32086450abd14f63e386bf17aa14f45eb87f517a213245e387b70da21484495892d08de217428381a3034a1ad4360852b16ba295441482ab0896114421f87390e662f2c5e4834f179a1bf437d833f01762f1430d82f90d1a09647c4485d8d7e2f540e08bc690a31ad4360855e90571b4429086b10d761bc441547b78a7a2f5c29087f50f6e2f42425c6b50d8220a23fac7f5178d2126289871e90571ccc414c62d0c66157a3fac74d17aa14f45eb86d10a4224ac49686f10a261c7c39985cd03f218cc3a78bd28a6b1eec29a47bd91162102065c14b019514f63de853c87cb12e423283e48fc321243eec84b0fe91f6e37b87d18a1e181438f47cb8e8e068c5e847c78d862f3a3e2c5c10d251ef63a08bc6864f147419347bb8a3a1ede28391608f5f1d345ea479d910e22123cdc51b061605840c4476b87021da6414853f910e202229ec6bf17a914e643f882a8a6b1d1c5e843e588ee05541abc829110e1e52193c4c903a90c062cb873285571b4429085b50abe1bec3168732855302ec07e42998a421bc4368863b0e6507e635886bb0abd0756282852e838b1e7c44587f083831d2c5e941bb897a149a093c04303810476284834708f9003604087b711021daa005c5a50b4612c2004c1b30b4a46ca002c02f1cae003474391b900d60034743811d1d2200bc72b81a9024e002473480051d6e07b48b587ab11021f143ed81bb055a002c8dd81c483770034743802f1cae001475b81ed22d61eac44087c5001239a4093806b035214fc0fc81c4800b075403582991c7e06ec00241c59cf209848e54005823a3a440178e5703520aac1568005038a15cc15442ab823a3a4434c82a9858a3af20ddc00d1d0e06ec7528e99064e01ac8de87de853307540178e57035200fc0e285730dba3af20eac1bb1d4a00347438e99064e01ac8df413390961e6a093c00d1d0e06ec752832b024d00260068e87005e395c0ef811d1d2206ec75282cb00d606a48b587ab11021edc3ed81d300120aa2093c06b001a3a1c0dd8ea5023a3a440178e570352049c71981331cd209bc1308ebb1cf2172c0fc87c711061f4c32f829882670b2c0ef82930faa21f409987ba824f003474381bb1d4a0474748802f1cae06a40938e690596077c02b82932332074a093c06b001a3a1c0dd8ea5023a3a440178e570352075475d82631cf202548dd87c90f8e21f444187af0fbe1f4c0938ebd0ae61a640e28005055907560d4865f0e520a643ea87d110fa22043d787df10ce07540e28005055a14fc29e862283ab14d429b8622824f0034743802f1cae0a4c0f6876880d706ec752811d0fba3a42006c1bb1d4a047474887dd023a3a440938ebd0d3200bc72b85730352) (ReplayFast.packedGroup 6 0x2202918c321245f1bf439a522d90421e92047c063011d48ae38f871d09e215fc2e88616a4530d5c0a8462f8a0a470a249c49322d20dfa1d9c3b30c5e0fea913c33d07b948962838ebca44705bc0cf5221808a021a3b4c3810ed211ca90fc7a3103e220290ec5072385486e35e871aa433123c1be52138986462a907c36307f948368dc91f7a3da1c728f8c3b107b9476e1ad83eea3ab15fc30a51c3899214aa8dec3fb093214aa8d6c12b030146762888862a31f0cfc23a83c922ef205c416453f89f60cfc8f8847486f70dec29f83c8a2e7132442fc50710bd05260a4802ca2db0eb41fd51658a0e14c28abc3a707dd452e26983eea2930524094513d85be135275cc6f10e6d20de3b188369d1b131c2954e8b86ae054a734c50d02761b2452a81808f1b1d543c64e578c7236063788732988f0e9c1f6413d827a0d4a622c04d06a5310e1e884f0988315ec1a74c3f8eb61dca61ec3630731222e262888a97a301842584bcf8afe160437184ab0731222e280852a910f102c2f0888387920fb48e788109103145c909487f88ce476a43ec571235921ce0d6918e8c3b088430e486f84fe470a433c51f17a1049e2ba812690bf14745e7485b83563ae2429c1e522c9213e0f4916c907f06b48ce418b8a36062a0e9c1ab03a50ab60d782ac83af06ac0eb41d9835607620fdc1ad03f507de0d681f683ff06b40ff434186660d021a1c33306850d16199834487df145c1f7447788ca11da239c46508e5063e28d818e830f146c0c3418d8a360632395c5190e550fce28b83f287db145c1f643f18a2e0fc20e1c1a9038506f60d481bc8eb721f43ad475991061d623fdc8830ff51eb644187ac906b220c42f481790e6205a3c4c8730f111f0e43987c2900b21fc4024813910e20d23f7c8871025135644584d486c31fbc1b0483d8fde21ba41dc7ef10b5200e3f788028eff20fc3bf476d907e1db22a0c8810a811d56440875490732204433477991021de22a0c84f0a8120de429854089ab20ec26a4835907a1352249c837092520ce41c8492900b20d4249475f9066124a1b0c80506c1003e3af800e8eb71d6c0074c3b828e062628d81888a4f12f428ac5150a4d0d1e2618509068d30e628d913c860314841804c298de246f2610c1ad22e5032e29180ca8333148c0cc4bd78a42452a5b5c51f22ad0d3e19b834e86ab0cdc1aa46a388d61a8a094c46d0251073e0d881ce83bb06cc0ee45318a3a14c2297c51d0a5d14b628e852c8a571474295448388ce120a23ec46708f912062338480876f0cec1db4351866e0d421a9c33706a50ff628f83fc86df0ce41b7420b836a082a1ffc51f07fd0fee28f83fa8803147c20044038a3e100a39dc5210e751cce29087328e6f148439b4b01805e395a159c1b70565066e291819a833b148c0ce47358a421cd239cc5210e7129ae26391f6928b1bc48d9484b8daa360240dc1b522ed2036263914888f711ec425479f8a0e14740d28bd688f7141c28e8b01038213245e7852f0a5629ac0d1840500ee2dac28d847b1d7a2f3421f8c39187630f425f835b074e02ec1f7881b11161e4c4a247979d1a1944745447b8382141c28e84c9179e29ac621828f160201dc152852b0a5e068c5b581410f3e02346bc8c390b563a2425f8405128a1e5c3cc86dd10fe21cc3c3880d01fa0e0405d833d187a11ec21991d48f3f146c202851d229210e461d8c3d074e02ec07e878311161e7c40d8187031a0fc40b083070c3e1ca4614914b188d25160d1894502b12bae02483dc82f704ac0bd419f8a46067a4a3c5130d7e2baa4a2c14116d511fe262850d08ce04ec23f484b98824834622873f0e92311c62186d10a42483c9068c4509f22c040e08945128e30844258c3900fa06ec202841b081e39a461d8c3d06d214441d6863907c20f7439985811c39212e5808c212432212c61f4c218286308290cc6d10b821b0c371484b8da2170437186a50a4225144a383e50256212c90bc4dd09de060290ac33f06f9212e36886e310961cca909c18709a60fba23fc6c308fd484635286e2a41f483462284f91602070424b8499099630e403e873f0e92311c6218e6918421f2e0a181bb897a14540ac87cb037539a6202841b081e30ec7348c3ca41b483458081c1241e30e403e84c50dbe30fc27a8513097a1454610871d0e36050c3788159188e1e5c3a1887f1886211430281bb083630ea907c4cb241938ce0a08e32a41b144c4a289470d7e1c8c38e8c430de21d0c623520b899648262e086e28e47144c35f91b90e3a1c8c8f65207821e0232180c6d70601481639192010e3d480e286817ea3171434233813b231548062f9915c8e4717fc3638722a3ff147c1b184b0a3fb07a480451fb8da222128fcc389096147de28e8503088a14b23fec5ed0d5b1ab43fe4bcd8a3a2f328fac35b07960df429fc53f102547ce2be85c2a3e31da41bd51ef8a3605040c451ed8dea1bcc2af480b90fe202a8f5c55f03f21b3c37151e58bfe47928f4c1430fbb12fc0ac47a78f4e1f7419751e780fa29b28f2c5f30abd478e2828ebc83ab14740ea47df90fa1f7a8f0c7af02a1477e2e0868aa3bb473c403514f8a46037c8a7447588ca11d28edc47b068e0d2c30b51d986b60dfa5e1c4c51785475e2c1871aa3ab30ec19f8c3e8ec7003c41f8762a3a71154349513b8a36))) (q (q (ReplayFast.packedGroup 6 0x31ec1858b80a73f14842918309061e2e2a9bcd3791bcd4e569ca87b2a73b147429181a6a737135c271817ea7330aec0c053978042157a9cac77501514e1e27084d723964e1a9c9c4e309ae4e3e160818097c72f8c3a38be6a6df1484291936f0a42148c9c78b6127230c645fb538f8a42148c185938d861a2d929c5c31b062e2e0a9c4c5210a3a305c3a08c18a70f148428e938597ea2fdc39f8bf0a707296452f874714c94e065fa874917e14dfe02a9364a6fb0c54656537b8e9e1d143a58d70a6f30cb46f753778a3a148c0d38db0a6eb172c0fd53738cb6163c2d745eb8b8e17aa9b8c05726c917ae328870d0bd54dbe5ef8b5f26db0c4c5f3536b80ae075a9b4c5210a3a341c682873f19fd4d9e2cb851f0a42173433b864aa6cb164c0eb53638bfa157a9b0c0570b22075a9afc2c703014d7627184d703014a8625a92a0a6b7299452f873f14c54d665f88bed08122faa9abc1d70be316bc248c83b0f810b3e2f881fa859b0b3c24882cca6ab132c0455183807a0d048c180aaa607163c2b4930326a700ec89a5351871e461a9a7c057269d469614b91a501594d3e2c8934b852e46640eb4d37a69634442078d369a171084685534d881610446874d0b882a109c685534b8812106c68d53498b9a184a9a3c05d26654d16262850b0d7a0d9a31ac63506d20fea1c9c3930af601241aa528d881a4a321e7c4b7079d4d0e2bb857f0dc5048e091809700594d062888180a67f3c8c812823321850d4e024857b07260d4a99ec5d30b0608ec30b5007821e0f72730c5810b0a1c6a725ce6103da079c0f88e4a9cc3401c0f781e31cc1401e8038e4ea67740c41178f2ea6734ce484f903b041e430299cd3390422088c80f5339a05a085c8485337a66a40ec79c822521814cd699a8f2b04463c0299ac22f045240b2999c04501154cc6998903904323cda998c21d042e3bfa997d09d1e3208bc80e531da65e4c74789821b1df14c76110931ca65f3cec81e821921414cb6996821d045e4082996cf1d042e3c0a995c1e303ce4092994c6f11091422e8459329215608747a35329843e08d478a508ba1e242641108f32a04f422c813821721754c9e0f181e7204d4c968bc878ea4af12d492b47bd896a1ef2991c4330a554c8677282171dc14c7e81c8f37044a42fa98ec233202d401e0f49006a6370fc498cc4cd0a294c5e39b87390dae387298ac50d06cd4c4e0b48180a56f4adc421531182d205fa987d13f0e3d4c3626e84df05e54c2e1da802ca61310041ff84ad09da067a08ec4c302394c1e0b1817e8307457439c40c7818e0334016417982f2137c0c153059c3a45d639a91750e6d4b7e21492dea60716bc980c83b0f694bfe27583daa5fb1274256839ea5f715a489a92f9a352075a942c6cd05a14526942834082d705ac8a452f782c605f297ac6110e3d21663b68858a5e70e9c1f852f18c0e1c7a0a5c20105d905260a58148833b03440ce52ef8a064bba8b0c51722c1124e28b835b09254bbe2268530a5db155430b43cf89f60cfc1e7523f86b648fa975d1790ee54b9697292ed25d642241178f10a5db083c11282231e254bae10b82191e454b9697290251dee087480a52e5a5ca3bd41149016a5d3083c113822321414b9e10b821b21854b9610982111df10486090814ca12b431c797821d212920960a0882523dd4b8e0268666a5c310ec34952df80f206ea91fc079247d4b762cd859909614b6e27a8476a5b312d425c84b7166d4ade3f783cc8af315e495b52d788620f7296ac14302a94b4e19f8474a5a302540fb52cf887e14c2966c07925970cfc75152c99d8e388c0788f5ea58f0d8c21d83a08d8f1b1c38d52c58c0a451a961c61f0d1914d690591b90a691ef63de92a0a583143c30283daa3cf01dc8f352bf899617041cc52bd889e045a95dc013010d463e25b918ea573026401652b78aee1c6a95ac0df08054ace1fc84608ecb174c3b252b18d0e14aa957c4db0a554ab631e92ab886a0ffa954c33b09e14a9e31d8738a54b18ec5eb52a380f603f2950c4f50a294a7e31c83faa53b0cfc87b529b8b2e387294cce1d0e654a5e28991cca52b1bc438852938afe4a462e6855ea33b004c8ce524d817649341f8528f89a60f32946c0bb01f14a2e05d8186a5131444278524382c2490a583d289160e12f46305289897212d4584528780ee1f2a942c8030f694a0e321863f0abd4a062c08352a2ef02ec8ed43cf88e645dc1e7527f89f60f2c8bb8472a4fb1ba426a5255a4aa061a93dc585069d49e637e873aa4ef0d8c1fd52018bfe480293ac3a709a949ce36786a2a4e3202c4228514a4df13b41f0526d8176062a935c35b188d033e067802ca4d314443e383ad24cf0d542c083e0a4cb067c931c0d501b600b2919c35b2465451e21a9146a4c31bc492fc6d10e65497619f9120a4b716243334ffd884614527e6cffd1f9a078c7e248479042211a92bd25708ed496623a92578b66210c28a5255891e0fba929c31524a3058461d524f82c64902926c4d3030d492e1b1845ea493191432081f8a48f173430b52458dee1c7a3b5c33f09f61dac23a5243863247ba920c51302fd48fe0a080bb02a6487e3d7921ea47b0d6c05d921f10160dfa5e5c38106fe11c45e5523b891e056291cc4eb07c548de2898163235948ae0b486f7245548d60a092338176) (ReplayFast.packedGroup 6 0x10ee21d93e692cf259c4b4802ca4970e7c925839ca8271604971541180be0222a07c3ff08060d8c231540d94c201e46004483a30e120aa05c41b155550268ad924090ff130c43f5407851a0a445315405a12e0d429f0c30f061631ea5bbcb7727c22e2a512c28d05222892a01c86f050a0702a00c3a70176061c91683eea7ff474407f53fd851a0a1c0e046b98a0e1bc438f87110bf6183435c915d0f6e1cca9e9c50709824f4a9fdc3c721a14fe65ba8c5f017629e28c5c4c123154fde817836121254fd618f86fd21d305a48a85097827205e27bdcf8f1ee2085c7bd42e385c642ac87482db21e10b8e17190a105ae425a171c2e305b2439a9f9c33908d212c2797c25704a61cea76dcf2f08e23b6a1dac167076a02829f8d0bd218e11c47d84fb79f6e43ac23890f4a7df43c487583bf21d94f8618593e0a7db1bc49f5c63b0e654fa623284fb10254f9e31e9276a4fb058493e40d981b22daa9f2c923124a00b2907c43d241d24ae283892aa7c7034c32484009257130409d892aa5a713ec96953e186120c345c0534f83ce4d3a3b5c4b70ed514fe25b853e979f15dc5e7536982224da29c5c311271534de6858d36a69b10549a652e7808a021292bc4f524ad0d8610792e6866b0cd41b051cb8a0e472a23cc58508f14c8e2819322a7bf144c98853dd8a2247c2093c1a9024d496625a84f524b138162608e048197068406553db8562212a985c40107fe0dac98553d98dae1b5470e88290e6d0fb6207835b07d94f5e8b7851b0dd21e6c0b0848b09a9459e0d2916691070e9c4414887874e13fc44353d582de148c37b850f09e14f4e09d847c833b06840b1819ca7a31afc38d53cf897a12e44fe53cd8a2205fa998c3370676144422783dc94ab144c52a817ea1ff43fc88783c71e7d404e26293149cdf1304280836688830cec19c844101a60ff2735ce6b1cde07a40f79012a10f1c0c2785057866e0cec1f1502d8a3e4e4a807c4ef0e3d39ae760908703c2415a429ce4b205a214c80781eb1cd54cbe998932ea79701dc0dd53c9889e4b029e3c4ef0e214f160dc931d04624cb2173c2e709e14e4e289833b08d24e4a936c31924d9276620292bf2582270e4ec84090836270a4ecc9d9081e26fa960c33706764b029e1c6f10a420cec234851302c613c295bc4f708120e9c95b92a0a7830cdc19d850f0c0a0f8a9dfc40725394ef619d8339253d4eee00c80210116419e22a8084a05b392c744902d03c2419a95fc33706724afa9bbc55f26ee4ede3a4874f0e8626d44a389bca74f0cdc9a2539f898a11f23dec7bd03114e7628993938dee4e260b484f0a6ef157c4d487450e9628444a38a0ca6df1afc388534b93320cfc4d25325a692184c2e78732a39711040d28530987b10ec61e513d8c3e16a43464e058a0211f223cc47906a937ee18f922e9be7165c2ea855e837f360c25381bf08f64e4c2544def883e33626f6c6370c62157a6e2c3d5230d36b64d689bd0e8626a26d2cda51bf611c46f94d839b060a846d64d83837e371412684a708f64e746c14ddf8e7e33ca6e2cddf1b5a0a849bb4dad894e138426b91cb1b89360e6c18dac9bbf0c1c27184e1273e44f41784daf8432364a6c1cd83043a36ba6e1c1b7036a0bd26dec593109f015c9a541ab8356213a6dbc05f0109365698085ac9b0f15d499247678d320ab2254c4a91b1e364c1118d8689531d9c6db82291b75129e27184e109ae129c9d384a88ecf08941178de28953138c27085210a46135c9c4832503020b1415b82c105ea093412f8dc3065a363c6ef936f1bda36dc2b98699007608bc355878f0ece1ed2253c4e309ae06040df84e309c2129425385210a3a12a426b8497058a0adc160871d05e24e7c6ca8def1c0a36f4385822f276731a43a38c70a74f4e9c38e53898a424e243a3874d183d074e8d481d2a75f05848f7539b8afa215602381ce907320e442a53978b864e562a68616a6d31a24152535d8d0a0a926f3cd730e8e35b20dfc1bf273537169b485210a3a340468487431a0906fe0df829d273936c61028203276e4e5c0ee4d9d8b4207720dfc1bf27664ebc2908523064a36c20dfd3b3275e148429181bf064a379a0dfc1bf26ba4ebc10684a5094e12a424b82c1058a4e74071823f04be09846de8e051b2a36742b9803b01224e543c741bfa7664ebc2908523064a06fc6e281df272636f29dcc9bd136a1cfc4d453b78aa2076c01653b58b3a07729d9c4e109c6080417a935d057608fa9d8c05f00b609d29d7c4e309c20c1c8a8939ea75b294c1858a909b3302ec6cc539f8a42148c9cf93ad27164df69be8b9aa75b4e7c290852316f232249d5c31918e50b3e167878e8c3b15b430e53a98b3a017c0ee537995421cfc54d53698e0a148428e93a926f24da43a68d6ea6f3148428e874b26f14ea6382873d0e824da28a1c3e92285370e6dd8de303be370a9d3c2c503014de63a48d02a6df378c3858dec9b530394054407f81ca014c03f4da7827606020dfc4e309c206fc183915126dd06fe9c9820d26f20a749ce8db11b4e096412682531b3236b40df8da8a6f34e4c2908523047e08041929378a70f46a49b85379a6f24e1a89ec4e309ae0adc0c042dd85ba44f29d2c4bb19ad4e8e5cd873f17294e862b986990d554e7e291939f16ef0c4c188830d16ed4e7e2908523273e)) (q (ReplayFast.packedGroup 6 0xfca926c0bb22de473c8a583070e72187c92653e180c604825bbd3e116ed2f3e2658bcea5b712d496d54a1896a5282969c4b725a546d68dc91b49b6306cc6d84bcb897e2f2a915c513245548ce20992328ed312dc3b451f5880e47d2a36d46d07b9534e0c2852529a3038c0d354cf811a0012a66c5b90dc5451e25d9146891b12343955147885202ec8a354cba42e1c42a64c60527a1531e03b8be08eab02dc3aa54c5a98a1d1c3a78ad6a98b2a843a18a9c87e31d3c56a41878176061c1f8514786b6451aa61c417229553060b49340a97f359c3a78cfaa923356c3a78cf2a4f3191c201522799ba1d1c6984dc3863e49e25fec63b24bd2f4e1168ef894bb297403c8bfc83fb3b4c0788f82810752dc0fe80830a221d1c3a7874d239a35ca347c57d17a507f604187470e9a4a943ed81850a4a069c28894911ad62d6c0a084f5097206fc0fe8357297d07f61508511262604e409a9331089e05a491384e509d60ec46e1802d0d1e017403082b705e20bd413381fd0d2552fe288931302560552041c083296f1b446fd408381064a5c1a4c3491a121d2468343498e861cfc6824083a97e1f6c0418b33018f1cfc59840838fb614449898139026a5244998844f0282031c6848cfd137213e41a48cf501061a3e15094b6810726e425e812b2662113c03781530f2a1ebc2d98845244e14541d8840f005a020c66f40c7828214449898139026a1f6ca48873f018e33ea1a4c511262604e4a48933102d20d2493440c789ea26c425e812b2662113c0b485110542031c347811719e601bc0a987950f5e16cc42292270a2a0ec4207802d01063372a5fc525030a069aa5ec79302b1522e8aa825d08615216a45948519b5522e213948aa97701dc0ac54b98b820e72a5bc0c7022d516e03e87ca80eb01d40978152a297473c8b780bb031a062c247914aa2db05040c6468f8c7a516c275843522da18d419c83a30c020f6c2bd868ea8b7147c1d6843528b645b2a3cc139030116f621e94788b6f16f42db528fa2de1fbc94745b78b6e157aa5ac611048d4aa623492a8a9670a1407d54b1952652be20b8cd4a95352a4549842d19b552b61f183df075a1182a55c429081e2a5aa54c429084e2a72a53d49903015296069843729470eb41ff54a189ea11caa4fc41719e95276142828b03814aae1d692aaa55b0eb4956549b8256495aa4cc51109da0f8a913c5110256489c23a549581764936926848f07e510c61d6843124ed4db636a86d722821c7a98cd2570256513a7fec3ad0a26184438f871b07c210c47fe51478f4a45bc410884126320fba7fec4ef09d64db40c04bd5882e13dc28a884122de473ca4a43b389ee3ff21a4c435075a18d428f836307662f543008349228d2f562af83a317a9525e2678514a92b0e9c92ac0bb24a910ee1d6843aa6371e948b7882110824c6a94fc3ad086a4a7aa49c50d292304ec989548f88864a7aa46d43707b9521621394849d6f3adc82781e12101522e20a8cd4a9130a7423d53d9a7b21cd2a43d331135952162078cf0a9071604333548182d2370aa3fc21b1fa14db61f18479809a11e23e0c83d0f8121a6185936c906b20d44345269886e49a2a3ec147061e06329f0c31327c151ee0f2937ea813425ca04547986c64f8aa3bc1b7036a0bb28ddc6f12375219e069863d10cd0a8e30482a3049151d61ad840706f951ce18f8bd6a8e301940ee546f8e664f6c41447f78b0215fc1b3415782ae1fdc8ec418790461ea40c3546d8b021852a35c54d0c2951a60b493cc95d714442768aeb22b5519e276817ea8cb05048a28186962b05040a38b14a8c72b2c556833f1571499e93383dca80745c407e52cfa59e062a9fec86f28064ff4530526d82c249b2a30c5750f1d517e0b4817ca8bb44dc31c843f09b613741fd84ab0e6549ae203926aa8b7127c278434d869a39ba1fbc3f70961516622a8694a8af08049865455a7ea0a92a29c35b0bb94eae18d93aaa40b1bc490245dd81760e9c2ee54518b020d3aa27c513262520663ae8772879b10940538819079950f6263943ca89318f41ff45dd831a48b4a2443b78bba0edaa26c40d07951d5605c8754891702ec1d384ff0a36058418586e9031612243d0848b1025512e87b83c71e6d512620683eea2ef107c1d39176a88f128439954458a0e069498852a5863e4a923abc4c10ead0e6e263836308720e6a43bc33910ed510e20f80fe903303ec3c58818a8831e0c07e433583ae0cd43e05401a80e306a1e6c425014e17941e652cfa2e203ea89bc639087e4b3c89b852a8913146c1d380bb081a50040c38489287f204c3d0543d887214aa373c6e70dd232b2a1dc3a727d150e63b68080a40b144c90293eca86f13b40c052f1887a457a623c6f125e113561d391cf09aa1224623400b80160772a0fc543283d421e2ad85570676421aa1acaf500f628ca92dc04f24b550ce730834ea863474407e542f82ce4902a16c5450a8e1c0aa15c54b0ab2185aa14c5e50512029c79652ed8a8e4bb2a13c5d3041550960d881b5047d508ea118319062a325aa11cccb063631d2a10c5d30c25507e2a68612a4fb016c042518982824a2a067c51b24f9032606480ce89074624241541d8de21c7aa0dc63d01a60ffaa0cc5df079d505e04c8278a82b0d942d353e78bee157a947d28f23dd25a62f380a70799) (ReplayFast.packedGroup 6 0x19dc30a552380a60ddc04088590b61546e2e6867b0c2d1e061c685c28be3030c41e8780835707a42c88377006e15b43fd81ab0bca17c2772c5df1dc94d5e02e80848d5b078c2c8805726ad17a635685e88ecf047c3b34ee5aa363ba4772821f1de13efe7df8fc9043e3f0aa3fd523046251faa91cfd3042e3fba248c591092154860249280aa3f12ac371551d878203cc5514fd1aa3a3efc1178fd0aa3b087410c8fc2aa37546c7e9821d1fdd546e11a82211fa13f3e7e7951b0452084c7e8551b9dd208447724fcf9f9e3b9c10e8fd4aa330dc4043469988e2010434c51bfa37e0cba93bc4c708724abc93b5231a4624b4aa8bc6cd0fca2014169835903a2169aa88c35b08260fca4b4c3a712d1311e2898c46a9d316cca505231904e473c9354c9b8da248ba64cc50308660f72649c28b01f932463689230990b142c2784c77a27e4f425edc22d1d39071619781c50fe92df63d187af1d212c4e0d2832694ff29fc64994e91932321435f87110de21d1c64d4a7fa9d2326435f951118ee2c4c0d18a7f16f92c4ea748327193129fea748c9910da326c642830d2316324419381a516262f6c53f5511a9d22f2464c5139827644e2a74d4e918ee32143a094b7193553a664294e92a2e0c2ca888b7caa2f53a464295172a23068ca885517aa2e29fc5be847f162632445edcbdb158f05045635517a9d232140d295118e9a324aa74cc850e9a1eec64943a189960e82a35c51128ce0f8a252c51329d10e262528499095a127c96e83890b855026a04900d03d23adaa04c1b903de3ada248c1d7092216b29fec3130282177273cd0ad06ee39e29ebc37720954db62bb8612a64f544c34552e988364a828e2d2e5047e11ea09ecbc3027a4d128c1c81b0ba64714105434788be0d1c230515b860e4a9a831d2eb0161405e9fe847b202e2fcc1448a58a02f0a041418a9c9c833b9c0728e40a02b0ddc8c14e57a64e418a566c163121a242c8ad4acb84424052564c54328d52a2631c925e8b3349ac25d84f715110e462cc92dd072213141aa46539592194c880864f22052b26882910b0cca44321b0cac925d20d848444ac9a04a40f410a9016958f01dc25c9145275d2af600a82b28ed30cfc3b446c78bfe1b1a559c67d2a252a9e2af83a30d6a0ac49394a99808a040c93e4a4d949a41442b6904a949b15d42b791208197068406594089467179c79d48c782662a62462d2010cf63602099ca4d026628cc56388c7118a1d1c3a78acd15921b446c08e57105646ec30f8abd24162acc2048aa7097649ac544c8470a29297630393d0949b04cc5198ac709ee4db45594a33946604ce56587410e962b34564863b026528ce8f48a4d15120c2c51993af0f461ebc9eb8acd0e8a297456453d7918e2314378925f249221b2544ca892a122b2ca8893d6aa2b10fc8e15511a96e2a229ebc741159922262838888a3d3141c53ec4c91113068c29741338da236046e1925f0d5e2b2c54484dd060e0be4099951122c644dc8e1844b157a2acc1d384ff065e1fc49eb81a3149904ce46288c72a2609f434685df0d261b446c08acb1b862a2417c925f0dca137453e951109923af422586e3154e2acc35284ff0e2622245198b35026647a2a89c2ab0df2497aa88c74d158d543e36892491b014db69b68acd29922b243a28a98aa1b0c74178500f8a26403aa85c61127a14db69b686f1118e23149248710a6db1bc446288c70a264db46c047638ec61f32419c35b097e050428d87930ad645bc8e791ef24d613443938832aa1314148e64a5da3c62a9c25f8a7d028629740ac550789921b44371485b8c02157a3f6c7ed10b51abe36887388ae315c43575435869233fc681873d1a012cd659a8a5d94ba01f403b8aa6966b50d459a55058af60d528e0c38d069d45ee01f917a8fff083430b46af88e247043ff86aeaa070fa432e94feaa03127403454ff99e235543a38d5ca9fb1d34633517b8ade45ea9c3c60907bd01a600481dd00d212c28bdc2310bd645ec3c741c3a70e070a6f7cdef153553ee66c841319dd4aee00d92baa9f33f540ef8fcaa9ef03a4773532d8036004c042531da63a4cb411a821f1de953d685e903703be41aa34fc69b0d3e0b221cbc397011953ce04a8c2101861dfc3e654f189de067a914c14703193a4625f8e90a05f13dc211852682f716cc0bd437b8cae0dea723c163033d2f5e1dc846f067e5014723487da4524b4a34cc69910f92f4e26584c908c50c86190816f245e2f5c2578269033d05ee0bd92d28ff7159c0d583410ff61ee2247d02f17a5121e243848f06fd505ea0b820aa9df176c10554ed880a1ef2a75c63924c14cfe283852aa05f40bc99f8223044a3cea99fd02f1e5a08bc99f502f846208cc1138f2297a740bc5e98ef7046a4cfa5e9c22b17a540be8178f03045240f2169c6cd05a5491628992448f1b058c0d0924082631e3409854e9a42e1c7aa73d1cf22de495298dc41729864c6ca4bc841292d539607194a919b210ac67f418b82c20c2c0c554e399fa1d0c67c54e1990a1d2464354df99121d0c64251bb905646eaa6ec5bf0b723872a6dd4db06320c2c67a54db99460c4c66054d98e9e35a2a6bd4d70e8e1d346b554d799f61cfc67e5227a44e1cfc3a68cdea92f06340c58487292d52568e7916f2929535614592a2a6371e9498d8821090a)))) (q (q (q (ReplayFast.packedGroup 6 0x253c4ef89f913b5253e2898337268a0cec4a789fb26622804a7683dc93f70cdc9a288d3118e27e64ec87bc929f230c013802101c6105c05d894f29a603849508f63138a111c50049419186009c0108a0d142a12f44f889e12662038446c80bb128127c62048b0692832834071841717aa253c0d389e113a2111c7b148a3918604cc28e84c91146250451048a38992147422588c30266228c49a89418da2252a451c4c910be0c2c4618133128e237c56389408897230c0998925128e24a2099c7470e8a1d0418686eb0e4a0b5428b844b0fea05843d087a30f5e04cc506891714121afc38d860528762772099c7410e8a145c19b84c90a0e217c0998a1511a64d144f68a01139a2034a1d89de82671d0428b83371d7a268445189ed117a23641d3934527d204ca4f6c1411d21228e28b833713a226fc9a283a727d22712225c33700320084492891d12424d14589844b23c6246c4518087122a244403c833f13d30c9475149a189922f324bec455257d24d619b8a05268a288248bc337141a4d144fe48f38a3a141c0b492a8918726844618b0f13d9230e47989a1066e14742838b6913f61d143a089f113f21e7c8b19393268a230c0d1897d13d2245c1868ac712692da628e802b0042132436893f311120532225c44b25812d9e0b48324961f1d1c3a6874f13f627e414c89f0961b14749c94b0b8a3a13249f94b09a8fe3efa582c55b0aba15242ab855126ed18a627384e10961189e56b8bbf0176357229dc6270a7618a2581c30b199d25560a0895495ff180c9f34887907a1f3a1bdc4b90bc213fc1d3840b06b60cfc1bd835b067e221a57ec5cb0c552b7625b8e8b25a529e60738e0c94ef0b0c37143ef86b60cfc1d3947523ba0fba53ad3a7098a4832539c2c323ae073a538ce5103ca4022537c047011529b60d093cc94d31b0c3ab4a67897e2f1a51fc4bf247d289e1ad93fc92af02ec209835b0282487c7484955897e01e491e4953872a118a4a8c50f2589253e05d91472986525a4a6c69525261a4a43ac6f310ea4bb24a5c021005605349f9486fa37e3a42419c693089e186a224c44907c1070636886af25361cd209ec1c1027a1b44419886f12aa11eca18863b110a4a9c9f583070df225443a682f9129a253c6118b6f0556051c4a589570f4645bc3d787f1065e09f4a4e869314e6115462687dd80fa1f724a8c6d1110a18ec634895312a230945b982ab028e494c3d187af161a12f4a97815914ee01f415091d318a12556437813d0da237ec4198c31186a1d3423d486f827a1b446fd8833099247a4283885f08f625543a5886f15fe2da46198a6902822f348ad8ebd226e30b46159453185d21be3688dfb0992217c23d89550a0e070417c847f10de2b745b38b6d147e050c18484b9293a46fca5d486f83820c2c4ab87a322de1ebc3f8832f10de52740998ebd14ce289c25c91e7028e05624abc7f524a62bf24aac1c1161a30d453b8b7306162b1c23f8c6292972c343a68b0892930cfc8fa490783da402a482c161104920ce4a3813c8a6b132c8d1415b809a0d4209ec47b12ae1d143a08535099204f46368b0d179a48744448c57087e2dcc62e8313028254a209ec5350c5e101419389570e8a25542648b13034629d409e8905120e1c8a09ec535064e255426489570e8a18bc2028b13034629d45e6813d087e0704189815b118e289c5388a6f14da12dc0a0807d106605620adc1c1293a056c4a48b031892312c0a0914b097252f24a4c949160a02ec8a5878329a925260a093b30176252c4a4872294eb023428e81c1189e2dc4152886f161629d40a0807d1d224ecc6bc8793017645bc62d87f5264648ac619495792aa14d4264851d0382314c4ab83270c5e14142028b13034629e40468b75161e52740ad8c5f02820a9474893b31af21e4c9fc916f26461fd49158c3692af255429a84c918e21d2c63791e916ea141c62f49558a6a255423d8957186e2f14638874b244a31ba5e2c1c1064e18bc8f184050872114c53c886f03462c3c5ba93f90fea01dca01495783821d043a291e912ae18bc8f184050872114c5b88c5b10de29d41898b0b0176452c03b944092af4894636495588f614d44aa87410e8a4894a848c6c92ab14d44aa8c6f0e9654246384955a44a14d623d853512aa1d1c5874955961214d623d8bc5038225544a6894f18d61d142898c670a6a308c8e686bf08fe1c8c0a18c3118c2132c38d8c4d0c0a01f462a9433067e255c5b780cb14e60234a4e841f1d0a1a1c7574957a28a490a4aac47b178a1d3c3a38c6f184e54c45ba895512ae070435f847f01961c6c6328a790c0a13d4a7e8c58aa63144c4aa895708f6050461391cd0d7e11fc391830f186e1c6c63284cb02c2181462987bd08363162a97c4bd2a5b050ca5d520da68a1af42858e61241953f62119286a8cb02eca4a9440a4370584a324c5f961e050423d8c53030a2f34295885f080a10fc53c8c5f27f20cac9d9413da68a486c2c0813c98bf29e46298c5928a6317aa18d43118d21d3c63654318e9653f29d9c07928623a423f0c32f0fc24a825e2d3b30e9a1d046354b0789ee145229acb09097e2c1c62693450a161af41a58bc5161225344a784b3097e2c1c62686bd0a6954ae2828a7caa531d14636874718d2115c2288a7718a220cc748552786e251449df55258aee) (ReplayFast.packedGroup 6 0x9c07088c3110a105c09985570ab615742a885491b3e4ddc9c98986984b4edc4d6874d14292f569c989b4917b22f429193931846324445ec8bd026626249e1813312e204cc62648bd8e0a04cc61288bc96eb132c1cf48bd8e9a25c2442c8bd118604cc45688b517aa102419b9345118e2f2435293188fb714942ab855b0aba15442a48c2d185e221462488d90fb62dd2624cc2d0e9a22d25eac74d11b124d63a3890c91c74e4c5104885926a30bc61688c3067611a40138021110a4f549c980e111c6020c6cc4885985e2f544428902926b30bc5ea833b08d224d49ea8c22926b0084616802701c2230c617801917aa31240438c4b126a02ec6cc8e23272601e44e8873f13a924d6494891100f235d49c98934989730b429281a6989330bc29285570ab615742a885491892312c04189fc989751a4617c5250266155c2ad855d0aa215246198c2d026622b44618971189225d46258c2f11cd312e61a8c4b11cd31363a38990986b105c19b874d254230d2625c4bb108a1ebc96a8958985f31244ba851106b6105c19b8469025630bc4bf92a1108245bc8e784a7246a24240b193c123f6421a624c447257d30de3a68988986b26249a2897e985b30b4099855b0aba152429285570aa24cc4619d377130d30c62d591d8985f14249cf4c2da96e156c2ae85490a4a155c2a8937718464f24615ca190e8e26b2613c9250e9a2432612cc911847308c3a3874d1441308e4da873f13792f5637e8521067611a40b49288959b11c47de4a0180ee324a4e2c6070d19253e277817e926742748478223203923d626193148ebf1184933447b8c0e04f21f9c44f270d05ee70282c71cdd04ce099817b0ebe0fcc4da84f908f523be2ab855b0aba15442a488ee88f723ac4618417126601dc3e5895c87e7251c3af8133137a0fcc39f89b487e704cc23d899907e61afc2ab855b0aba15442a49377135a181438d447b918605ec3af8133137a0cdc3a189ad0e7e26d49a289a50d7e297438d847b0bbe029c95b48858e7e23fa3afc13307e626a226ac16123110dee500897d138905ee0bd83f30266155c2ad855d0aa2152445a89bd11ea251c1f981331352266427b88c30ebe265420788eb0a2e26d4374837b121a0584293884122de13548f7861f060e1aba1bdc75f0da2221409989b51332230c4ca88eb135a0dec23f89a48ebf04cc1f985570ab615742a8854912fa23ba0bdc3f3026626a447588b5097a253c4ae81430d9a24344d488c3003200840d08acd14da266428b83370e861cfc4d689b5268a144c4d2846512fa26541ad817b0ebd2f360d080d103312f1e42089f0929f04cc47583f31352050418c8161030a0fcc46185570ab615742a88549097a1cfc8f7916f108227c49bb894f11b2285499889e0978b155c2ad855d0aa215245bad37711a527f69bb892092cb04f49e2931c92971cfc494491b866e006401580270042246c9a293e4926b0064015802700421cfc9f248f5a6ee521a477d37713590fce09983f323d224321f9c13311860fcc477862f080a23ac47a8b13116923d619b9345134a13ec0a083a702c212240c386e50dd6187c92f89bc91df26d40b088eb0dd213fc2449173116912260a0848887e7058409988c311de02ec4cc89a111d626b40a0841925161e944108789101a0fca477c9990992140c5ba88b487e726541ad807907e6197c07e448d8f52223c3d288210c420c6424683f2826704cc47288c3026627f44b28935178a132428e81610a2e0cdc47f894b268a1b4447a890324a61bac3d0874511f62684a1d88ee978b24d4264851d13fa04cc4a586d10e82240a5bac44d0a5524d649a813311ed2dce27f8465067e12dc0678b719022209c1e48b6f8e1211ca5b6c741142127f649a813313f92c3e52e813c960f1d0450649fda3d223da4fcc74b11fd276e3a2874b144127663a2892892cb04cc47149358e9a04cc49a88e302c20c2c19b88ff12ca4d1447a87bd028e23924b2c8c3082a276c47d49358e9a04cc49a93c311fd24d63a389030267155c2ad855d0aa2152409991e926ee259425e87470e9a27e451089351432276495088450f5e48dc96a896c93f325943a6855b0aba15242ab8551026647a49bb86d12786221450a4965826647a44b2847f13f925962ad855d0a92155c2a8813323d24ddc5048465097227e450689fb118627241ad851712ca4f0c508816302861b34418879302aa3a4409588cd03423aea4fdc3370672132c2e092bf27760e7a4fcc55b0aba15242ab8551026647a49bb8a090e8247ec50849db9186103c20289d9257e27424a0c33714024d1450a491da2d251d2225c451257d04ce461813308961d344a08929123a26fe36885210992252a4a0c44b0e961d344618941141226fc20292bf1392104c20388cd266227724dfc44b0e961d344618941141204cc50887f50f461ebc3d081610dd2009c01089bf13ba4cc407088cd034e02ec4f68f63088e27224dfc6d10a42145c1d393e913fa13144a549418fea1e8c3d787a102c21ba43a585170992141c42f89bf074e4fa44a049bf93b627b44fc89df1d7a26fa4fcc9a1101a27324edc8bd1342234a4a0c48b114711fc463444b88961fd48b7884102c20c2c0a088c302660cdc2ab855b0aba15442a488a326ee25049a293cf13b627c44a749db928e28424a7c337268a)) (q (ReplayFast.packedGroup 6 0x834a3d82951b8209ac6e849a5937e06e41214969806a07ac0de87ad0fa61eac8d089bf041a51ec6e0859d0ce2376432a82968ce315dc34185c28bd707ac33883790b6114be6bb85eb0a5d2196233837106ee374c1ea94508bd700d44b48dd703de06f43da8865134a37642b789bf041a136424a852b0d02376c2f58dcc92d3136424a86890a5514be6bb852f12d106f64df820d037928fe12e82551bb64dfc6e0496993a228fc6c484e7094225a40728dd10e6a366c12e8ddb0e522fdc1948dcc947f139c23484d914b22294530874b0e8a298c532950f24be541c38c89fd8b2e26224e8c4e7094207846e082551e5e095c1298d9b1bb637443948dcd1b120ca40728aa08a5f136424a852e938b07840e147fb86ee1fea4e1c73304b61cd24dfcdcd1b1208bc09e452f8a5e044c29549a589b21254958498988d611a42bb929092ff371c6e68223037225f611f813c92f3044c6d549759bb2193c2d6496d80a603ac040496981ca03c46cd82591b8d259e4b38dbf043e36ca4b3c231042e3762217c1e112cd0bbe1a082ef085d259e2c993710f8218924b0c3e912bf4dc44aec7bf0efe030a4acc2111e75252e4a589591e22087c7914959846a0884844494b9e5a424c10e90c2844f089c112822d04264082113c2271e06083c78e4227842a089c77a4943885210b46884935896e4612494c51124cd2496492842508422aa2492caa3085a343a398c4ab0e620fea48dc3752a3924563a08d409223337419f8cfa9213336c20f8a9c91e7172c9bf919503f50b9e17482e691cf3cf481f82332219239676d8f268ae315c4870866321c515c6328865721bd0106020857091c712bca8047fb806e1fea268c04309a101fe018807e889713fc22542ad897e0ab2461c4f729f922f69e091ba915b043404248a981764c6a012c02700490d162ba83448ecb08ec3b244418b9a54921dbc4410065027e04f83b691334ef40194881806646d2426c6fd28dd055e25f8156879b0a241e648478342046203ac4b900e91f6e27d918e804b00948ce46cb86264eaa1a2c043068917a6247824902790a5619582948b331444286866689a315d48a48126897712ec268902b03ce413a268c1e303be436225dd08120ca07b480644a78026082a23ec56d0bd20d12225c40d12d10dee25583a0855b104c91f413386ce0b1c23e40bd866e0ce41cc8105073d00ce05e813306f6242401982ad1252243428e93930e8224921bdc03306f6129c22582ad1379112e01985070066132442f837b00661324295840509a2129c28e8bd511860dec45a80bb134a00cc25d89a1089626644ca84b707de01e447544d186f600cc26488c3066e4d1470289b50256217c47588b50976112c51f899489771cf44d644a786f604cc4b8437b806604cc46180190056009c010837b12b2129c4b394b70e8a25b2253c4a7055a25b2253c9a112c2112c4af879f11520d6c9fe88e486f700cc05e81331186051c187837b137e129c4c4862f09762684225845712f225d4a2988ac897704cc4c88745130d129e3a0899086f752dc019851d11860dec47184c9161a23fc253885f11b1129e3a28957142a112c4e8437b8066132446187050e82240c1bd885f11bd0dee4ab89d50896276c50c42ad8dfa23ca019c0330266260c1568a11063e00cc0998983055a326c50842ad806626a4019813313062c1c2539392817b02f401991e90266260c2919393141a32445b640bf814e3d4a05ed1e9135200ce3ed884d006602f415680bf0266230c4c889710a4a155c2ad855d0aa215241bd897512fa30ca1bdc4090b32187c9308c36855b04cc156874712e10ab64268033017f0c740ce40bd826625e44238c9113c900ce01985250aae156c2ae85510a924ddc05e8133296e261a05ed3b7185500ce42687db02660dec019890928e624d44944033918604cc3ed884d12fa270c1bd88bd0a2e239ca398033132a26644de895d06b612ec0a3831b0d9a27c4420916f1062134461d40338fb621344be89c30266230c28b83310e8e279444c89d512da13dc1ad84bb028e0c3c28a8841108a45bc3f191cf0f5e220461d80bf017a13440af88310d96240ca2d92d502b200cc3ac800f0f721d849b282ad0599239e4b88c4d0da24fb461b48bd92fa22f4a3988e713aa1d1c4ca48e78b32239a1bdc37b0266239e48a88478e8e26621bdc97d1386230c23f861f12fa193442388e7239e21044f892a109760dea473c61f12fa49ac31d874713a9211e4ca89a524d6211c95048bd92f225d4442c4bb24d6473c5e3484d8fb604cc4618885117a2134488891b12862624484873f11cd250e30f88c318461b4491783072636309a48dc91b131251cc611491b8e7e246c48494731251239e20b897913221b449268841205e239a48dc41712362644368924d12e2210461a491ba96e308a48ac979296e2792488c0bb12122494a5b894a909b27f4010802701c22214292813311860cdc19c891108b6132c2e0839f00de213405d8914909b213448ad2971211213619b9345252e105c4bc897f2542210442694950f16187c94680fd014e09f44e2894292230cdc9a28417257e244405d8f9d1b3e4e4c4bc897f067e25d2488c705066e2454484891b12220cfc703939293fb230c44285250aae156c2ae85510a92309405d89fc984b3094292845f0042) (ReplayFast.packedGroup 6 0x251c6a04af38e9e34fa454c8a90e9a3502454d26129d6187c4548d3295e32bcc5784d759aea35dc81d82351e0135de11882331e7135d67ab9055045e4422099d1870265344625f807d1861343e04f84f0992747f47284c8583f21c6a638d38518e2307c3a38c1698e31d043a68c18818f2ccc0638b2c98df535c67b496b8e8e25aa636c93f0e8e24da632c4df05e924ce4998c650446089479f4c65a676431a499d041206208a4783420f9266319410b820e98cb319481c49818aca27424bbc98112e6106c4bb4c6b8932126c2d34c698dee0bd2633c0372a45312619d8c48853746c414d47d78b3a51c23bfc77f0fad319649982112055083e84e820f217d318e19c833b07f600ca113c2270279085610a813c977753bc38f4b87a8462dec5c383171775318624c951e98bf0a541cc49359e663c941118efa8d6f13ec49a450b8a161bcc35b871c98930ce4624803298bb18f40198dec98b7145ca1d4c59a12a316479f82132149316611482111e412566275863523d9252e4a58de31b1e08746e4494b9296373c1148d8a9297084c1088d92842b252c10a8c590426256262cc215214208a478e4215845608b410a8f1298af119c6424c4988860ff2565cee51fa5089e1138c4918ae08cc5654c579dee086c7884c5588463022629c5b503f1314619f841b24b1313e13e80f701d607f2626c20102791b5e32286d71b852d8e03c8b628d371be434d873a96d713bc26f92f481af035c5b54af5a81a2bda0c1c5430a9a060a579caf3067e2bd2284c4eb0e5e100a158c2b10d450d9e28484c506cd20ae4158c36989713249914c49844e4fda61bc4cb0da2482261ac1f9185f47b438847579cde31143ab437d897e202c3d7923b06f90d062b6803d068130b65578d1f01762e8a615c56903de44d2613c219043a36e2612c54327292f5635886a2978f143c1ee434d80664c14325434b9cde0d341a5845c8df71be437d87b703052db675087091d3920a637c86fb1052060a21bc43707f525d64ba8e6283eb07d410c94892389103e207945a961b109ca2d4b07802a022251fc0e51cc520e62b185c70b5a20e431149d180ae12424bac97520dd26fe3a58bb6934b08fc4c4d2e502790d861208361027925fea36861892f33a040f490c092eb07bc8044969a05a00ca432c31d24c9200e2bd91c08fbf2fcc60d874118391f4e07382968f6b08ec09e46558dba1c722f6c6550b8e0f1c2f647ad840a04f23bbc1e726c117ae2e593750cb6163c3e7883d0c4516be27394468a5f072409e44e58f921f7c3b341c7838e04f2268c047010906f64018777016500fe01f8db302170b04149403f89421254085803f1b4201fe16286e2807f36ac2688d9b007e042c6eb897f00fe37040f1859100ae4be40de407f80fe04340858dd7137e139424f82571bb6100c14f8d9b09d2139c25084a304a63cbc6e8819f0cae1ca431344d1937e06e411f807f037226fc268810b1bae083404683711b12097412a8ddb1b82078c32b930289a3040c11f42958092520a085c10b00fe119c1c98dd30aea010c4df820d011a0dc41ca878f1baa1ecc400834107823622149c4e909b20602085cdab037226fc03f810d047d02b61b8808c80ff01fc14980ac80ff0a4c03f8dd51aee042c6cd80ed00a6127c27283fd0a5e00d40de8a5b14be1ecc2079438852726fc149829d1b8d042e6bb82931b8e09546e081e1006a042a03fc2931b8e35dc01a807f04aa37040f0810a80ff01fc1498dc70d1214bc4df820d09ca127c26c8295015a36ac2d78dd309a20dc423184610806165c33894ac89a313a4272849f094613441dc81a708be067c12d84028b5f1a24272849f071a15ec3c084610b2e100a14ac29312f2371a056cd77052627446e3407f8526371c2978d77006a375c2b481ef037a1ecc3da876d107602b407185af06e20de403c8dd51b1201fc4328d9b1bb217ac2d68591052917ae326864f08c20fe46ed45af9bae35dc01a81ef037a1ed441d85690bd616bc6ed45eb9bae02b407182931b8e14bc27484a30bd636ac0d3825b033d17ae1498dc71bae35dc01a81ef021706f43d591a1147d02b66bb803503de06f43d9876d0eea0a4c6e3852f137e08343d68dd50fa6376c2f5868106e236244b483b9015a02446cd810b256525a61b8897908c51f4e6bb80350526371c2b481ef037a1ecc3b687b510761eb46ea858f0b5e21944ba45af8b1e195c2d747ad86f217ae040805300aa366c14ac2551b810a4e6bb8035137e08340f581bd0f5a1f4c1498dd501ee0a546ed8661052d0a566bb82931baa00d40f581bd0f6a20ec14a85eb1bad0a566bb82931baa03dc01a81eb037a1ecc3b684670b2e0a544c481b3002e370402a808106e20dd4a828dd2852b09f44d242939aee00d40f581bd0f5a1f4c3d891ab04fa2f1c5b6829512d2366c07589bf041a0a4c14b8b071bae165c4c486dd036e1d2c6ee93a11b9525a66bb827d178e2db46eb82950cfa0dc429783f9161a118214acd7704fa2f1c5b68dd706e200d40f581bd0f5646846ed947b12d23704075859d1b3619c414a86551bb12f1e6bb803503d606f43d9876d12da366c6c480f1010201546e0826f1bb6197c14acd77052a376a5b6c9bf03722194121452f8a5e25fa586c1091b552c1e3358dd8852b00d40f581bd0f5a1f4c3d591a1137e))) (q (q (ReplayFast.packedGroup 6 0x1c24933c0f11e75495638d82c7094938ee631921d1856497ca6e808c9bf307c40f2906e9be312643714c139c762db47508e9708e2304a0cbc197034d368e6fc8df108e2368a91fce2d03e23e3291ec28b15aa0fc43a08acf2a0e2b5a91dce9720263a845b6847119f543d6145832b15aa43d438490f0a383167437091c0a46f0cfc74b52358bce2b620f5c1eb1ca207c481d41eb83da07ac74d4a7194e207ac0ef8e62a45f0dc422e51a9a6e246a40935199a3324d925d2c3391749070e0e19070a43f0984838403786ee00da90cc3bf2179483607b80eb1f150e8e0da83a329dd48262e387c0a3fb19ac32f910c909347b442451f594ca29643a08a62a39308648e448198062039440c51f380a603b406151c98076472240cd371103202aa8f7c58718b9476e1ca91daa3cf09b41a651dd871a461a8edc67d23a5254e341895292db173434948598cf2491a01bc0370ace25b442c9372a3b31a241ca91c495472a8c4a1c42312851f06a3d87c12149475e075829692bb160c11e8854837b00f411683c7037a0d023bbc0910eee015c4ae51d38b2e47ca551caa30842502a8e2c11108c540562b183c720292a8e55b84271545470636d80689b5302446d44c458af631140c051bf8b661ada8ddcce519ee0cfc66c4241864618ec12051b588e22cd24f5c40713d5464e2e5877b232607ec703c20d054934d69a68d19083a34d255ac41d1569325e672842515350c267038ccb0612325a5b1ca8500fa295a571ca2d164a01ec5774adb96c62b8c03d8ada96c701dc5b151b180fa2aa259bca3500f62cda3dbc7b704b65092686c6d117a63432521cba1067e2eca186c30d148546868ad8a2ca32b0e9c8ca4b03a36246845818d06a3632e5c5df830d171146861898319195146760b0943ea337176c381515180f212fc40587af22a1465628d88130f42207492a518f9dca3fba8c4c2251f8537b67f78ded1f85178e8c485e30bca33a28c4cd050bce339a8c2ccdb067e339a8bad03f1e7a08648514d778c4235da8add15714b201f4549515780f201dc5f45151a432299a8a4c1ed1f85451e74090bf06ea42f248ac29f1229450e74080e51ef921960b7886483af164c0eb87c10c4544de1e38fe8a1c7004c87151358d4a5062871c3b124cd208641087a4a1c301e403d8afaa1bf01e403d8aeca14b164c312509598c64c2a702c65922851e062bd878091c7128c4714c2b9b9650d237fc3391c0900d601a8c2a86830f1c1a042b18dfe0ac25eac6cf17a9009600d8024a12718cc31686390066157a844c5192a2d421e1dc95268723150c1c84bd786e22f5a246c6eb0919420663193268d5b15a4356487590ea1c6a3c0c6890f01419603794089c830c2c5634a79a59239040758a78904320847e946d58daa4faa7e9c3a71fa538162a4855b1c09231646286871131090e3018242a0630ce419d8ba48df71bec8ba40c981924bc2817c74d205b1d1c56c4de79bce2b4a50ec74d14394086019844318c5403626286e29fa7101c8ed4fbf977e2ef63a08bbc9f3b0c3c64e4d658f6e497a121c1c90485358e6b18d6487e31d341f84f5790961eda796c7411acd358e3a094d71ac531a615b8c689e43106ca2d4d65a9ae35926a3cd470e9e1d346a54d479a8a1d2c6a34f1d8a6235843a58d629e230ff40194f078b6a1a4a6cdcd9b198d27167f88e431fe63f2c7e18f611dd200c42b989c49deb466c30a4edb8c1204f21f7c4b7080e0fba75dc51724e93a2e22a83a09c47106c3f04e0d8da61b3c57f4e0786220c3463a4e0598ba0cec95a80329bdb08cc7744de78e822b426eecddd0e821d1c6a34ddd9a921d346a743f387e604f26edd1012072078c8364dd9893a12bc3714dd78b82132c61e4dd58e8237526e9cdd30e821d1c64a4dd58e8e2d4a6e9cc9d0e9a325a5aacb5b0e9a2d526e8c16f063a45426e6c06f2881372e9bd8de70e9a1d046b74dc986b6101c8e791569b8f16ac1c04dc18c1e4d8a29fc35b080e14fa4f8c84313e136fe7d18fe908e23fca6d9cd810bf64572120c7390e6e12bca7842278482089a6d5c74d11ed1ede32480330f6d368670e925e9b3f1d2c5684d9b8e9633226ccc74b1471363e26586e29a23104468849bf9b1e26fa6c9c74f0e9a2d5a6c7c74f0e9a2ef24dfc9bf1771362e3a7874d1999362653f874f0e96325238cc50524c21bc435f950710f21c626bbc40b25e5350e0ef9038901f344403e85c98b92203a6a0d177245a49b269fc443283534f620f80049a671b44686d3432649338ea07845e85e313ac27682f092ab136c40fc4eb0e390dfe21584bf00f202ec1bf89548f1710d44a88e6112b10dfe32b842b06b6544440f882310161e2c1bf866f01f920a641493d8991b137459fc4eb07b928165028a030059216e2fa885a91532cfc4544ba5880600ca59fc74729c52bce1028244922b182434648a9a9b233f2298d4bf0e9a1d2467c41d583aa338a14cc507034614c20eac1d5174a0a644548d430e9a35da454c1d5174a1d1c14cd1e91a7907560ea8d3d05321d1c6a1429983aa34f457981d51a7a1d3414c8d4083ab22a469f81d51a861e7c6c588c683ab245459f88a91a7e13240ea862f23c6069421f8d0d118e255c69948a98e8a350c8b988c7191a0c3c6c48d3f1b1622a469e4d8b967e51746998957244a34326c4c74b1aef) (ReplayFast.packedGroup 6 0x4ca2b6c1a7231d0bc628885e9042a415c1a08695088e099c1348dbd07c652642b6881b27320bc22b6c5e90a22415c4d083410d2a111c6de844f042a080c0d8851120ae51ac2b69499039643d675081a68267019c31d8132a0830b0c61b4f619fda3f2c9a78f60946b1d3451a4fb9947628e439f8a34826708542f4806720821a54099945908a206f42f6826308a209a4133913706562bd443d938497b7132c7dc413380ce410434a82150bd219348c3813317b6038c3cf81bd04c643fc13391370656444487d8f35045a43d289bd0eb21e20f1c799511198260cfc63750f5a1ea43e25edd041042a1934046826304d209148fa8df9247e2f6c731934f1d3543fe0848ee9226e3fba6efcddf19e943d67c4934f20d5429679a80e71f1140be57a902f1bcd410610a85e90cfa16ec2e0921d02660d3c0de9041214a068431e826704d24fbc08b832b2736304c6378201277e431ea6d8b90a14b09a408c5075856a1a8a820d0410656099c9f7504195ea31bc609841f25393ee616191b89f6f05240cc4fb198462844506874127713a860a4819e95eb4de454f487b95ea039c43d4af59e72079c785487b9f1a079c7b9483581ee03c479b481984d20852350d20d1d3203bc716447d84d201b2175d0091eda40ec4c09040815f0bac35082b280cf4f4423e85e900ce206405791730992203486190c50ca202347408af5106a21ec368820514ed21ee5ac807715ad20d657a8ddd22b601dc43d447d815e20642f493d10a2230ac92f86d109d6081416186e3099613143c883e2815f4f442f48067103220d428384c91112487486190c50b8e1944057847d1c470b0ca8340afa18a1944057872921760c941609312815f35cc38480ae9bbb2cbc3a08b56906b430c9e888349b6f26b450c87471411359e0238db6906b43143288c2b24be1abc18388351bba0b0c61586d1218e1b8c38484cb098a352c6b68d051a5a388c6b34ddd89de13ac26e81b10afa537470e91870b3642f46ee83fb0806118c084817e9bbb116485f8d37077e35125d2cbf3182a1d3460d4835935a28543a68a08903317a4348868d103210d401983418b6a17041a048198d1a17a43488067218643142e3865108fb477485e86dd0582431c7d88f230e1211f23e0c33b04ca2e920decddd106902ce0488818815f0b0c863406780ce17a43e081bc800702bc00180b2837b06f44068ea08adb0b049a0856d29313a861608ea09f5706949774ea18a220604a4c8dbd88fe1e426d1c5110e36129438f8479247108162be851120ae06c492f94dd04092a9654e8ad710f71d0456a47c18d22019c21a8033088e1a342f485b5068115b6027847f06a90d062be82050a2206c423f879107c652641d781810a7a157c42882bb0d45081628884eb242e0f8c025813b06a9019e2f4834100ce15b410281a51b4508162b680470d1a08540d887c1011a405c26382c30dc6072410247c1804200cc6318439010d019e1a085e900ce45cc2b6c68d037b0b043e0406786821a3410a85e924aa47f40338a9d14c20b0c91e4067a3fa495443d84c91112091404c8261037a49dc07080670bda0e7a0ded187037a0f9c2b6487b90f62a940de4da58932126c61fc5a7253121ee26587c11856492c368887b0dc52a961f391fd1856444412f86ae837b461c552845d220243dc79b9103005e0ddc0de43418bd20d046d28c3f1b7938ee16092169b7b06c49e8808d072a38ea6d2c5e906821a441ca808d021e368e16081789827489c66c434198260d042f48c3f858205e40d287c0840b081429e4c138bd20d043488455230e115c81080e30afa08548fe81b10b6a544c424813305821b740bc810918260cac6b18fb704be36fc61f8ddd0ffb1ff423890fe987f3cd487e8e9721f63e2411681e51b79304e6378835018e1ff487f812f025a48ec2388f3521f63e24116870900a602448e389b3135e30fa41acce919d61cfc67247fd9f7a3b741e38fb88267131428681328f8312943fe45ed88fe496a23ec3c7007a11c423e456d9d42385c74e8e9f17b63a5c73185c70ada429441a85ec868317a410a87c106e2132c2e086dd05821c6c1a0913924b50d0680b820d23fa0d042408c13118e298454e81e521ea097c6df4c13a3fa091407882611e7a3cec79a8f3f1e16171c2b6926d03ca50048d347c18f8200cc2f491fd0362461c36e86e105821c6c2408c13118e46846d28da31b7e0794530951323e936fe83a906b08e23eaa609d18705821b8436e84810e36304a3e0c5e90f82170493b86dd05821c6c3fecc2b242e497a3e0c51f07ce47f40d891870dba1b84160871b09021ff48d08da30f8246d46df8690a36b298456a81e50e1241c28d0ce9716da518a6dfc43f0dba1b8424088c70e36147c1f391fd1b461f048d0832b1f6e36fc0cb90312a2647d40f2907120d61c24a314da38dba1b8424088c71b4647023fed1870582304a1a0ce171d3a3a7c5ed8e970682171c1e3856d0ff9304e8da8e171d3a3a5c6098b6d078e0a2c67451b581e23cd476e91b51e7d482670b8e9d078e3a5a888d18708c6444455b8aab159e106c79b9103078e43da888cea11c2e03d40174ea181e23cf479d92091e1509167508e1701ce38b210ac245042906f607881bc97b72f6c70b4ea181d603c476747c1a21e44442e38ea122221f0483a526d96da)) (q (ReplayFast.packedGroup 6 0xcc1a684dd09d613bc0e5817f014243d2102c3bf00ce0d0491d83b10d5e497c1028259246936266c494e11905305e9c0874b0e9e305a948c3b124be044c2b65289985649de12b8d4784a61aba1dfc3412496019c1df8d4718564686368825b2341351e92a924a877f019c925834124aa30ac92f86af09ba13ac277817f24ee044c1f08d470bda0efa93bc323034d49b68c69310a4970d0412382510682091c12686af00ce4a2291dd23b22121944885523b8cae198c886523589d6338a89bd1371d3148267e58e4303c23f0a8eed1dd0e961d3c50551dd934e1d244d84da3940e26ac3a38a16924b10ac4924a13a0e640fc0f08e9e8cd3284c503874d13550ec61d891050ca2440a1d8c65d0cd24432033c06707620d04125824687630ec4033c34100ce144414f917d07c613b49c743b1848e06d4033834105420944126824f07621a2c2238da320ae02344ba50578d5e31c21d8c51120ae1a241f083df09da0ec40bf8181009a43d2609d24b182545367b681e11ee544de81c81e120d9253e74c8e1701d238b21e1d2771d3d02be3fe894e80cf019c05782570785253e87c83791d2d0f0e033829f226e019c1e180ae8ffb0dcc1ba8e9a878745f409e894f0cfe1934128863b229a06f463887fd078544de03388e7015d43f6217901501d2416e7c681e31ed9405677c81e31e7137767678f731f1a48ec7b64d95a47616446ca8e169ac74a4488449659f863f2c0f18fec929f1c6c289871f0de64774473491b9ca23a7410d8e7291cf094412340af815e495447341338266440a473c0af00ce0a7c289871f0dea491438d864d027a129412388e70416093c125801b004e0a84126823312ca4b9c91a80570e52246c6ba897503ae14dc248491b848e06d4629461da13240d410d90f08adb13744a743bf877e440c6ee8f3a815f02bc3268067053e0a8409e917d0c3a06f448d926d0ada092c127824d226e358c3fe90fb1e6a43f42f380a70e522b626b1d2192412416c83790711e1640547b9456d827a06f4936917d229a1ff490483c304aa094c2b6927525fa391a1e1d05b07851ff68be88550b0e11fc16087fd18df358c637514da1f63cd4110909a92371a249cd85c1077e48248818f3b123643ea82dd219241207a488483c71e711876033861d05420a7c127824d0482453439b809d09ba069c0bf461d80ce0a7c09e82a123f615b21e1d05b20e23c2c30e906a815f019c1e180aea5370394728529380b64b9a91dc5910ad216b4980935292eb48ec4ba42339f1e3b3c1198f6ca46b40d4878903384663cca057c2470c9a093c126824b053e0a8409e8d7512ca164494981e3207a40fc7b68ef9206a171c02b87290c4621ac3ae81d9059640cc05781bd014e48d2057d14d0e6e008c05752938d5e06f4936d35b24da28ce0538a3292cb2594838418384a6060c0ee5291a076086c84f523ba476078c0f48e50a497489c92587411a5536562b481ef1b2a00d293bce73184238b293ad2751f7201f49138aa8a4eb01ec03b9227166d49b660b8c1f0e8e2fd291dd03b1d3607848375219a1f23a5c0f4906aa34f100c5ba845aa223444419f8d6286cb0d941b4845aa29b4a94a7787369bbb0f0487d45f1867e34a21e1c6890c9a091c0da824f049a092c14f813d078644348818f3b1f1e43c483880e901220fa402b87290be214ea1e1cc630c9a37741e195130379259678582332011091e12389649c47440c6eed03904663cda217cf0b01d23dca1e1c3bf07860d4c79e8ef91c2e3b3c78585c7085d0efea2583c3077e3cd2424c72903ad10be1f4842e8267427410d903880cf4f441a08067026617a410a8e230afa47f233ec2670df504ce1a0867d0266430c03391730bd23774860914d101a21228a6d173218637748608663154a17a490e8f23042a09a47be80e51d024d4485e83c71a9a339c6f1c7411a9537762f4914d042932166ee873d0e8a2cc233ec3410cfa1a5422884570266430486180670bd22126791821524ee48ea33ec34100ce19f490e4361856a212a1a0c34100ce04cc2f490c306c22124860866325124ca436886450c921904791821524da099c2888735234e0d32424c34100ce04cc2f48de11bc60d842cb857d109247f410a48499856403c38d85130d6221242eb8db68683019c318863706c218f40198c850c7604cc2f490c30682430434a8f23042a49d41348447089e49dc7be4c6798ce3a021a0c5e9218619f42e08341217e36f490c526da4da351e6a38ce6a51b351c6738ce90e923392945ccc71b1632a2944d3d1185549de6de808d217a3a0480ac09101ca405293ac1bd24db0f1c2f690bca497489c69449d19efa27448304341837a3ec41a0523f83c23a028a1d1431e4548f61338214a47709a47be520d81da3df21b0c1b1036a0d828fec649006606d413381c0a0eb06c429e885120e947d600d8013011504ce8fa81329b6f4ddc6db51f5a4aa17a28f7d1ef03be079c81d51efa01207b483751dd836247ba8dac9bf172d469e2c49238826704cc03385e9042a1b4413391a19c761cd23efcd2d0e9a349a178cacf07e22a72099c13300ce17a410a914d05e230ac8b98aa504d20914023808500be21ec3ef514d8bb2165c2be864b235e09a48a68c2aa31f2a8439e8a9ea1ff440483690f70ace1242178c66b0cde4422099c06705e2) (q (ReplayFast.packedGroup 6 0x4312538d0bf0cbe441251fc5f90c16450429e89bf9be2169a49bc03f184e364247ad4c5159d21d63588874918b48046c048ada0763ce410c909e910f40d484c82191e6520f67e88ee88fc353e47e14655878617045f88beb08362fa22b9c74d14c50e5e28983968787144c63683978b6a314c8fb4341a17e350c836423fa3de418499590c08083010411f834087133f2c5389060868301044c441f58c1a36ca083c42317d501060fa82590ae610bc0208573068207d408382591d720d0403382a50c220e5c1c4845f01be1b6c1e14389a26e2a641c48fea872f019c30686110bf6101463183970caa1f843e783c28fc31d142128d488f9f368c87a841f0a26349c2dc873783f247da32ac74f0ca901062b9834103ea09640838041085f1abc6154041868201041e1c975153210ba083c10702064822020c2591d720d0403382a50c220f0c020845f01be1b6e36e85130e3a13bc0d3924080831c148769137220a1ca454c83530dba33ac7dd8bc321ee441c67e833f00810f0e2028c6307861b6c2168c968db733fc32ac42321e915ce0fa825900ce1a14343829f054204f42b990570c0a30a431288a5265e18ae302862b126e301c53a841f081a2ffc60583630742132c14a8c3c8c571d1c62a462597e229645f58bf7084643b439491048ae70a8403386870d0a09644ba8ddb00b62a6480a8965115a0e2490b81a700921cdc0c881810a2206f41e0906b21f2078c81b44918302058c0d3442f92ca0e2628981a703220602167d05b1ee507d6248834103ea3dcc7bb8f911eda172c0f18f8d0dba3e4c2b98ecf0432024c01d82ce86830efc1d8827b868209ec3a78745183109ee60a8747183907d613d8c1704f60a7409e81f5092240c40338857085e0444997917507d219741c4442f80ce15dc14e813d142610bc32e932f022618942eb8c2b20e61852312c6dd14a910be509829d027a0e241f49041265d0e26a7f8d5507621d346ad427b83ea124413d903100ce0a941c4839721fa376c4b281a7064614ec6e543978c5618341f88d9f05e10e260338491054a08340fa827b206215dc3158655071218941cb80e9085e197479e46258aee0e2451f442f81d210bc79e8f130b260fa42e58c21110e189232ac06720620a942bb862b060e09f44a7832f0fe245bc36d874b0e9e195461594550646332464a9253137d1b6e183827d065e1fc48b780670db61954615945506464a2c53f9253176d195615286110a26338c27586548db71b84202827d00ce1d1c3f086db185634cc78e86dd07aa404a36dc2a50c220ec42318d69071a1b7447a462b8c561d2c3a7874515a223246d98ad28c570bc456788cf1b6653120fac49104f607d44ba8ba52062019c15283c321fa376c4b281a7064630ac29dc6bf0e22184491a43c3854a14ec54e8a9b0c1a0d263a48a9e83eb124413d80670aee07d41a48a131e7a0e24074839725623fc21a4c067092207d407182a50aee09ec1a4865d07860e2451f839781c637dc6fa83970db612c47f5805d26ae065400a814c8787188c1e181e101ca3be21e1c0670c46164c02b894f06920834071827b1ce60f0c04a85cb23261f3c41e88c515fa0f9c31580c50e4a061461583250dba2f2257ec0e308be33bc30880bb18560c8c5ca48c581c61d243a18afd07ce02ec22f861118560c8c5cc434981c615dc13d83490712231451fd1d9072a0f4491c48c581c610044628cf11bee37d405d83970db62e5c25881951fd50d26071894f0c460d2494d8ef88c4728fc785434999fe08342c981e11ce60f0c2e587cf107a188c312872507ce0d24308845e83eb019c2bb8491206214ec8a7903f214607d479e514f80ce124481885770a760a7442b813d118a4cbc9b49040a0e715346d048c58cba4aa242bc577294a4bc49cb453b854a2a744588a9b0e9253146d98a9e89230a7c09e84911eee3db410c8ece89230a8403386870d0a193455f914f114a14ec839910b092240fa29dc64d255619341f4853b18164ab48cf8c07083e2ffa29dc3e90e8e10a429d886b10ae1d742d8937120dd22964528a5f0e9a1d1c53188c514c9453e3268bf114b2453c955d06d20724404248c0570ad212428a7c423082e2fac9558bec957f0a8403386870d0a25d46ed92b507d24acc87e8965034e0234120914f158a1d1c55f52b5a0e6442c0f1903ea567019c34286871bb625d415090fd152e467c04652b1872a481a954c3e919e14a462d1947083d707ac8128e8103de4302906d0bd06ee4302350c6a1241a3a02925c395008e50424a7d24b129d49be9aa8a76a28709148a14e4380f2390a906d20d217d492e92592559e6e03947c5524b81e603b4767523f80ba2f428fcc6db0dc24d5c8fc808c92f325e40f381e51d353f2e538923f204919a63348fcaa343468438f52398806118280ad0151e15477626284cb0f21270e36889c2a343137491c50f59a9a339c3a38d44a083044c9044c1792ea2e9608689648e6b137c937472d822225d2334cfed03d2390a320d0410119175e8ee8668877f305c5d243b1a4c2096c4a2434197e62fc43a18bf6840b175c2cf872d0c95072e126905681431ca46814067a496019c1a09255014230ac12682510d5d02861df80670682495461580a123424a42050c06724aa30ac36881b106820a94102825b04ba190432486450e6a) (ReplayFast.packedGroup 6 0x180c08080410ac240c40da85d322ba1ccc70e83530c120d94a89869308aa1934106823f1bba16340718035021e1f8201ac23f078618948eb884f0faa402483791790069158613286ae86cb019c17586090c06010408083530ba606d4818915d0e663874a89869306ca19ca175c067008204042b083530ba606d409e87c1004e02642b985b72a260bac41945b7804e08fc1c4857722ba1ccc37c85b723e91f0695294268ae704049529031027a019c02081010ac20d4c2e981b50416544c11f869305d6186c22392bb228629642b98a5e8c573df407490be8ac306d446287c11d71129e1279031036a093498b4353808204040e5c24d0d5d040608083530396129c02042eba66e02242b0857f126618ac4e8822505d5229679180ef1e6d129e615806704f608fc4bc823b008e29ca1a9c1cb18560d4c02080670472072c0808875094e20d660b827a894f06d41279031267a0b0c51f43538082019c11c81cb05490b3e47a94c515361d1456941cb80ce010408081cb059e129c349844f06a5136616182c129950d4e2e9823b0b060d4c30d44a7859e04040e5804100ce08ec2c181cf008e25e40099427003206fc63886050d7e3a1c26c84a6859f019c3438c630082072c11d85830202174c0e780130096509c61494c10c35072e16780670396040411f860518e10b3e03381cb0c0a040416747e1aa423d848309025218a3df48d490bc8f9f42f411290368cab06ec6f3462b9e16260476746259ca2398c6ca8e9a878708fc83090251b2a43020e5c3c30202072c11f8c708397019c02085d3078608e430d8687179e0a8404681ca859f0b3c63841cb808204044ba81ca87eb4e7404fc3f5013d0f0e08083c30d26019c303813d0082174c3128443013e12a43fe939d013a505c0d083248c4b0f0c0338607027a189425487fd0082301c033462582020f0c11f93830082019c303813d22860264a1384a90ffa25a4253c06700820404303938322860264a138bc90ba606d42ff853d0dee1c5c0fc85a702d20da468743c38542019c0208101036a29d412786870c9a09341e18295059e1894452862b20da43fc02b8f8a859f01041278abf059d0f0e3438975129e2294312410180ce010408083c30caa1d942878765047615dc2e981cf239a129a32ac0670d06318c158c23b0aee174c0da85b50a7a073c2af885100260ac4a1343c380ce040402085d30aee08ec30d823b0aee0d4e0e780130096513ca13434181ea039c7c541018f9e19540808c2b00ce0f0c3088353008208e413d94f5182a0d0432ec10f0fc10d0632e8341078243d23e7c655020230ac03383c30c22010411c85770ba6254c631865d11ea1f3c1a0827a8f9f43d461584230f9d0f0e0808c2b0caa019c2bb80410ba6185c41a85b90a1e47d48e69426813b49049ef809d0415040632a806700821a0c3428c6307860d0460c8d49020218241a981bd29ea0f0460a41019832019c2e985770c361a143418c63036a2bac08085b50d06318c2e981b50aee157c6c084c50d6644e26c0c5d3036a15dc3418c630a7a16d42af868507264f74a1383a304f20b9442886a295d704649e6805b15d535262e0808c9833019c2e981b50aee1a0c6318396982b3c8c78581df1df1301e509932d034e350ca139293063a09e2509c51314aa4f7c38a91828ffb36e46f082251b21195632a87fd071209ea42bc55b1b6d20d661585d3036a185c43a8db7228119563fe838900ce01043418c630787170403386830aee174c0da8c710c0a29d41e18beb0caa51445f7929d17d11ff602080670d0a08e412782a504f6215c50986412a06410489b4641a29a38b2240c4810c8242fc41a8e988c8303cc07a8e8089033c8c41a8e168113305460c4041808206c43fe8c070902011c044827518564ec492f8d490c82041463194dd011535263688c3d808e49ba320c5af0a42011c8fc40898082120403385830362022436886412042544c61e4089808212040238c070ffa019c13a805b0112041434985c10115022602d8fb1008e022464bc0470b0606c40e793551c1a29da044c5c1011112066038041090231546154481980e1ff4020848112f231c462ace3b24bd120660387fd00ce01042c181b10d0617042da8c631b4231c460982c10dba1b8462a8609037a461c8a3848118de44446df81e51d2d31561608c71027a45f48a3848104fe31bc0638bff00fa302a603c7fd00ce010464b8c0704ea4ec405ec0470b0606c40e793550bf629dc93e808b017a14f2603cc9724c21ff462a827b12f325e4603906098ab31540204d438a261246248817898ab019c3038c5499c71afc52a4c9780820b0436e94ca992b011c93e4c3fa17a0f0485f47fd8082019c61f87fd192a0a846154c9580ce010411e8c558b06073c629c6bf0096532a40fc50f103e2f1a61fc23d0b0606c429085af24c21b4492f84dd09de3bd4342868718c630f66d28a768ffb0104033895d047a160c0dc82a526ba073c8be868700320e746148c1318e248643fe8b0106ee4402614c583036217cc35f853d056a1b8c24c85a723ca47b45ea4c19a18a195c8604c158cbe19bc8854c0792f2301a605c2131ce5301e6fc8e6297ff3b7479a84711e7d2e962c181b10be630d2398c3fb0e620da494c4afd99b2101c6774a71832e45aa339d15d187d1976538865d0ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186a1d8c5430b0607744d2801b0f810a6e044803700ce00d40d981f92062180c2fb882922ba097c3998e3b134900de04481f9006a019c30985b70d26113c22a803718e206740f5805f021e4ccc0bc419d8b06073c0ce861a806f184c01a84d9134a097c2db813d266e12a43fe89a5011207e43498455089e193407180350366019c53a94510b5a14d40f585b1006e0ec4195829a8c4b302c70b45b7811200d42db80668c2702240fc803500ce181c63885b70d26184c0f5810f1fda45247ea461380ce00d40fc9031011216dc0d98e0d0c26017c61e4613806a019c044860903f240c430381bd0b6e1a4c22a9187058231c431282c3182646e42628c6f2222184a312c0670c12461c1608607182600d40d98e0d037a31c457f831f18de44441618613a7e243e40f88e968b6f1a0c9d481168b47485c3514535821e284a0cec0110a9a0772044c1f9006a02246a38c2b011207e401a825304960a7409e85a30b6e24dc8ba8535110e22b432b87291ade20f40ce8b03177e020c91545b78e0a019c1618a73058245f44aa82b50022077461283b9178e044c7f48fa31fe61a647f145a3985600d40fc90310366189403345359b7636bc6e7408983f200d404486af04be31544d2408983f240c401a8067185609ec32280890cba19a40f5853500be07742d18c250a1e1afc8e686e3284e004c9aa453580ce19a42e990310c8a18443069031036614f4004853502321afc4aa84030b6d14d60f5810f0a6a184a334d33d0476143c35f8a730e3a473400994ee8cbb30ac325c4d9134919160d986258b3a15dc36e8c2e8c27184c200862a8c2742fc81c81ed220107e601a806703f219ec62486770cf2045c02f8263192e26920fcc03504ae00d413185a100ce17340d989a50b0607e41b08c2b10ae143c39b41f984c626942c185a10b9a06cc9a4924706c2215c15a81f88433086470b45b198ce3df201bd0f31f0e00dc74a45ad8f9e3cd2268cafd0836102466a43b18ace16c42d683770b1e3a7a1b0c5a1036619248f3423fa30a33e20fcc53d03f2184a020c49909564d0a01ac035008218ec11f4271881a108c677423f808200d403383b10bae0efc1b082f104e208fc152823d0c9219144e1825d21fa00cc37c8ddb1b823432138c3b10bae010403380350b9a15dc2cb82710c92096c1a6410182020e548a143618c4a08fc1d883bf008200d403385cd0c9219144e1825b053a137427584d10e5a25fa11fc04107621b441df85d700ce00d42e6823f12f2160c3b28c3d0c2a008402d864504e61edc42883608c4b0ec4033803508820a74138c03500ce0ec422080410aee09c48fe82730f6e269436e836087e31afc4aa434997a6468a178c2f106920fc46cf434986922a6a138c6490c8a09c413484d113490ec631283b1008119063248033036a19f2315cd371a4e35142038d548c4b00d402086490066191403385cd128a099c4d281b10b0630d2311c6d11b1d13462e681b10b060d321fcc74313710e469c491828713440474c805d86ee43da020c38900ba010401a8067185609ec1c883f912f2016c05e43f980ce17342cb864b01a603741fc82cf09a212021c4c04104f60e2402e8041047e13646154613a3da1a8c89f45b78066116429e8d8e8b5f342c69a4389871201740208067006a17342bb859710f2192c5ae843d241e491c309820f09b6509439b438980ba010403380350b9a30ac13d82cf071208fc4bc81b10b06011c2d781cf2a161afc5e986e3010a008429e438980820b3c02e80350712450c8ed81008713019c01a85cd0082165c325887922aa0b3c13d805d0712254c080405d806a097402e434180920e6210cce7304323942062cf0b1e72385c3fd8f3480bb0314020803500ce30ac13d805d0682160c11e895d2a3645f435f881f022619a21a0c83500bb09ec61582a504b608f44ba89651a86069c973805d1c8d03160208067006a17342bb859710f20974325948b06c6546c309820d047a0a74167827b0dba03148ec895507f903161f38641129e188c02b87810db606141a0809101ca03147288e970efa00ec6c343419df2078470b410182020d0431545af820221ec315436584263cda020c36500ce00d433b863d006616bc02d8c97008116be01a863d006618dc03386770cf625e402081b10b0631746388573836247b415a8bd48ac330fc79143c3a1da3ccc1e090ea872309a44d2436580ce00d433c86770cf6173410780410362160c1c886070c1206f429e8c5d063e496c1b284cb14ed0d96609836522223e221c8c0670082160c42a8391006a019c33b867b12f231c21c8c04100ce00d433c820f0c6e2e94033436598de304c8889087217a3cd483590f9214a1dda1a9c73f13610c7e26286b30dc50bae0b18b66841f0ce419d8f10820322947674041806a019c33b867b047e010431e803300ce31c42ff85cd036a18dc61a404180ce00d433b867b047e31c4303813d0c0a17fc33c85cd041e18f431b803326b2144c6368736806b04042d785210082019c01a823b05d61abc99e87650a1e1bc418f918285d7010403380350476160c08087c10026073a01ac10100821abc1329031006a0d4c08085af0a42019c02085d3036a0bac1df823f26da0e2492f857729ba13742758e1d011a19741ee80490722017404542eba4c2040201ac06705d6) (ReplayFast.packedGroup 6 0x349c20f8d448fc302ec6bb47d7825e04b43ad47d580ee4ffca964609a682182439a47d18a3646749d7435786ae299a3bec42b0ef91f3e2fd913f0a7a53323e0c5c125c11e760a0840d229617743c9848502b11e2e3868ec484930ff412444838582120a124c5af097507260e482488f030074583477d851e4a8a0e4c1c915e6157a3bbd2e922b21ada3b4c07b18611cde03d8dc68a7f48c489e853e8e5b52aca584037885a00da389c41719e11bfe08783988df71704a2c46918e7e32221a9c353137118ae29290f50e8633aa29dc4fb0ed103ee20580fa84df103429d421b84de086a2c7c6910fa10d2e2c7834a838b0bdc0e244d7880e135a2d7c5af0c551b9e07189248db700c46d446cb8aba1bfa359c6f317a91aa615b81788d4312fc4074691a7821e2a1a5c64f10710d1e1a5834681bf037c01992628cfb4b94a13848e8ceb0cfc2a6466988361ef232ec41b152519560a087bc8c97466c27845a18b421a4a13fc2a1089e1a4434985b510b50716185827f03891916556807d14c5184e7da90d508e24392303c4b5274917ae2388fd88b9314c467b45b780fa109c2d58bca8b63202c4388674899f1b0c80643cd8852108c66940fb8512029c05d83a701f60f343c184cf29cd0d76354835c8b4b0c2c0e244d7867e13ec26b45739b9220422b0c3a706b6101c41888110791153603e8534847712dc11d453b8176452c3c180a7296512265528489231d14d625f85c928e9135e1ad888289ab45443c384ad80f2510a246c4bf00f2107c90a435f99be1cf466e435d86ba0d7c41b4489954a1d143a58ad8885f1d2c5ad43c382820c3c437430996ee0c221dad4950e52452a1d8cbad0e7a2eba1cbcc8516650e2626a917105510d8610183b4855310641544349884a10ac669432b89fe0584244431f9fae3bac0788e44861b2d849c88bde861309dc9be8c8885e7086c55042a597320c6c643418f82c212340c7421b8436291213bc6cb04ed0a6e18c8ae084ef4e2c5bc426f86260c32136c31106262dfa05fc4250bca02fa11dc4fb1291086e18c8a82843303bc07a8e08841f03cc7664183830638d20cece0f1c3e086c70841839c4e078c71240bda1c23012033c0671dae03cc7cf406781da03947aa406580ca3c640768eca80cb03940798f78806f108454a4035806a00dc12a8035006e09844d28035006e060c135826f00ce02f4217806525224a9a032c0651f621f5c64b40bd80ce060c01a803700ca1f5c05e418380ce00dc01a8261134a160c135826f00ca06cca3893b50aa21bec10c905718562f6c349819d24ea3a0474f8183041d06766158261134a09ac1378109089e06741068fed1faa07c41078e9e843300dc01a82610c95083e74d8e171ce63a5404987290bd5080627b8f2083d70d340de40af815e0e220c1c6251d0104062a18534811351e4494405d82d20bca01bc101006a095c0d9805d2062017c0c181eb1856019c3438253011200dc0468085099601140248399095a05e472381a683d70404033805d006a095c8188089006e06cc0f586870bfe18142f98a75052a023426583990b4a47aa0f5c101006a017412b9031011200dc0d98067054a184430685fb0a7a07ac10084cb23d61b8c2d286bd18bd080601b808d00b907ae0d98257206214f41a4405d806a040412b824b04a6022401b806703d61a1c14f894f027a49dc9c1820f22fa0e741008af5182602bc558805d005d083e4a788ad265e0864443917503de0de43948f6d155e0fa48cf8ac4840317fc0e7804b1a8507ae01a810104ae094c01b80670d5e30ac167894f0a760a92080c067006a00dc044810103d640c4136805f192e26942e9808d0476083c3498447037a021402284cb04be101403785df03ba150c8dc861b04021a9463886c318de13ec0bc81a71c8e04fc13b829b279612e40ac87950f3a0c7c145830921750c7e68086e70e250a6e063828b1ba62d5418890ba84ef2bd432a8fb884db083c01a8089020230ac11dc1eb00be1abc368825f187a2692107c035006e040402f8085008a350a0f5c05f1b390406080820f011200d48a1826d047607ac4d2825f20ad08ee044820f0202450c1368693006e00d4033823b1c762ff211dd14327062bd411d813d033a45f413f84471d024834609423b8582182411d85ed04ee0bac004818109b6469a136c693206200dc01a81b300ce181430388c5270607ac8be86bf001225548d34101841e00dc14d8100841f022401b80350366019c2e685a104da0d8433c863b041e1a849c181eb0b060b042af853d063e0e5c57a832b0c1214448be948c865706f492d856106560f0a1cbc5830ae50d8601a826300ce173401b9143134a160c1b082ce869b4444609429ba4c20e5a080c03722860bc2044c089006e1704046806701121a1434186a1006a06cc33b90312a2600dc8178067011219dc8188577053600d2044c0670aee00d42ce80370366170c265810104ae40c415292890bf644fc29e873708d60222080c067006a16742bb85c3006e06cc1a690311b420404167434d8b3a15dc2e184cb036617344fe936706c209b41a688570a7a238c8ff4397a2860b3a14dc1b30be60e5a044c4d700d100de04482a1006d07e62688ce4806f02240fc9031006a06cc0338037118a0a6c1d8882904be26940e78011008e077495e85358a9a)) (q (ReplayFast.packedGroup 6 0x503a09dc965027a2d4467f8a071aaa261c095813b1ac2119425c8a7f25aa0c4436681430f261f8c8b082d10e82349c1538d6d0d7e4f4435984cb131318343e7498782c6060206dc16328f2281c06f80db026a218a4c1c51318552606392878d185525e667f8741252e35b24b8c725185525a6188928492cb33fc4b28d6d05fa00d24b2d29719fe331c17b80348f4f0c2c3d3879a92bb52d409e495986720c220d5d0691d2a43ac87781ab21e1185e8f1861684573b9c1158ef0906320c411482111c21254e5158aed00f62c6a41cd427177520c6709821d1ce1184e4188613045208ac7a78f5b08e23b7a41bcc59106e4fc45ff82131f5e11c484d46138c2608d44724617901a185a41bc83710722392418d3f117fe08b47de90fb08e2443a00cc0191061207e00c881e8f9f00643e741c98032072213fc01904fd0ac600c82b08ce70064339473180321cc24a8c01923d5231600c88c4929f006483a494d803236924a4c019262d0e8e00c83a2928700647db494180323a8249dc0191b4124de00c8e0c924b00646e041f5803207d2490c01912b1216e00c885a922f006461a453d803214f2415c0191055243600c926490cb00644324829803220a2481c01915fd23fe00c91e4838300640e048fb803225320a4c019029123de00c8c7691eb0064a8948ef80322aca065c019019523ae00c8aa691c70064a6e48df80324922426c0191099236600c92048d73006435c48d3803237ca091c019024505c600c8170919b006490048b580324a0a452c01923d91c8e00c872290a300644284137803204da155c0190555226600c8e1c90c70064431489780324502441c019227d157e00c855e805b0064016487190e2415410b90b490e308c410f901e8aaf388c2ab8231046a3bfa41ec5430a8a082c00d81dc891f091c128848e8ec70dc42e146cba90a3364677841119fd1656a5494e51535157600c8ac90c2a15642e68da08ab7408c1178f1e8aaf41441178f528aa320f46f64549a1223c6c114909e88d31bf4a40443d96d604f221ac687048d0ede0da81b1284a26221d9c6f729010e6e0a0914522d90cee874813c8673141c0d192f6866f4fd409e40fd89ba4bfa019c019036a4ae2015c22f203d009e20d925c80431414a1e40198aae156c2ae85510a92008400c802726ee28243a3874d1432251c50a4027803200844774019876e0062010c3390066219c00cc0fd086a00ac19d8027073626a407e89fb1392006401080870066156c2ae8549066e0ecc5088a8921261bf481886af1306065c17c8e42866f03f44fd80270736272401589dd083e0cec03c80190042021c19b8549141a245c4b4833f1d5e29740e7888302790ece1cd80270e8226a21cdc0fd066200ca015c02701fa00cc19888cc804f009c3828c23004e13e407e833b0ab615742a488992126101481886af016a0c1c293884122de45b43a6843c804f03f4019839b004e237ca7588d8804f03f41cd8469067612f400c855b0056157401385490042165451089e121260ecc81886af108202d4183916f22da1b2c9f2459581fa0e6c234852513f600cc19b80190056009c010934529d628144ea89e518a204ac6a1446980660cdc19c8951253e28821cdc747073603f421ec6cb12190e6e19d84bd01fa1d1c45a89b5278226641d9884122de490c4b48970867703f401988eb066223dc19d88ff29d6238a19dc8eb006603f46d583318a0e545207ec0fd11d623ec4fc80fd11d623ec4a38745120503f6015802110e2141c49288710992222407e8337006621c4452839b066222d44ca89bd00f210ac002843306761cf44da433b921a0cdc019839b132a26f49a28969269625c418c89e8866303f443888a506621d1446f4331866e00cc1cd89d906621d144ea4331828200cc28f833b08d21d14748879322de1fd44c8939d13b503f619b803310e222941cd8595041a0cc44d6889711a6273403c893b243a0a2c202843313be2da450c88f5067e2f5c43e8e8506fa068c097812d087a1e8c3c389211cee490c07f80fd012607dc05c8762924b1b448b18b0b0346053247ac7411281229600c8021010921c65828bc514122294211842913be21c44e648a5960a28244d688a50e9a2502452cb05141226b4950884122de23d450a8969130e1fd449093c3114923d65828a090e9a26b2438c033066e0cec28892d68b2b155c2a488710c2a185c2ca89471b5a155c2a488710c2a185c2ca8969027a156c2ae8551006a0bdc61948e38e8e240a452c747143121c600c8549039e21c2441c0270cfa1a1c438487b865a00d2438c13d048e10f4247459580660cdc19d8c98886b00cc21a863d18c50fb68e783ec810705a404193cc866b41f475681e922390166a9680590b2a0cd2209c4190826336a437c6510cae4462396d08503c23afa335c65f0cd644ca2f7d0651d6e17bc58041f98e5a07e242bc21f1ed1213e4278ec9046a3dc2427c231045e3b5241ec83d046208bc778483d9dc208d47e4483984223b642388f16906f08a410e8fad08e2423241acee71dd2088c77046ff8dfe0e7a419cfd1264220f221ec251049e40c205ec0bd14c910de26d946681930324019843d18c50eb61d684368dcf1b9c5518aa9156a2b3a418c4e709c24b748f6481fa3da4c3a373c9430dcd203ea01916c8ff701dca6746e78dce) (ReplayFast.packedGroup 6 0x9bc47842d18e8247a41688ae711c22982168c4d51cd2135416891e91232298226ac2d10e8247a423f8bb285a3243c25f87410a0e3af43cf91e9134211bc1688a511752290c03c841f09f60cc45d683a707de08eca3a80a7100e202414f91cf0fde023493583c91d0a187c2ef8c410d190b4648785070f3e47a4587889f050a244c20f833f014e0b448d684d4922726844898a60921f1d042838ebd23d22e844878a6094e723fc452871e87df0fbc073823a913f227c530c4c90e45297e481829f0391297626e8c64947f078c7324a0994123a1251bc06d00590fce1f9879105452886086808c8b4316742d04a1986e60de473b82171ca928165f48b61055a2fb24f4c2fd15b11e9e36283df07ba1e9c27694788f17456c571478196da1c2c3c5442d80b600ca077c42d01de3b1c07a8f5e81df03bca7b4219a2be1e0484a420f80f634f207bc0f7000a083c10c8e2a83fb10fc31e8a0513d103de0fe80f6942b48840c04a13827204d40164a1197d2107c5f54a0d84464132504c2231ca9281e111904a906b281c41a82292311281e41a8fd5045e3f02502c63d087e141c502947909da46f2502c0dd036a27f4283886293fb04d409c803288e33fd47d284711ff127ee83d904903c23aa24fcc2b3059127c64b287b493d310041ff8499255d07fe2e5809503fd003602a800d28f527960b882f48433313c10c49e19fd63bb41178fc493bf0aa43c1916f239e48ca4eec7491731276ea5b8c2a93b342cc78c83c72159241e0f3890685df0dcc01e856707820bba4eac8c715260cfc54a4999a6664d1c5e8427184e22bd2348cc870d22320a107c0ef01d2384a0fec0ed133103de0fe80f7041d274620e8cd887ef147c1fb49cd87ae310a4e4c10f034d26f64298c70908f011483393328e27393480f901b06ee304a32ec109034d10c62658458885b3f6c77680e71ec510666f784230cb900de20a80370b29105620a8a9b084a016220ac42308422a7201bc419082a10c401b8ce6882b10543898a9c883301646728431082903460688846882b10546778419153510562168415152d26d63a5805892a317cc4a849b18ba6185226bd26b09ae207438491be8fb712d462d89f08a7f0e9c3ed85df0a7d26b6094802c91ef4d0c47b49a98dee01724cccc4f03fa039479449958bb2082a4a0c5830c2105be105816f12811fc622685030fe123e62c181728fef14f437147f187be0f742c183af0c211e9e2c181cf1db505ae16082b502d51c863fb86148c37186c28387208c37186c390c72100b1186e3d38a7d15c9185e59787a715ca185c5ac861b16ae0be46488b1e8f4f186c59787a71b2601623d3c7a722e628da3d3c61b16ae185c5ac8b2f296e2c7c17c830b14fe494c8b787f1065e2cbc1458af68e43186c6c98b2e8c37185c4a38b588c2f321494b8725190a144c30b8ae5165e23e458f874700b20d1c26484c1169629fc0a392530f421afc2d9871d0e362bdc14587a705ee260ca65813d168204ac9698b388c2f2cbc3a3805903462cbc3a0832716ad142e36786d3114a186c390413d8a1604f2106c20d0c2d20e61068838907b083441e4173841a05ca2aec20d0ab919f6106867c8297052c09e46098c1204f2080c20d020126461068ac8872308341c84875841a21d242ac20d10a90276106809c8f6f1edc09e4859841a21621d1c20d0745245648a813c8487090c09e4937926e04f2492c925027926261068ef4930f374409e4983aa1604f20fac1f5027926061068c2492ff08348c14533841a14ca4bcc20d12fd25c6106901692cb0834a134903920604f247bc20d248d11061068440911b23dc09e4883988e04f243fc20d29dd0a8e151813c903f08348ea481ba8ae04f2408c20d28551ae635c813c8fcb08349cd47cf9b6204f2362c20d22f91af6106881a8d67454c09e461b910604f22fec5fd027917ee2fd813c847b08f409e4237846e04f211cc2390279080e101813c839f08340e745f78bee04f214fc29f02790a7614e813c8c33083430c4615841a186a105c20d0415183e307813c8c1b183409e46038c0604f2308c20d0c291466308813c8a171bcc38a89888983222c28084c117861af49a2850b0a32217438d804d0dea0f5494087cf10fd14e640f813c8a3339843628e6e868f01641a3917323d2293a1a3c34722e62b5a1a3d173153a12241a393d10c2204f4a848a37151a07145304347864e487454e8313146e061455b8347158210e45558361118e50cc19f9509064a2984903807d1d450d8635e93451cc21d5a1a3cab7243a1324467850707ce0e9c22e8361118e1af41a3850b10ba1c6c3e786f510fd0d861898a3708ca13ec188950915190c4637587d08393072409e414f880e0cfc27d846504760f2c408881522c214e40a792d285a3403c89a93c6854f2d5c03c8d2c827707bc8544059854e01646b7813b12ca04f4503932911be07d2153c0591ade4a5409dcd6d19fe036c02c8d6f12ca04f49fa8cc681b70be401a40598e4a30ac5a88cff12f2331c02c8bb70fea11fc6b084b90f461ebc35f8a7f25aa04aca6540598e4a260c4c08acf02c62d4428c8965027a33fc503947901b604ec1f3836114fe250418886cd02860c746638971054e22343d787e51d220b4c69392131ac2119425c805910090a9e37586cd0e56187c7fe86bf12aa))) (q (q (ReplayFast.packedGroup 6 0x135430d8b1b15be2c744a989de855b0ab45468a8514ae0d8454342ad905a0ab45c28b5f06c22e22416ccbf0e9632f2156c2ad229602ec5f08783140120964128b8319462a0c58c8957193d20963c585a5104a28b44038a58904b20944038a04904b2c9457089df1651201e0a8879322de4ebc5c683611721169654e8b970c362fcc5638cf88aa7541c1b788e3138600a4a8385bf0b720dbc0e0893b04ce1324436880d1a6608521b7c029099206c40da836f101a16942a9471980ee0e222d2c6bf10d90dbe8f48719036a06c401484c906de4c8c2a9cd33048d0dfe17c85a486df132442f871900520dbc2a9874b13ea235449188fd06fe273a2a9c8b1133a242c474895713250dbe30d88cf123e27bc4ab89ca80531b44264945d0a0e222490e8ebd100e007c2a9802906de0edc340925f029a18a2403d21d0da223bc9f595070ef30b1490b47539966437c547472786461d2c5208a4f0a0e51744d08ebd149629244518a4709aa050c19f854d1479135e21f8ad889ab28b426a8a39146a10fc51d94b7145628b426488891446058426a8a390dd211fc4638a2918721e8426b861b28ba26845188c5b145d135e5168d9909ab10fc4a38a3a887f1c940a382cf03ce1d1c3a08ad1006a4a5c545826b85ee2c3a0f3c8b10e4a051c57a82cf0d7e1b1c53a871b12aa296430285f3152a14f49058419011a1e2c4ea94331d5e116c34186870cf21b8c7588e851d6a12640f387290806399c1358ea2828f1c94292814709120d1c3a288b10982231c35f950910ba29ec5418317145a12e48f48a4502c220940959216828f11fc90e88c7001e1d4c54f89a1152a10fc2288a971526275426b872709aa051c8f48a448eaf13fc5b844d5896e119427f916109aa209c5b74147828e29ea3a9c00f13422a5445788b10c9a149441587050c5e478c4038a750ea6101421f8a930d4a231c4ea889111262a5c25b86b724fe11943bc8827105a473c8b48fd324d651d402980910e4e00c43ac80c1028a4582364c6c90ead22162ec868c90572274459882b0e9a235a415c8b31142230444e8895114e1d3c4689261117a20ac30f88bb110a22da453c8a711652286459889d114e228446b94eb0e9e2342453c8dd0e8e2272450c74d113b22cc45088d7113a23444a3874511b9228644e88d10e9622ca44ec8cb0a0e0ccc4d083311d7a47a445d889d118222dc45081410a9a229a236c24f08d90a2e4a7828b051e33e24a7cbef0522304248ec03f123a36441088d8c923b08741098de092330b049a048ff807e309c10b8d8491e323fc80c822f11e123b647687fc9227098c429490fa42e144ca27818109d225fa2a4c549043a084c86048ff910e087447848179e36205c79c48f1910e3c5410b8efa86430c844b28099048123b66c682231b09239685f822f205523861118efc86cb42741b290be8ab745d42ad821d042e3c1245fce59042e39ea45cc2fb1505226e8248f47045e43c2332c6650cb2226a456c37906ea3d3210fce6d1cc6087c72f436b9fee08d477540dd86d603741fe44a38946073a455cfc71dde08bc7f647c5a47e0212251c04b02f1127e43f84f088db128c24f846d146d18763e2861c826704cc455821f04624072455d0b3042e414244fce4d043e396a42bc8571ef521c62c1804b039d00ae456802b043a21c244dcf59221a08bc82c4871842e3c02427c8711ac510d621a89a49043174c2c18614902f0844795402b80563c6a119c84f04650a0614088e49013087c80247fb844640623e2c7c5043e085c82447c5a03208c48554785a66e0a0435d8ef703de384a35dc22f1ed6039472745a18d7617742da86370b421a8235dc6b10d7629cc62e8f068ed3317434645dd8e3a177438d476780b628523b0c1a1260d1cc63c1928f0f0918e60b18a6c87f72a24275863921021cc41fd4737951213ac31c8443291e4204398c04107951b4e22a87c4875f0ebc2af414f897e053a350c6d3137d1a7607187fa8ae710ac39b441188221da22b0c1430fb9145e0219460836f06dc34e855e89ab145c2b044858a8e253a1f7c40d2329063e18c818e87971cc44a4436188221a821add45124b617a2168c40d067e0fbc07880eb0ae60f2a043c82d123a20b440b8827239e0cfc27d944d01ca3f4a00bc82122d9003e168835b02821d042838ebd0f3e2684198800f002e2ae45618aad08fe518c2a68a62802f003c264879f1342005c45c8722802f26843cf85071d7a0b441ad83310992003c1b088c7002e119418984fb074e0c4494b88ab0e45005e45f8722801f141c264833106b60b4418987411d7a2684007801706c2075404389d70e45021e25c80bb073601e403b8bf8802f344c4ab8d38801f0cc4168835b06261d0424284d5097e01e41cd80b9016e005c4f989f700f212fc0a0847f1aa2021c647815915ba1e4c3ca812f025a1f8c2d9800f12d21adc3b08766810f3904606401780f20cc42838ebd0f3e26841b0943314c2007c00b83b312f6279c0438b0f05ee48da403c4c910ba1c6c8dc85dd8de623fa26ac4c90662141c75e8d1d13821c8a242c50723861014168835b02820c4c51393fd229609bc242879329762c3c3a085071d7a300a1adc2d106261d042838ebd0f3e268426a8a3916862cec1988b4706b62c542ee44d5961e0cc416883130f3e268453088ed1136) (ReplayFast.packedGroup 6 0x28407e803504e20ebc35f94c912aa4f442f98723122e1a1c265863503f10ebe14f8bf505f60ebc5ef4271853e0bdc17e827117ca0ebea5b8c7084e31afc4a38bc917c503f6498803505ee0bf449783b312790286150829f08fe128c01a80a1027203f4342868704e2007c0d981b50ab202142f783db06aa0ebc30a8511053e129c59f8bfc875f4a5ca64897705ee10644cb427181fa1a1c33d8685014204d409c84a3006a11fc6c182a1053e09c41d783db06aa14842a982c5094e4a5c28994c90bba1c7449081f90d420bdc1948253055a394a2a9d2771299148623f813907b60d54391807f0da2129e389821d265e383c4568c1287b7132c1d084ab00fd0ebe996808d010a132c43b8399282617d447f873884e31a1c33d86850542093c2e984a7212a14f4099808d02ef132c03f4133849619142f78e6b06521ca4681949f154103f605084a3006a0a840bb867f0d1217040468133036a03f2099d3d105420a7c44f8599026503f605082b7058a04e4251803502ee170423f95050b6a1a24138851101fa0f6c93983ae84e3128c01a80a102ee19fc47a82a10b82023434493d105420a7c2a88557048e069c2b181bd049a093c984832904e105de0bb87a7033a1a2a0bbd3d10272360c150829f011a0214265801f058a30dc37184a10d9e14f42a8824702ee05d4104864a8143128c290819d006a1e9c23f82a11a861fcc18383290d5e2bd42cc80051cba154c050419d84ae19fc0ce47f38f4e0a8414f85630d0a19ec32288f104a6096473587f31c9a087470747f38bde00ac6cb81e91f5240147b380ed00a60254702882b118e13543eb886a8c8b093412584288ac71e9c1508133036a0944126824f0ac642048228e531ede170460980ed0c3b01f426a413385420a7c099889f0c3a096412d88570d1603b42e084d50f160bf432247a785420a7c34386810d124f442b1884f113e07a42cc861d04a620241464599860e0ca435780c700ee2bd22b1c1b5049a092c414828d1cd610a438683290b8910a621490468a43158c15084a3006a0a7c2cc82a1011a0a7c3438447242e350c1238bfd037a093433583290dfa148457a45998922350c2ab932f0a2226c22b1c2a1011a170426584a3006a0a7c20285990732375c0bc92170922350c25581a717fa137c28886e3057254340de827105ee0bf43f985631991166615080490b32124239cc53d247d128e14f8855039e128c0258035053e1de490b8bfd05421ce43d382b5034e350c37e81632a1a0bdc3f980a719711fce8168ad08f4f0a7c3bc921705421e9a39cc29f0ef2485c15087390f4f0bf417d8797856a069c0b1950d163231cc5418ca7118632823bcc6c50a2206043d3868729311ce690b829f0d8a0a840d384911a86058c28886fd05ee0ad4161950d164231e46648a8f00ee230c7058e1b1c421a6470a46fd99d2340454f8c8711862cc221dc24f048d10a680581e91ca5041e1508bf114b2105c214810717da10ec5f446d7934200d2338c30921150dae1b58fe68cd7226c335823504623bea335d0332069192e35e864a8c83144424846298a22529a2f3ca1114b11696922883883f307e42b245718026073a2b2c08d0f1600122b1c0a708463bfa2a9c429082e108c6098ddf087606f2290c0a70bce3c0a1f1d4fb06ff10a4a574107820e2fc2110c43f1541087e0748f5c833b214c14f867b04a2213c0ce81ef03c6087a0cec28d06fe07a4726822103390dfe80282211de5072e31d81cb048d0cbe64981ef03c6398a146d01120aa07a472d41578ace15942b19126805300a40ab82c5242e270a014c029051a17a2180c5710cde19aa156c3e312a500a6014828d12fa1324368934302ae19043bc925e851b0b0c0ab424589aa05040a18a4080531324368934302ae00a435f855c838323b43fe8229045e36d20abd1730382154ca83832f0382154ca8380290dae13743978307099214ac20286fd09de139c18081c10aa6541c2d4886d00521484191837f1a6619c4991934125ba04ac090813f00c609146518b191506055c64f4245811a0ab41228a8d051a295a122c32d04890dfe046837f0b4a0f8c3c08ccd280e1e5a2d2c08d0f1618a2180c1c10aa6541c180832f805246cc92f887923a6099c113430189921374295840522c613bc27382d50382154ca8385a910da00a429086d7060e1ce469983d50ce24c8c73792dd027e06549a0812b0242018c180878b0b4a209419784d5051e2bba197c80717da29640ab8be886030c1c264852b080a154c04681c12a0e16a443680290da21fcc1809143065a0cba3f9c61b144a20b239cc1c10e4f38ec2f446d78d5e21e48e985e88c531e0465543e396c6437ca63437f9642254c3c041c1899200a4a8389c309ba14ac2a984eb038215ec2be86d126860f8c22e86490e720dbe1268246860321b41bf41c1aa0e09f42a985a910da0dbc01486d1099207042e1830704b20c0436b859b0646137427786290a1214ac09f840508ba11fc9a0812b104a0ab4416832f06ff231c25c81550f2645bc3cd872714a10cbe1bf88931d221e4c3d7916f0fe61e6c19782f91759224e5fd8b9d1c82345a1bfc15706fe05443c9924d173e1d2c5d0437f95b601dc1bf8c0282af01e40ab482d89aa186c449874b167620b45a348938e962b9a416c9df0e9601ec57c42ad855a)) (q (ReplayFast.packedGroup 6 0x2784455813b07c60dc40c98ec71dc61ab47704193845e087a09dc2a1087e1abc550413381fa0a840ff829e81fb47ec004409d853e04ec04e82410011027614f813302761a1c33d82a10306069c01a89e11066174c04e80fd254a00220c1c3ff034e10da09dc24f006a047412c88f082670a7c0ce8246823b0ca401a41078d0e072a004c00923d20472004c03502760024150829f020e1a1c3008bcf011a04cc0de8c13041e2bd421f89e882670a8413885e70ac9041e0c18107001216ec08e86c10266162a0c1c0090a9615142a1849d095e16ec0b5c8510dc504ce099831d0876488a099c11d0012151c2a2829f02d60acc099804d059105ae011820b048d04ce0b180090a960dbc48641078266002408e8163020e09640c9854b02d607344864107801204742be8587020e37647234107823a04cc004813b04b60c74a16803500120734291818302d6041a0c1c29f05821de2083c29f054204ec083840505821244279818303320bec37e8bf483331e5c5ef418382760a8414f82f705fa09c463c8a8f16424a1c6644107801215f4085829f0d8a04ec2a582a1212a041c26594b9073212ac3e24107811a041c0fc802f05ee0bf43a94133801204742be85871bb2066c12c8198823b0a7c1508009030604cc2c1811d034e0dac0bc8309057649b2099c11d03060024150829f0266180433583090a22069c9884133823a0a8414f813303ff069c2a84133853e0a84004813b023a1a1434381e90496093c2bf867b03062f3c02081a7011a100445589c503f231c4194826f026507a60d3883283cf0a94684411da43a1a24343818300120a7c0f381e90582152c2a28507039a218c989801b041604720f4c4511342162c283847f02b619ac989830883cf00242a585450a8621420c1c18303560934123824d00121b042dd818309921b8c2558259095e094c150825b0d161144046806d056a0c942a581cd1c7627920c1c0090d820c9416a825b04b20934150829f034e3b940c18b09159640047b2900305820ad40ff8fa709ca3f920c1c24d00120a7c2c18832829f0bac0c0413b8d8e002208ec3250ce1041e07e83e311722a7a07ec2f705fa2a3c65f84171991002e0f4900480130a8414f8d83001603f409d8107006a047400486850b8202341d74009853e08c410b81b9001219ec12b884f03c6417a004c29f045e085c150818304aa00240a7821d0d0e10041d0878b0aca39fc71483e903cd053e150829f011a053c02f84cb0d0e0d040424183837200ac0f18f08823b06e4150829f036a0944127824b023a1a1434385d30a7a05543c5808d0aca060c73583e903ce528ca2483f10c29079e1f18a9682ab132c197411d84960934128829f045e08c40dc82a127a204746ba81e31e1d047635785c10dba1e2c0468ec30f0217144fd4107827603f45ec8931020e079c5fa82a114b22fc414f8aef09f212f40a1852725be06ec421884517d201bc3f785b30f5e132c2e092c702aa2fb4095844b17d6111c08e839d07422fbc19e84ab242252820f3c2a10d7e4f442f986870a7a482c2b2413b81fa04ec13880348277002c14f813b0d0e4f1409d868701fa002c0dc829f033b093401a83290cd504ee00581b91b060a7c0f38231048a067409d868b075e0934125832913f50ebe11882170372259c73e91c103c2417a09dc29f042e1a141d783290766094c09d8e7487670ecc82e81e11cf50ece0f781e31cbd0ebe126824b06520d2e137907903c23a9a137c1ef147d091614f8231042e0a8404684cb0b82091433d826f036a092c2e9853d065f1b8ca0a885084df08bc10b81b900560ca40f18f1504a63c22122c68b04a2096c19490aa843b08c410e824b0e5a07bc0f18e6c843b08c410b81b9109e07bc73e41e781fa00d20a7c24b278903f6005829f029e03f417e81e7243a06e4150829f0d0e1a24228808d12ea092c48d81ef109d079e14f80fd05fa00a4150827d243a11448f4800f16ca29946028bdd07862bea0a7c2a1053e053c00581ab03720a8414f81e7278a0944125821d011a11448ef421d865e35d4344921c83cf1324150829f042e08c4912878b011a39f499f824b0d12028673681e31d7d002e150829f014226840f3800b048a489410e86c510aa05ec3c582c303561e0454f8ce9014e244470d421d853e0a84137922503ce26841a58235043a1e2c0468e5b136239321a5c2a1244a1e2c0468e0e84df079c26489a104de2a7c6748b31014e01dc1d7834b08a24cfa1d7c8551c2d09be137922506971e2c0468e5084df1b1442a826f0f160b0c0d5878084df1144a5c424580160284150829f01fa0bf40078029134211fc90e833123d21a1c228826f118e13545628245155e19d455d426f946634545a28bab12ae34ea07ec1e700522684150829f001e353c56c8c9d066247a46af8bc1061e09ba005c0a105420a7c07e800a83cf18bc34393d0829f00a44d08bd914b22fdc5f586cd014e26845f5847f243a0cc45778bef08a22fb40a78be881fb03f40d5c687243903f601489a127a203f400781e717ea2fac385870d014e3d6c1618f0281fb2fdc17e8c1e8017028414f800b243a1a1c3408689207a091c81f903b069609343949034801713240148d830d8a042c42a81cf00220054025921d0d0e1a2428391e926260c94184814d001606aa050c29f0542) (q (ReplayFast.packedGroup 6 0x30602484611acd02ce230821d1e7600e4072907104aa3e3a054c02914c900e600088f301263cea000c0011fdd000e0548003007a0ee49a890fa800302cc7c78461007208740248f3b046e428400080c12205000661087cd0eea02441f480e901520004a7940c188c200e4060821d01663e3c0248237214230843e491811e7602349588371071e442487d803d0ace047e2208342818300e40248051018208dc85040c1807202cc7c780511d3a3cec61087cd0eea1b6a028c461043900e602480c11d3a011c0598f8f21863cec073846103860b0415a8fbd21ce047c0d7803901ce20ac04891c70ee61d6c028808483870b0c23082c10d8a184c80988c6818302cc7c790c31e76039c10a804900a607c40f28031221241c42be859d04be0b0406081cf00224ed2060cfbd01663e3c79d8091009206c430f8c4d0f5a157c15a90f108c220ac87381af023e1d643bd80c1030a04ec34d884a8167070c74e80b32186105c10a40b383861184024821d1d3a0954838805501663cec1278259214243c42e5809303f61f243ae81d905960ad487341c38092030e2308c948167164c12a9070809302cc861843b009102ce13e85e8810309c413c40499f1e40f479d85e9048e012406181c31d3a1a2402980e500760244230824b20e2078424f937107ce1efc3b6808106e211741dc80b28387030c23083950119030e12385e9207a442406181e30945030e12385e9049640f488485691e7600ec0e1405786e211e2024c1b51f1e3cec30f910301d20fa424e8e9d00ae442432982ef009243ea055c21914b501260248461043200245604057893a3a747c78f3b220603a41f4803b0122092c838805701861dec3b8839321f60f04055439388520e4a24ecf8f22063cec0748091220612740f084a2893b3e3c24e84a3849641c224fc05712bd127602b896088c33fbc14bc1a50069001e8d28297000e4662220c2c305822b348874429911600d2211c457006910663cf8034882f079490f40fd811a03f474e4413904226843b2419983324c7a206ce4f045e384a1f8c2c707cb070438a84a9134a1c5c8e6897e8333066411182291dfd0f8e0df8c568423409c10887fa875f1c6c15283af242e0b041edc36f0bd10ebe38d8c2b0da20a943998267042a1c6c4e18c2a874310942118058818f031c6ea8b5486d7374c348434b910a08521a0cf9d17810cf603c8388865f14142d243158ba6184217cc1010c2a2264316873285d74f5c58042e78bde04347e642a5808230aa0efc1df208d01fe4718622808301048d984ef09ba4e3c1524041a3661be427784dd128a00a43688c9b0d5e00d417385d705e6010408e82a105f205fc0c0812b062a1d3c5a99479026a01fc24e84b305d61d844828bb8862b1b4435791b30df200a44a282e70bae0bcc27784dd02fe060409580350082326c150811d00b2185ca3c813500fe38cc24e91b50ec20baa150cd8b1b3501068d984ef09ba4e3c35791b30df200a44a282a105ce175c17984ef09ba1b44020817f030251e409a807f093a0a74175c90d034d010635791b30df200a44a282e70bae0bcc27784eb09ba06044d2826905d61014020832f0d950bae8d984ef09ba06040958029128a0b9c01a8c9b05d61d8423f83150e161c3c19e92570a610cf65968b9519ee05041f243159a0232ac5cc8b3119f605840a087bd062a321a175c6af054226948d984ef09ba060437c8029128a0b9c2eb82f305d6343430788b508c20cbe162862285d71abc8d986f90052251417385d705e6098c17542f38aee234a020c3fd008222d2175c029128a0b9c25d83be85cf1b4495342a18da24a9c8d986af0baa2514014894105410ace3198902854b1abc12382510bd10a8635784412366175440f862309ba186427784eb279a25e490383bf0542044c10e42a19226269214fc6bd093d09c6173849e84df430c884865b221908d62a48816845708ac7f78fdf04523bc2115c26f046a08aa137cfd5045a3ba2122cb3700ee46c20efd07903be4332120c42113a108ce9c68b5e82c74c4c0c08163160505260a4890c8463194432b9054843f00243b4421d8012381a10dc64d252e30aa107c71b027a1c720ffc14314cd07f62e7870283f323c444341e99bfe380c3278e0083970a24143822083570b2434f82b2833b0d2c214419b9e923d143278f46833323947944193882633c42158cd4830700d454d8183152a29ec11088b108fe231c26a8143032606645498c370d6a1b0490b909324bd066626a8a7b040229620c9c4d509f204ac38583e48307060c0d391fb0441060e11086d1279a13bc9f541478a0e4c4a05ec78b001e027605e80fd155e01dc59e4009813a13745fe8008813b051c1508491058202720a3c029001104ee10d93ad05e5041e37b887e81fb02f4870861c813b027428380fd049a04ec953849b020e14aa09dc09d01fa07f4125824f049a141c15091e913420a7c8e191631d7a10143438689240e19ac119814703061e2c09d80a71c1e385c1188e1e8307141c8f489a1001e0ca40c18975014e30220a3c1470442299419489748307060c75e8c2d011a438470b83291c31060e11986871da504ee67080bb171d04ce669840d19a903f604e81ab048d027614f82a101fa07a407e809d05420a7c3268251049a093c12581330d0a1a1c0c181a7006a) (ReplayFast.packedGroup 6 0xde452871c804f4a3401383a105e230ac01b80390842102420d874d292216f43ef4039806e4a3401383a105e230ac02c840b083a1d2c6ab85bd1a5100de946802707420bc461580370482102c21085bd19dd009e61582a50646276c013928d1856044402c874b02fe2ee40a085d705421e6c0b0847f0f423c7401c86b50d82034c6ab8c5b0dca3592069c6c10d6a05f461585d7038622d40698156807330ac0be8d33054a040c0d781a70072034a088c2a5060e00d427b874f022246d4293884122de4ebc09dc9db0541009e01389db1956340461582a5060e11fc2988323023f2cc46808b9902c21952013c9db02fa047c09d8026835f30ac0be8d33004e00e415240c98e5e099c4e18226804f30ac0be85d724be137427780c911c61b746229315035e38ec01341af985605f4699928d03b206bc3a7874b0be23c720ecd1210ca2448a013cc2b02fa34cc946803500b200dc3ef8531004e0cfc628904b22f6448a064cc2b0da2497c0be8d330dc61a940ec803708fe032478e41d983b2198c328912a83b344bc32b912882fb30aca5b817c832b0b9c25d417d89961264615817d032a1b9c9f185ae83871b0435a88b524be13ac1e54195899613140ad817d18561b4494682a5006a070c0ec93250b0615dc36083bf03ca06543859053225a07b40f190dd04a6420a0f2d04b223e07b40f190d104a641fa0e1c4cb098a056c0be928d006a1c340ca81c302fe1b841df8d89223e198c02c82010fbd070e26584c502b605f494680350e1a06547fd84b3006e070c2e441d9899613140ad817d251a00d489081950e161b7c8984195898a132c4888f1d067e06520add25b24f60d3c0ad83510592151c55e41c3854a0c1c33185e11a0232ac5988cdd25422104422916f10164ebc1c08b9900f2068417841afa3761d24488417d97a605f406941959a521d3c3ef417f9b262d4a0becc2b0996192422c40d398560a9492f817d093210c4069850882fb30ac92f8d3309de1374393811302fd055e61582a50bae117c231815724be0d8c26e84ef00fe29c4284413b985634cc15285d7006e04ec22f846306c6055c92f88e30a120964180415798561b4415285d70c7e190c42886e30b7e040c2af81a7032a11ac1fb413b985634cc152813b247a1c9c92f413b9856044c09d856d24bd04ee12d82a4823f30ac152832318560a9423f85c908ca00d401b8749194e0bec6998b2d0e1a1c2c38787070da20c1c9468b95023e1b8c8988f5b1006449c1de87d0823f1b0435a87b6806f00dc94689db195233c41d3805909ee11fc2e484650c3600d46828707054a0c1c61583230fa22e5a064c0592936485a01bc05918564a342eb811f24be1374277847f28f2172401b9217025604d462880c919b500de01a8c2b023e11fc2e4925f09de13ac26e8d050e160a9401b940f00b2065ca4d817c823f192461541118c2e1d246c98b3082070ebc08185d70dc234cc2bb93cd0d5213bc7ab925e82071b44311900d1b120efc01a810300b2186c29884f5028604443ef874d0402103c96f8ad5251a524484b9268822313d46828cdb0e161584a2d8fff0f2a0dcca744103877e318408185c902221d2427a8cdd161a2cc2088c03519b234042d5870b1ffd040e43d874b0e9e2d4c694814300fa16ac1b08fdd1c92355c0468111020610dc1fe40fd9cb6194472e40f582e226b2061c3f1289d0306754870d1d2902ce2788715131102ae7cd86571f2d02a64a087650b9e17444a5891d09e101264d2894712ba087431c804902d231a4a274053a20242c410b904e80a30c34434823280930c2419281f880631a0c871400d8df21b52003c0290a0e3af426a91e9134208840078aaf1576294c0a0847f0662231c562833f0a9a2992001c5c703ad0006000910d001a18ec001800d000e00d2006c461001a00d40148003009243c409d8525068e000488680510396430c128803080a3118400680350052000c02490f1027605a4359848880930004886803984b648f2006c00d006900c64d48488800f1184110800f0a0e3af407e8aae8007000c86180071f1e039c79d400d83463fba003c001221a2064001c001221a000c0288f3b0002443423080e901ca440c74e8007046e476c850910904b602341618371071e055c87d803d023e1fe48bf92d1056a0b8a003c00111ce4432001c25d1f1d00062308001015208748618003220603d479d40018006440c02484611e76014c00080f3192a3a72000c04900023a74023805308c249f2000cf3b0006440c0008049006202ac838803921861984006800706e20dd41dc918721f500e6024823700724282055c0530156095486140ab80a609f406040539e76000c88180010092187c2308f8f01220fa407480ab1d3a014ca7990a1046e430c33091d70efe47ca055c1b1008e02aa001c0031d3a02cc86192670151030613082148153000423080a90069000e05982150166430c000804901823cec0d790710b26030c7c7936b01ce02443dc8771000506be0248f3b008e02cc86180010c3e1184a08924b06e20e3c884826f21f6159c9b9883b0fb21f4c1308f8e818302cc23090c312e201243f292c2816701240598051046d02ce05990a08007000c02440b38002118401a80c11d3a02cc054c43f015103060248461043a172c00080c120e2164c3f68c951f1d))))) (q (q (q (ReplayFast.packedGroup 6 0x268427786f921260aac3498321023d05de1b681db0b4d05b610189a482af002428985a0827f144c2ee40d581aa080c0b6413b889e190208fc44f034e4f32089c5f70695044649b834b0a79040ea398c3701b318cc316885081a74a9401340c9a366464418440838192020c589894701a6032c4b5896281a72dec3a38b808193020c4ad80cb16f1020e04180c91626320a064d29701062c4c01a802704d631d2041c08301921d1c94b894718f50326041929718e5020e064808305aa061418481610a4a009c3a3895b14ea3204a648723162231fc26581410cd231f2064c5250a2600d4013941d11064fb417b895b1199020e644852500ff00d41358026809323640134039a19a3a0c1bb90c8804f009c01c86c10aee0eba01cc039004e0124615855d0dba0eba013c039185601241528027006a144403f8083075e15742c18581077e03240698113191a270a069c9a5266a097c72594b70d7a401a064c039185601fc0248083075e188c1df855d0b060a9401a82f1032e087404687848107009c01c8c2b00921b042ae85110da2133c1628181242e1244276949924be11243c8848e80ff012401c8c2b0da2009c03f86c10aba51ac0bc817708f101fe01c81031855012601c8c2b054a175c013808300921444248921724be099c069860f13863d5c15a89a48093020c01c8c2b020604ac041803918560a942eb802700fe012406483670b924b6406c81111a0a34045988cdd0cda4a8492c884506ee4782064c0270072175c1528c2b0106047c03fc07f24be0b0406486230b7201fc49282b724e5012609580830092047e23f804d0072009c152879106aa183c1ed40498072009c1b38f1d25b201243a689b4809330ac152832302fe0a9418380491772241409d4049854a0c1c3a78049236a24146664111854a0c1c01385c901b234146808b3119ba109c92b92a1108a202c3d78bcb00f20bc431c8049023e32aa06cc2a5060e009c01a870f0e1611dc413882f22de15ac06c81a70f8e1b2c92b8b2d172a4ebc4ed8ca681b3009c31c82f10b2a362492b8cd903fe2cb2069c1792682485c39a925f04ce044c10a40838d821ad401c8c2b054a0b1490b87b724bd01260138083236a1d3c4ee4039804e260c4a38875004e143c01c8495092e126426584c501b20164069821b02ae269c6818b2d27a21afc2ef8897278e255413d94cb050616ac4388049053e438c04c840524f233bc31085b11a21036601c84c50996126424b849510ea009c287803527a21afc94b93c712aa044413d81a1112e532c4388049053e04fc32380d8827f1b2c45492a1108a1ebc40588430b6621048b78157004e04ac09c92db0ebe18e409f8d070c3632a49218b96827f1d0c2db8b32807300d494b817d0072044617b874f0e8e333a01cc17d006a00e459987430c2d00e601393d10c16143c35f871d02fa06842fc853d0dc6006409f8875112e166c179803902ae39a445484f504f600d403e81110d9606ea0bec03910ea009c287803500b2034c0ab89a71a0606fc9e886bf1cd22cb430585f9112e1c7467b827b190612fc03e853d09ce11942d581430d9a1b8c96e82f30b360444365849319dd044635f8955278e143c20183ad0ece018c10e94cb13fa20c201cc035022200e417b874f0e8e4a5c66740398222009c0d0850f00710446013850f00b2034c4d38039a7a21afc30585f900721fda069c03505ee1d1494b8cca804f00d401380d302fa070c02c8745099606bc17b81cb0222332a0e5c6d124c223dc99441af82fa070c02c874501a6009c28989470996283c0d741c3838605f43a3874f01a6009c01a84dd0de21bdc50b8ccf09960bdc0d741c3a6de009a0bec027128e05f4013851301a618ac27b81a103864f4435f89810e22537c01c88a518c239845e78b75080a01bc0e587430f96186a0e5c4f70f962cca0e1c17d0342034c26580270a2606ba0d0c3f9135505f6013851301a6070c0ec81e5165a33940d0841502fa0b3c02c80270396029c7348cf704f6320c25c87d483cb0764927802683b30764671802683b3034c26589a7004e144c0d381c327a21afc4c08711007222946308e610dfd070e26589a7035f1afc10740d381a605f64a3802681a7009c94b80d282b71d3c3a38d2e82af336c66f874319b1034e06986e708c60b3c13d808d02b600d2069c157004e144c06986bf278e51e438886f312aa4f44306878d24820edca65888d026a09ec0be8c61064a0c24160897d0f9e1a840ce89c904d209220bec02702ae034c1db86bf2996144c9e8860d0a161c44379888d278e49043c684e712aa06fc179859b02fa1b844cc92dd27c2045a0bec4590212100a0abc0270d7e295401a827b1442055c16786e708c6056e34e8565000a185c3a7824482af0a74069c027006a0444069811d27a21afc40889810e224f1c4528d7f04f6160c6ec8157043a2f340ad810d2481056e1928583130235fc0ce883d03f1055e0d788a481a70444013803527a21afc734815b1022260438888a51afe09ec2c18dd902ae18ac069817d035f06bc0e18853107a4ce20e1ce4b107a26920d7c08d23ea2f340838325061208420bec21d179a0c941849043045e3d020abc05919ca46ec66c8b2d04820a0c2d5807d223e434c8e28eb082234a5c01340d391520cfc11f874319bd00e62bc86dd0b72) (ReplayFast.packedGroup 6 0x11409a82c1134a10b41db80af0036250c030805f0bd2174c3dd8c4d004e180c066811901de001a066c0270d0619e413c8673064902be0198179008a04d416089a5085a1eec042808b02321154013403381be00cc05786a924d902be06d8033815e05e401982c101b100ce057856d02f204d41608139134a00cc13480cd000e0c7c08a86d10611045639d830881b702bc13280da81bf05e409c8135015e0edc06f40db82f2269415d8a5d2621036613289a4815f045453c8006813b16440f192fa80ff0e74057808280b32cc417d8b188083218428b4007800e4a5c0204007800e251c020404980520122003c43f000e2a44110807f0081001e02c843f1522135411087f50f461ebc46d8141000e010426484c1118e12e40ac86bf27a21c44532809d038a04f202cc43f23d2294a020c059023a060c020802901b61d345454059823a00a4368846902d2009c6e180d900b104760e1818280b3068402c92031256069a081c5e92842269202cc183034201043a5874d03861b4401481a701b62a2c4648059006a05a49ed81031b86213417e93cd05565014159811c830708840148182834306848f48183830601020d0c1c3005201040dd81a11922070e02087410e9a12240038ad283771d34020c4d703762944191804083771b440dd8dfb151d06ee0148ad1150206140d384d51c7e04ac0bc41af86c6020a0d0c0db1515060e0c18026832f131c04141939d1a020a0c7c18f09be13a427184ef0012064c36289a5032b05a44bf41938012063c39a85e9088e36f20c7c6c5031e002425485e903820af20c7c0090d8a00c44d2417d8b82132c35f93d10d8e46e44a8415b873a020a0a4ca6b010504ce3bb808281a7101c1d38465096e0cfc75d8756819717a42bb8195021e214a041c08301a600a4065815b029234bc0c78197134234540998cb513a6020c3dd84c906620694391817d155e122c698415b831e056c0cb41338106034c0998149019600a4697415b819606ba099c15b0266511406580831342001c0148331174634540be8c8b013a0c3c3ce4133819604cc0148b3c82b7020c8f480d28293020c06980290196020c0ad8197029254240c941498196068455781c30256020c59e81bb196a05246988bc31a4a390460241a18196056c0d081968387020c065815b032e2cf40dd8c8b061e274c326874b1a62130469284b9120a4a5c65a41bb8196056c0cb81afa3d22e8a0d0c149162634c20adc64d02b6020a0c9c74b1a6105263a580828197032c0a48083064e034a0a4c0830e82034c3a2800f1a59032e06580830292065c00795090e8a020c3a08d2c82931d1c04140cb810605240418193019606845cf4193810606bc0c9872501061d0401387470e8a05fc4e58d2d068e13046908e41180106be04181a1801e034a0c9c7451961063e041852501a505fe007861a8293068c069413381a6020a065c745010704cc01389930106335c0a48a7519b9020e0a48cdd0266065c4c984f5096a009c0418a93031e14544228b250f5e05fa041c14919ba032c041418f86fe163c1e641498292337c099873f032d0526099802723f6020e0418149254a063a0a4c13318264a5c041cc9f0266020c5498b8d032e31f492987a30f5e11fc30381491649020e5c6819319be04cc0cb89930342335c303846509ea009c91381570a26101439191cd27a21afc28a8b2509361b8433c8083061217744228141211106860998993182629d40134193971a04cc4c98035004e1b4446c873708fe33740be8707032637ec64f419399ae04cc0cb816105f61f6c1f98cd28197264c065418f804e04ce264813310be2a4a099cb2508fe335c25c81330f2605fe63e8149aa5a2fa2099c17f029204cc0148cdf02fa47a41da8b8c82ff00a40c7833102fd063e0148cdf031e1b3463e418fa3d22e34a848c9f02c205246698b250052337c92187a10a361bac4c983190662336c2608cd727d20e9425c846523962a4c1a487a9111e1e8c0a0872b100a187c32f8359080602d48ab880e829300a40a489a102ff0d7c66d4149829210cc3174149829200a466f4149a3d22e344d08cdb1f562a4c592817d0326050405d818f193e141c39e91cd19b90476297858a81ab0c74a3b831d02d2261c0a5881b09d60abca3c80d50291034e0cb8035004e034c08e817f032e00d401380d3192204768fd8747035d034e0cb8747023a1d34013803501a606840d7d22704d632d20d0c1a119662e844e782f702c211fc59d8d231c6605043de812b080a18241fd8d13081205f20d0c88305ee25cc46c40d381a605fa0cbc197195e05fc0cb94b7195d065e66c819701b634a20cbc1971a56271c024419799b21c9401a802704d6304a0bfd297182505f666a817d1a3200a468f800f0e8a346a0beccd50e9a347429289c119aa009c3a388d91a3d048628284c90c5e1afc587820f08b9047e0a18e9081133f842f58fa0806300c42278c8d0bd2176c0da86010a7a13ac90b82c5009a022442d85b52372403426589288113137427792170c72113c2ed81b50a7a13ac27084e70a9e0e8c00d8d3f08fe022409084cb110100c64d085e90c0a047c30084dd242e0b140be854f0746006c009847f03ba02144de85c1006105f60da86051342137442d81fd0b6a0ba49888dd9034e488c13482610d41047e2f48601036a)) (q (ReplayFast.packedGroup 6 0xb4018841f000e101406880c7080e13ec2328cc91a0235c46ab8bb9065234fc1d283108063020c01a876b0a7604ac352870b1a0221ec74290d1240e0222016c4b709f6106c9388380803f009c63885c1010601f4063401d804e004c0048edb042a009c00480131db6313403685e88027009c08481b5003e174c00985770d06040c30a80c50415004e08481b5004e007c2e9803110a2318400480130022376400e801b12ca21944758601005a030406d947100be03844338c71018e16045ba808300fa06f41b58143006a24cc385847f03d6080429a8d5681c3001c0d38a7881b7009c34989bd139220d2060c01f0212004c00d8965036a009c638802d0012098c134826701b5004e084801f0ba606d4013803118e22144630802d001207744de80c10d2609a413380db041611fc00991f5018a0a549aa83988183009c004802d0062042400f85d303ba26f442380c1041600cc087932c8183009c08481b5003e174c428802d059231c400488eb05ca18042c080db037a24b40828c6f000e029c1404031805a042400f8027037e002431b81010d260f441eb81c100620e42016c109003e174c0da8027001201b4158858311d614f431b817701e9007e08481b5004e00242f480c100da176413482670c6e081c070802d003e00440b74109804e002410a80270012042416186c510e224b441b8c6e8213009c00489a48183009c00485e90d1a01b410480e080db0b0c084806d004e0ac40048115038e012c02780c0822b0b04013810900da06c40e787ad0b6a002415881c9242e1212084c027001214bc2c185890b0e0b04060c92d0c2631ba036c1b1004e0024084853d01821a3410f826904ce1ad46308dd900da0ad40cf84ef0d4503064f885710f6901b601381b1021214f42678c6f018e31c4004868d0d2a087c131826904ce1ad46ec86e305820ad418491dd0996020c03e806d187a03047518e8f066a38f41a6869880db01b49038470821315542e9821e803f009c10480e1189a007c07a8011039e160c2c3868d1bb23184131847c81c306c42be80e081eb081c62682090362009c01685430a9e18dc0e7821f0d26012c09d8820805b06c442888eb05820ad46ec81cd01e9007e1038c4d041206c402388550fca150c2c3801f1bb20b040b8802d056a04a2081c57701c316d447540db804e00d413982790412313431b863d0bd223ac33c86770c022f3c25d81bd0106101c20d84d105fa355a00fc027003e313447587e50582160c34a82b513924634a2f40cda7462e62062c511031e47c2059c56100fa1e643e181f2813f284c431409ba1a20ddc86c409781b6020a047c0e30439000e001803522e6087203fd2551d3101ce2158e9900e610ac7c5407381da039479b4071873e020a001c03500e2000c0d2822a80e301c44d28073012e371404b808300e201fc11a8119011e0ddc312409780e6025c001407f80e6000c03f809788a600d203fc07300e2000c03f81091f9d01fe03880730d0626943478583235e09d2039c071134a025c6de809700fe0f640398002812f01c403f86d70006269404b87f10069025e001807f00e2026c04b808280ff01fc00184190c31026e1b29147011e0dd4312408f9e6a084c84d407f811e01fc03889a50b06000c20c89810b85023e00180730a0a00d203fc003022e01c44d28583123a252c1db807f009e027c8c3925b06f6130c34b808f016603141c28123026e026c1f140c580e226942c1809f0c3225b430a40b389ba173c4528720813f01fc03889a500060f6401a807311161e42038c0030ba601c404f80b300fe045c2c080990ffe0c544b283d3026a042c3fe40b3813e01c42e9800301c600d42928453089a020c3ff8619267a16042bf9337023221b43378346813f01c40018423022e09a434940978a1e01ce8b3803480e3000c0388297023501c600185770ba61a0c3ff844d004d000e0038481228604540c180710772000c1ea83d10dae00d4222808300e6174c13080990416025c09a8532812f046407880c480e7001c8a181150306000c038848107ae0f4436b80350a3a10cc4d28fcf00e6160c05980970322038400881ce80e7001c08a8035090201c400183d5134a05ec22282c1106e2cd2001c00722860854134800100e204542408035088a020c130807b00e6040c132809f051203c479e8f330e52000a04fd0c52176171c328884880e3001c08a9143013e000410a8269019a04e42f182851e46431405385c70ca209846a5861b02061d0403b807103ad04e60038115090200d42288029017903360039143013e085404c832f0069027e00381150306450c2408139134a12a42e98099013e082c9ce8139000e450c4d280990ba6082c08a8619006a4a940664139800e04e430c88210279060e6f080f11b2104e62c18007027204f43ff85cf006a1afc42e413d822a12043418235006a1144041918702320ddc0788f348273001c240858310b204541db933d118a00d422880bc826b06fc9ce4115a28612047408d7b1afa385c08a8225042600047288e730ba60264105813507ea208209ac3d10dae4e743b2411da87a020a08cd20d1d010456740822d1c2d040e731906101e23c2a077c2c30905037e20987b481b7131c99f40cda44a02f2057ce831e4a03947bf40618bd215fc081403382f20b0441a803302f2) (ReplayFast.packedGroup 6 0x38ba00cc0c50186006401180310ba64cb41054031811626942c188550031008e04580308033003404580cb0bd226942e980bd00321ffc2bb806d0b02026c06180070afe1c74083809914f214a400187851cde00746308971073e2bc435d808300f2384a00cc0cb011626942f485d3095207041db80c3000e01b430580cd019e19f44bf801b0046026438a8a79001a14a429e86e3003247a40a640cf8116032c2f480cd07a2070409a40cd8116032c2f489a50186001c07b8099006219f2065c0cb017a01b4066933d201e4d7c38d40cd8196003428e806d0d8a4684438890e8197314c04582150b06073a05ec0bd018b022c10a85e900da1c7c38d81070b0e15c205ec00d0c0a478c2ff86c928a2020c05e80030186001c045806d134a0074062871d020e026407b8683266a0ddc06586bb1c25031604583e5017b17cc2ff80bd041a003205ec871037e06c4061808b121e23640018831017a003204dc39d0106000c04d80c5019a0dd474482231cb1033650690d281370e740418003019a033c1bc8a070135033e5048002819b0dcc1bb80048197000c11182291c1d00762d6801d11c23c9a061c0cd01850316827822321b1030e019808b801a0874061808b019603140bc40cd834a0032065c2c710e21c6a063c3d52905031600681a50439030e006806d043a0694a1793df1071014e0018053073a020c73c821705d503064d0800c8167203400640a1800602840598375209a085c85740b3917e000a050ca190005022e0d2883281130bdc001407d8cca35d2036c505001900e621c8082806b003c006402d80520032013c5250019007e25f835708e90076114822f2051003600e8027001200341db801f237204fa00fc6bf00190076013801f0012003401a84c5099600b423d860528a20074018c0c31791007600483b711b2144c3b0847b0106055c26c8683003a0c941848039045224d2016d3d10019007e00f8027001a2c3c10e86bf29921b1c1db817d0e2200cc26c87230de6069c33e849902ae317406b845a803f4a5c006401da40e00ca009c0a10519003600680270026007c00e8032803f0024013400d804e004c9528027006a004c00483b7003e1b440198bfd001a18ec13f921705561a3434982c505820be42028435126620f438580cb17ca0bdc5fa401f80121b445fe800d0c76297c90b82ab02ee0b040b68a12803b47ec0d34013806a009c0048013003a007c06384bd005a0cb4638836b028600c40de89151db6187c31e86951bbe10142278447000e020ca9693cb0f2613341f64031804e0074018836b18e2318401a801f018e00b419684f71186001c4338ddf081208043e5808300de3a2a018c035004e007400f8031018e00b419680090d821ad43618c5d18de1a4c27a840518e20dac943800708861b4c6ef840f010500b6016836b003e00c40098027001201b42a185470c060722036c02708fe31bc00f8031003a004c044853d00da18dc350891502aa1a9409981bc80db007c018802700260074044853d08fe31bc27a814310a21b8c63884cb0106080496f81bd07e6001a018c3530e8e2872016c36b004e31c40d981d1003e00740098009005a020c2658031037a230c00386fb0da617dc49b863702d500c600489151db6098c10a402d803e009c23f8c6f09ea31c40a1801325be08040598007037a06e4151401f803a004c0138009006a007c23f8c6f08ca00c40608693122a10140de84fb18e2031c25c802d03a2097c03687c10da60dac00381432a5a1e4c3cc87e30f1201f4194887b14020b4c16690cf1bca332c6ac83eb05b901f66538d03062e0b4a036c0130062009c00e80090182031c638801f00662454349806d08fe020c90381eb06b601f40458eb0805b007c013802d00620074009800901821a3401987ad126e1a4c03689bd02aa481a060c01f006201b400987ad005a0074013800904c609a4133863710a231c46ec8e47170e077c4838e56806300b400e8013004e002412180890a7a00c4428855f134a0b0415a85a281173a140f68e54806300b401380090026090c00e8089018e14f401a847f0c6e05dc3498915086a31c40dc8a770bda2f6c5378c6b010607ac1b581d100fa050c2b080b31cee386c3c9832d232e1f8c1698d02803f00b400e8013004e00246268031037a007c0418243011223ac5ed89a4811315542fb821e8063313400489151db618c431b82270a5e23aa00fc01f06e2004c62682d5004e002401a83b908fe0d6c0f580311a020c0c43d87e701aa3f6484690d122fe4b4432e8f8080630ee41b88027003a004c626847f03d600241ad8c6f003e00b401a870d0e1600c40448693224a18dc35a88fa81130ee41b880270026313416a801d001200d423783cf06b610d41218113042a044463881c711d619e40bb80c7011601f44398e76806300d438583b906e2009c004887b08fe0d6c0f590d121ae0b0c21a402d9416269c3a08a0e803f007400980270012101434a86930bee3b6c30186370c7a23ac4f581bc803b004c01380090b7616d41db8a5f0aaa23ac013801300121704041801d037a16a423f8c6f06b607ac00f8035005a00c420f8007076e16d452f86b5080a034427d846501121c2c86b86b71ea20cb441383bb194e033c0664089804e00242e08083003a06f42d4847f18de0d6c0f5801f006a))) (q (q (ReplayFast.packedGroup 6 0x4f43a58c1e807f004402788e6802b00fc00980d1001a004402788890bd20044009800d01320084041801509ce128479782530496095c0f4805d00a100fe00884e70026003404c80210136020c073804f051e03a402682530496095c0f4805d007e05b491d404d801a004c02780e7013602640108083051e03a400ac0110026039c0278293048e01340da820308d9004623f80c7001a47a400980110116504c00a814700ae147406d80d1009e03ae0a684b10db206aa02bc58100ad002e1d98e4d0016407a074cdeb1b6a07bc6bc405788ce4b8c1494013801a004c1ea858108fe03aa009c507009e03bc13e812301d2161402b8339048e06040da84a5262613b4004824b049a093c12880ad1292004c0bb80510dba39aa009c0ad0042003c328800102f20144194872900f60e5c5cd801307121d8c04690c682f33d1c7cc80e51d5105de7558f4901ca3e6a091c00701dd03a601480ef001224ac0278247049a3134127825123d202b4010830901d202ae0cd80ab10de039475540e98af61d8c074854f002a01344fc40ef809e17a2042c0390019008e0a789590045013e006804f24b61404077404f801a140c0918589009e03a43618589009e03a4495800c80ff0114042406b80d601fc01882d900c900ae2ad802b0cb24cba0b9cf8501ca3cc2057c2bf015d056ea84800e81430cc4010406d989a003a018c06d0061014e02980a102b5050e180814282e3165c3b1416d85b2003a0abc009004105568b2800c82871a340104139822a003200bc507022a04e2007c00d0052005c63d800d001e00843a28142801f00a40a18017001e31ea0a1c01718e504fe26d9436827b003c0ab4017826600b40a18b83061200340a1813d02aa141c4d08331027e05ac6508ca30176005a0a1c13d02aa0034283800f005247a4198813f02d62e2c4ab8cc0827b050c0068029027a008409987451715050e09e8133170504f6006813f030a00a4184802102aa4874202817102da0a443a28cd1131a263c4c58019019e043c65d8cc5016e00e4660914b01761e0c5008be6816f050c03c93b307862b7405b80b9027a0c0a0b8d21d02aa061401483250612141c4b78cad0e7a32ac067810f194232940b78ca3007201e419f86bf27a24f1c05680ed28f2199c751416f81761f84916922882db1d2c010416b8132064a0b1c50d1b4d04e60cb813882af1d140104155801a055458c817f00522c8a0aac00d163200a43a28b22827f04543dd413d8fae1fa208cc119001904ee0d784008273026c2964137832e222209ad23f010900860108133a3d20032094c1af07f9048e0cb808b0a550486374832a81c7038ca8c411b81c648ba042c0e3010902b607180ac800f0a740034119889a001a086c10d000d045e22b8006822b069400340c9860e0322069c4fd01a502a600c80a8810f12dc04341138682342202cc01900b1040e27d82d0819f040c067411180320c52087ca750981042600c88f8820f00640b941058032178a081c0190879040600c861881ef00644c840f580322c3a079c0190bf503c600c847a81db006430640eb86e20d3a074c37106a9020e1c6808281cf0e3c04140e1870e020a06dc3830105035e2dc808281ab16fc04140d18716020a066c5070019030e203853e817b00644bc40b38032142a024c0190a71008601680210166030c5de80c3017a02cc006861b009212e401083130c3614941a38741189620346ad82a701760e6a061c0bd001a186c2928347177e312c4068d5d12ae020a05ec0bd183a02cc3a080bd0042306a05ec0b3004202f46f18d4c817b02cc0108fbf0166003429283470c3601dc02484b90a0e00840a094bb0f2645bc0618d7306261e746ad943d017a020a061c0b3001a14941a3861b009212e40a094bb0f2645bc3cc878900ee038c28380bd0106131ca1e852b080a1d043138a00817b050443e812b02c606040ae81888167003430d804909722e5c5f980b31a0e186c29283470a0e4874a1e840519e20ed43c9952d14fd02ce0598ce7004234140068525068e038c024861b172e2fcc03b84fd1a0e020c8c2890914fe15841be87950f4620542d9913b0d6e134c38483c8816700345cb80b30106186c29283471896255c6784049809211fc67c4049804211fc7968d68804301240108027068d008628980211356003405e886c809300844d580490186186c0a080cd004226ac289800d26de1b9427786f719522c0c0b093af0f42130467c80cf19ce316c678943d1d22020a067c513003214648d0880d268211e438d40cd8f2629fc016916f0042030c683831b0c364ebc94b8ca8811b0da493c402181864a5c01680cd16060c94010800d0a4a0d1c07184c11986141400c8983024232dca1e808328660ab404692ca8043003430d8a7f019a14941a380e300321fd43d187af023e020c010880d024103360068525068e186c4c28e6913fe390449c40cb80ee203a05ec8df0179030e006891f0186031600c86b881870034a848b03123e2efc00684c117622e5c3a3834709921eec90e851300321afc4c193c7041e481c5d3832528f2020c56d8351259502f600c81f5283902be62682f48137020c229800681331144041408b888a020a036c06d1c3203a4717406d81da03cc76840319f2a3d0c0728ea4804702bc01180eb01e23b42011ce1901ce) (ReplayFast.packedGroup 6 0x22203ec00300fa0082029c0210006014a01ec021000600f2081c28f00410406148802081ff0a1c01040fd8cbe008207bc621004103d62f2802081e3198c01040ef800646dc01040eb80062eaa074c00319d5039e0018bea81cb000c0ea40e380062e3a069c003132d034620e8020819f109401040c78e7a0082060c74b004102ae0018ce88143000c6a740998006302204bc003164d021e0018b4480eb000c4f140638e8a008202cc00d004210ac2028096809315e435880d7009100d628994788043000c00680c123d2141c01080750132016401a80292386018c5e08bab15d213fc03c84bf08fe2ed4081833f0476021c23980a725a61a94385800b02ae04ac9f840598006026400691e9171e01d4283802101420054095815701560162050c003013200348f48b8f00ea141c01080c100522e6c37580a1025611fc5c9833f010e4b4a050c003001a47a404c80631732141c5c78075004206040ae80d314d22e4a04cc00d0a0e008403a80c112ae000c0508075001a141c01080c1164e00b459980cf166202646a080c6819f000c00680a1005a2ccc06080750a0e00845939177103a16cc3f7844b2386002c6a0801502564b4c59586c3202502860068029000603040068507004201d44ab803501762d148bb88230f5251f458b407580c600340148003019e003405080d1165205042838021097e030403c8ce100ea007400a812b02a61e542d992d302c633b203ac003001a02840688cf319ea141c01080c119c2107c0678b29028212fc03c899b133e490c3d087a30b66202c3d7815308fe33b45b986b7091a01d409683a907561a9c1ae40d1819e003428380210142030401a802d169203443fa80df8f461ebc4f640d18006033c01a800d01422d240a08507004212fc06080791a76007400a812b02a61e542d992d302c6354a067c00d23d202845c8803500522eba060c00d027203040aa405980b22e4a008c0011d260b5c75440038006004200dc64d0035030e16a80ea815f193408d400f815e003a010c16b0041030608b802080c319340304035806a008205ec64d051502c632683968157030c010405d80ba003a054c2d512b1027e3268100813726a4007409981e2008204ac14b001d024616a827681170b5418440898c9a0412040d311001d01f6326936c80c703d4010405fa52e003a02dd313001d0166a49800e80a71934a0f40478676003a022c337001d00f6326933c80774734007402b9792003a012c6f7001d008e17a800e803b05a4007400985aa0c92001c00d01160024056801d001a268404584050012000c01189a1004200a40264023816a008403d85ab00521df43c3880b0f5e121c3ee801b80420e5c642842e80070034014801d001a2684010804d003600344d080210116000c0058009077201ec14780231c56393c74280251c25008e006808b134200842d5800900f6006c001800b0772008c0158e551c1e396401e809101621dbc8bf803b0472094407e403b848e39343078c2102e23972015c009001a2684010828f011616ac03d801d23d210cc001800b080a0ee40d4802b1c3603fc19980430a2e1e0c3c387ab0f621ecc8b7880b0fd620042438345096e10441d8875502be0624a6d82d51c2e0ca417f402b812200aa011c0230472094471b86511c7100ae01d80b10ee61dbc8bc917f0a2e1e3c29b856f03f63acc11c8e76804b00ec28b809120c5008e7148e311c4a38248e492eb0a2d0076067800c8037000c00582c10c5208f4307800d05265304012801b0a52022c4d0851d0a220024015801d005206c40e3809f00c6008a015c00300160b0431485fd0c1e06c429e800d003614a453b401da5ba1d8a00dc003001651ac11e80328007003403e80030bd2085400489a1011610cc8f480210512006c0b38169132a014c02c401b80fa000c48c85e88007144403e800907aa0f4406080210512003428e808b0866011c4d2801d038200ac99b837701124f340c089cd0a52006c20680028037011407180930036017c02d8205010102262778194808f47a40108289076e006406f80a90212059c0b48059008e4ec404f405980060064007808905f62e6402c833d19e501f6047800880a71f940a1400982320022015c577018204444d240098a2202ac0158095000e002407b85770ec60262015c095000e0024010851100fa00ac1288107021217342c08053017900ae288809500120084003807d0056026c1ee402b804216043628111005501f61ef86c5091e01f42ab40ab87c2026e09c843680a710dc08680528133003408a8148812b04e40194093a47e038a041cd51169a1c645d9405191e602540498ed2807f3dd40728f0c802b051c00740138016004690e800c80170044009800d0132008404d80390106039c068804f002a00fc028800b00ae094c12580aa81b7079c1368112815748ec05580db0cc63b0c0f7905881b744cc88d8ec1216e1c3419482d900ee2cc4063d245001d02ae32b865110de3afc85a83290e520b6403b800f066e2cca02bce6b0cae194439682308017014428e825704b609444ba819d00160b64007833705da4c3415c86e30b3e05a4380405180420c044898226807f004402785e9001a004c068888900220264010809b0106039c027803f048e3134127824d00520144055404d809a2fd439e8bf6809b)) (q (ReplayFast.packedGroup 6 0x3a018c0611abd00be0308d6a804f018c012402380c22f02009c085001a18bc0068299004a0184009800d0052018c5e04013802604e40aa4013804a003c08080cf0026009c0278031001e00940098027019e055401e80bf009e042c11b89d9004600fc18582bb0129008e02581750362096402084eb005e008c092825b212900be007804b0362033c28f825b0276100484a849909560494049802f00e60b6c0b9403d801e00940138013019e00f4027813f002a0c2c01f82590083096c1ff403f801e01a4889403d804a003c0678101009e00c60298f28804f00940078013019e040428d809f047a00f402790bf1bd24344794908f0666028c05283c5077a06b40138fb3027e0054185816105c200c440987d1016a02e43d081290f360cfc0a28130802b00540064031804a146c0b0818b05c250fa013c2c10027011c0098025001e033c080802721a200c44d2800f004a033c08090bf007e0ca4865403f804a003c03080cf0332040481590bf0082009400780610202033c0cc8f29077a0f142e9902b008606a42ba83331bd242fc28d816101b2145c7c187ab0f621d548d581450f361e8440982df0dda1bbc85c85410b1a1aac86e857f036d00c62f48027801e033c0238055004e08e402e800500ca00c412d82530276019c01f807b00a100c6007802500c2033c0c2806b0062011404d8313022501760128047004e08e4040825b04ae01f4185805d09d6485c06e807e80fb003c2e680cf02aa06147ca9045222641dc05c8043013a445403e862f29a10206056813a80db141c08e4027801e033c0368027000101b6012800f019e2934036904b01020c2c1b791128103018400780cf008e0c0c3f491790f1e02947a5406d808e020403083030fd21f9c8bc917f0a2e01b2040c02506160dbc00780cf00d3445c1e38f42808f027c0234055804a003c0678259016a040428d8055061605840c591131bfa43b496787a1078a0ef41e38813222e0b8411c90a680ab003c01280cf04b2020487b903921da0c3c0348e9904aa41b40f0805503a6049a034c155030a01a2040c061001e0094067825906061fa43f3917922fe01b428b8329222501b600780cf20963bfc00780cf01460f1c0fb905104724072034ca99002a5342030c0c10049009ea25800e804b00940068029004e11fc67e4027801e0094006802900d2342427f87bb022a2ccc90e806119ea00e425f91e917360504013833f003e04ac64480a924a21e8c405810917ed01a6007800d0f7604540148025166648740308cf5007201e425f91e9173605044dc89b7137614940138705021e1d4467e889109f60cfc00f812f025a1d5490d4061801e00340148025166647a45cd8141004e05844dc87bb022a487420284c90a0e0e9c09080fb030e539c684800b01fa1e0c01a810480af003c06780ca804f00b40078027004a340c00a812b0042068c5cd80710a0e11fc67e8b33097232245fb81032a5a01dc3cc887d0f12041408e8cf480a7003c9fd90da8077002c9e94025801e008401d86eb004a1c94474800d0346045414d8ae102c202c490e810f1656119427d83ef165200e425b833f162230ec3d1880b02122bba01dc0250e4a017c00d4025801a031c90e803b0072009201dc03b004202b408a4025801e00ec03780250042045406781a317322fd4679810301ee5192023c0bf001d00ee01081150076011c03c8141004a068c39280c700ae014c5be924280af003c04f8089014e387a029c00f136626bc26485070a5601e40a080cf001601b406d847f19f613ec19f801f1d2e39dc097812d060a21cc3f3917f0eaa20fc39880f8808f003c01d8141004a008408a850703461c940cb80c70a5600e4679810d0176208c3d480db031900ee01280210346031c5cc403580de01e40244025801e0064317800b268a13240108115019e141c0d1851d0e4a00ec35f93d10122002438893c712aa03b401a80251726268c64080bd17de2294088807719da203c015c0b501190096012890b158e24c2012c00f09ce229405986e3026a4b3406b40218f760032007c00d0042003c02980ab003b0454193400f801e008402980ab2a560032007c00d00c2008404b805701ca12e4071814101ce01dc0ac8021012e03a402980ab0a2600643c9916f24860074012802b008e003c0a740618042034c02980c50155015e01080530156034c087800c8043018c006805300420454193805300520282029c0c1005a031c07440118dbe1b7436c81bf058a0b0c15c86c1001a487401483390a0e1eec00d804d022a01dc00880ad01c20a4c00a8181247e0594061401180c200343dd8115005201342838339011e004414980528023004412d825300ad00460068095015200440788ea680a7014c07785cf029e01a4064819c80eb03cc48b40718a0e0454040404980e200de02480d501ae00da038c07500e1021e35f93d10e3a1b8c37a80ed0a7901d635f8c6080430034014802100c6132444480ea804300a4031808700ea028408780e502b6018c72080988037006c01040838106008202bc0570041013602680208007008400180ae822305bc01040618042000c030407380e6008205ec0bd004102c60588020813f000c04f8020821b1f8401041098ae6008207dc0fb004102fe05f8020820f50a4010410585520082044c0210006) (q (ReplayFast.packedGroup 4 0x11c076807512aa00ac1cd400f8266003c013800d00522ba2007c00d0052000400780510039003e000800f00be058401380050002005c02c81970a0a2404317803900162d2402480630176539c6e6400f800200140c28007008e462c193862f022a002c00480ad004e2d3c87080651d45001e02f8000800b0064000c011000e027c0208001009e012c006800523d201f4038803d13da47440394007800a001c008802700a2003401f802923d2008c02a8053002600bc021811f001e1e4c8b780688027003401d921c800f003408a800700650016035800d00fa004c0168005004e00c2002c011005a003400b800500de014402c8027017601ec4074005801a004400280290099004600680290035001600680170022018402c8077000a002c737806b00a2141c009802700fa05040228151297604ac25c802500b50116006801700a2018400987930f3245bc3c48069020a0114018407d804e00a4011406b826e0032030c00d002e023c04f806a804b0184041400f804a003c03080b680f701840894073895a003a035c107001d01a63fa802480cf39040124065867e003a031c3a7001d017627d800e80ab018450f405380c2286a028c1010049013e17b8024809703fc012404786160092021c0611939010607a800e807f0344007403d814e) (ReplayFast.packedGroup 3 0x26600040668027000600b44938005006e003400080cd0992021a002c005019a003c000800d005a13240018027124e008408a862f001600d40878bb500ca056c056808b00123a8a001c007001a00140078001019a000c0cb852b0016005c0288027008e01a43d28789005a004405d810500ae24fc01a4011819a00340028001001e000c0cb852b00164d1400b806d004e354c0338c0e800700b4007800d0282008408a800300ba019400f812b002a037c0344003800a0034000800f0c5e002c9a280271406008408a8079000612fc0ad93d10d7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31564 : (runProg 6 (evenMask 217) (s31564,get4 s31564 0) p31564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h87 h90 h92 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u90 Z1443 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1452 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1454 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1455 90) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z7392 u16 16),(R u1 Z3 1)⟩,⟨(R u87 Z1070 87),Z4680,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2047,(R Z5386 u84 84),Z2047,Z2047⟩,⟨Z2772,Z6614,Z2772,Z2772⟩⟩,⟨⟨Z164,Z3866,Z7552,Z164⟩,⟨Z1213,(R Z4847 u91 91),Z1213,Z1213⟩,⟨Z2205,(R (R Z5666 u91 91) u96 96),Z2205,Z2205⟩,⟨Z2876,(R Z6820 u94 94),Z2876,Z2876⟩⟩,⟨⟨Z384,(R Z4118 u76 76),(R Z7782 u94 94),Z384⟩,⟨(R Z1541 u26 26),(R (R Z4956 u76 76) u96 96),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2356 109),(R Z5781 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3151 109),(R Z6941 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4534,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1863,(R Z5257 u91 91),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3390,Z7111,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3684,Z7419,(R u65 Z27 65)⟩,⟨Z1105,Z4732,Z1105,Z1105⟩,⟨Z2063,(R (R Z5444 u91 91) u96 96),Z2063,Z2063⟩,⟨Z2795,(R Z6729 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R Z244 u70 70),Z3983,(R Z7601 u94 94),(R Z244 u70 70)⟩,⟨(R u87 Z1237 87),(R Z4867 u96 96),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2233 107),(R Z5709 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z6854 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4240,Z7819,(R u65 Z434 65)⟩,⟨Z1614,(R Z5010 u76 76),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5803,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3209 u94 94),(R Z6969 u70 70),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4564 u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1888,Z5283,Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z6182,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z7176 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7459 u94 94),(R u1 Z44 1)⟩,⟨(R Z1143 u94 94),(R Z4772 u91 91),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2084,(R Z5468 u96 96),Z2084,Z2084⟩,⟨(R u87 Z2828 87),(R Z6767 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z321 u23 23),Z4023,(R Z7655 u94 94),(R Z321 u23 23)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z4885,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u107 Z2269 107),Z5737,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u90 Z2987 90) 124),Z6875,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4312 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1754,(R Z5032 u76 76),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z5826,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3268 64),(R Z7009 u70 70),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z906,Z4594,Z906,Z906⟩,⟨Z1956,Z5312,Z1956,Z1956⟩,⟨(R u124 Z2671 124),Z6350,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3506,(R Z7295 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,(R Z7503 u94 94),(R u65 Z118 65)⟩,⟨(R u87 Z1186 87),(R Z4795 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2100,Z5494,Z2100,Z2100⟩,⟨Z2850,Z6794,Z2850,Z2850⟩⟩,⟨⟨Z348,(R Z4054 u76 76),Z7679,Z348⟩,⟨Z1475,(R (R Z4927 u76 76) u96 96),Z1475,Z1475⟩,⟨(R u109 Z2320 109),(R Z5761 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R Z6917 u16 16) u70 70),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4484 u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1807,(R (R Z5198 u84 84) u96 96),Z1807,Z1807⟩,⟨Z2522,Z5853,Z2522,Z2522⟩,⟨Z3324,(R (R Z7059 u16 16) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z992,Z4644,Z992,Z992⟩,⟨(R Z1993 u70 70),(R Z5364 u84 84),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2748,(R Z6458 u94 94),Z2748,Z2748⟩,⟨Z3559,(R Z7341 u16 16),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3653,(R Z7402 u94 94),(R u1 Z9 1)⟩,⟨(R u87 Z1083 87),Z4696,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2051,(R Z5396 u84 84),Z2051,Z2051⟩,⟨Z2776,(R Z6713 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R Z190 u84 84),Z3878,(R Z7569 u94 94),(R Z190 u84 84)⟩,⟨Z1217,Z4853,Z1217,Z1217⟩,⟨(R u43 Z2216 43),(R (R Z5671 u91 91) u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2885,Z6824,Z2885,Z2885⟩⟩,⟨⟨Z388,Z4212,(R Z7787 u94 94),Z388⟩,⟨Z1573,(R Z4961 u76 76),Z1573,Z1573⟩,⟨(R u109 Z2360 109),(R Z5788 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),(R Z6946 u70 70),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4548,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1873,Z5264,Z1873,Z1873⟩,⟨(R u113 Z2558 113),(R Z6050 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,(R Z7138 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7427,(R u65 Z31 65)⟩,⟨Z1109,(R (R Z4739 u76 76) u91 91),Z1109,Z1109⟩,⟨Z2067,(R Z5454 u96 96),Z2067,Z2067⟩,⟨(R Z2812 u23 23),Z6735,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4004 u91 91),Z7607,(R Z268 u14 14)⟩,⟨(R Z1275 u26 26),Z4871,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2237 107),(R Z5713 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2963,Z6859,Z2963,Z2963⟩⟩,⟨⟨Z455,Z4252,Z7833,Z455⟩,⟨(R u64 Z1629 64),(R (R Z5014 u76 76) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2479,Z5809,Z2479,Z2479⟩,⟨(R u64 Z3220 64),(R Z6976 u70 70),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4572 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1898 45),Z5290,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z6240 u16 16),Z2628,Z2628⟩,⟨Z3467,Z7188,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7464,(R u65 Z65 65)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4776,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2088,Z5474,Z2088,Z2088⟩,⟨(R u87 Z2833 87),(R Z6774 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z330,Z4030,Z7660,Z330⟩,⟨(R (R u90 Z1358 90) u94 94),Z4890,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5745,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u90 Z2991 90),(R Z6886 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4342,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1769,(R Z5041 u76 76),Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z5831,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3278 64),(R Z7013 u70 70),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4604,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1964,(R Z5318 u84 84),Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z6404,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3521,(R Z7303 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R Z7531 u94 94),(R u65 Z128 65)⟩,⟨(R u87 Z1190 87),Z4802,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5501,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2854 64),Z6800,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z357,(R (R Z4082 u76 76) u96 96),Z7708,Z357⟩,⟨Z1507,(R Z4936 u76 76),Z1507,Z1507⟩,⟨(R u109 Z2324 109),(R Z5766 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3115 45),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4500 u91 91),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u107 Z1827 107),Z5211,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z5859,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩,⟨⟨Z999,Z4652,Z999,Z999⟩,⟨Z2006,(R (R Z5373 u84 84) u96 96),Z2006,Z2006⟩,⟨Z2755,Z6469,Z2755,Z2755⟩,⟨Z3601,(R (R Z7363 u16 16) u94 94),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,Z7407,(R u65 Z19 65)⟩,⟨Z1097,Z4708,Z1097,Z1097⟩,⟨Z2055,(R Z5404 u84 84),Z2055,Z2055⟩,⟨Z2780,(R Z6718 u70 70),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z195 1),Z3887,Z7573,(R u1 Z195 1)⟩,⟨Z1221,Z4858,Z1221,Z1221⟩,⟨(R u43 Z2224 43),(R Z5694 u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u128 128),Z6833,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z398,Z4220,(R Z7794 u94 94),Z398⟩,⟨Z1579,(R (R (R Z4992 u76 76) u91 91) u96 96),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5792,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R Z6959 u70 70),Z3176,Z3176⟩⟩,⟨⟨Z752,Z4552,Z752,Z752⟩,⟨Z1877,(R Z5270 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2579 49),(R (R Z6066 u70 70) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3418,(R Z7142 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7432,(R u1 Z36 1)⟩,⟨Z1113,(R Z4744 u76 76),Z1113,Z1113⟩,⟨Z2076,Z5459,Z2076,Z2076⟩,⟨(R u87 Z2817 87),Z6741,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4010 u96 96),Z7618,(R Z272 u14 14)⟩,⟨(R u90 Z1287 90),Z4876,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2241 107),Z5721,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2973 124),Z6864,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4274 u84 84) u96 96),Z7838,(R Z481 u14 14)⟩,⟨Z1678,(R (R Z5019 u76 76) u96 96),Z1678,Z1678⟩,⟨(R Z2485 u128 128),Z5816,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3255,(R Z6986 u70 70),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4582 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1925 109),Z5299,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2653 u60 60),(R Z6264 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3493,(R Z7229 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3769,Z7475,Z88⟩,⟨(R u87 Z1178 87),Z4782,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2092,Z5479,Z2092,Z2092⟩,⟨(R u64 Z2842 64),(R Z6784 u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u87 Z334 87),Z4035,Z7667,(R u87 Z334 87)⟩,⟨(R Z1383 u28 28),Z4896,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2308 45),Z5752,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6893 u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4362,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1779,(R Z5047 u76 76),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z5841,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R Z3287 u60 60) 64),(R Z7020 u70 70),(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨Z936,Z4616,Z936,Z936⟩,⟨Z1972,(R Z5322 u84 84),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6418,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3545,(R (R Z7323 u16 16) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z146,Z3828,(R Z7535 u94 94),Z146⟩,⟨(R u87 Z1194 87),Z4806,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,Z5508,Z2175,Z2175⟩,⟨Z2859,Z6806,Z2859,Z2859⟩⟩,⟨⟨Z365,(R Z4094 u76 76),(R Z7772 u94 94),Z365⟩,⟨(R Z1515 u94 94),(R (R Z4943 u76 76) u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),(R Z5770 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3134 109),(R (R Z6928 u16 16) u70 70),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4516 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1837,Z5218,Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z5868,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,Z7078,Z3373,Z3373⟩⟩,⟨⟨Z1008,Z4660,Z1008,Z1008⟩,⟨Z2020,(R (R Z5377 u84 84) u96 96),Z2020,Z2020⟩,⟨Z2760,(R Z6574 u94 94),Z2760,Z2760⟩,⟨Z3614,(R (R Z7367 u16 16) u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,Z7415,(R u65 Z23 65)⟩,⟨Z1101,Z4720,Z1101,Z1101⟩,⟨Z2059,(R Z5411 u84 84),Z2059,Z2059⟩,⟨Z2784,(R Z6723 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z232 65),Z3970,(R Z7597 u94 94),(R u65 Z232 65)⟩,⟨(R Z1225 u23 23),(R Z4862 u96 96),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2228 107),(R Z5703 u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R Z6850 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z403 u70 70),Z4230,Z7808,(R Z403 u70 70)⟩,⟨Z1588,(R (R Z5002 u76 76) u96 96),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5797,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3205 u128 128),(R Z6965 u70 70),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z772,(R Z4560 u96 96),Z772,Z772⟩,⟨Z1884,(R Z5275 u96 96),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z6108 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3436,Z7148,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R Z7455 u94 94),(R u1 Z40 1)⟩,⟨Z1125,(R Z4749 u76 76),Z1125,Z1125⟩,⟨Z2080,(R Z5464 u96 96),Z2080,Z2080⟩,⟨Z2821,Z6745,Z2821,Z2821⟩⟩,⟨⟨Z305,Z4018,Z7637,Z305⟩,⟨(R u92 (R u90 Z1337 90) 92),Z4881,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u43 Z2246 43),Z5730,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2979 90),Z6870,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4298 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5025 u76 76),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2492 49),Z5821,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3262 u128 128),(R (R Z7004 u70 70) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z883,(R Z4586 u96 96),Z883,Z883⟩,⟨Z1943,Z5305,Z1943,Z1943⟩,⟨(R u124 Z2662 124),(R Z6314 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3500,(R Z7258 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7483,(R u1 Z104 1)⟩,⟨(R u87 Z1182 87),(R (R Z4789 u84 84) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2096,Z5487,Z2096,Z2096⟩,⟨Z2846,Z6788,Z2846,Z2846⟩⟩,⟨⟨(R u87 Z342 87),Z4044,Z7673,(R u87 Z342 87)⟩,⟨Z1468,Z4903,Z1468,Z1468⟩,⟨(R u109 Z2314 109),(R Z5756 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z6904 u70 70),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4472 u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1784,(R Z5053 u76 76),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z5846,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z7031 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R Z962 u23 23),Z4624,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1986,(R (R (R Z5353 u84 84) u91 91) u96 96),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z6434,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3551,(R Z7336 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z159,Z3848,Z7541,Z159⟩,⟨(R u87 Z1199 87),Z4812,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2201,(R Z5661 u91 91),Z2201,Z2201⟩,⟨Z2869,Z6812,Z2869,Z2869⟩⟩,⟨⟨(R Z375 u16 16),(R Z4106 u76 76),(R Z7777 u94 94),(R Z375 u16 16)⟩,⟨Z1523,(R (R Z4950 u76 76) u84 84),Z1523,Z1523⟩,⟨(R u45 Z2332 45),(R Z5775 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3143 109),(R (R Z6937 u70 70) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4524,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1856,(R (R Z5248 u91 91) u96 96),Z1856,Z1856⟩,⟨(R u113 Z2550 113),Z5982,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z7101,Z3382,Z3382⟩⟩,⟨⟨(R Z1064 u23 23),Z4668,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2032,(R Z5382 u84 84),Z2032,Z2032⟩,⟨Z2768,(R Z6594 u94 94),Z2768,Z2768⟩,⟨Z3632,(R Z7375 u16 16),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7393 u16 16),(R u1 Z4 1)⟩,⟨(R u87 Z1071 87),Z4690,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2048,(R Z5388 u84 84),Z2048,Z2048⟩,⟨Z2773,Z6618,Z2773,Z2773⟩⟩,⟨⟨Z174,Z3868,Z7555,Z174⟩,⟨Z1214,(R Z4849 u96 96),Z1214,Z1214⟩,⟨Z2206,(R (R Z5667 u91 91) u96 96),Z2206,Z2206⟩,⟨Z2878,Z6821,Z2878,Z2878⟩⟩,⟨⟨Z385,(R Z4120 u76 76),(R Z7783 u94 94),Z385⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z4957 u76 76),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2357 109),(R Z5782 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3153,(R Z6942 u70 70),Z3153,Z3153⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4536,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1864,(R Z5258 u96 96),Z1864,Z1864⟩,⟨(R u113 Z2555 113),(R (R Z6040 u16 16) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,Z7112,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,Z7420,(R u65 Z28 65)⟩,⟨Z1106,(R Z4734 u76 76),Z1106,Z1106⟩,⟨Z2064,(R Z5449 u91 91),Z2064,Z2064⟩,⟨(R Z2809 u23 23),(R Z6732 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z251,Z3984,(R Z7602 u94 94),Z251⟩,⟨Z1243,Z4868,Z1243,Z1243⟩,⟨(R u107 Z2234 107),(R Z5710 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,Z6856,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z437 65),Z4246,Z7820,(R u65 Z437 65)⟩,⟨(R u87 Z1618 87),(R Z5011 u76 76),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5805,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z6973 u70 70) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4566 u96 96),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1889,Z5284,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z6198 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R (R Z7179 u16 16) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7461,(R u1 Z45 1)⟩,⟨(R Z1144 u70 70),Z4773,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2085,(R Z5469 u96 96),Z2085,Z2085⟩,⟨Z2830,(R (R Z6770 u16 16) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z323 u23 23),Z4024,(R Z7656 u94 94),(R Z323 u23 23)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z4887,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u107 Z2270 107),Z5739,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u90 Z2988 90) 124),Z6878,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4328,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1755,(R Z5034 u76 76),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z5827,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3272 64),(R Z7010 u70 70),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4596,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1959,(R (R Z5315 u84 84) u91 91),Z1959,Z1959⟩,⟨(R Z2677 u84 84),(R Z6368 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3512,(R (R Z7298 u16 16) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3816,Z7504,(R u65 Z125 65)⟩,⟨(R u87 Z1187 87),(R Z4797 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2101,Z5497,Z2101,Z2101⟩,⟨(R u64 Z2851 64),(R Z6797 u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z353,(R Z4056 u76 76),Z7682,Z353⟩,⟨Z1477,(R Z4928 u76 76),Z1477,Z1477⟩,⟨(R u109 Z2321 109),(R Z5762 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6918 u16 16) u70 70),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4494 u91 91),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1815 107),(R Z5199 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),Z5855,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,(R Z7062 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z993,Z4646,Z993,Z993⟩,⟨(R Z1994 u70 70),(R Z5368 u84 84),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2749,(R Z6460 u94 94),Z2749,Z2749⟩,⟨Z3572,(R (R Z7344 u16 16) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,Z7403,(R u1 Z12 1)⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨Z2052,(R Z5398 u84 84),Z2052,Z2052⟩,⟨Z2777,(R Z6714 u70 70),Z2777,Z2777⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3881,Z7570,(R (R Z191 u76 76) u84 84)⟩,⟨Z1218,Z4854,Z1218,Z1218⟩,⟨(R u43 Z2218 43),(R Z5679 u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2887 u128 128),Z6825,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z389,(R Z4214 u96 96),(R Z7788 u94 94),Z389⟩,⟨Z1575,(R Z4962 u76 76),Z1575,Z1575⟩,⟨(R u109 Z2361 109),Z5789,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3171 64),(R (R Z6950 u70 70) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4549,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1874,Z5267,Z1874,Z1874⟩,⟨Z2574,(R Z6052 u70 70),Z2574,Z2574⟩,⟨Z3399,(R Z7139 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7428,(R u65 Z32 65)⟩,⟨Z1110,(R Z4740 u76 76),Z1110,Z1110⟩,⟨Z2068,Z5455,Z2068,Z2068⟩,⟨(R Z2813 u23 23),Z6736,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z269 u14 14),Z4006,Z7608,(R Z269 u14 14)⟩,⟨(R Z1276 u26 26),Z4872,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2238 107),(R Z5715 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2968 u26 26) u60 60),Z6860,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z459,(R Z4254 u84 84),Z7834,Z459⟩,⟨(R u64 Z1634 64),(R (R Z5015 u76 76) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2482 u128 128),Z5810,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3237,(R Z6977 u70 70),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4574 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1899 45),Z5291,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2647,(R Z6242 u16 16),Z2647,Z2647⟩,⟨Z3488,(R Z7206 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7468,(R u65 Z69 65)⟩,⟨(R u87 Z1175 87),Z4777,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2089,Z5475,Z2089,Z2089⟩,⟨Z2834,Z6779,Z2834,Z2834⟩⟩,⟨⟨Z331,Z4031,Z7661,Z331⟩,⟨Z1371,Z4892,Z1371,Z1371⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5746,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u43 Z3015 43),(R Z6888 u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4344,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1771,(R Z5043 u76 76),Z1771,Z1771⟩,⟨(R u113 Z2510 113),Z5833,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3279 64),(R Z7016 u70 70),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z928,Z4606,Z928,Z928⟩,⟨Z1965,(R Z5319 u84 84),Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z6406,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3522,(R (R Z7311 u16 16) u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R Z7532 u94 94),(R u65 Z130 65)⟩,⟨(R u87 Z1191 87),(R Z4803 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5502,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2855 64),Z6801,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z359,(R (R Z4084 u76 76) u96 96),(R Z7769 u94 94),Z359⟩,⟨Z1510,(R (R Z4937 u76 76) u84 84),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R Z5767 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),(R (R Z6924 u16 16) u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4510 u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1828 107),(R Z5212 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),Z5862,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,Z7070,Z3351,Z3351⟩⟩,⟨⟨Z1001,Z4654,Z1001,Z1001⟩,⟨Z2012,(R (R Z5374 u84 84) u96 96),Z2012,Z2012⟩,⟨Z2756,Z6474,Z2756,Z2756⟩,⟨Z3602,(R (R Z7364 u16 16) u94 94),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7408,(R u65 Z20 65)⟩,⟨Z1098,Z4714,Z1098,Z1098⟩,⟨Z2056,(R Z5406 u84 84),Z2056,Z2056⟩,⟨Z2781,(R Z6719 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),Z3888,Z7574,(R u1 Z200 1)⟩,⟨(R Z1222 u23 23),(R Z4859 u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2225 43),(R Z5698 u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u128 128),Z6835,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z399,Z4222,Z7797,Z399⟩,⟨Z1582,(R (R Z4998 u76 76) u91 91),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5794,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3183,(R (R Z6962 u70 70) u94 94),Z3183,Z3183⟩⟩,⟨⟨Z755,(R Z4554 u96 96),Z755,Z755⟩,⟨Z1879,(R Z5271 u96 96),Z1879,Z1879⟩,⟨(R u49 Z2588 49),(R (R Z6068 u70 70) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,(R Z7143 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R Z7435 u94 94),(R u1 Z37 1)⟩,⟨Z1114,(R Z4745 u76 76),Z1114,Z1114⟩,⟨Z2077,Z5460,Z2077,Z2077⟩,⟨Z2818,Z6742,Z2818,Z2818⟩⟩,⟨⟨(R Z273 u14 14),(R Z4011 u96 96),Z7619,(R Z273 u14 14)⟩,⟨(R Z1306 u91 91),Z4877,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,⟨(R u124 Z2975 124),Z6865,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4276 u84 84) u96 96),Z7843,(R (R Z484 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5020 u76 76) u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2486 u128 128),Z5817,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z7001 u70 70) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4583 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),Z5301,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2654 u60 60),Z6298,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3495,Z7232,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,Z7477,(R u1 Z89 1)⟩,⟨(R u87 Z1179 87),Z4783,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2093,Z5480,Z2093,Z2093⟩,⟨Z2843,Z6785,Z2843,Z2843⟩⟩,⟨⟨(R u87 Z336 87),Z4036,Z7668,(R u87 Z336 87)⟩,⟨(R Z1385 u28 28),Z4897,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2310 45),(R Z5753 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6895 u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4364,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1780,(R Z5049 u76 76),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z5842,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R Z3290 u60 60) 64),(R Z7023 u70 70),(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4618,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1975,(R Z5323 u84 84),Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z6422,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3546,(R Z7328 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z148,Z3830,(R Z7536 u94 94),Z148⟩,⟨(R u87 Z1195 87),Z4808,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2176,(R (R Z5653 u91 91) u96 96),Z2176,Z2176⟩,⟨(R u64 Z2860 64),(R Z6809 u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z366,(R Z4096 u76 76),(R Z7773 u94 94),Z366⟩,⟨(R Z1516 u94 94),(R (R Z4944 u76 76) u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,(R Z5772 u96 96),Z2329,Z2329⟩,⟨(R u109 Z3137 109),(R Z6932 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4518,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1849,Z5220,Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z5871,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,(R Z7086 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R Z1010 u28 28),Z4665,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z2021,(R (R Z5378 u84 84) u96 96),Z2021,Z2021⟩,⟨Z2762,(R Z6576 u94 94),Z2762,Z2762⟩,⟨Z3616,(R (R Z7368 u16 16) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7416,(R u65 Z24 65)⟩,⟨Z1102,Z4729,Z1102,Z1102⟩,⟨Z2060,(R Z5413 u84 84),Z2060,Z2060⟩,⟨Z2785,(R Z6724 u70 70),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),(R Z3974 u76 76),(R Z7598 u94 94),(R u65 Z233 65)⟩,⟨(R Z1226 u23 23),(R Z4863 u96 96),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2229 107),(R Z5704 u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R Z6851 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z405 u70 70),Z4232,Z7809,(R Z405 u70 70)⟩,⟨Z1591,(R Z5003 u76 76),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5798,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6966 u70 70),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z773,(R Z4561 u96 96),Z773,Z773⟩,⟨Z1885,(R Z5276 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2604 113),Z6118,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3437,Z7149,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7456 u94 94),(R u1 Z41 1)⟩,⟨Z1128,(R Z4750 u76 76),Z1128,Z1128⟩,⟨Z2081,(R Z5465 u96 96),Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R Z6755 u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z309,Z4019,(R Z7652 u94 94),Z309⟩,⟨(R u90 Z1341 90),Z4882,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2247 43),Z5731,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2983 124),Z6871,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4300 u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5027 u76 76),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z5822,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,(R (R Z7005 u70 70) u94 94),Z3263,Z3263⟩⟩,⟨⟨Z899,(R Z4587 u96 96),Z899,Z899⟩,⟨Z1947,Z5306,Z1947,Z1947⟩,⟨(R u124 Z2665 124),(R Z6316 u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3501,(R Z7259 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R Z7492 u94 94),(R u65 Z115 65)⟩,⟨(R u87 Z1183 87),(R Z4792 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2097,Z5490,Z2097,Z2097⟩,⟨Z2847,Z6789,Z2847,Z2847⟩⟩,⟨⟨(R u87 Z343 87),Z4046,Z7674,(R u87 Z343 87)⟩,⟨Z1471,(R (R Z4921 u76 76) u84 84),Z1471,Z1471⟩,⟨(R u109 Z2315 109),(R Z5757 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z6905 u70 70),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4474 u91 91) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),(R Z5056 u76 76),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z5848,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R Z7032 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u87 Z981 87),Z4628,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1990,(R (R Z5359 u84 84) u91 91),Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z6438,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3553,(R Z7337 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3849,Z7542,Z160⟩,⟨(R u87 Z1200 87),(R (R Z4839 u91 91) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2202,(R Z5662 u91 91),Z2202,Z2202⟩,⟨Z2870,Z6813,Z2870,Z2870⟩⟩,⟨⟨(R Z377 u16 16),(R Z4108 u76 76),(R Z7778 u94 94),(R Z377 u16 16)⟩,⟨Z1528,(R (R Z4951 u76 76) u84 84),Z1528,Z1528⟩,⟨(R u45 Z2334 45),(R Z5777 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3145 109),(R Z6938 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4526,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1858,(R Z5253 u91 91),Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R Z5994 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,Z7103,Z3384,Z3384⟩⟩,⟨⟨(R Z1065 u23 23),Z4672,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2043,(R Z5383 u84 84),Z2043,Z2043⟩,⟨Z2769,(R Z6596 u94 94),Z2769,Z2769⟩,⟨Z3633,(R Z7377 u16 16),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z7398,(R u1 Z5 1)⟩,⟨(R u87 Z1072 87),Z4692,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2049,(R Z5389 u84 84),Z2049,Z2049⟩,⟨Z2774,Z6624,Z2774,Z2774⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3874,Z7557,(R (R Z188 u76 76) u84 84)⟩,⟨Z1215,Z4850,Z1215,Z1215⟩,⟨(R u43 Z2212 43),(R (R Z5668 u91 91) u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,Z6822,Z2879,Z2879⟩⟩,⟨⟨Z386,Z4194,(R Z7784 u94 94),Z386⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z4959 u76 76),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2358 109),(R Z5784 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z6943 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4538,Z724,Z724⟩,⟨Z1866,Z5259,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6042 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3393,Z7122,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R Z7425 u94 94),(R u65 Z29 65)⟩,⟨Z1107,(R (R Z4735 u76 76) u84 84),Z1107,Z1107⟩,⟨Z2065,(R Z5452 u91 91),Z2065,Z2065⟩,⟨(R Z2810 u23 23),Z6733,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z260,(R Z3986 u84 84),(R Z7603 u94 94),Z260⟩,⟨(R (R Z1253 u84 84) u96 96),Z4869,(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u107 Z2235 107),(R Z5711 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4248,Z7821,(R u65 Z440 65)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5012 u76 76) u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨Z2435,Z5806,Z2435,Z2435⟩,⟨Z3211,(R Z6974 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z818 78),(R Z4568 u96 96),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1890,Z5286,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z6200 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R Z7180 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7462,(R u65 Z63 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4774 u96 96),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2086,(R Z5471 u96 96),Z2086,Z2086⟩,⟨(R u87 Z2831 87),(R Z6771 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z326 u23 23),Z4026,(R Z7657 u94 94),(R Z326 u23 23)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z4888,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5742,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2989,Z6879,Z2989,Z2989⟩⟩,⟨⟨(R u43 Z525 43),(R Z4330 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1756,(R Z5035 u76 76),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z5828,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3273 64),(R Z7011 u70 70),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z908 u26 26),Z4600,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1961,(R Z5316 u84 84),Z1961,Z1961⟩,⟨Z2681,Z6372,Z2681,Z2681⟩,⟨Z3517,(R Z7301 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,Z7506,(R u65 Z126 65)⟩,⟨(R u87 Z1188 87),(R Z4798 u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5498,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,Z6798,Z2852,Z2852⟩⟩,⟨⟨Z354,(R (R Z4076 u76 76) u91 91),Z7683,Z354⟩,⟨Z1503,(R Z4933 u76 76),Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z5763 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R (R Z6919 u16 16) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4496 u91 91),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1818 107),(R Z5207 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7064 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z995,Z4648,Z995,Z995⟩,⟨(R Z1995 u70 70),(R Z5371 u84 84),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2750,Z6463,Z2750,Z2750⟩,⟨Z3575,(R Z7349 u16 16),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,Z7405,(R u1 Z16 1)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨Z2053,(R Z5401 u84 84),Z2053,Z2053⟩,⟨Z2778,(R (R Z6715 u16 16) u70 70),Z2778,Z2778⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3883,Z7571,(R (R Z192 u76 76) u84 84)⟩,⟨Z1219,Z4855,Z1219,Z1219⟩,⟨(R u43 Z2222 43),(R Z5681 u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),Z6826,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z396,(R Z4216 u96 96),(R Z7791 u94 94),Z396⟩,⟨Z1576,(R Z4964 u76 76),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5790,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3173 64),(R Z6953 u70 70),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4550,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,(R Z5268 u96 96),Z1875,Z1875⟩,⟨Z2575,(R Z6054 u70 70),Z2575,Z2575⟩,⟨Z3412,(R Z7140 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,Z7429,(R u65 Z34 65)⟩,⟨Z1111,(R (R Z4741 u76 76) u96 96),Z1111,Z1111⟩,⟨Z2069,Z5456,Z2069,Z2069⟩,⟨Z2815,(R Z6739 u94 94),Z2815,Z2815⟩⟩,⟨⟨Z270,Z4008,Z7612,Z270⟩,⟨(R Z1279 u26 26),Z4874,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2239 107),(R Z5716 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),Z6861,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z463,(R Z4256 u84 84),Z7835,Z463⟩,⟨(R u64 Z1640 64),(R (R Z5016 u76 76) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2483,Z5812,Z2483,Z2483⟩,⟨Z3248,(R Z6978 u70 70),Z3248,Z3248⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4576 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1918 109),Z5296,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2650 u60 60),(R Z6244 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3489,Z7215,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z7469,(R u65 Z70 65)⟩,⟨(R u87 Z1176 87),Z4778,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2090,Z5476,Z2090,Z2090⟩,⟨Z2840,Z6780,Z2840,Z2840⟩⟩,⟨⟨(R u87 Z332 87),Z4032,Z7662,(R u87 Z332 87)⟩,⟨(R Z1381 u28 28),Z4893,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2299 45),Z5748,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),(R Z6889 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4350,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1774,(R Z5045 u76 76),Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z5834,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3280 64),(R Z7017 u70 70),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u90 Z929 90),Z4608,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1967,(R Z5320 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z6414 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3524,(R Z7314 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R Z7533 u94 94),Z139⟩,⟨(R u87 Z1192 87),Z4804,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5504,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2857 64),Z6802,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z360,(R Z4090 u76 76),(R Z7770 u94 94),Z360⟩,⟨(R Z1513 u94 94),(R (R Z4941 u76 76) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R Z5768 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3124 45),(R (R Z6926 u16 16) u70 70),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4512 u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1830 107),Z5216,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),Z5864,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3357,(R Z7073 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z1002,Z4656,Z1002,Z1002⟩,⟨Z2017,(R (R Z5375 u84 84) u96 96),Z2017,Z2017⟩,⟨Z2757,Z6488,Z2757,Z2757⟩,⟨Z3604,(R (R Z7365 u16 16) u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7411,(R u65 Z21 65)⟩,⟨Z1099,Z4716,Z1099,Z1099⟩,⟨Z2057,(R Z5408 u84 84),Z2057,Z2057⟩,⟨Z2782,(R Z6720 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z206 1),Z3895,Z7576,(R u1 Z206 1)⟩,⟨(R Z1223 u23 23),(R Z4860 u96 96),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2226 107),(R Z5700 u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2892 u128 128),(R Z6848 u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z400 u70 70),Z4224,Z7803,(R Z400 u70 70)⟩,⟨Z1584,(R (R Z5000 u76 76) u91 91),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5795,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3189,(R Z6963 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z756,(R Z4556 u96 96),Z756,Z756⟩,⟨Z1882,(R Z5272 u96 96),Z1882,Z1882⟩,⟨(R u49 Z2591 49),(R Z6070 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3433,Z7146,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z7453 u94 94),(R u1 Z38 1)⟩,⟨Z1115,(R Z4746 u76 76),Z1115,Z1115⟩,⟨Z2078,Z5462,Z2078,Z2078⟩,⟨Z2819,Z6743,Z2819,Z2819⟩⟩,⟨⟨Z300,(R Z4012 u96 96),Z7623,Z300⟩,⟨(R u92 (R u90 Z1335 90) 92),Z4878,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u43 Z2243 43),Z5724,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u90 Z2976 90) 124),Z6866,(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4288 u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5023 u76 76),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),Z5818,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u128 128),(R (R Z7002 u70 70) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4584 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),Z5302,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2659 124),Z6302,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3496,Z7234,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,Z7479,(R u1 Z91 1)⟩,⟨(R u87 Z1180 87),(R Z4784 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2094,Z5483,Z2094,Z2094⟩,⟨Z2844,Z6786,Z2844,Z2844⟩⟩,⟨⟨(R u87 Z340 87),Z4042,Z7669,(R u87 Z340 87)⟩,⟨Z1466,Z4899,Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z5754 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),(R Z6897 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4366,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1781,(R Z5050 u76 76),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z5843,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R Z7024 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R Z958 u23 23),Z4620,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1981,(R Z5325 u84 84),Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z6426,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3547,(R (R Z7334 u16 16) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z156,Z3842,(R Z7537 u94 94),Z156⟩,⟨(R u87 Z1197 87),Z4809,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2177,(R Z5658 u91 91),Z2177,Z2177⟩,⟨Z2863,Z6810,Z2863,Z2863⟩⟩,⟨⟨Z369,(R Z4100 u76 76),(R Z7774 u94 94),Z369⟩,⟨(R Z1517 u94 94),(R (R Z4946 u76 76) u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R Z5773 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3139 109),(R Z6933 u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u78 Z698 78),Z4520,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1850,Z5221,Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R Z5968 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3378,Z7089,Z3378,Z3378⟩⟩,⟨⟨Z1042,Z4666,Z1042,Z1042⟩,⟨Z2026,(R (R Z5380 u84 84) u96 96),Z2026,Z2026⟩,⟨Z2763,(R Z6578 u94 94),Z2763,Z2763⟩,⟨Z3618,(R Z7370 u16 16),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7417,(R u65 Z25 65)⟩,⟨Z1103,Z4730,Z1103,Z1103⟩,⟨Z2061,(R Z5414 u84 84),Z2061,Z2061⟩,⟨Z2786,(R Z6725 u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z237 65),(R Z3975 u76 76),(R Z7599 u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1230 87),(R Z4864 u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2230 107),(R Z5707 u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R Z6852 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z4236,Z7810,Z406⟩,⟨(R u87 Z1612 87),(R Z5005 u76 76),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5800,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6967 u70 70),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z774,(R Z4562 u96 96),Z774,Z774⟩,⟨Z1886,Z5278,Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z6140,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3439,Z7152,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7457 u94 94),(R u1 Z42 1)⟩,⟨Z1134,(R Z4768 u84 84),Z1134,Z1134⟩,⟨Z2082,(R Z5466 u96 96),Z2082,Z2082⟩,⟨(R u87 Z2823 87),Z6756,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z315,Z4020,(R Z7653 u94 94),Z315⟩,⟨(R u90 Z1342 90),Z4883,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2249 43),Z5734,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2984 124),Z6872,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4306 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1731,(R Z5028 u76 76),Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z5823,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3266 64),(R (R Z7006 u70 70) u94 94),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4588 u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1950,Z5308,Z1950,Z1950⟩,⟨Z2666,Z6320,Z2666,Z2666⟩,⟨Z3503,(R Z7261 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,Z7496,(R u65 Z116 65)⟩,⟨(R u87 Z1184 87),(R Z4793 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2098,Z5492,Z2098,Z2098⟩,⟨(R u64 Z2848 64),Z6790,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u87 Z345 87),Z4047,Z7676,(R u87 Z345 87)⟩,⟨Z1472,(R Z4922 u76 76),Z1472,Z1472⟩,⟨(R u109 Z2316 109),(R Z5759 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z6908 u70 70) u94 94),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z618,(R (R Z4476 u91 91) u96 96),Z618,Z618⟩,⟨(R u43 Z1792 43),(R Z5193 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),Z5849,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,(R Z7053 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4632,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1991 u70 70),(R (R Z5362 u84 84) u91 91),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2726 113),Z6442,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3555,(R Z7338 u16 16),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,Z3854,Z7544,Z161⟩,⟨Z1201,(R Z4843 u91 91),Z1201,Z1201⟩,⟨Z2203,(R (R Z5663 u91 91) u96 96),Z2203,Z2203⟩,⟨Z2872,Z6814,Z2872,Z2872⟩⟩,⟨⟨(R Z378 u16 16),(R Z4114 u76 76),(R Z7779 u94 94),(R Z378 u16 16)⟩,⟨Z1534,(R (R Z4954 u76 76) u91 91),Z1534,Z1534⟩,⟨(R u45 Z2335 45),(R Z5778 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3147 109),(R Z6939 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4528,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1859,(R Z5254 u91 91),Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R Z5996 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7109 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z1067,Z4676,Z1067,Z1067⟩,⟨Z2044,(R Z5384 u84 84),Z2044,Z2044⟩,⟨Z2770,Z6605,Z2770,Z2770⟩,⟨Z3635,(R Z7383 u16 16),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,Z7399,(R u1 Z8 1)⟩,⟨(R u87 Z1082 87),Z4694,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2050,(R Z5392 u84 84),Z2050,Z2050⟩,⟨Z2775,Z6632,Z2775,Z2775⟩⟩,⟨⟨(R Z189 u76 76),Z3875,Z7558,(R Z189 u76 76)⟩,⟨Z1216,Z4852,Z1216,Z1216⟩,⟨(R u43 Z2214 43),(R (R Z5670 u91 91) u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2882,Z6823,Z2882,Z2882⟩⟩,⟨⟨Z387,Z4196,(R Z7785 u94 94),Z387⟩,⟨Z1572,(R Z4960 u76 76),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5785 u96 96),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3162 64),(R Z6944 u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4540,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1870,Z5263,Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R Z6044 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3394,(R Z7137 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z7426,(R u65 Z30 65)⟩,⟨Z1108,(R Z4736 u76 76),Z1108,Z1108⟩,⟨Z2066,(R Z5453 u91 91),Z2066,Z2066⟩,⟨(R Z2811 u23 23),Z6734,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z263,(R Z3987 u84 84),Z7606,Z263⟩,⟨Z1254,Z4870,Z1254,Z1254⟩,⟨(R u107 Z2236 107),(R Z5712 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2952,Z6858,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),Z4250,Z7828,(R u65 Z446 65)⟩,⟨Z1627,(R (R Z5013 u76 76) u96 96),Z1627,Z1627⟩,⟨(R Z2457 u16 16),Z5807,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3216 64),(R Z6975 u70 70),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z4570 u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨(R u45 Z1892 45),Z5288,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z6236 u16 16),Z2626,Z2626⟩,⟨Z3465,(R Z7184 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,Z7463,(R u65 Z64 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4775,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2087,(R Z5472 u96 96),Z2087,Z2087⟩,⟨(R u87 Z2832 87),(R Z6772 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z329 87),Z4028,(R Z7658 u94 94),(R u87 Z329 87)⟩,⟨(R u90 Z1353 90),Z4889,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2273 107),Z5743,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2990 90),(R (R Z6885 u16 16) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4332 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1768,(R Z5040 u76 76),Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z5830,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3274 64),(R Z7012 u70 70),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4602,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1962,(R (R Z5317 u84 84) u96 96),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6402,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3519,(R Z7302 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,Z7507,(R u65 Z127 65)⟩,⟨(R u87 Z1189 87),(R Z4801 u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5499,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z6799,Z2853,Z2853⟩⟩,⟨⟨Z356,(R Z4080 u76 76),(R Z7701 u94 94),Z356⟩,⟨Z1506,(R Z4935 u76 76),Z1506,Z1506⟩,⟨(R u109 Z2323 109),(R Z5764 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),(R (R Z6920 u16 16) u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4498 u91 91),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1819 107),(R Z5210 u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),Z5858,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,Z7068,Z3328,Z3328⟩⟩,⟨⟨Z996,Z4650,Z996,Z996⟩,⟨Z1996,(R Z5372 u84 84),Z1996,Z1996⟩,⟨Z2754,Z6464,Z2754,Z2754⟩,⟨Z3598,(R (R Z7362 u16 16) u94 94),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,Z7406,(R u1 Z18 1)⟩,⟨Z1096,Z4706,Z1096,Z1096⟩,⟨Z2054,(R Z5402 u84 84),Z2054,Z2054⟩,⟨Z2779,(R Z6716 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3886,Z7572,(R (R Z193 u76 76) u84 84)⟩,⟨Z1220,Z4857,Z1220,Z1220⟩,⟨(R u43 Z2223 43),(R Z5691 u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,Z6831,Z2889,Z2889⟩⟩,⟨⟨Z397,Z4218,(R Z7792 u94 94),Z397⟩,⟨Z1578,(R Z4965 u76 76),Z1578,Z1578⟩,⟨(R u109 Z2363 109),Z5791,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3174 64),(R Z6955 u70 70),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z750,Z4551,Z750,Z750⟩,⟨Z1876,(R Z5269 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R Z6056 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3417,(R Z7141 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7430,Z35⟩,⟨Z1112,(R Z4743 u76 76),Z1112,Z1112⟩,⟨Z2072,Z5457,Z2072,Z2072⟩,⟨Z2816,Z6740,Z2816,Z2816⟩⟩,⟨⟨(R Z271 u14 14),(R Z4009 u96 96),Z7613,(R Z271 u14 14)⟩,⟨(R u90 Z1286 90),Z4875,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2240 107),Z5720,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2972 u26 26) u60 60),Z6863,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z474,(R Z4270 u84 84),Z7837,Z474⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5017 u76 76) u96 96),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R Z2484 u128 128),Z5813,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3252,(R Z6980 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4581 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1924 109),Z5297,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,(R (R Z6260 u16 16) u94 94),Z2651,Z2651⟩,⟨Z3491,(R Z7218 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7474,(R u65 Z71 65)⟩,⟨(R u87 Z1177 87),Z4780,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2091,Z5477,Z2091,Z2091⟩,⟨Z2841,Z6781,Z2841,Z2841⟩⟩,⟨⟨Z333,Z4034,Z7664,Z333⟩,⟨(R Z1382 u28 28),Z4894,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2301 45),Z5749,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z6892 u70 70) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z567,Z4352,Z567,Z567⟩,⟨Z1778,(R Z5046 u76 76),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z5837,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3284 64),(R Z7018 u70 70),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4614,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1969,(R Z5321 u84 84),Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R Z6416 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3525,(R Z7320 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3825,(R Z7534 u94 94),Z141⟩,⟨(R u87 Z1193 87),Z4805,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,Z5505,Z2155,Z2155⟩,⟨(R u64 Z2858 64),Z6803,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z363,(R Z4092 u76 76),(R Z7771 u94 94),Z363⟩,⟨(R Z1514 u94 94),(R (R (R Z4942 u76 76) u84 84) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),(R Z5769 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3125 45),(R (R Z6927 u16 16) u70 70),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4514 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1833,Z5217,Z1833,Z1833⟩,⟨(R u49 Z2529 49),Z5865,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩,⟨⟨Z1005,Z4658,Z1005,Z1005⟩,⟨Z2018,(R (R Z5376 u84 84) u96 96),Z2018,Z2018⟩,⟨Z2759,(R Z6572 u94 94),Z2759,Z2759⟩,⟨Z3613,(R (R Z7366 u16 16) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7414 u94 94),(R u65 Z22 65)⟩,⟨Z1100,Z4718,Z1100,Z1100⟩,⟨Z2058,(R Z5410 u84 84),Z2058,Z2058⟩,⟨Z2783,(R (R Z6722 u70 70) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z231 65),Z3958,Z7584,(R u65 Z231 65)⟩,⟨(R Z1224 u23 23),(R Z4861 u96 96),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2227 107),(R Z5701 u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,(R Z6849 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z402 u70 70),Z4228,Z7804,(R Z402 u70 70)⟩,⟨Z1585,(R (R Z5001 u76 76) u91 91),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5796,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3201,(R Z6964 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z758,(R Z4558 u96 96),Z758,Z758⟩,⟨Z1883,(R Z5273 u96 96),Z1883,Z1883⟩,⟨(R u113 Z2602 113),(R Z6072 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,Z7147,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R Z7454 u94 94),(R u1 Z39 1)⟩,⟨Z1122,(R Z4747 u76 76),Z1122,Z1122⟩,⟨Z2079,Z5463,Z2079,Z2079⟩,⟨(R u87 Z2820 87),Z6744,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z302,Z4015,Z7624,Z302⟩,⟨(R u92 (R u90 Z1336 90) 92),Z4879,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u43 Z2244 43),Z5728,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,Z6869,Z2978,Z2978⟩⟩,⟨⟨(R u78 Z492 78),(R Z4294 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5024 u76 76),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2491 49),Z5819,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3261 u128 128),(R (R Z7003 u70 70) u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4585 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,Z5303,Z1939,Z1939⟩,⟨Z2660,Z6304,Z2660,Z2660⟩,⟨Z3498,(R Z7257 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,Z7480,(R u1 Z100 1)⟩,⟨(R u87 Z1181 87),(R Z4788 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2095,Z5486,Z2095,Z2095⟩,⟨(R u64 Z2845 64),Z6787,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z341,Z4043,Z7671,Z341⟩,⟨Z1467,Z4900,Z1467,Z1467⟩,⟨(R u109 Z2313 109),(R Z5755 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3042 107),(R Z6898 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z589 u28 28),Z4368,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1782,(R Z5052 u76 76),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z5845,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z7027 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R Z959 u23 23),Z4622,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1983,(R Z5326 u84 84),Z1983,Z1983⟩,⟨(R u113 Z2719 113),Z6430,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3550,(R Z7335 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z158,Z3847,Z7540,Z158⟩,⟨(R u87 Z1198 87),Z4811,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2178,(R Z5659 u91 91),Z2178,Z2178⟩,⟨Z2867,Z6811,Z2867,Z2867⟩⟩,⟨⟨Z372,(R Z4104 u76 76),(R Z7776 u94 94),Z372⟩,⟨Z1521,(R (R Z4948 u76 76) u84 84),Z1521,Z1521⟩,⟨(R u45 Z2331 45),(R Z5774 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3141 109),(R Z6934 u70 70),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u78 Z710 78),Z4522,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1853,(R Z5247 u91 91),Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z5978,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3380,(R Z7098 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z1063 u23 23),Z4667,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2028,(R (R Z5381 u84 84) u96 96),Z2028,Z2028⟩,⟨Z2764,(R Z6580 u94 94),Z2764,Z2764⟩,⟨Z3620,(R Z7373 u16 16),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7418,(R u65 Z26 65)⟩,⟨Z1104,Z4731,Z1104,Z1104⟩,⟨Z2062,(R Z5417 u84 84),Z2062,Z2062⟩,⟨Z2787,(R Z6727 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z3982,(R Z7600 u94 94),(R u65 Z239 65)⟩,⟨(R u87 Z1231 87),(R Z4866 u96 96),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2232 107),(R Z5708 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z6853 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4238,Z7818,(R u1 Z414 1)⟩,⟨(R u87 Z1613 87),(R Z5008 u76 76),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5801,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6968 u70 70),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z776,(R Z4563 u96 96),Z776,Z776⟩,⟨Z1887,Z5281,Z1887,Z1887⟩,⟨(R u113 Z2612 113),Z6148,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,Z7160,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7458 u94 94),(R u1 Z43 1)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4769,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2083,(R Z5467 u96 96),Z2083,Z2083⟩,⟨Z2827,Z6758,Z2827,Z2827⟩⟩,⟨⟨Z318,Z4022,(R Z7654 u94 94),Z318⟩,⟨(R u90 Z1343 90),Z4884,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2251 43),Z5736,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u90 Z2985 90) 124),Z6874,(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨Z512,(R Z4310 u84 84),Z512,Z512⟩,⟨Z1742,(R Z5030 u76 76),Z1742,Z1742⟩,⟨(R u49 Z2499 49),Z5824,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3267 64),(R (R Z7007 u70 70) u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z905 u26 26),Z4592,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1955,Z5309,Z1955,Z1955⟩,⟨(R u124 Z2668 124),Z6334,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3505,(R Z7294 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,Z7497,(R u65 Z117 65)⟩,⟨(R u87 Z1185 87),(R Z4794 u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2099,Z5493,Z2099,Z2099⟩,⟨(R u64 Z2849 64),Z6793,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u87 Z346 87),Z4048,Z7678,(R u87 Z346 87)⟩,⟨Z1473,(R Z4926 u76 76),Z1473,Z1473⟩,⟨(R u109 Z2317 109),(R Z5760 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z6913 u70 70),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4480 u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1793 43),(R Z5197 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),Z5852,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,(R Z7056 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z990,Z4636,Z990,Z990⟩,⟨(R Z1992 u70 70),(R (R Z5363 u84 84) u96 96),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2734,Z6452,Z2734,Z2734⟩,⟨Z3557,(R Z7339 u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z7546,Z162⟩,⟨Z1212,(R Z4845 u91 91),Z1212,Z1212⟩,⟨Z2204,(R (R Z5664 u91 91) u96 96),Z2204,Z2204⟩,⟨Z2873,Z6815,Z2873,Z2873⟩⟩,⟨⟨(R Z379 u16 16),(R Z4116 u76 76),(R Z7780 u94 94),(R Z379 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z4955 u76 76),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2337 45),(R Z5779 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3150 109),(R Z6940 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4532,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1862,(R Z5256 u91 91),Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z6006,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3388,Z7110,Z3388,Z3388⟩⟩,⟨⟨(R Z1068 u23 23),Z4678,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2046,(R Z5385 u84 84),Z2046,Z2046⟩,⟨Z2771,Z6610,Z2771,Z2771⟩,⟨Z3637,(R Z7390 u16 16),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31564 ok31564)
