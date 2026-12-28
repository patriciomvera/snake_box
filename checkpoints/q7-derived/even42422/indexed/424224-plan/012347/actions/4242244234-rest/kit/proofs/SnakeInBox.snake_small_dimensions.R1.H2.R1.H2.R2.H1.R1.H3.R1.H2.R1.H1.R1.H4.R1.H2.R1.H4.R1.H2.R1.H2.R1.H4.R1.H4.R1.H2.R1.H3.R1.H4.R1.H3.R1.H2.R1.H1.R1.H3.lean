import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s36457 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202005) (lf 7331836686534664) (lf 3589)) (node (lf 14103629321) (lf 13424771230766) (lf 14103629321) (lf 14103629321)) (node (lf 7473132551373956) (lf 7893826718952472) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 26511909) (lf 12530313882670) (lf 26511909) (lf 26511909))) (node (node (lf 22722974341) (lf 200005) (lf 6203739358644244) (lf 22722974341)) (node (lf 6589009423) (lf 14595960645708) (lf 6589009423) (lf 6589009423)) (node (lf 16247379040970) (lf 14039999600670) (lf 16247379040970) (lf 16247379040970)) (node (lf 28613165) (lf 14043233425462) (lf 28613165) (lf 28613165))) (node (node (lf 13383187) (lf 214393) (lf 8319477040074790) (lf 13383187)) (node (lf 10774259140674578) (lf 17065016619048) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 45651) (lf 8741138678726686) (lf 45651) (lf 45651)) (node (lf 64349909) (lf 14596199980096) (lf 64349909) (lf 64349909))) (node (node (lf 57750676) (lf 15415080173592) (lf 9023579219876920) (lf 57750676)) (node (lf 33468797593) (lf 27686664270) (lf 33468797593) (lf 33468797593)) (node (lf 8811378329097370) (lf 23369112620) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 6886012574028586078) (lf 28364526604) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 99987) (lf 207141) (lf 12114504722444) (lf 99987)) (node (lf 24876765863) (lf 15417633194038) (lf 24876765863) (lf 24876765863)) (node (lf 14114132551) (lf 14588952215576) (lf 14114132551) (lf 14114132551)) (node (lf 29150759) (lf 15416541872174) (lf 29150759) (lf 29150759))) (node (node (lf 11279883) (lf 213327) (lf 9021512803721236) (lf 11279883)) (node (lf 25682075307) (lf 17070935568468) (lf 25682075307) (lf 25682075307)) (node (lf 8389164252632206) (lf 12528166399006) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6597710727469374510) (lf 26862452794) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 55915157) (lf 213375) (lf 8317828309491754) (lf 55915157)) (node (lf 64309909) (lf 23391666222) (lf 64309909) (lf 64309909)) (node (lf 126675) (lf 22581106728) (lf 126675) (lf 126675)) (node (lf 66973415) (lf 7473132521691208) (lf 66973415) (lf 66973415))) (node (node (lf 38679904286) (lf 26213905438) (lf 9023170124238928) (lf 38679904286)) (node (lf 17062723119) (lf 10878095211544) (lf 17062723119) (lf 17062723119)) (node (lf 65119) (lf 15417615608876) (lf 65119) (lf 65119)) (node (lf 131713) (lf 16383600024618) (lf 131713) (lf 131713)))) (node (node (node (lf 51726981) (lf 213295) (lf 12668020744204) (lf 51726981)) (node (lf 8175442375035016) (lf 51181626) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8177645701663940) (lf 14039206893592) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 27562537) (lf 8951422426589230) (lf 27562537) (lf 27562537))) (node (node (lf 10615537167) (lf 215387) (lf 6908253586874404) (lf 10615537167)) (node (lf 32128196263) (lf 12527383637016) (lf 32128196263) (lf 32128196263)) (node (lf 28105874065) (lf 21238936606) (lf 28105874065) (lf 28105874065)) (node (lf 29151793) (lf 14595931543610) (lf 29151793) (lf 29151793))) (node (node (lf 41758355) (lf 42803264) (lf 8598067143015472) (lf 41758355)) (node (lf 24878337687) (lf 24465438774) (lf 24878337687) (lf 24878337687)) (node (lf 23368217) (lf 17065010295848) (lf 23368217) (lf 23368217)) (node (lf 33485083321) (lf 14183625169996) (lf 33485083321) (lf 33485083321))) (node (node (lf 60117669) (lf 22591330344) (lf 60117669) (lf 60117669)) (node (lf 34275679903) (lf 7470652178059288) (lf 34275679903) (lf 34275679903)) (node (lf 54885) (lf 28476211244) (lf 54885) (lf 54885)) (node (lf 17346904641) (lf 7328125834763272) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 70153) (lf 205113) (lf 17624968783884) (lf 70153)) (node (lf 14642600491) (lf 33337176128) (lf 14642600491) (lf 14642600491)) (node (lf 8247326714725514) (lf 17475181279256) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28628523) (lf 14180660314166) (lf 28628523) (lf 28628523))) (node (node (lf 27829026447) (lf 207209) (lf 7330054006658086) (lf 27829026447)) (node (lf 8737020457) (lf 21244182558) (lf 8737020457) (lf 8737020457)) (node (lf 109267) (lf 8950595645378590) (lf 109267) (lf 109267)) (node (lf 65923827) (lf 33318563898) (lf 65923827) (lf 65923827))) (node (node (lf 14863981684872) (lf 13421544225816) (lf 9023990462998576) (lf 14863981684872)) (node (lf 16255315481) (lf 33323806784) (lf 16255315481) (lf 16255315481)) (node (lf 47643) (lf 7895340694935592) (lf 47643) (lf 47643)) (node (lf 32831091) (lf 8952251355283534) (lf 32831091) (lf 32831091))) (node (node (lf 31050256007) (lf 17596460) (lf 31050256007) (lf 31050256007)) (node (lf 104131) (lf 6415533324393496) (lf 104131) (lf 104131)) (node (lf 124651) (lf 27412961324) (lf 124651) (lf 124651)) (node (lf 201987) (lf 7330049980126216) (lf 201987) (lf 201987))))) (node (node (node (node (lf 34323) (lf 214297) (lf 8177086256685064) (lf 34323)) (node (lf 7661177353) (lf 14594747181102) (lf 7661177353) (lf 7661177353)) (node (lf 101959) (lf 20417901592) (lf 101959) (lf 101959)) (node (lf 61196965) (lf 7893829671742510) (lf 61196965) (lf 61196965))) (node (node (lf 27017945737) (lf 197959) (lf 6485626654315540) (lf 27017945737)) (node (lf 8468059687) (lf 27423209548) (lf 8468059687) (lf 8468059687)) (node (lf 10892383759) (lf 17063668111390) (lf 10892383759) (lf 10892383759)) (node (lf 31871060172) (lf 14180672379958) (lf 31871060172) (lf 31871060172))) (node (node (lf 11415071251) (lf 221561) (lf 6908254392180778) (lf 11415071251)) (node (lf 16654588003474) (lf 37778476) (lf 16654588003474) (lf 16654588003474)) (node (lf 42567) (lf 8953894180286494) (lf 42567) (lf 42567)) (node (lf 17075377129684) (lf 17482429013056) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 5155429569463331854) (lf 21917399064) (lf 8177093504442430) (lf 5155429569463331854)) (node (lf 11056284949046314) (lf 28491970644) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 32817757) (lf 14179586563116) (lf 32817757) (lf 32817757)) (node (lf 34560931575) (lf 17612083865108) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 5509637) (lf 202023) (lf 12666410125324) (lf 5509637)) (node (lf 23800924809) (lf 17480967322678) (lf 23800924809) (lf 23800924809)) (node (lf 5911824443228325896) (lf 17475181248536) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64869095) (lf 8739491558756398) (lf 64869095) (lf 64869095))) (node (node (lf 44906123) (lf 221519) (lf 6203878945082404) (lf 44906123)) (node (lf 23802498703) (lf 17072546181216) (lf 23802498703) (lf 23802498703)) (node (lf 10892384841) (lf 7471615056047134) (lf 10892384841) (lf 10892384841)) (node (lf 34288291503) (lf 30089969722) (lf 34288291503) (lf 34288291503))) (node (node (lf 76421) (lf 221567) (lf 9023577340828714) (lf 76421)) (node (lf 7664854567) (lf 15416554471470) (lf 7664854567) (lf 7664854567)) (node (lf 102039) (lf 11979770059816) (lf 102039) (lf 102039)) (node (lf 127609) (lf 7473269960645704) (lf 127609) (lf 127609))) (node (node (lf 26147) (lf 13770109259806) (lf 8601235755161704) (lf 26147)) (node (lf 17062196791) (lf 7469964983286808) (lf 17062196791) (lf 17062196791)) (node (lf 130783) (lf 16806956) (lf 130783) (lf 130783)) (node (lf 17347443265) (lf 17620552187952) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 10228231) (lf 201009) (lf 16241447165964) (lf 10228231)) (node (lf 5370334616419582986) (lf 26894700608) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177645701663880) (lf 8739900922829848) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481412265) (lf 17065816682542) (lf 33481412265) (lf 33481412265))) (node (node (lf 27821153931) (lf 213345) (lf 9019315927932964) (lf 27821153931)) (node (lf 8386960926004390) (lf 14039212136472) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 30253882057) (lf 14177439088670) (lf 30253882057) (lf 30253882057)) (node (lf 28627537) (lf 17482160576570) (lf 28627537) (lf 28627537))) (node (node (lf 48049799) (lf 27431608396) (lf 9020691928090672) (lf 48049799)) (node (lf 6697699689188502) (lf 27418204218) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 65385173) (lf 14178781265960) (lf 65385173) (lf 65385173)) (node (lf 34559349465) (lf 14595942033484) (lf 34559349465) (lf 34559349465))) (node (node (lf 7394315783) (lf 26216529960) (lf 7394315783) (lf 7394315783)) (node (lf 34141461662) (lf 11977602127896) (lf 34141461662) (lf 34141461662)) (node (lf 58983) (lf 34124365868) (lf 58983) (lf 58983)) (node (lf 33866305) (lf 5851894024521736) (lf 33866305) (lf 33866305)))) (node (node (node (lf 9293627404848132) (lf 219451) (lf 6204150870201358) (lf 9293627404848132)) (node (lf 6588484109) (lf 51181632) (lf 6588484109) (lf 6588484109)) (node (lf 10354461197) (lf 11566095290398) (lf 10354461197) (lf 10354461197)) (node (lf 65919723) (lf 24460165174) (lf 65919723) (lf 65919723))) (node (node (lf 7259959083209862) (lf 211313) (lf 7330466323521574) (lf 7259959083209862)) (node (lf 10700453750265896) (lf 14589773260830) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 109141) (lf 8739764289181726) (lf 109141) (lf 109141)) (node (lf 125557) (lf 14183076237376) (lf 125557) (lf 125557))) (node (node (lf 14868143220872) (lf 13423691717656) (lf 7331843128985656) (lf 14868143220872)) (node (lf 16255308313) (lf 15420044132424) (lf 16255308313) (lf 16255308313)) (node (lf 6237280849675981850) (lf 7895478133890088) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66975475) (lf 15421649502292) (lf 66975475) (lf 66975475))) (node (node (lf 8104935117636742) (lf 27423184940) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 13578310213) (lf 7189589516114968) (lf 13578310213) (lf 13578310213)) (node (lf 124579) (lf 27681397804) (lf 124579) (lf 124579)) (node (lf 207763) (lf 8174887233413128) (lf 207763) (lf 207763))))) (node (node (node (node (lf 83589) (lf 217375) (lf 9021511193108488) (lf 83589)) (node (lf 14107828777) (lf 26218133550) (lf 14107828777) (lf 14107828777)) (node (lf 5876288089845695494) (lf 14588952212504) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64342725) (lf 14591905002542) (lf 64342725) (lf 64342725))) (node (node (lf 7047339141565572) (lf 216393) (lf 8315626333429780) (lf 7047339141565572)) (node (lf 14910510607) (lf 14596229081166) (lf 14910510607) (lf 14910510607)) (node (lf 6020121941324106766) (lf 11978410581022) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29152847) (lf 14592989243446) (lf 29152847) (lf 29152847))) (node (node (lf 18977855382532) (lf 212349) (lf 9019316733239338) (lf 18977855382532)) (node (lf 125619) (lf 27686640684) (lf 125619) (lf 125619)) (node (lf 60951) (lf 22563805224) (lf 60951) (lf 60951)) (node (lf 31780455) (lf 17483234322496) (lf 31780455) (lf 31780455))) (node (node (lf 15281266961550) (lf 11566791020574) (lf 8390123883911230) (lf 15281266961550)) (node (lf 8740697655) (lf 17484849675360) (lf 8740697655) (lf 8740697655)) (node (lf 59095765) (lf 23386414124) (lf 59095765) (lf 59095765)) (node (lf 34560929471) (lf 14523744937002) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 18094597) (lf 197931) (lf 12116920650764) (lf 18094597)) (node (lf 24876765833) (lf 27431573562) (lf 24876765833) (lf 24876765833)) (node (lf 31325523653) (lf 7895063669542936) (lf 31325523653) (lf 31325523653)) (node (lf 62770855) (lf 8739766436665390) (lf 62770855) (lf 62770855))) (node (node (lf 10346568197) (lf 217429) (lf 6204153822991396) (lf 10346568197)) (node (lf 32124526223) (lf 17484863044704) (lf 32124526223) (lf 32124526223)) (node (lf 21274185) (lf 8949358694788126) (lf 21274185) (lf 21274185)) (node (lf 16455422287022) (lf 14045636759610) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 77335) (lf 26212376600) (lf 6697698719199280) (lf 77335)) (node (lf 8470160935) (lf 24465404982) (lf 8470160935) (lf 8470160935)) (node (lf 25473621) (lf 7893828866436136) (lf 25473621) (lf 25473621)) (node (lf 16271069753) (lf 8740319682144328) (lf 16271069753) (lf 16271069753))) (node (node (lf 91811) (lf 14594742986782) (lf 91811) (lf 91811)) (node (lf 8470158879) (lf 8947708622027800) (lf 8470158879) (lf 8470158879)) (node (lf 34553051857) (lf 28476208172) (lf 34553051857) (lf 34553051857)) (node (lf 33881697) (lf 17622164897848) (lf 33881697) (lf 33881697)))) (node (node (node (lf 39654023) (lf 199987) (lf 13493731356684) (lf 39654023)) (node (lf 31587128971) (lf 27700010048) (lf 31587128971) (lf 31587128971)) (node (lf 28088907) (lf 8740313239693336) (lf 28088907) (lf 28088907)) (node (lf 33481396905) (lf 14043220833334) (lf 33481396905) (lf 33481396905))) (node (node (lf 23529857679) (lf 220075) (lf 8316178236731428) (lf 23529857679)) (node (lf 8386960790473870) (lf 17062869135384) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 15421268400328) (lf 21238939678) (lf 15421268400328) (lf 15421268400328)) (node (lf 12956659814027344) (lf 17482429013050) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 14955029) (lf 28505350228) (lf 8319478382252080) (lf 14955029)) (node (lf 8668436978551958) (lf 33323806778) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 59093657) (lf 22581116968) (lf 59093657) (lf 59093657)) (node (lf 9024343486091480) (lf 8952251086848076) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 5299825683971458054) (lf 15415754145832) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071665) (lf 13764315338776) (lf 17071665) (lf 17071665)) (node (lf 120549) (lf 15420031537196) (lf 120549) (lf 120549)) (node (lf 34560667872) (lf 8314800089090056) (lf 34560667872) (lf 34560667872)))) (node (node (node (lf 20573393543) (lf 211265) (lf 6908250634084366) (lf 20573393543)) (node (lf 10562739784406052) (lf 14183106911304) (lf 10562739784406052) (lf 10562739784406052)) (node (lf 5984586550283113540) (lf 7892865451577374) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772939) (lf 7895067696074806) (lf 62772939) (lf 62772939))) (node (node (lf 28097979017) (lf 218023) (lf 9019316196368422) (lf 28097979017)) (node (lf 46488720) (lf 17475991305246) (lf 46488720) (lf 46488720)) (node (lf 6128138514200037396) (lf 7895476791712798) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 16808995429) (lf 26876088384) (lf 16808995429) (lf 16808995429))) (node (node (lf 15480331) (lf 21917368344) (lf 8317830188539960) (lf 15480331)) (node (lf 48590489) (lf 14595947276364) (lf 48590489) (lf 48590489)) (node (lf 113307) (lf 8740315387177000) (lf 113307) (lf 113307)) (node (lf 6849983639570143324) (lf 8953903038656608) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 7661178405) (lf 30115938348) (lf 7661178405) (lf 7661178405)) (node (lf 5840189336935760900) (lf 8737701899557912) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28627557) (lf 28486707244) (lf 28627557) (lf 28627557)) (node (lf 198921) (lf 7331012052807688) (lf 198921) (lf 198921))))) (node (node (node (node (lf 83591) (lf 198949) (lf 9023435338471432) (lf 83591)) (node (lf 5335924988247821320) (lf 26220199990) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 60661447) (lf 17475181245464) (lf 60661447) (lf 60661447)) (node (lf 118375) (lf 13767268139054) (lf 118375) (lf 118375))) (node (node (lf 7048439728771716) (lf 215373) (lf 8386957150813204) (lf 7048439728771716)) (node (lf 5442533085787212814) (lf 27700033614) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 32132931215) (lf 7471065300229150) (lf 32132931215) (lf 32132931215)) (node (lf 33349199) (lf 8952248134058038) (lf 33349199) (lf 33349199))) (node (node (lf 76435) (lf 219517) (lf 9019866489057322) (lf 76435)) (node (lf 64320149) (lf 37812268) (lf 64320149) (lf 64320149)) (node (lf 111303) (lf 14178781255720) (lf 111303) (lf 111303)) (node (lf 66974455) (lf 33318563904) (lf 66974455) (lf 66974455))) (node (node (lf 25461279) (lf 13423693290526) (lf 8319481066606660) (lf 25461279)) (node (lf 8740695599) (lf 10878089968664) (lf 8740695599) (lf 8740695599)) (node (lf 113365) (lf 13768341875756) (lf 113365) (lf 113365)) (node (lf 9024756340341950) (lf 14527771484202) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 39129733) (lf 208171) (lf 12667215434764) (lf 39129733)) (node (lf 8175442375036068) (lf 30107549754) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 28104297097) (lf 7262019845134360) (lf 28104297097) (lf 28104297097)) (node (lf 119401) (lf 7895478939196462) (lf 119401) (lf 119401))) (node (node (lf 9434640309031940) (lf 217431) (lf 8596691142857764) (lf 9434640309031940)) (node (lf 25681548943) (lf 34142485628) (lf 25681548943) (lf 25681548943)) (node (lf 25469517) (lf 14177439085598) (lf 25469517) (lf 25469517)) (node (lf 33873517) (lf 17069305270330) (lf 33873517) (lf 33873517))) (node (node (lf 40185491) (lf 26218143790) (lf 9019867294363696) (lf 40185491)) (node (lf 5588619149531696150) (lf 14180677622838) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 25473609) (lf 13766462829608) (lf 25473609) (lf 25473609)) (node (lf 6777925770117427256) (lf 8952250549977160) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 5263725831013024772) (lf 17068644167710) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5733016363415923758) (lf 11565288411160) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 17622443342040) (lf 34124362796) (lf 17622443342040) (lf 17622443342040)) (node (lf 17346916961) (lf 17623895038035) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 52240007) (lf 210231) (lf 16379960389644) (lf 52240007)) (node (lf 31451858058) (lf 30107549760) (lf 31451858058) (lf 31451858058)) (node (lf 53843595) (lf 15413596438552) (lf 53843595) (lf 53843595)) (node (lf 8741766846058664) (lf 24460162102) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27824823947) (lf 204131) (lf 8177090014781476) (lf 27824823947)) (node (lf 12869165) (lf 21244172318) (lf 12869165) (lf 12869165)) (node (lf 108115) (lf 7472852006637598) (lf 108115) (lf 108115)) (node (lf 12956659812966448) (lf 17483234322490) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 5047131659050690568) (lf 33337188472) (lf 8390122004863024) (lf 5047131659050690568)) (node (lf 8739122713) (lf 27418204224) (lf 8739122713) (lf 8739122713)) (node (lf 8741146621743256) (lf 7472853348814888) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 9024343482937528) (lf 7895895551027278) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 31050257063) (lf 42759212) (lf 31050257063) (lf 31050257063)) (node (lf 35395) (lf 15413589071896) (lf 35395) (lf 35395)) (node (lf 120551) (lf 14183613110316) (lf 120551) (lf 120551)) (node (lf 197891) (lf 8174200038640648) (lf 197891) (lf 197891)))) (node (node (node (lf 27017941639) (lf 219457) (lf 8597100506931214) (lf 27017941639)) (node (lf 8468586027) (lf 17069324955720) (lf 8468586027) (lf 8468586027)) (node (lf 31864494789) (lf 12528165345310) (lf 31864494789) (lf 31864494789)) (node (lf 8812479994762410) (lf 7262023871666230) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27963499150) (lf 207221) (lf 7331428396203046) (lf 27963499150)) (node (lf 7933290003) (lf 13766481711144) (lf 7933290003) (lf 7933290003)) (node (lf 7755433910044820) (lf 7895889108576286) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 13097123769017444) (lf 15420568410176) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 41760403) (lf 14039194306072) (lf 9023166903013432) (lf 41760403)) (node (lf 33468804761) (lf 17482165320780) (lf 33468804761) (lf 33468804761)) (node (lf 108187) (lf 17065011376168) (lf 108187) (lf 108187)) (node (lf 13378667733375068) (lf 14522662278152) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 6587436553) (lf 51181612) (lf 6587436553) (lf 6587436553)) (node (lf 28641168005) (lf 7049401782529048) (lf 28641168005) (lf 28641168005)) (node (lf 30726757) (lf 17484844941356) (lf 30726757) (lf 30726757)) (node (lf 203021) (lf 7331424369671176) (lf 203021) (lf 203021)))))) (node (node (node (node (node (lf 9733) (lf 205077) (lf 8176261622958088) (lf 9733)) (node (lf 7663276581) (lf 26218102830) (lf 7663276581) (lf 7663276581)) (node (lf 8036082504795268) (lf 8738251655375896) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62247653) (lf 12530315455534) (lf 62247653) (lf 62247653))) (node (node (lf 27017941637) (lf 202053) (lf 6907426805663764) (lf 27017941637)) (node (lf 14911036967) (lf 15420585984076) (lf 14911036967) (lf 14911036967)) (node (lf 16247378252996) (lf 14177439078430) (lf 16247378252996) (lf 16247378252996)) (node (lf 16805829165) (lf 8950873744513078) (lf 16805829165) (lf 16805829165))) (node (node (lf 47000211) (lf 215971) (lf 8389845784776742) (lf 47000211)) (node (lf 10774259677545490) (lf 22586390568) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 45639) (lf 15414401744926) (lf 45639) (lf 45639)) (node (lf 65399525) (lf 15420836846656) (lf 65399525) (lf 65399525))) (node (node (lf 81439) (lf 15419375140888) (lf 9023991536740408) (lf 81439)) (node (lf 17067308306584) (lf 17482433756238) (lf 17067308306584) (lf 17067308306584)) (node (lf 113245) (lf 23370685484) (lf 113245) (lf 113245)) (node (lf 6886012574028577854) (lf 14522663851022) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 6836920372497540) (lf 208165) (lf 13488899500044) (lf 6836920372497540)) (node (lf 23800925833) (lf 15419383005238) (lf 23800925833) (lf 23800925833)) (node (lf 14112033289) (lf 15413589082136) (lf 14112033289) (lf 14112033289)) (node (lf 31247911) (lf 17065815605294) (lf 31247911) (lf 31247911))) (node (node (lf 40705675) (lf 215375) (lf 9023162071175188) (lf 40705675)) (node (lf 23802500751) (lf 28505339988) (lf 23802500751) (lf 23802500751)) (node (lf 8389164252630158) (lf 12528167971870) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288293583) (lf 27400372282) (lf 34288293583) (lf 34288293583))) (node (node (lf 40184453) (lf 215423) (lf 8389846321647658) (lf 40184453)) (node (lf 16792295131284) (lf 14042164926510) (lf 16792295131284) (lf 16792295131284)) (node (lf 108183) (lf 17477328721960) (lf 108183) (lf 108183)) (node (lf 66973367) (lf 8739769926326344) (lf 66973367) (lf 66973367))) (node (node (lf 18979) (lf 21918941214) (lf 8601232533936208) (lf 18979)) (node (lf 17062723103) (lf 7047752515075096) (lf 17062723103) (lf 17062723103)) (node (lf 48671) (lf 17066889341996) (lf 48671) (lf 48671)) (node (lf 17347443321) (lf 16795916888106) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 13491068014725) (lf 216367) (lf 13080339177484) (lf 13491068014725)) (node (lf 87595) (lf 34134096954) (lf 87595) (lf 87595)) (node (lf 7614145052117128) (lf 8950869717981208) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267907625) (lf 8741140826210350) (lf 16267907625) (lf 16267907625))) (node (node (lf 9505144613639174) (lf 218459) (lf 8174890991509540) (lf 9505144613639174)) (node (lf 32123997839) (lf 20438873112) (lf 32123997839) (lf 32123997839)) (node (lf 30253883081) (lf 17475986551838) (lf 30253883081) (lf 30253883081)) (node (lf 33873489) (lf 15420568410170) (lf 33873489) (lf 33873489))) (node (node (lf 48049811) (lf 51191872) (lf 9020279611227184) (lf 48049811)) (node (lf 25683650215) (lf 17479212530742) (lf 25683650215) (lf 25683650215)) (node (lf 31765017) (lf 22581113896) (lf 31765017) (lf 31765017)) (node (lf 34559355625) (lf 8951014136257612) (lf 34559355625) (lf 34559355625))) (node (node (lf 15690632610948) (lf 26216519720) (lf 15690632610948) (lf 15690632610948)) (node (lf 25683385502) (lf 7892864646271000) (lf 25683385502) (lf 25683385502)) (node (lf 58981) (lf 30089969708) (lf 58981) (lf 58981)) (node (lf 33878625) (lf 5991532002289672) (lf 33878625) (lf 33878625)))) (node (node (node (lf 9804452357) (lf 210235) (lf 6202639041701902) (lf 9804452357)) (node (lf 6051088909) (lf 32538659) (lf 6051088909) (lf 6051088909)) (node (lf 105037) (lf 11566090047518) (lf 105037) (lf 105037)) (node (lf 29152811) (lf 14592978747446) (lf 29152811) (lf 29152811))) (node (node (lf 6132957785691270) (lf 209257) (lf 9018903879504934) (lf 6132957785691270)) (node (lf 12868137) (lf 13765139533854) (lf 12868137) (lf 12868137)) (node (lf 108227) (lf 7262020650440734) (lf 108227) (lf 108227)) (node (lf 64874163) (lf 17488066179130) (lf 64874163) (lf 64874163))) (node (node (lf 14868143221908) (lf 21917358104) (lf 8319478650687538) (lf 14868143221908)) (node (lf 8739115545) (lf 37812288) (lf 8739115545) (lf 8739115545)) (node (lf 42571) (lf 8739765631359016) (lf 42571) (lf 42571)) (node (lf 32831083) (lf 17070111649870) (lf 32831083) (lf 32831083))) (node (node (lf 6415535501558918) (lf 51150892) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 100933) (lf 11977605274648) (lf 100933) (lf 100933)) (node (lf 120515) (lf 17482160576556) (lf 120515) (lf 120515)) (node (lf 203659) (lf 8315212405953544) (lf 203659) (lf 203659))))) (node (node (node (node (lf 4650039322884967428) (lf 217369) (lf 8317823746088968) (lf 4650039322884967428)) (node (lf 14107824677) (lf 15419380908078) (lf 14107824677) (lf 14107824677)) (node (lf 20746823) (lf 13764315345944) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 8738254608165934) (lf 64346853) (lf 64346853))) (node (node (lf 27022140041) (lf 211273) (lf 8315214016566292) (lf 27022140041)) (node (lf 6319525391) (lf 27431598156) (lf 6319525391) (lf 6319525391)) (node (lf 14918915599) (lf 21238929438) (lf 14918915599) (lf 14918915599)) (node (lf 62248140) (lf 8951011183467574) (lf 62248140) (lf 62248140))) (node (node (lf 11415071237) (lf 199555) (lf 8174891796815914) (lf 11415071237)) (node (lf 94899) (lf 37781548) (lf 94899) (lf 94899)) (node (lf 61011) (lf 17475986585630) (lf 61011) (lf 61011)) (node (lf 126583) (lf 15421642156096) (lf 126583) (lf 126583))) (node (node (lf 15277104901262) (lf 20433634840) (lf 8317830993846334) (lf 15277104901262)) (node (lf 11056284949046298) (lf 17483239062612) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 24422989) (lf 14591904996396) (lf 24422989) (lf 24422989)) (node (lf 34560931567) (lf 14522669618212) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 9703941) (lf 204071) (lf 13078728558604) (lf 9703941)) (node (lf 31319216805) (lf 42762298) (lf 31319216805) (lf 31319216805)) (node (lf 5912387942937561096) (lf 7191376222523416) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 61198023) (lf 13767281774638) (lf 61198023) (lf 61198023))) (node (node (lf 53302923) (lf 211285) (lf 6485353923890212) (lf 53302923)) (node (lf 32124526247) (lf 30107564128) (lf 32124526247) (lf 32124526247)) (node (lf 13040393805) (lf 7893827524258846) (lf 13040393805) (lf 13040393805)) (node (lf 34288279215) (lf 33317486650) (lf 34288279215) (lf 34288279215))) (node (node (lf 55913093) (lf 20438861336) (lf 9023989657692202) (lf 55913093)) (node (lf 7664854551) (lf 17065821925422) (lf 7664854551) (lf 7664854551)) (node (lf 126615) (lf 12529510149160) (lf 126615) (lf 126615)) (node (lf 16271600185) (lf 14183088299080) (lf 16271600185) (lf 16271600185))) (node (node (lf 84643) (lf 14044987168798) (lf 9023448223373416) (lf 84643)) (node (lf 8471207455) (lf 7892177451498520) (lf 8471207455) (lf 8471207455)) (node (lf 114335) (lf 26862449708) (lf 114335) (lf 114335)) (node (lf 33881721) (lf 16242520925752) (lf 33881721) (lf 33881721)))) (node (node (node (lf 10231303) (lf 203057) (lf 16378886643724) (lf 10231303)) (node (lf 5372024291182269986) (lf 27423184960) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8177645701662856) (lf 14176645848088) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481411273) (lf 17478134069294) (lf 33481411273) (lf 33481411273))) (node (node (lf 21378702983) (lf 215393) (lf 6908803342692388) (lf 21378702983)) (node (lf 8385998717799566) (lf 14176651090968) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 28105347729) (lf 14589757521950) (lf 28105347729) (lf 28105347729)) (node (lf 28627505) (lf 14596199980090) (lf 28627505) (lf 28627505))) (node (node (lf 6414433838244998) (lf 27691655246) (lf 8177091625394224) (lf 6414433838244998)) (node (lf 8668436978558118) (lf 27686640698) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 56994457) (lf 14591099699240) (lf 56994457) (lf 56994457)) (node (lf 34559349433) (lf 8951426453121100) (lf 34559349433) (lf 34559349433))) (node (node (lf 5298136284355380230) (lf 13766462820387) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740696625) (lf 12527360038936) (lf 8740696625) (lf 8740696625)) (node (lf 54851) (lf 14045636759596) (lf 54851) (lf 54851)) (node (lf 34560930529) (lf 6203737748031496) (lf 34560930529) (lf 34560930529)))) (node (node (node (lf 4758337233296296964) (lf 220475) (lf 6274931931766798) (lf 4758337233296296964)) (node (lf 14642600485) (lf 34134096960) (lf 14642600485) (lf 14642600485)) (node (lf 10891856397) (lf 7048440515153950) (lf 10891856397) (lf 10891856397)) (node (lf 62248651) (lf 17479207780406) (lf 62248651) (lf 62248651))) (node (node (lf 23794622089) (lf 213361) (lf 8174891259944998) (lf 23794622089)) (node (lf 23802499729) (lf 15414406987806) (lf 23802499729) (lf 23802499729)) (node (lf 15726848581) (lf 14040012199966) (lf 15726848581) (lf 15726848581)) (node (lf 16808995443) (lf 14595394670656) (lf 16808995443) (lf 16808995443))) (node (node (lf 79387) (lf 13424765463576) (lf 8317005554812984) (lf 79387)) (node (lf 10981929802813464) (lf 17069311586376) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 113363) (lf 8739903070313512) (lf 113363) (lf 113363)) (node (lf 66975467) (lf 8952252160589908) (lf 66975467) (lf 66975467))) (node (node (lf 8104935922943110) (lf 27431573548) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 11427678725) (lf 7259958260816920) (lf 11427678725) (lf 11427678725)) (node (lf 100003) (lf 17482429013036) (lf 100003) (lf 100003)) (node (lf 209815) (lf 8315624722817032) (lf 209815) (lf 209815))))) (node (node (node (node (lf 99973) (lf 218399) (lf 8389841758244872) (lf 99973)) (node (lf 14105727497) (lf 24470385718) (lf 14105727497) (lf 14105727497)) (node (lf 54366919) (lf 15413589079064) (lf 54366919) (lf 54366919)) (node (lf 64342693) (lf 15416541869102) (lf 64342693) (lf 64342693))) (node (node (lf 7048438653193348) (lf 218441) (lf 9019313780449300) (lf 7048438653193348)) (node (lf 8468057615) (lf 15420862808142) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485732878) (lf 11978412153886) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29152815) (lf 8951423500331062) (lf 29152815) (lf 29152815))) (node (node (lf 18977856170500) (lf 213919) (lf 8175441552633898) (lf 18977856170500)) (node (lf 94885) (lf 28491950124) (lf 94885) (lf 94885)) (node (lf 6165082517612825622) (lf 22565378088) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780407) (lf 17072526508096) (lf 31780407) (lf 31780407))) (node (node (lf 7824008685366414) (lf 13422887981086) (lf 9023442586228798) (lf 7824008685366414)) (node (lf 8740697647) (lf 33323808888) (lf 8740697647) (lf 8740697647)) (node (lf 59095757) (lf 17478134029356) (lf 59095757) (lf 59095757)) (node (lf 34560925375) (lf 14524550246442) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 9710085) (lf 199979) (lf 12666678561804) (lf 9710085)) (node (lf 31321318057) (lf 27700010042) (lf 31321318057) (lf 31321318057)) (node (lf 27030030985) (lf 8739488605966360) (lf 27030030985) (lf 27030030985)) (node (lf 64868007) (lf 14042159683630) (lf 64868007) (lf 64868007))) (node (node (lf 18422728758276) (lf 218453) (lf 6485628801799204) (lf 18422728758276)) (node (lf 25681548967) (lf 33337178232) (lf 25681548967) (lf 25681548967)) (node (lf 25469519) (lf 21223207966) (lf 25469519) (lf 25469519)) (node (lf 17486886575278) (lf 14183076237370) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 8139287) (lf 26213949470) (lf 8175442357940272) (lf 8139287)) (node (lf 5586648824694721558) (lf 24465408054) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 23374409) (lf 8738253802859560) (lf 23374409) (lf 23374409)) (node (lf 16271061561) (lf 14595405162568) (lf 16271061561) (lf 16271061561))) (node (node (lf 84517) (lf 15415081746462) (lf 84517) (lf 84517)) (node (lf 17062194735) (lf 11565284741144) (lf 17062194735) (lf 17062194735)) (node (lf 34553049809) (lf 30089966636) (lf 34553049809) (lf 34553049809)) (node (lf 33881665) (lf 15968447276606) (lf 33881665) (lf 33881665)))) (node (node (node (lf 43848327) (lf 202035) (lf 14318368223244) (lf 43848327)) (node (lf 23398794378) (lf 28496930880) (lf 23398794378) (lf 23398794378)) (node (lf 20223499) (lf 14588962711576) (lf 20223499) (lf 20223499)) (node (lf 17073763371208) (lf 14592978744374) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27824824975) (lf 221537) (lf 8386546981433380) (lf 27824824975)) (node (lf 90673) (lf 20438906904) (lf 90673) (lf 90673)) (node (lf 14390073069712) (lf 17475986554910) (lf 14390073069712) (lf 14390073069712)) (node (lf 12956659814027312) (lf 15421642156090) (lf 12956659814027312) (lf 12956659814027312))) (node (node (lf 7656974857) (lf 30107574368) (lf 8389847126954032) (lf 7656974857)) (node (lf 8668436843023510) (lf 37812282) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65385161) (lf 17477328732200) (lf 65385161) (lf 65385161)) (node (lf 9024343486091448) (lf 17069843214412) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 5299825684776764422) (lf 15419379335208) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17068593) (lf 14039194294296) (lf 17068593) (lf 17068593)) (node (lf 124645) (lf 17069305270316) (lf 124645) (lf 124645)) (node (lf 67501280) (lf 6203875186985992) (lf 67501280) (lf 67501280)))) (node (node (node (lf 22720877191) (lf 213313) (lf 8174888038719502) (lf 22720877191)) (node (lf 10562739784406028) (lf 14595423774792) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 5984585725245949964) (lf 8737290388000798) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62772907) (lf 8739492632498230) (lf 62772907) (lf 62772907))) (node (node (lf 23660403848) (lf 219505) (lf 6908803611127846) (lf 23660403848)) (node (lf 23802237072) (lf 22586349608) (lf 23802237072) (lf 23802237072)) (node (lf 6128983214411523092) (lf 8739901728136222) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16808995413) (lf 17481623703616) (lf 16808995413) (lf 16808995413))) (node (node (lf 81563) (lf 26212335640) (lf 9021517635559480) (lf 81563)) (node (lf 65368759) (lf 15420581003340) (lf 65368759) (lf 65368759)) (node (lf 114331) (lf 8741140020903976) (lf 114331) (lf 114331)) (node (lf 13378874296035436) (lf 17484844955744) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 5513169417) (lf 33328787500) (lf 5513169417) (lf 5513169417)) (node (lf 28642218693) (lf 11977622576152) (lf 28642218693) (lf 28642218693)) (node (lf 30724709) (lf 17483234322476) (lf 30724709) (lf 30724709)) (node (lf 200969) (lf 8175436989231112) (lf 200969) (lf 200969))))) (node (node (node (node (lf 99975) (lf 199973) (lf 12113699413004) (lf 99975)) (node (lf 23800925861) (lf 13768365740086) (lf 23800925861) (lf 23800925861)) (node (lf 54365831) (lf 13764315349016) (lf 54365831) (lf 54365831)) (node (lf 29151847) (lf 14042147094574) (lf 29151847) (lf 29151847))) (node (node (lf 71179) (lf 216397) (lf 7331838297147412) (lf 71179)) (node (lf 5444222897855681574) (lf 17482447125582) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 32132402831) (lf 7893277768440862) (lf 32132402831) (lf 32132402831)) (node (lf 33349167) (lf 17066890424374) (lf 33349167) (lf 33349167))) (node (node (lf 55913107) (lf 221565) (lf 8316591358901290) (lf 55913107)) (node (lf 84629) (lf 34129116204) (lf 84629) (lf 84629)) (node (lf 126681) (lf 14591099689000) (lf 126681) (lf 126681)) (node (lf 65400503) (lf 17488066179136) (lf 65400503) (lf 65400503))) (node (node (lf 25461273) (lf 12528863702046) (lf 9023168513626180) (lf 25461273)) (node (lf 8740695583) (lf 6132958833949720) (lf 8740695583) (lf 8740695583)) (node (lf 113357) (lf 14043220831276) (lf 113357) (lf 113357)) (node (lf 9024756338244798) (lf 15965762922026) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 43324037) (lf 212269) (lf 13079533868044) (lf 43324037)) (node (lf 8174891678910600) (lf 30089971258) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31329718981) (lf 7473126079240216) (lf 31329718981) (lf 31329718981)) (node (lf 31773285) (lf 14179598638126) (lf 31773285) (lf 31773285))) (node (node (lf 73231) (lf 218455) (lf 6274934884556836) (lf 73231)) (node (lf 32128196267) (lf 10878116183064) (lf 32128196267) (lf 32128196267)) (node (lf 25469513) (lf 14589757518878) (lf 25469513) (lf 25469513)) (node (lf 29153873) (lf 26876088378) (lf 29153873) (lf 29153873))) (node (node (lf 41759383) (lf 24470429750) (lf 6909217270168624) (lf 41759383)) (node (lf 5588619561984085014) (lf 14592994486326) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31769177) (lf 14041341785128) (lf 31769177) (lf 31769177)) (node (lf 6777925770114281528) (lf 17069306343496) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 10280713976038404) (lf 21918971934) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25683648159) (lf 11565289984024) (lf 25683648159) (lf 25683648159)) (node (lf 17622443342032) (lf 26862452780) (lf 17622443342032) (lf 17622443342032)) (node (lf 17346916929) (lf 14311925749768) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 43855495) (lf 213303) (lf 16243326221324) (lf 43855495)) (node (lf 16103756350602) (lf 30089971264) (lf 16103756350602) (lf 16103756350602)) (node (lf 61710027) (lf 8952244107526168) (lf 61710027) (lf 61710027)) (node (lf 17073763356840) (lf 17479207777334) (lf 17073763356840) (lf 17073763356840))) (node (node (lf 27829018251) (lf 207203) (lf 8601226628356132) (lf 27829018251)) (node (lf 8737021481) (lf 11978433125406) (lf 8737021481) (lf 8737021481)) (node (lf 43603) (lf 7895064474849310) (lf 43603) (lf 43603)) (node (lf 12956659544530992) (lf 17072526508090) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 20574972553) (lf 42803324) (lf 8601228238968880) (lf 20574972553)) (node (lf 16257413687) (lf 27686640704) (lf 16257413687) (lf 16257413687)) (node (lf 47699) (lf 7895065817026600) (lf 47699) (lf 47699)) (node (lf 9024343214502072) (lf 8951426721556558) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 24606232199) (lf 51147820) (lf 24606232199) (lf 24606232199)) (node (lf 36419) (lf 17062862805016) (lf 36419) (lf 36419)) (node (lf 124647) (lf 14595931543596) (lf 124647) (lf 124647)) (node (lf 199555) (lf 9018624975064072) (lf 199555) (lf 199555)))) (node (node (node (lf 20573393541) (lf 220481) (lf 6908800389902350) (lf 20573393541)) (node (lf 6589011471) (lf 26894727240) (lf 6589011471) (lf 6589011471)) (node (lf 8318658068976836) (lf 21221627934) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 121453) (lf 7473130105772086) (lf 121453) (lf 121453))) (node (node (lf 27963499144) (lf 203659) (lf 8177090283216934) (lf 27963499144)) (node (lf 15450533427) (lf 14041359620136) (lf 15450533427) (lf 15450533427)) (node (lf 8600134121530516) (lf 8740314044999710) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 13096848487663700) (lf 17069842143296) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 41760395) (lf 14044985595928) (lf 8390123078604856) (lf 41760395)) (node (lf 48583321) (lf 14596215711822) (lf 48583321) (lf 48583321)) (node (lf 128715) (lf 8953895522463784) (lf 128715) (lf 128715)) (node (lf 13378874294458460) (lf 14527762571272) (lf 13378874294458460) (lf 13378874294458460))) (node (node (lf 14105727527) (lf 34134096940) (lf 14105727527) (lf 14105727527)) (node (lf 30791801541) (lf 7190139271932952) (lf 30791801541) (lf 30791801541)) (node (lf 28625445) (lf 33318563884) (lf 28625445) (lf 28625445)) (node (lf 204045) (lf 8316586795498504) (lf 204045) (lf 204045)))))) (node (node (node (node (node (lf 5639) (lf 206101) (lf 8316999112361992) (lf 5639)) (node (lf 6587435529) (lf 13770113454126) (lf 6587435529) (lf 6587435529)) (node (lf 8036632260609156) (lf 12527378394136) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64344805) (lf 7049404735319086) (lf 64344805) (lf 64344805))) (node (node (lf 27022135941) (lf 204101) (lf 6203876797598740) (lf 27022135941)) (node (lf 8468585999) (lf 15420594372684) (lf 8468585999) (lf 8468585999)) (node (lf 16247379040964) (lf 14589757511710) (lf 16247379040964) (lf 16247379040964)) (node (lf 31871060172) (lf 7895480012938294) (lf 31871060172) (lf 31871060172))) (node (node (lf 7400970914441363) (lf 217465) (lf 6486041923969066) (lf 7400970914441363)) (node (lf 48064147) (lf 23391657004) (lf 48064147) (lf 48064147)) (node (lf 61017) (lf 8952244912832542) (lf 61017) (lf 61017)) (node (lf 65399509) (lf 17070110579776) (lf 65399509) (lf 65399509))) (node (node (lf 8138255) (lf 17068642594840) (lf 8317006360119358) (lf 8138255)) (node (lf 8471209515) (lf 15421654745172) (lf 8471209515) (lf 8471209515)) (node (lf 25475669) (lf 13767268129836) (lf 25475669) (lf 25475669)) (node (lf 6886012574026480702) (lf 14523469160462) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 68101) (lf 197927) (lf 11704333781004) (lf 68101)) (node (lf 31319216807) (lf 26220230710) (lf 31319216807) (lf 31319216807)) (node (lf 14114132489) (lf 17062862815256) (lf 14114132489) (lf 14114132489)) (node (lf 27037223) (lf 23386423342) (lf 27037223) (lf 27037223))) (node (node (lf 44899979) (lf 216399) (lf 9023436949084180) (lf 44899979)) (node (lf 32124526251) (lf 17483252431956) (lf 32124526251) (lf 32124526251)) (node (lf 8389164117101710) (lf 7049402587835422) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288293551) (lf 27669332026) (lf 34288293551) (lf 34288293551))) (node (node (lf 28628560517) (lf 217471) (lf 8601227433662506) (lf 28628560517)) (node (lf 93751) (lf 14179603881006) (lf 93751) (lf 93751)) (node (lf 114327) (lf 7893279110618152) (lf 114327) (lf 114327)) (node (lf 64868023) (lf 14045649344584) (lf 64868023) (lf 64868023))) (node (node (lf 20003) (lf 26213908510) (lf 9023445002147920) (lf 20003)) (node (lf 8471211567) (lf 7188490004479000) (lf 8471211567) (lf 8471211567)) (node (lf 115423) (lf 24460160044) (lf 115423) (lf 115423)) (node (lf 33881725) (lf 17620550615082) (lf 33881725) (lf 33881725)))) (node (node (node (lf 69127) (lf 220463) (lf 13492657610764) (lf 69127)) (node (lf 7931189803) (lf 34142485562) (lf 7931189803) (lf 7931189803)) (node (lf 8177095005538440) (lf 7473263518194712) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6489412817325690920) (lf 15416549228590) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 21378702987) (lf 207763) (lf 8315628480913444) (lf 21378702987)) (node (lf 32128196239) (lf 20438876184) (lf 32128196239) (lf 32128196239)) (node (lf 28105872017) (lf 13765120655390) (lf 28105872017) (lf 28105872017)) (node (lf 33873457) (lf 17069842143290) (lf 33873457) (lf 33873457))) (node (node (lf 41758343) (lf 26886348872) (lf 8176266991667248) (lf 41758343)) (node (lf 24608853655) (lf 37781562) (lf 24608853655) (lf 24608853655)) (node (lf 59093717) (lf 13766462832680) (lf 59093717) (lf 59093717)) (node (lf 34559355577) (lf 7895895282591820) (lf 34559355577) (lf 34559355577))) (node (node (lf 85543) (lf 13423695911976) (lf 85543) (lf 85543)) (node (lf 34141465774) (lf 8737289582694424) (lf 34141465774) (lf 34141465774)) (node (lf 51779) (lf 33317486636) (lf 51779) (lf 51779)) (node (lf 33878593) (lf 7328538151626760) (lf 33878593) (lf 33878593)))) (node (node (node (lf 9808654857) (lf 212283) (lf 6203738553337870) (lf 9808654857)) (node (lf 14641550885) (lf 42793024) (lf 14641550885) (lf 14641550885)) (node (lf 10891859525) (lf 6415121812836382) (lf 10891859525) (lf 10891859525)) (node (lf 28087851) (lf 15417615614006) (lf 28087851) (lf 28087851))) (node (node (lf 7258857692533894) (lf 205711) (lf 6486041387098150) (lf 7258857692533894)) (node (lf 17064493) (lf 14040017442846) (lf 17064493) (lf 17064493)) (node (lf 124627) (lf 7473126884546590) (lf 124627) (lf 124627)) (node (lf 65922739) (lf 34124396602) (lf 65922739) (lf 65922739))) (node (node (lf 7612489329617032) (lf 26212325400) (lf 8316593237949496) (lf 7612489329617032)) (node (lf 16257413673) (lf 34129116224) (lf 16257413673) (lf 16257413673)) (node (lf 63051) (lf 14041354377256) (lf 63051) (lf 63051)) (node (lf 32831035) (lf 17482429036622) (lf 32831035) (lf 32831035))) (node (node (lf 8104935923207842) (lf 26886311980) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 11428729413) (lf 11977606847512) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 15420836846636) (lf 120483) (lf 120483)) (node (lf 205711) (lf 9018899852973064) (lf 205711) (lf 205711))))) (node (node (node (node (lf 69253) (lf 218393) (lf 8388192490790920) (lf 69253)) (node (lf 14103628297) (lf 17068648362030) (lf 14103628297) (lf 14103628297)) (node (lf 27038279) (lf 14039194301464) (lf 27038279) (lf 27038279)) (node (lf 62245573) (lf 12530331184174) (lf 62245573) (lf 62245573))) (node (node (lf 27022144137) (lf 213321) (lf 9018901463585812) (lf 27022144137)) (node (lf 14910510631) (lf 17482170301516) (lf 14910510631) (lf 14910510631)) (node (lf 14918913551) (lf 17475986544670) (lf 14918913551) (lf 14918913551)) (node (lf 62245068) (lf 7895892329801782) (lf 62245068) (lf 62245068))) (node (node (lf 18969802318852) (lf 201607) (lf 8315629286219818) (lf 18969802318852)) (node (lf 91813) (lf 26881331244) (lf 91813) (lf 91813)) (node (lf 60999) (lf 11979749611560) (lf 60999) (lf 60999)) (node (lf 31780467) (lf 17070915889216) (lf 31780467) (lf 31780467))) (node (node (lf 15281266963606) (lf 26212366360) (lf 8319480261300286) (lf 15281266963606)) (node (lf 11056284949042202) (lf 17072532811872) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 32815701) (lf 15416541862956) (lf 32815701) (lf 32815701)) (node (lf 34560931519) (lf 14522670142502) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 5511685) (lf 208167) (lf 13491046991884) (lf 5511685)) (node (lf 31321313957) (lf 51150906) (lf 31321313957) (lf 31321313957)) (node (lf 5912387943877872648) (lf 7261744967225368) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61197991) (lf 7473129032030254) (lf 61197991) (lf 61197991))) (node (node (lf 13904191757451) (lf 212309) (lf 7329778860313636) (lf 13904191757451)) (node (lf 25682075279) (lf 30115952736) (lf 25682075279) (lf 25682075279)) (node (lf 21274189) (lf 8738252460682270) (lf 21274189) (lf 21274189)) (node (lf 17486886587598) (lf 32538682) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 109205) (lf 21917409304) (lf 8175030041076784) (lf 109205)) (node (lf 15986880051) (lf 23391696942) (lf 15986880051) (lf 15986880051)) (node (lf 8670640303869078) (lf 7190141419416616) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17345866345) (lf 8951013599386696) (lf 17345866345) (lf 17345866345))) (node (node (lf 85667) (lf 14178131155998) (lf 9023997979191400) (lf 85667)) (node (lf 17062196783) (lf 8736602387921944) (lf 17062196783) (lf 17062196783)) (node (lf 115297) (lf 27400369196) (lf 115297) (lf 115297)) (node (lf 17347441249) (lf 16246164740152) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 18619911) (lf 208177) (lf 16791205077004) (lf 18619911)) (node (lf 5372023466279846922) (lf 27431573568) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 104011) (lf 8951007156935704) (lf 104011) (lf 104011)) (node (lf 33481411241) (lf 24444433462) (lf 33481411241) (lf 33481411241))) (node (node (lf 23526186631) (lf 217441) (lf 7331015810904100) (lf 23526186631)) (node (lf 8386960926004366) (lf 14588967954456) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 30253882001) (lf 15414394388510) (lf 30253882001) (lf 30253882001)) (node (lf 33870385) (lf 17070110579770) (lf 33870385) (lf 33870385))) (node (node (lf 78361) (lf 27700043854) (lf 8317829114798128) (lf 78361)) (node (lf 8668436978558102) (lf 28491950138) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 59093705) (lf 15415736565800) (lf 59093705) (lf 59093705)) (node (lf 34559341241) (lf 8741144852742220) (lf 34559341241) (lf 34559341241))) (node (node (lf 5299825684777029154) (lf 13766462834216) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17071673) (lf 20416321560) (lf 17071673) (lf 17071673)) (node (lf 6381115388755739682) (lf 14183076237356) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560667872) (lf 7329637663262728) (lf 34560667872) (lf 34560667872)))) (node (node (node (lf 9293627408781830) (lf 201023) (lf 6486038165872654) (lf 9293627408781830)) (node (lf 14642600461) (lf 34142485568) (lf 14642600461) (lf 14642600461)) (node (lf 12502469133) (lf 7189178004557854) (lf 12502469133) (lf 12502469133)) (node (lf 62248619) (lf 7191380249055286) (lf 62248619) (lf 62248619))) (node (node (lf 28089589385) (lf 215409) (lf 8315628749348902) (lf 28089589385)) (node (lf 23802237072) (lf 17063674441758) (lf 23802237072) (lf 23802237072)) (node (lf 15725791765) (lf 8950870523287582) (lf 15725791765) (lf 15725791765)) (node (lf 16271074901) (lf 15420031537216) (lf 16271074901) (lf 16271074901))) (node (node (lf 15482395) (lf 21917365272) (lf 9020693001832504) (lf 15482395)) (node (lf 10985778093510680) (lf 26881357896) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 113355) (lf 14178793331752) (lf 113355) (lf 113355)) (node (lf 34157225194) (lf 17070916956244) (lf 34157225194) (lf 34157225194))) (node (node (lf 86569) (lf 28505319468) (lf 86569) (lf 86569)) (node (lf 5840188786643076100) (lf 7471064494922776) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8530729332999330) (lf 15421642156076) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 218023) (lf 8385993467518984) (lf 218023) (lf 218023))))) (node (node (node (node (lf 71303) (lf 203041) (lf 9023160460562440) (lf 71303)) (node (lf 14107824649) (lf 26220196918) (lf 14107824649) (lf 14107824649)) (node (lf 60658375) (lf 17062862812184) (lf 60658375) (lf 60658375)) (node (lf 60132005) (lf 17065815602222) (lf 60132005) (lf 60132005))) (node (node (lf 7048439726935172) (lf 211277) (lf 8316176089247764) (lf 7048439726935172)) (node (lf 14914706983) (lf 17070130262094) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485730830) (lf 7048852832017438) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29150799) (lf 8741141899952182) (lf 29150799) (lf 29150799))) (node (node (lf 40184467) (lf 215421) (lf 8316179042037802) (lf 40184467)) (node (lf 94869) (lf 30102569004) (lf 94869) (lf 94869)) (node (lf 111315) (lf 13766462822440) (lf 111315) (lf 111315)) (node (lf 33353271) (lf 30097326144) (lf 33353271) (lf 33353271))) (node (node (lf 17055257) (lf 21918930974) (lf 8177094309748804) (lf 17055257)) (node (lf 8740697631) (lf 17488070900856) (lf 8740697631) (lf 8740697631)) (node (lf 115421) (lf 24442858540) (lf 115421) (lf 115421)) (node (lf 34291445439) (lf 14525355555882) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 18098693) (lf 203051) (lf 16240104983564) (lf 18098693)) (node (lf 31319216777) (lf 28505319482) (lf 31319216777) (lf 31319216777)) (node (lf 28104298121) (lf 13764328984600) (lf 28104298121) (lf 28104298121)) (node (lf 60657319) (lf 8950872670771246) (lf 60657319) (lf 60657319))) (node (node (lf 18427023725572) (lf 210263) (lf 6696735035905060) (lf 18427023725572)) (node (lf 23533014671) (lf 17488084270200) (lf 23533014671) (lf 23533014671)) (node (lf 13040392777) (lf 13765120652318) (lf 13040392777) (lf 13040392777)) (node (lf 17486885526702) (lf 14595394670650) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 14430743) (lf 42803244) (lf 8316179847344176) (lf 14430743)) (node (lf 5588619561984091174) (lf 13768360759350) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 31765077) (lf 12529525877800) (lf 31765077) (lf 31765077)) (node (lf 6777925770117435480) (lf 8741144315871304) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 10276865685341188) (lf 15419376713758) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 17062194719) (lf 6133646028722200) (lf 17062194719) (lf 17062194719)) (node (lf 9022690991124688) (lf 33317483564) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 17347428929) (lf 17617721009726) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 52236935) (lf 205107) (lf 15967641956364) (lf 52236935)) (node (lf 31452649122) (lf 28505319488) (lf 31452649122) (lf 31452649122)) (node (lf 54368971) (lf 8951419473799192) (lf 54368971) (lf 54368971)) (node (lf 17073763371176) (lf 15417615610934) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 27829019279) (lf 197987) (lf 8316590553594916) (lf 27829019279)) (node (lf 6589012521) (lf 17475185998872) (lf 6589012521) (lf 6589012521)) (node (lf 15421268398224) (lf 7191377027829790) (lf 15421268398224) (lf 15421268398224)) (node (lf 12955422593949744) (lf 17070915889210) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 14955017) (lf 30115962976) (lf 8600953361059888) (lf 14955017)) (node (lf 94777) (lf 34129116218) (lf 94777) (lf 94777)) (node (lf 56988313) (lf 7191378370007080) (lf 56988313) (lf 56988313)) (node (lf 9024343486083256) (lf 8953900354302028) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 24607806119) (lf 17065021599784) (lf 24607806119) (lf 24607806119)) (node (lf 17331155505) (lf 14176633772056) (lf 17331155505) (lf 17331155505)) (node (lf 117443) (lf 26876088364) (lf 117443) (lf 117443)) (node (lf 34560667872) (lf 6485350165793800) (lf 34560667872) (lf 34560667872)))) (node (node (node (lf 27015844487) (lf 215361) (lf 8315625528123406) (lf 27015844487)) (node (lf 89647) (lf 15420049113160) (lf 89647) (lf 89647)) (node (lf 5984586550283113484) (lf 11566111019038) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65918635) (lf 13768355516470) (lf 65918635) (lf 65918635))) (node (node (lf 27955371144) (lf 199029) (lf 8175441015762982) (lf 27955371144)) (node (lf 46485648) (lf 12529531120680) (lf 46485648) (lf 46485648)) (node (lf 32939281045) (lf 14177451154462) (lf 32939281045) (lf 32939281045)) (node (lf 16271067733) (lf 14183613110336) (lf 16271067733) (lf 16271067733))) (node (node (lf 79507) (lf 13770107686936) (lf 8319479455993912) (lf 79507)) (node (lf 24878338713) (lf 17069848457292) (lf 24878338713) (lf 24878338713)) (node (lf 108235) (lf 15415743922216) (lf 108235) (lf 108235)) (node (lf 13378874296035420) (lf 17488066181240) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 14103629349) (lf 33337176108) (lf 14103629349) (lf 14103629349)) (node (lf 30789702341) (lf 12527361092632) (lf 30789702341) (lf 30789702341)) (node (lf 27576901) (lf 17072526508076) (lf 27576901) (lf 27576901)) (node (lf 206089) (lf 8316174478635016) (lf 206089) (lf 206089))))) (node (node (node (node (lf 75403) (lf 202021) (lf 12663457324044) (lf 75403)) (node (lf 22726658697) (lf 13770115551286) (lf 22726658697) (lf 22726658697)) (node (lf 8106588688450694) (lf 14039194304536) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 14179586572334) (lf 27577895) (lf 27577895))) (node (node (lf 3938827) (lf 218445) (lf 8317000722974740) (lf 3938827)) (node (lf 5444222897855681550) (lf 15421659725908) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8389164252632262) (lf 8737702704864286) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29138479) (lf 8953897401511990) (lf 29138479) (lf 29138479))) (node (node (lf 40184453) (lf 210303) (lf 9020278805920810) (lf 40184453)) (node (lf 125605) (lf 12530336427054) (lf 125605) (lf 125605)) (node (lf 111255) (lf 15415736555560) (lf 111255) (lf 111255)) (node (lf 66973427) (lf 34124396608) (lf 66973427) (lf 66973427))) (node (node (lf 38671498264) (lf 13424767036446) (lf 9023443391535172) (lf 38671498264)) (node (lf 17062723127) (lf 6414433812757528) (lf 17062723127) (lf 17062723127)) (node (lf 49759) (lf 14180660309036) (lf 49759) (lf 49759)) (node (lf 9024755801373886) (lf 15971283161130) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 51712645) (lf 216365) (lf 16240641856524) (lf 51712645)) (node (lf 8175441434724488) (lf 30115938362) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 31325522569) (lf 7895338547451928) (lf 31325522569) (lf 31325522569)) (node (lf 31773257) (lf 7895891256059950) (lf 31773257) (lf 31773257))) (node (node (lf 10611334667) (lf 210267) (lf 6486041118662692) (lf 10611334667)) (node (lf 32123999887) (lf 20438865944) (lf 32123999887) (lf 32123999887)) (node (lf 28105874121) (lf 15414394385438) (lf 28105874121) (lf 28105874121)) (node (lf 29153841) (lf 17481623703610) (lf 29153841) (lf 29153841))) (node (node (lf 40185479) (lf 26220240950) (lf 8175854674803760) (lf 40185479)) (node (lf 25684176563) (lf 15417628213302) (lf 25684176563) (lf 25684176563)) (node (lf 25473561) (lf 14591099696168) (lf 25473561) (lf 25473561)) (node (lf 6777925769845846072) (lf 17481623730248) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 10280714512909316) (lf 26213939230) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 34275684015) (lf 7048439709847576) (lf 34275684015) (lf 34275684015)) (node (lf 17622443339984) (lf 27400372268) (lf 17622443339984) (lf 17622443339984)) (node (lf 33880673) (lf 16236078438408) (lf 33880673) (lf 33880673)))) (node (node (node (lf 52252295) (lf 198969) (lf 17617720998924) (lf 52252295)) (node (lf 6588487205) (lf 30115938368) (lf 6588487205) (lf 6588487205)) (node (lf 54367883) (lf 17062863892504) (lf 54367883) (lf 54367883)) (node (lf 17073762832552) (lf 13768341880886) (lf 17073762832552) (lf 17073762832552))) (node (node (lf 23529856647) (lf 209251) (lf 9023988852385828) (lf 23529856647)) (node (lf 12869161) (lf 12528188943390) (lf 12869161) (lf 12869161)) (node (lf 58963) (lf 8739489411272734) (lf 58963) (lf 58963)) (node (lf 124531) (lf 30097326138) (lf 124531) (lf 124531))) (node (node (lf 24870465161) (lf 51191932) (lf 9023440707180592) (lf 24870465161)) (node (lf 7664849433) (lf 28491950144) (lf 7664849433) (lf 7664849433)) (node (lf 47691) (lf 8739490753450024) (lf 47691) (lf 47691)) (node (lf 128635) (lf 8741145121177678) (lf 128635) (lf 128635))) (node (node (lf 31052354215) (lf 16799779) (lf 31052354215) (lf 31052354215)) (node (lf 101059) (lf 20433623064) (lf 101059) (lf 101059)) (node (lf 118467) (lf 15420568410156) (lf 118467) (lf 118467)) (node (lf 199939) (lf 6204150064894984) (lf 199939) (lf 199939)))) (node (node (node (lf 22720877189) (lf 222127) (lf 8316175283941390) (lf 22720877189)) (node (lf 14911036971) (lf 14183643782220) (lf 14911036971) (lf 14911036971)) (node (lf 15146256012484) (lf 21223200798) (lf 15146256012484) (lf 15146256012484)) (node (lf 32823885) (lf 7895342573983798) (lf 32823885) (lf 32823885))) (node (node (lf 13380115) (lf 211321) (lf 8317827772620838) (lf 13380115)) (node (lf 10770410849977362) (lf 14591115438120) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 8599858840176788) (lf 14589768017950) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 13097123365570644) (lf 27412961344) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 79509) (lf 14182424550424) (lf 8601229312710712) (lf 79509)) (node (lf 65368745) (lf 15420849438798) (lf 65368745) (lf 65368745)) (node (lf 104091) (lf 17477328762920) (lf 104091) (lf 104091)) (node (lf 130687) (lf 15352396292104) (lf 130687) (lf 130687))) (node (node (lf 7661178377) (lf 34142485548) (lf 7661178377) (lf 7661178377)) (node (lf 28642216581) (lf 7260508016634904) (lf 28642216581) (lf 28642216581)) (node (lf 30722629) (lf 17488066179116) (lf 30722629) (lf 30722629)) (node (lf 200975) (lf 8386955540200456) (lf 200975) (lf 200975)))))) (node (node (node (node (node (lf 9735) (lf 211225) (lf 9020686559381512) (lf 9735)) (node (lf 14105727525) (lf 14044991363118) (lf 14105727525) (lf 14105727525)) (node (lf 8036632797480068) (lf 8949357889481752) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196997) (lf 7190142224722990) (lf 61196997) (lf 61196997))) (node (node (lf 22722978441) (lf 206149) (lf 6204151675507732) (lf 22722978441)) (node (lf 14914708015) (lf 17069861826636) (lf 14914708015) (lf 14914708015)) (node (lf 106063) (lf 15414394378270) (lf 106063) (lf 106063)) (node (lf 62248164) (lf 8739904949361718) (lf 62248164) (lf 62248164))) (node (node (lf 76309) (lf 219513) (lf 6697148158074922) (lf 76309)) (node (lf 63794867) (lf 24465402924) (lf 63794867) (lf 63794867)) (node (lf 45591) (lf 17063669198878) (lf 45591) (lf 45591)) (node (lf 64342741) (lf 27681397824) (lf 64342741) (lf 64342741))) (node (node (lf 16530959) (lf 20433618456) (lf 8387375104821310) (lf 16530959)) (node (lf 11052161375425562) (lf 17070922199124) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 25475661) (lf 14042147085356) (lf 25475661) (lf 25475661)) (node (lf 6886012573489609790) (lf 14522665423892) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 3412485) (lf 200999) (lf 12116652214284) (lf 3412485)) (node (lf 31317118601) (lf 17479217511478) (lf 31317118601) (lf 31317118601)) (node (lf 5912387943877872708) (lf 20433633304) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62771943) (lf 17478134038574) (lf 62771943) (lf 62771943))) (node (node (lf 53288587) (lf 218447) (lf 9023574388038676) (lf 53288587)) (node (lf 25682075303) (lf 17072537792608) (lf 25682075303) (lf 25682075303)) (node (lf 107089) (lf 7190140077239326) (lf 107089) (lf 107089)) (node (lf 34288291535) (lf 28476211258) (lf 34288291535) (lf 34288291535))) (node (node (lf 55915157) (lf 219519) (lf 9023439901874218) (lf 55915157)) (node (lf 8470687283) (lf 14591920744494) (lf 8470687283) (lf 8470687283)) (node (lf 126663) (lf 8737704047041576) (lf 126663) (lf 126663)) (node (lf 8953906156129462) (lf 8950876160432200) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 22051) (lf 13765814292510) (lf 9023582441102416) (lf 22051)) (node (lf 8471211551) (lf 7258858749180952) (lf 8471211551) (lf 8471211551)) (node (lf 114383) (lf 17479207775276) (lf 114383) (lf 114383)) (node (lf 17347443297) (lf 16383601597488) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 3936775) (lf 198961) (lf 15966568210444) (lf 3936775)) (node (lf 14376786475) (lf 26886312000) (lf 14376786475) (lf 14376786475)) (node (lf 8177644761352328) (lf 7895475986406424) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33481412297) (lf 8952247060316206) (lf 33481412297) (lf 33481412297))) (node (node (lf 23526186635) (lf 211297) (lf 8597103459721252) (lf 23526186635)) (node (lf 6697148857535630) (lf 13764334227480) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 30253883025) (lf 14039999610910) (lf 30253883025) (lf 30253883025)) (node (lf 33872489) (lf 27412961338) (lf 33872489) (lf 33872489))) (node (node (lf 48053911) (lf 26894737480) (lf 8317004481071152) (lf 48053911)) (node (lf 33199842983) (lf 26881331258) (lf 33199842983) (lf 33199842983)) (node (lf 56994505) (lf 14041341788200) (lf 56994505) (lf 56994505)) (node (lf 33484559033) (lf 8740320219015244) (lf 33484559033) (lf 33484559033))) (node (node (lf 7394316839) (lf 22591340584) (lf 7394316839) (lf 7394316839)) (node (lf 34141465758) (lf 11565305712664) (lf 34141465758) (lf 34141465758)) (node (lf 54887) (lf 32538668) (lf 54887) (lf 54887)) (node (lf 17345856065) (lf 8313700577454088) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 9291426234108932) (lf 217403) (lf 6203875992292366) (lf 9291426234108932)) (node (lf 14641550861) (lf 32540224) (lf 14641550861) (lf 14641550861)) (node (lf 14649955909) (lf 11566093717534) (lf 14649955909) (lf 14649955909)) (node (lf 62773995) (lf 17066889347126) (lf 62773995) (lf 62773995))) (node (node (lf 7259957204161670) (lf 209263) (lf 6697147621204006) (lf 7259957204161670)) (node (lf 17064489) (lf 14177456397342) (lf 17064489) (lf 17064489)) (node (lf 108179) (lf 7895339352758302) (lf 108179) (lf 108179)) (node (lf 8813030826419378) (lf 14045636759616) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14868143221896) (lf 11979106311192) (lf 9020280684969016) (lf 14868143221896)) (node (lf 16257413657) (lf 14595410405448) (lf 16257413657) (lf 16257413657)) (node (lf 63003) (lf 8950871865464872) (lf 63003) (lf 63003)) (node (lf 33355323) (lf 8741145926484052) (lf 33355323) (lf 33355323))) (node (node (lf 8104385361822854) (lf 26894700588) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 13576213061) (lf 7048852026711064) (lf 13576213061) (lf 13576213061)) (node (lf 124611) (lf 17070110579756) (lf 124611) (lf 124611)) (node (lf 206083) (lf 7330462296989704) (lf 206083) (lf 206083))))) (node (node (node (node (lf 71301) (lf 210207) (lf 8599298724896776) (lf 71301)) (node (lf 7663276553) (lf 23396677678) (lf 7663276553) (lf 7663276553)) (node (lf 19172871) (lf 14176633779224) (lf 19172871) (lf 19172871)) (node (lf 62245541) (lf 23370691630) (lf 62245541) (lf 62245541))) (node (node (lf 5921439234722948) (lf 214345) (lf 8174888844025876) (lf 5921439234722948)) (node (lf 8468059663) (lf 17482178690124) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732934) (lf 6415534129699870) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 122479) (lf 8740317266225206) (lf 122479) (lf 122479))) (node (node (lf 9716662359303172) (lf 211325) (lf 8597104265027626) (lf 9716662359303172)) (node (lf 91797) (lf 27418204204) (lf 91797) (lf 91797)) (node (lf 36375) (lf 12529507522600) (lf 36375) (lf 36375)) (node (lf 33354359) (lf 28486707264) (lf 33354359) (lf 33354359))) (node (node (lf 15281266963598) (lf 17480959458328) (lf 9023167708319806) (lf 15281266963598)) (node (lf 97855) (lf 30102583392) (lf 97855) (lf 97855)) (node (lf 32815693) (lf 17065815596076) (lf 32815693) (lf 32815693)) (node (lf 34560929519) (lf 14523476500522) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 9705989) (lf 214313) (lf 16239836547084) (lf 9705989)) (node (lf 31317117577) (lf 26894700602) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877871624) (lf 7472851201331224) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62770887) (lf 7895341500241966) (lf 62770887) (lf 62770887))) (node (node (lf 10346568203) (lf 214357) (lf 8174203796737060) (lf 10346568203)) (node (lf 32128197295) (lf 17484854656096) (lf 32128197295) (lf 32128197295)) (node (lf 13040393801) (lf 12528183700510) (lf 13040393801) (lf 13040393801)) (node (lf 17486886587566) (lf 34124365882) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 55913093) (lf 20438877720) (lf 8315767530480688) (lf 55913093)) (node (lf 8470687271) (lf 17478138788910) (lf 8470687271) (lf 8470687271)) (node (lf 111193) (lf 7471616398224424) (lf 111193) (lf 111193)) (node (lf 17345866297) (lf 7895894745720904) (lf 17345866297) (lf 17345866297))) (node (node (lf 87715) (lf 14182426123294) (lf 9023998516062316) (lf 87715)) (node (lf 17062196767) (lf 10878110940184) (lf 17062196767) (lf 17062196767)) (node (lf 6345578553394901072) (lf 27669328940) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17347441217) (lf 17620554285112) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 37556871) (lf 197939) (lf 17615841943564) (lf 37556871)) (node (lf 5372024291182003210) (lf 27691621440) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20748875) (lf 7895888303269912) (lf 20748875) (lf 20748875)) (node (lf 31332864681) (lf 13768341877814) (lf 31332864681) (lf 31332864681))) (node (node (lf 27821153927) (lf 218465) (lf 8175440747327524) (lf 27821153927)) (node (lf 8386960926002318) (lf 15413601681432) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 30253879953) (lf 17063668121630) (lf 30253879953) (lf 30253879953)) (node (lf 27566641) (lf 27681397818) (lf 27566641) (lf 27566641))) (node (node (lf 6564361) (lf 28496961620) (lf 8388197859500080) (lf 6564361)) (node (lf 8668024526163094) (lf 30102569018) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 65389273) (lf 17065010298920) (lf 65389273) (lf 65389273)) (node (lf 33481405113) (lf 15420575760460) (lf 33481405113) (lf 33481405113))) (node (node (lf 5299825134215644166) (lf 14044989790248) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17331158585) (lf 20417894424) (lf 17331158585) (lf 17331158585)) (node (lf 118501) (lf 14595394670636) (lf 118501) (lf 118501)) (node (lf 67501304) (lf 8174062599686152) (lf 67501304) (lf 67501304)))) (node (node (node (lf 9293627408781828) (lf 209815) (lf 6697144399978510) (lf 9293627408781828)) (node (lf 14641547789) (lf 14045667956808) (lf 14641547789) (lf 14641547789)) (node (lf 14649952781) (lf 7470652983365662) (lf 14649952781) (lf 14649952781)) (node (lf 65920747) (lf 7261748993757238) (lf 65920747) (lf 65920747))) (node (node (lf 28097979023) (lf 216433) (lf 8385997494050854) (lf 28097979023)) (node (lf 46488744) (lf 21244213278) (lf 46488744) (lf 46488744)) (node (lf 6128983214411523140) (lf 7473264323501086) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16807945813) (lf 17069305270336) (lf 16807945813) (lf 16807945813))) (node (node (lf 15480339) (lf 26212332568) (lf 8177092699136056) (lf 15480339)) (node (lf 48590505) (lf 17481628449864) (lf 48590505) (lf 48590505)) (node (lf 128733) (lf 7895890450753576) (lf 128733) (lf 128733)) (node (lf 17346914925) (lf 17072527568992) (lf 17346914925) (lf 17346914925))) (node (node (lf 6587436581) (lf 30107549740) (lf 6587436581) (lf 6587436581)) (node (lf 5840189336398889988) (lf 7893276963134488) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117349) (lf 17070915889196) (lf 117349) (lf 117349)) (node (lf 220075) (lf 7330599735944200) (lf 220075) (lf 220075))))) (node (node (node (node (lf 75399) (lf 205089) (lf 8601222870259720) (lf 75399)) (node (lf 5334235587691431944) (lf 24470388790) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 52792967) (lf 20433630232) (lf 52792967) (lf 52792967)) (node (lf 8601235784829092) (lf 23386420270) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 7048439728771718) (lf 212301) (lf 8316588406111252) (lf 7048439728771718)) (node (lf 14910508559) (lf 27691645006) (lf 14910508559) (lf 14910508559)) (node (lf 28105870991) (lf 7189590321421342) (lf 28105870991) (lf 28105870991)) (node (lf 29150767) (lf 15417622970422) (lf 29150767) (lf 29150767))) (node (node (lf 40184467) (lf 217469) (lf 8597654020845610) (lf 40184467)) (node (lf 125625) (lf 33323806764) (lf 125625) (lf 125625)) (node (lf 114393) (lf 14041341777960) (lf 114393) (lf 114393)) (node (lf 31247927) (lf 17484844941376) (lf 31247927) (lf 31247927))) (node (node (lf 25443865) (lf 26213898270) (lf 8317831799152708) (lf 25443865)) (node (lf 17062723131) (lf 34129116284) (lf 17062723131) (lf 17062723131)) (node (lf 58043085) (lf 24444431404) (lf 58043085) (lf 58043085)) (node (lf 9024756340350174) (lf 14526160865322) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 18106885) (lf 204075) (lf 12117457523724) (lf 18106885)) (node (lf 6486041818646664) (lf 30089966627) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 31327621829) (lf 8950594840072216) (lf 31327621829) (lf 31327621829)) (node (lf 8671741968485542) (lf 7473266470984750) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9434640309031940) (lf 214359) (lf 8315216164049956) (lf 9434640309031940)) (node (lf 32123999911) (lf 34134097020) (lf 32123999911) (lf 32123999911)) (node (lf 21273161) (lf 14039999607838) (lf 21273161) (lf 21273161)) (node (lf 29153897) (lf 15420031537210) (lf 29153897) (lf 29153897))) (node (node (lf 14433815) (lf 51191852) (lf 8386548592046128) (lf 14433815)) (node (lf 5588619561984091158) (lf 14043238668342) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23374361) (lf 22565385256) (lf 23374361) (lf 23374361)) (node (lf 6777925770117435448) (lf 15420038889544) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 10280714513697314) (lf 17064349200414) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17062190623) (lf 6415121007530008) (lf 17062190623) (lf 17062190623)) (node (lf 15491736383696) (lf 32535596) (lf 15491736383696) (lf 15491736383696)) (node (lf 33880697) (lf 16386402865235) (lf 33880697) (lf 33880697)))) (node (node (node (lf 43851399) (lf 208179) (lf 16242520911884) (lf 43851399)) (node (lf 16103756350602) (lf 30089969699) (lf 16103756350602) (lf 16103756350602)) (node (lf 61709003) (lf 8741137873420312) (lf 61709003) (lf 61709003)) (node (lf 16042568028328) (lf 17066889344054) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 23529856651) (lf 202083) (lf 9020278000614436) (lf 23529856651)) (node (lf 8737021485) (lf 11566116261918) (lf 8737021485) (lf 8737021485)) (node (lf 15421267873936) (lf 7261745772531742) (lf 15421267873936) (lf 15421267873936)) (node (lf 12956659814015024) (lf 28486707258) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 23360025) (lf 33328799864) (lf 9023165829271600) (lf 23360025)) (node (lf 8739122729) (lf 26881331264) (lf 8739122729) (lf 8739122729)) (node (lf 65385113) (lf 7261747114709032) (lf 65385113) (lf 65385113)) (node (lf 8777846451450040) (lf 17482160601164) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 23532490375) (lf 17068646789160) (lf 23532490375) (lf 23532490375)) (node (lf 11267803901882416) (lf 14588952205336) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 117411) (lf 17481623703596) (lf 117411) (lf 117411)) (node (lf 67498208) (lf 7329775102217224) (lf 67498208) (lf 67498208)))) (node (node (node (lf 22722974343) (lf 217409) (lf 8385994272825358) (lf 22722974343)) (node (lf 6589011495) (lf 15420057501768) (lf 6589011495) (lf 6589011495)) (node (lf 5984586550283110412) (lf 11978407434270) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 61707947) (lf 8950598866604086) (lf 61707947) (lf 61707947))) (node (node (lf 14317311564936) (lf 205173) (lf 8316178505166886) (lf 14317311564936)) (node (lf 91699) (lf 22586359848) (lf 91699) (lf 91699)) (node (lf 8600134121530564) (lf 8951007962242078) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16807938645) (lf 14595931543616) (lf 16807938645) (lf 16807938645))) (node (node (lf 79499) (lf 14039194289688) (lf 8600954434801720) (lf 79499)) (node (lf 33468804777) (lf 27418228812) (lf 33468804777) (lf 33468804777)) (node (lf 128723) (lf 8952246255009832) (lf 128723) (lf 128723)) (node (lf 13378874296031324) (lf 28364553770) (lf 13378874296031324) (lf 13378874296031324))) (node (node (lf 7663276583) (lf 42793004) (lf 7663276583) (lf 7663276583)) (node (lf 27567426181) (lf 12527362665496) (lf 27567426181) (lf 27567426181)) (node (lf 27576869) (lf 30097326124) (lf 27576869) (lf 27576869)) (node (lf 198925) (lf 9019861925654536) (lf 198925) (lf 198925))))) (node (node (node (node (lf 99979) (lf 204069) (lf 11289867855884) (lf 99979)) (node (lf 31317118629) (lf 14182432414774) (lf 31317118629) (lf 31317118629)) (node (lf 102985) (lf 14176633782296) (lf 102985) (lf 102985)) (node (lf 29150791) (lf 14591905005614) (lf 29150791) (lf 29150791))) (node (node (lf 11278859) (lf 210255) (lf 8317825356701716) (lf 11278859)) (node (lf 23802500775) (lf 15421668114516) (lf 23802500775) (lf 23802500775)) (node (lf 7825252091006094) (lf 11978427882526) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17074789935) (lf 17479207811126) (lf 17074789935) (lf 17074789935))) (node (node (lf 78485) (lf 211867) (lf 8317003675764778) (lf 78485)) (node (lf 125589) (lf 23391663150) (lf 125589) (lf 125589)) (node (lf 108231) (lf 17065010288680) (lf 108231) (lf 108231)) (node (lf 64874167) (lf 7262026287585352) (lf 64874167) (lf 64874167))) (node (node (lf 38679886872) (lf 21918938142) (lf 8389851421921360) (lf 38679886872)) (node (lf 8740691487) (lf 10878093638680) (lf 8740691487) (lf 8740691487)) (node (lf 48719) (lf 14592978742316) (lf 48719) (lf 48719)) (node (lf 8989227831901374) (lf 16246161070122) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 51718789) (lf 210223) (lf 12255702310924) (lf 51718789)) (node (lf 8175442375036040) (lf 33337176122) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 31327621769) (lf 8739763483875352) (lf 31327621769) (lf 31327621769)) (node (lf 31773225) (lf 14591915501614) (lf 31773225) (lf 31773225))) (node (node (lf 10611334663) (lf 212315) (lf 6697147352768548) (lf 10611334663)) (node (lf 25681546895) (lf 11977627819032) (lf 25681546895) (lf 25681546895)) (node (lf 30253883085) (lf 17063668118558) (lf 30253883085) (lf 30253883085)) (node (lf 29151825) (lf 14183613110330) (lf 29151825) (lf 29151825))) (node (node (lf 48050839) (lf 51191866) (lf 8316592164207664) (lf 48050839)) (node (lf 33201943223) (lf 17066895667254) (lf 33201943223) (lf 33201943223)) (node (lf 31765065) (lf 15415736562728) (lf 31765065) (lf 31765065)) (node (lf 34559356649) (lf 7473270497516620) (lf 34559356649) (lf 34559356649))) (node (node (lf 44386949) (lf 17480961031198) (lf 44386949) (lf 44386949)) (node (lf 34275683999) (lf 7189177199251480) (lf 34275683999) (lf 34275683999)) (node (lf 52837) (lf 27669332012) (lf 52837) (lf 52837)) (node (lf 33880641) (lf 6202225919532040) (lf 33880641) (lf 33880641)))) (node (node (node (lf 6977933276680327) (lf 202041) (lf 16386939738124) (lf 6977933276680327)) (node (lf 6588487181) (lf 33328787520) (lf 6588487181) (lf 6588487181)) (node (lf 61707915) (lf 8953893374980120) (lf 61707915) (lf 61707915)) (node (lf 120427) (lf 14043220836406) (lf 120427) (lf 120427))) (node (node (lf 27824823943) (lf 201065) (lf 6204154091426854) (lf 27824823943)) (node (lf 17064495) (lf 21244179486) (lf 17064495) (lf 17064495)) (node (lf 42515) (lf 13765134290974) (lf 42515) (lf 42515)) (node (lf 30729779) (lf 17484844941370) (lf 30729779) (lf 30729779))) (node (node (lf 12664958429320) (lf 34142494846) (lf 9023578146135088) (lf 12664958429320)) (node (lf 16255315497) (lf 30102569024) (lf 16255315497) (lf 16255315497)) (node (lf 63069) (lf 7473128226723880) (lf 63069) (lf 63069)) (node (lf 33356411) (lf 15420844195918) (lf 33356411) (lf 33356411))) (node (node (lf 31052357287) (lf 42762284) (lf 31052357287) (lf 31052357287)) (node (lf 102083) (lf 17475181238296) (lf 102083) (lf 102083)) (node (lf 118435) (lf 17069842143276) (lf 118435) (lf 118435)) (node (lf 201607) (lf 6485625043702792) (lf 201607) (lf 201607)))) (node (node (node (lf 27015844485) (lf 198981) (lf 8177087061991438) (lf 27015844485)) (node (lf 8468586023) (lf 14595952257100) (lf 8468586023) (lf 8468586023)) (node (lf 16245767640260) (lf 13765120645150) (lf 16245767640260) (lf 16245767640260)) (node (lf 32823853) (lf 8739767510407222) (lf 32823853) (lf 32823853))) (node (node (lf 13381139) (lf 213369) (lf 9021515219640358) (lf 13381139)) (node (lf 10774259678340642) (lf 15415749165096) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 8600133718083732) (lf 8951420279105566) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65399539) (lf 17482160576576) (lf 65399539) (lf 65399539))) (node (node (lf 113301) (lf 14594741413912) (lf 9023441780922424) (lf 113301)) (node (lf 65368729) (lf 17070116892750) (lf 65368729) (lf 65368729)) (node (lf 128667) (lf 12530312829996) (lf 128667) (lf 128667)) (node (lf 17347436095) (lf 16246152157192) (lf 17347436095) (lf 17347436095))) (node (node (lf 14107824679) (lf 12530341407790) (lf 14107824679) (lf 14107824679)) (node (lf 8036632798268098) (lf 7471614250740760) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722597) (lf 34124396588) (lf 30722597) (lf 30722597)) (node (lf 198933) (lf 9020274242518024) (lf 198933) (lf 198933)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x413839a0e58c42025a01a7e08576900508f1899fe217e9fce3ed87967fc835615984aa336a4693edcc1e17e8fb605281ee5854fb73ed9ff217e908e15da4668d8508f0d584a53edc6267f88d120f685fa7f383564238fb6412a3fe7eb834a13f865e47b839a0e58c42025a4058ffe46e052a3fd91bcd1210fa01217e9fce0d58d96360a0168068cda15b84ad8ffcd1210fa01230785fa7f39f8207b850a582856e8ff508f423a46e17e8356919a36233984b191bcc1e34483da17e9fce0529f8214285d191acce68d86467344838290864633139009916c34a19485fd47cc4ea47b80967fc91f20e7643f412921642385d18ffcd8280660033ee801547ac34a13a839a0e786620259ff215c9f81307c5fa7f38c1e47a51f3310857680651ef13a834a197839a0e58c42025a01a15e9f8147ac5fa7f391ee7dd85fa7f384be90f4d1317e9fce0d58d1247c83867dd84be47a9fc147ccd1217e9fce307cc1e47be0161369f75427d21642751bb3c98789088cdfa0888fd33f491f139fcc5a0f48caa02d80ba3a48e7e296480f1ee880d43fc0ba296500b3c98d5d3f2d1ca47b4d131899fe21869fde18d9f8a18ea01e7dd805a903a0021ec8bfa2768fca1f888c640288de8058c1e344500b7dda40e800863a80786367e2805a276861a7f786267f881fa17e83567f091ba8ff8c1e0e1801a4028fb63ff8221402c13e18d9f8a1869fde07e863a8078dbe0d486267f885fa7f38356418909e402849a180a45a33186527fca01a7eb8c6216083cd3f2c1fa36f835243f910a3ed8fca427900647ba46218063ff8009f767f3a01623f88de68ba3fe6c3a3620fb85867eb646337d86c2087645f02b83cd914d21a424643713a85fa7f38356141850290151bb7f085fa7f384ee13d91ba02b9f8146edfc217e9fce0d584ea13b84fa0f38c62806502f48590493f5cfc64144c5f2e68fd646e4937472902d02cc7be02c8936317883990bccc21254cd33348cd62c0641f0a486a147adf7600785fa7f38356136a42e805500b04f84be1244beb413921a41945fb18d9f8a1899fe20d5a41e10da40e800a4624029ff215385fa0e1801a0f383c6316864a1a1a0127f78bea07e863a80789da3988dbe9148601402e41e918a46640245fb18d9f8a309a01e90784369038c12222a4361899fe28048e622f78b9e9179fc2918a00201a87b20d583ca0f3808a02b9f8205085fa9169ff21a19fde07e8dbe0058df647a8fb117ec64a18d9f8a309a01e90784369038c12222a4361899fe28048e622f7a4624029ff21a185f9917c4360d5a45d918c4360d5834e918646710d8356916a4637f0a45f14fa4561298ba20078385916c70a90a645714f84a917edfde36f85fa914cdf642791eb48591e9402c6267f8900a193a429402c6369078436903a00218e86261869f8a80789da01a9fde07e85fa4278fb63ff9009907e41e913c63a80745fb07e85f9912c13e1278cbe3308d0e8056443144a4427f064473f290a9910c4ea14a852690150bb427921642e643f9089fc190ec7ba0208c2a201643727489da800a4331ee808230a880990bccda12c641f9079fad402e3660874fd33f49009907e41e90ac61a7f764274859061908ccda3434d133368d11907c34a18d9f8a1899fe207e8dbe19486024278fb643f91ea907a40e80087b22fe806a2768df61f78e52398883e32da011907c6267f886520d28dbe18d9f8a07e86024278fb642e83da115a012398a3661b6641b413921a428490b003860123fc90a2b688fd905ca8e904cb3227d51073fc91f6441640f0d5808230a8385902d1f640e4cef2fd80660de415733b815612c64077e0a01a900c14a35a63ff16981ee5874d1b2c88a8a2db4d173458ba234663fb0d38096145839d407d23e40763f730887fd8fccafa23e576f1b286b61b3976d8fbc6be1b497ed8fac30e56c63e756396ae0ca95c58f8da3e3209ba5081c3628eb804608183018f7c1562c063db0528cda12d4fdf480920643a4cbb32e98d631f99b93f6d20a4838fda3f79122406885a28782b18f5c9c227d89f237487c639e885e8f4d20a8f3d1e244844ef7eb9fce13b9fc18f2cb4a2a6899e2db63c75d18c7a5d663c3065a3b532ecc8231e98e532dccba2e78cb58efcb4a2708a8a2965f9f0fd83de7e763bb2d2897e22a893d8edc2e60c548772d3a385218c8762188a59338ccde35648970bd8045222c89628c8889337cce23378b018eccaaa0b263af0ba82ee01163ab2aa82cd8e9d1928e8d226456639f0bd81598e6d226464639722e89498e4c3560d684793cacb522968f2a2c0638f34c924e247914f3f7914d8e2cb4e20988aa25e893d8e1c8262514b6b2d289922c98b6935acce612d4d6735a8bb235942d31bc8aae0b342bf0b48a3a0af638305484b18dfcc0a329637b2a186c239c63775b0971a8dcc332576636b8da999e789832e612636b8da9a020ca98ad8dbc2e60c6636b0cd83325d663677e282a27f86363806a01635e9fcd) (ReplayFast.packedGroup 6 0xf79fad0dbc03a1169f9a0d1836e47d906a1a29fce0f79fae160857e92743731169f9a0d184b50dbc36e40e837112dc63233b9f890dcc45a7e6834692c436f00e845a7e68bfe807836e7f3840605c436f00e845a7e6854e7eb83e205cc62e7f8403b1169f9a0d1803a7eb854e159858215f9fce7f0a01a7e084ba148906a47d903a2e0413f0d1903a4148372000839500ec13e00e9fc21169f9a2e0836e40c9f82485858a146a01904fc03a7f0845a3359f9900ec02e7f7845a7e6854215d9fce8068c4247a904a48590323ef8b8100bc45a7e683461859fe200b9fce101879604f9032485904a00e9fae12d81727fc84f27f0857247c9f8113cc1727fc84b600e9fae1e5813e40c92161859fe21169f9a00b9fce101851a0db890913bcaa63aa44b71859fe21169f9a00b9fce101803a11b879612d84ee68644b712d8e5e7e044b700e9fae1e5813e40c921641286167f8845a7e6802e7f384060d185020db80967f0839e1438c4230e9ff2806a012339a4628089f761ea84f100ec79604f9032485906200b9fce18583621169f9a0d19efa05c9ff21a184f68f684fa00e851e12d9f827f08142148849a8068cc2318a0160f583ca02e84823588c0624f88aa34263db05c9ff21e5813e40c9216418845a7e68346159858215fa49e7f0451f02b851e12083c51e5c02e4239fcd05cc6167f8802e7f3879605c84ea7dd84f31859fe21169f9a00b9fce101a3d905cc02e7f3850e7f084f21859fe21e5845a7e684ba1018171143c6167f8802e7f387961169f9a101850e7dda3db1348171397c02e0d8814a8f68d6a8d84dc79149035143c02e7f38362143850a90148631978c42922451f316a4b905cc13e40d921a42485d104fc6167f8845a7e6802e7f384062e0402f187845a7e69f7601783467e2802e80584de33b903240e921647d904a3fc8dc500bc02e1169f9a7dd805e147836204f88627f0a4be34584c640e88c647d8ff205c48631508cda12a468b157a4361a2403b0d880391a2c45a7e6834613a855a12681427e0451f00b86167f8845a7e683e21059fae397a01100bdff200b851e0f68862804861e1169f9a2fb868a40c921640e91f63fc904a1169f9a7e280667dd8dc791c86167f8836247b84a604d8165218c02e1169f9a7fc851e185847a0d8a4aa80588627f08cd71319f75218ccda915468b1169f9a0d1a44e0dd451f0f686167f883621129fae197a4420d8851e930845a7e683460e6839631080968069f821589f7613184de7f0a3da805451f0d8845a7e6834692f9032485904a418839a0e58b8e310800a025849a8069f827f0854a900402f7fca4a61859fe21169f9a0f89fae105a012316802e0d89ef67be851e805a4b63018cae2a986223aa8e7e1a28d0e3458862335868f2cd88f900bc362371868e00b83d1929e4a67fc86167f8879a187a3665dd64c3412921640ca4bf1169f9a0d18622187a01e7e28bfe019837592ec0ae0f564b7301a4af316844a32a451f1169f9a2fd86167f883620d183da0f89fae316a4827e0a4aa92b9fc23308142147849a41a91f640ea4b3913837992bc53e129802a0f364ab1169f9a1379f75929c61618782bd397c3621a18c5a112854e0f24df33978df1146ccc614664a33948f9d927e01a7e0852333185220508499920c552316844a9174b831169f9a0d1a49d0dbc09614583462e0839e2df8b8e0dba4823f14b830d1904a41392164869032419836e2e08fc5927e4660da649b3de984d3f1c1421458499146c51a3108fc5925d006472903d924cb2227d648f2a98ca23ab648b0d183e214a839947bc45a7e6853e1509fae7fc83e247b64872e383a5920e42640c510f462910d04fc13604f813a7f09f82336854612b647f3018d0991ed02e40c64770d18379110c4420f464737f0813e059482f20b804591bd06a47d903a0de646b05084913edd06a47d903a0db44fb0d88bb22f083d600bc02e18444f70d884ea13d803b00a803a0f58bb618444f713a836213e83d600b80ae1849f822f084f63ed44fb13a8bb231884b680684fa7f064671169f9a913c05e7dd643f04e8165423c45a7e68fbf1349f75124c34612e84913edc4b67f04eb72a38a593a9dfe23a38ca9344c0ba0f445fb3a98a363ad445b344838217e9fce116843e8048d82365a01a8058cce343445b1898fb617e84ee7eb9fc20d38d120f69fe2116861a7f786520e6904e3ef90a23ed9fc20d386367e281fa1808dbe9134fc70d3904a418839e0028499116cb9234485fa3ed84ee7eb9fc20d383da3f1861a18d9fde7e2845a07e800a423642b90f83953f1dfae7f8865290a4c1f2f08d0d242e01a1629f81116cfb617e84ee7eb9fc20d38c1e34483da2e38b9230e849a804906641a845a3ef8fc67f8904e4298652242839590dccc680663ff2f08d5d423c60290683953eccfb20054fb734483da17e9fce0d586267f88fb61e59ff218d863a1869f8a8079fde07e8dbe0d4908e7eba43619486024288fbe)) (q (ReplayFast.packedGroup 6 0x2d5a3c28ed818a08a86fe0b1422b08e822a01144431688b4a2ca8a9e2db8b723e59a4269184421c7873a1d19a1e631828e8db44433e59a461109232468916648892264908b4226d851e05c8a0a68c89de261897e68a87ca68b45a32c69a41160cb2a2dc456f489922115ad15e3ba920648a454b2178547456853f4899119148d206457451f2d08ebe3d484423c1851b4889226490450309d82c513ecc4e3cb44f78e6922112dc27e0b1449f4689025125d19e468920d124d23e438445b09f8e461a644433d483a73af8ee90decb4a346437738c83733828a923aa436f2a38b3227c41ef2cb87e627c41733d08f966909a4634c8ebe3c2416f31a8c6629641433918f3104fc35a31a8d11004cbca2ec80a60f340071169f9a0049fce3ef800500ed1a240640070049fce00e9ff21e8800500bd09e40c400705b80127f3803a7fc84ea00b9fde1169f9a0d181ee7f880067e0813e7eb858615aa01a7f08cc61259066486909217483da1038d8a8d8a01205ca02104fc6620f785d242591f612d813d001c0127f3803a7fc84ea00b9fde1169f9a0d180067eb86620f7809690a400707b9fe2050a0220db91f6001436f07b9fe2050a02205b80127f384ea1169f9a41a909691a85d27f083da103856e804a36205ccc5a3a58c0632a400705b80127f3802e7f7845a7e6834640e90a62e0840e8048c5a0018e962e083da05c41ef0049fce13a845a7e684061748dc62e0414305b80127f384ea00b9fde1169f9a0d18d8a806856e7f08142124906a41991f6486903a429909207b80078078bfe36f837a001860507bc0127f384ea1169f9a17483da0f7840e3629fae804a01a3188e8e05ccc0a32a416f00e9ff200b9fde1c29fc205c856e15a801207b9fce1169f9a7dd84d205b83da1019fe2103a012316a3627e09ff200b9fde1c29fc20d79efa336a38212c802a0f486820c9a3e905bc0127f39f761169f9a1348b820049fce00e9ff200b9fde1c29fc205c856a7e09f7604e845a7e6805e134856e806903a47d8ff205ba36236088c6336a47e804417300e9ff200b9fde1c29fc20049fce13a845a7e683467eb86620f781727e0857a8068c420e6904a48590327dd845a7e683de1348b8105cc0127f3845a7e69fae0f7802e7f7803a7fc866213a83460258396412921640c908e2e0401300e9ff213a802e7f7845a7e6834605ca01e2ff8dbe004870a7f0854614f854a7e09fae80680961988c420e9904a41392164869032428860200181fa0dd9f8a0f8862a7f8401300b9fde05ca01e36f845a7e68bfe00e9ff213a83467bd9efa13d9fc20db9fae0d6855615483728069f82050849e41a91f640e90a646b85fe181864a19380060049fe20de8b9a1328c3230da016110a01292d80ba02d8e823a78a590dbc4f67f0802e7f781728078dbe1169f9a00e9ff213a834619885fe42a91ca415906e13e9f82158a01a3318c420db44fb0508096921849d13dc02e7f781728078dbe1169f9a00e9ff213a8346151853e1529f827eba01a198809631085fe90683a505cc45a7e684fa05c8bde2fda01690884fa05c803a7fc802e7f7845a7e69fc21c284f67e085527eb8502198906a47d84b5140c03a7fc802e7f7870a1169f9a13e84ea0d18cd612544b72e1834612d44f700e9ff200b9fde7f0870a140a01a1169f9a13e81722fba0122fda01613a834605d8142168849e92d906a4198e8e3a191f64869fe280890524368efe13d450313e81722df803a7fc84ea00b9fde1169f9a0d1854a15585627f09fae7e0870a198809605083a62fa849d13eccbe2e3850280684fa805850f3058d0d140c02e7f7803a7fc83727eb86622e38b9632f84ea1169f9a0d18cc67f0835e151a4667e080960e9904e4868fba12c813600581fa18f9f890dcc53e155a4367f0417300e9ff213a802e7f7845a7e6834605c8502198864e7eb9fe214f85561549fc28069f821c28c36050a0121278e8e41aa4b647da01640e84ca0dc450330c803a7fc84ea00b9fde1169f9a0d18502806854a15585627f09fae7e0870a30e8096050a0121278c0a41a91f641483960f683e23a945032e4803a7fc84ea00b9fde1169f9a0d18c427eb853e1549fc27e0870a050849e41a91f612dd0a617f417312da01613e817280644fb00e9ff213a802e7f7845a7e6834615285561589fc27eb9f8213e8662025906a3f583a505cc4b6805803a7fc84ea00b9fde1169f9a05c921a40d906613e9fc214f9fae18b9fe27dd84de1169f9a0f88b8113ec3461c284ca90b44f700e9ff213a802e7f7864e47b879e7f0870a1dc417312da01605c8d728084173413803a7fc845a7e681728048c0a3a1862e7f8886292b9fad05cd04e12da01605c803a7fc84ea00b9fde1169f9a0d191ee1059fc21c284ca3eda42d13cc3460dd44b7305a46600e9ff213a802e7f7845a7e683463438cda7f0870a7dd84c691ba4490dbc3a6002849d00ec45a7e6803a7f08cd60db403b00e845a7e685421599fce) (ReplayFast.packedGroup 6 0x6de9b826e2813231f93c66dd8cb61f2a3528fda331915ca763dca455919c6be3898e71918c6963ba645768d8ee9914d1fe39a55e71b895e5913cfde1eb644b12487ad910d0ea90dd206447642f0d9820e191642b09d81120b064232549bb9906ce7647ea41748f8b4248e8f05429d1f642964133b38b421d48e2a3c14c33368891e33d8c31346cb56209898a346640716e9b05900c6be8f6ce2639d61df2d593be04c831a0c5877e1e08f2606581a66cb9b0617783c66df85ba34e838e87763c30699b7d050cb561df81418e6c89e2558a762ce8c861f2881621389228e3d13e44563872d581c28e149e326d89e18d8cb4a2dc629f4748db1806c55e1775ff320588597f8db7e8ee9b797f7cdb64809fcf48191d97f0ce323aa5faf34c9b7d7e6db7a1f29b817e0c97225d89666de9b768e29b7d3f3c0164628fcd7ddce163898a5a09f9b2d7beca520b050178f39015459d1a24595ef72d28aa22dc513f48f913d283ca0e282867527bc9c227b41ef27081ed477d1e24775a4728e8a563aa508b43e9089690c38e19d5a3f49290874789085116c6e21165a3b35b8d7e8c55a3739c86971a5922168cc56e4395a2768a8e71686c2320948045371c25e37158c72948a4e1a6576722a8b01425c9c22cc825a425469748991fd1a4c69229586953a3ce8e39a55e7090827e4e1ca960b1538326d8de627950672a88fd709f86e23f54e9f044a3a904cc1326318e9e5d9832a6894e9f4199a3a6868aa23a7827e4e09386579823e0b080f60389a2f8eb830168ae3a247f506704c90666315a2303d80e20115a1f3b28569686c1326318b2a68e90670cc9a2504cce9e04c9a3e2d582e60a3831a689871e1df9a226918b423878f5e3b38f0648e923e47e906668e8b2a68697662a186ce5798e768f28c7a68a5a1b4199a3a2ca8b563a7828e4e093862a88b6e57991f32d582e60c5877206281da08a82c147bce1e14751eb270a41542dc66e1c590b6432d22643251af26d87ca277516b3af85fd42cd23e42c515f35290a9452c79e0af512339c8f0643dc68247e50db48f916a28950ab38e8e422f650a3270a411425ca9627d4ea743e90f53a7cea6687813268f9a261ad8e263a798c62d1826e0ca83325d995e668e8aa22d28b2a2dba3ca253898e68a9a3229f8c7a2058e7647e920a48f91e245a9122289884e26d89b21f19a3609089f13a7cea6687813268f9a261ad906668e8e9e579508f492906f47891493a7cb2a0b98b5604c9a3e6878e268f29a2a29f8e9e0de8b6e68d8a3a2a889b68ed9766069826a68c8b3e205906b289916a48f91fa05c4e9f04c9a3e29f8b56253898e2669a3268b8c7a2cf88162278e7647e923e44f8922247817634e8d320c78e9e68650670b98b563a9813268f9a264e093862ce8a760cd976657982761dca3b605d818a06881a66869a324198a962aa9a3668a8b0a25788162d7918e48f913e34e8929419c22a0b182c203d804627386160824ea704c9a3e3e29a253a7c7826914b8f29f817331e8e7504cda2604c8171110c0aa049413304c9a1e2e39a3a1108b2a2a78b4a0a38b6e3a9a36d04cc1326918b8e68e9a261ce84422ca8a9e2d28e9e2db5063044905708f82bd414ca7225d8b5d412c1a68e2503b3168cad2e5c9c22e54b8f2e39a25409c1ae0114b8f2e393824e183320cd98c65d995e62d58aae09d87720b1a3b60628229406caae3aa8a563f5c23e0b144431109a3a160cb4a2a785813a3ca1a21644436898b8e04c84420cc833663197665798aae3a38e363aa4fbf06aa3893eec9c29244fb72c9899a2db4eff07682cd397d2064044dc708d80452e3da262e38173631813269187460ca83325d99a3a5798aae2d28b2a2dc81722db4b8f68981326918b562e38e5e3719a3a2ca8b6e3a9a36e0a39a1e1ce8e9d3a9c71e3a7d5e605cc94e04c9a462d0898e8f2899a68c9a2a68b8172205889e8e3449312492393a3cb5609da3b68db8e830688789397cb56371858268e4dc76898dc60cd9765371c1320b98b5609d86f28db83161e281a2579413304c9a25362ced63b48bd935cc9ca3b48dcd346c1a624f4d132708b2e27d4cd727089f504cc1323e59a3a5798b524e093860cc833663197661dc82762aba36e8ed8f261e0818a0699a1a177822a68c85be0b0896634e81da8a749ef1f989ed32fcb362608c6b22a88f930dcc063434c3322689052fac9c227b4bdf468919d2e5c24227d413304c8b8f2ab8a9e5d9833668e413338c84423aa813268e83361bf976504cce321108ea25798b522dc8b7a267899a6908ade2c89a2a68b8d163cb9a3633e87ca3138f7e32b8c0e8ce412f04b801a04c4b873018cad2e0cd4a3548bd9242cdfe3818bd9218ceca3ba47ab2ab82c51e7c0e203da3ad1e5caae12d47730a2a3c11a2c2f606283151a0d23e48e464f2d08e2a1ce8f0517fcb4238a876a3c144431108e0a68d45a338a873a147444337493824e19a261109a3a0cd83325d998c6579823b2ab8276))) (q (q (ReplayFast.packedGroup 6 0x48ecf4216052232d28a9e2dc463319e979e18c96166e2813231f8b2a2d293c62dca3ca2dd8a8a6dd8cb62669b82032a02a6de87ca48ea33518cc632585501339ea3026e3463319e9b8a04c8c7e5e786d22caa3ca6dd8cb6032863228c8a3a2a28b6648890121c1a2668b79fe625b89620759fe1488cb2a8f29b7604c85a616e9b06488896e2589b7a6df81aa8ee52236e0979e04c9b7603293c680492226de87ca8ca923b01e8801488c1f2027812a01c807a467e3f280c50132caa3ca6dd8b4a4f1901225b89626de9b7e8ee8cbe22a81aa24085de3069fd201e8809404e0128a585de075a0fe8ed98fa0c3a3121dea01a6e489467eba33d18cd79e04c8b2a8f29b76032867a32d9b8a31f8a861b48b4a3eda4866de9b8e3458cfa8c0a3f68baa35218ca3d5287c07a23e467b2a78b2a2d2979e04c8b723e59b925858b422d28b6e2538fb68f2898e6de9b766df8a820328c82924431f19e8a1e0c74e7f08383010c7db86850979e6e1832e63e8b5658581320c786ba6cb9f5e0a38fa68dba3b61dd81a66c185de3599b7e16e8d3a8af431f6e1979e585832e63e8b561dc82e604c90126cb8e7e6dd80ca0c79fee04a807201e915a80c9f9a8b64e7f6e1832e63e96164049b2e8f08a7a2ce8e7e8b989966de8b0e2d7918e48f923a87792226e44e7f6e1832e63e96164049b2e04c8e7e0c750132d581327d7828e8dba3b61dd81a66c185de3599b7e16e8d3a89b431f6e1832e63e961609a9b8e6e1a3c20b98b5629e8b3a2c48fa62d7919648190120ac820e80c9b7a3458cfa8b89fea07881da89a831e16e87826c14e7f6e196160cb98fa8f08a7a2ce80c29019b7a2c38b5e464919e48991a244b91e639f9b8d877e4126d44e7f6e180c29019b7a2c38aa68f082e62d581324ef8cfa3e98d167d69f5e8778a5292c8c723258e7e8d2640726581f607aa39f06885dd8d2db7a3458cfa36d83f287b62730b9828e1dd83272d58325850cf7a6e35f632d5a36d27dca9227d52237d88aa604c93be4f18e323aa8eb23028c8e2428d8a3cb8f328068d4a901a27127dcb32270825a27d4a1f6e19b8e3de8a1d447c26609a98fa7d79b2d287db8619e979e0cb98fa8509b824889b7604c979e1aa9b8e2c482e68509b820328a7a2ce8976320905246592064479012217885a1f28a1e6de82b2852c20e80c61432cca1fd488d79e6e1832e63e82e658592226e38b1229e8b3a8f08b5e4639192465923e489920641f912e404a14285286e68089b8e1aa979e04c9b2e09a82b2083a0326de8d1633ea34a21f8872078a3568cea2ba276840e189862e86e60332cd8301808db8e80889966de8d1633ea031852db860cb98fa2d596161dc82e61aa8a7a04c93be4f18fa6877a4b67d782620a080fe6cb82b2011820e06283020c78ada1c78782346a39e6c19b7e121838e16e8d3a14d61436e18a7a2ce9b8e2c496160cb98fa8f08b5e464922644b82e6030829e92d862a6e3a1422659b7a3458cfa85264b76e19b8e2c4a4b63e964b392f9b7e224888e26587c692c9b7992fc82626288918f0c9668f09f8192dce968778a52224888e253899626287c66de9b7e92cccfa8c1c89e23849f738289f5488db8e3de922187fc62a7edc2e60c052235e78aa66dd8e9a28e8a2e1b9813203293be6cb832e63e96160b983161dc81a20699b060f19b7e0e3895e87f81da7ed4d770cb98f931acb560c7467b6e1979e04c93be4f19b8a1b48d761c19b8e4889b763218c6a0cb9b8263e9616270825a2d582e60a3a36e1dc868a456867a0828045488c6d2488a302448cf7229e8b3a0cb98fa2d5828e8db9f5e1c79b526e48eca38791218c0cde66e09fab270a4b1488ca8e6e08a2e4885f5f2d4a4bd35dc1325e79b8a1b49b8635d8a2e28e9f5e6dd8ab20329b8e3dc832e63e96160b9a36e1dc915a04a9faa3e89fed7eac1324ef877e1e09b2e0f19b060e39fa97d7c1325e79b8a1b49b862a39f5e6e38f7292d5f5f2a39b826e29b865e781326e39f5e3e84d7704c979e6e286d26e18d766e38fa22c48b527d79b82270a4b20cb98fa0b9a48a9158e266cb828e1df83197d7cb52488c6d24884d7704c9b8a1b48a7a2ce9b8e2c48f727d78c7e8bca4b692ca30639e8c0a4808caa4818bb23139196343a3022d78d768bf64b76e2813231fa2f26e39b82379a3063028e122ed8ca9488cde60cb98fa3dc8b1229ea4b66e4922248991fe39c8e266cba4bf0a3877e8db5223488a4bb9228ee992dcde62c48ebe387a45592ccb32374825a27d64af09a867513ece4213e515b2cc82560c04c6b2c289b629e8b3a3dc8de639e91fe4809226481915a46589de2d787c61f2894e2579b7a6df8b3631a64ab29582c5929cdd23ab649f0b182be29580c23ab8c722176493205889e34c885a8e3891d1a2cb561a2646b2d2a469922ceca6d45fcf7f3911d44ed1a244e64872d2894e25b8b6e2c99b7991fd16648c453f14f912d91cc546213646f0628196011646b2c989922db63f7) (ReplayFast.packedGroup 6 0x63e82e61dc860a0c793c24ef93ba4f1820e0a8a0326dea2d26e082120859b8e80080fa04581da2009b767f987ca0a382826cb80466d481363b280161be9b8a379a0f73898ced005c3da83da0a290f8ff290280160da8096865843a87960035e79b860cb98fa083a2d26e09b8e0b9a0326de8b0e0a78a7a90a9b8a8008f72915e3a24648b5d90adb8e6e1979e0cb98fa0b9820e80c9b7a0a782a20c78d1633e86fa7fa641f2c587ca91c89e1901d17649363832478da28d2d14e479453f213853e23861372ca9a2d807c2820115f8b3879a1f3af8f0546dc1a2079512328e9fe5447c262288826644798fa6e49f6234c8f621c78f0d182c31e5e79122182837a6e08a6e8e082aa8d29b8a0de9b822caa3ca2dd9b763d09f8a094863e80780e66e39b523798b1a68791b5807e01e3799b8d7e2d3be4f19f8a03980fa8eba135472cf9e2de460b5e79b864729b820cba37a63e420b18282098fdcb328eb89f2335a0328d9cc2220151cb5e79b8629ea3828d9a3826e1979e29e831e6e2832e47298f98edcf4217e51cb2c29b8e47281166dda3b62cd9b7a850c7ca85089e18edc2e647280fa045a1366dd9b8e1dc8b0a46da1438e891923de8b5d46dd3be4f189e21f187ca6de823246d88f984ddb76274a0326de88021f2a135472cb0a472a1422d7638344882a25e751235e791228d29b8a8ed91225e7837a6e08a6e8d29b8a0838b2a8f29b764679b8e0de9b823798b1a8e0a3ef68a89dd467c7c61f2919e6de63b78ed9b8d8f5c8aa24e63b70de9b8229b8de62c689e68e891fe2caa3818e5c81624a63838f28b766dd8f4231e8e798d2ca9e456cb2a2db51235e79b864569b8a448a34a63ea36f8db9b828dec25a8b4636f29ea365448d15a6e2979e6e18a7a083832e63ea2d26e08b0a6e38f723798b5e44891966cb91867e763676e3a3532c28f723798b5e8e989e58d2c32e5e7515b456a2e727d9b818b4c2e6485cb320c051e30b9823280c515b6e1915a5e7832e63e82e64789b8e2c48a7a0c78f7a2d7919639782b24478fa61bea2e5478c9d20c7979e083a0326de86fa8d980fa0459b7620087ca8b4515b030979e6e18a7a0c7829e0cb915a63e4cdf3378d61456db864ef93c66e38b128508b5e46491ca15b9b824569b7a6e19b8e2c48cfa9228eed456c2e6456877280c81ea08d818a01151cb463919244fa3a227887c647891ca6de9b762cd8cbe23e921607a9b7e226a32b05d892105ccf8605c63133f391798b7cece3c162db0ea86a18a5c3b6907523f48f8e69808cc7a21760036e18b0a6e29b8e3dc8de627787ca6dd8fae8085f9f3dc8de683f509b317909948fca1a2135227227891d486caca3bb521720488166df81a6481c8aa24f476734d87663c352032268cf624051f70ea8691478c7c61f291ca6dd51cf34c891d472cca222251c730387fd46dc8b201151b301c807a27c51ab02a8a59468cc163068ea2293888143ec2860114fdb2568cfa238891e44f912930ccb3e30c4fc72aba49d33bcb1291547db2a08fd90d2c34a3f146071b2a3ed0fcc3f27e746030d18ced0e5c34a0e543530d48601126c352181439f0d2839d0e6c34a0e6434f0d384991ecc7b21f647df1ec87dd1f8c7b21f849232cf8921279c9b627949df26d89dd2d7cb3a2d74f072d08f050c4cb460c44f0b2d08f093c0cb423c0492b2cf8929247cb3e24749272cf89250dac3460da50d743e90d545dd1a245d4fc34688fc1449d1a2449401747d8015400d1f640050bf47d90bd462d21a8005103486910140dd21a40d5137478913541ed1e241e51134819111417d2064175187481920145bd22645b512f489912d41dd22641d517348f9171431d23e431507f48f907d437d0de473518343791c53fad18a3fa50c347290c1401d1ca401517f485917d208d2162084fb34858fb12e6d1b22e6517f46a8b9945ed1b62e64ad34608ad145dd1862b4517345e8ad145bd17e2b44a2745c8a25444d16e2894fc345d8a25208d11220840173f0801589bcc3a0e8c34a0e850532ce905127bca8e2cb89ed877c2e609d83193c3cb423c360ff389a37913ecb5213e4fb72d28fb5806caaa90a47971bc87950dbc9c20db5fef0d6a45d1dccb561dc5fe72d5a3b57f8cb4e8e54d6b0d78d691ffc7ba1ff480b1ee8809373c9ca3735faf0d7a381082c9ce08243870d583850f4c35a0f443d70d683d5129c35e1294b772d28b752dbcb4a2db43cf0d683cd0f2c35a0f243c70d683c527fc9c227f49f327089f127ec9c227e48c31f088c1200c7ba20048071ee880524fcb4e24f4b7b2d28b7920ec7be20e44ab0d784a912cc35e12c44af0d784ad250cb4e250493b2d38939251cb4e251494b2d389493cfcb523cf4f2f2d48f2d3cdcb523cd46130d886110b4c27e0b443232d583210c5cb560c5431b2d583193cccb523cc4f3b2d48f3935cca9a91a4b6b38e8d7119ec35a92041570d7815518cca9a2da431f0c7867a6e286323db9b8d7e6cb2a2dccb4a2a68b71)) (q (ReplayFast.packedGroup 6 0x6cbc23e0c04fc79308fc5585d21e3b84fc76e39b825859b7a2c589b6005860a2a88b2a419a5362db9b2e3f18a6629a9b766e289863e59b7e6e4889e9014fc7005860a2a88b2a2db894e4199b2e2c59b526df89866dd87ca94e8a1a3f19b8a3798c7a68ac9de68a8e693f1c60a3e59b9245a9242491a3a290d8fc56d4c89e2d18b1626d8016182906694d9b2e9019b923e59b8a3799b5192ececa45c91296d4e4ba6d4921e950ceca45c64072d18ebe901916994ec60a00590666cb826e2d18b1626da53a6e28de638990da487a4b9948d18690d911239d885a09886aa948653b18280161e58f966cba53a6e4653f3f0920d94ec26e45a8e2a444924594dc2da6d4561718280162a88fb6585652f30887fd435d0d648d5f8322c8905182c01618293be4f19f822a582422cca51a1bd82be0409a2d8fdc6f60af5f83005860a2a593be4f182422cc9f8294b82be0b191b28fda53309e812594bc60a005a52b2a5824294963f70908a96038a3f5949cb3218b8cd57e0c60a0058a960908b3227c87f24ef93c67e0860a0058b322a582424ef93c60b0827a68b652303082cd947c82624e651b03ba51709e82c1944d18690d923d8caccfa8ca88e1937c0ee09ea4dd943c0c20af650b04482bd941c89e45c650328d8a560b064ff2be890193ec816489511f2c28a6225a87ca447419f067804593dcb3632f88aa93cc80a306890193bc1ae06e804593acc8690064bf1c0a35304382bd6e1c2761a2877208a479f38c8f2d182db861829b7625d9b822c28a620059b8e3de905246591861e79b8a31e8de68d487ee39e820e03086aa0af479f6e1860a6dd89766e38f7a6e08b0a41491928e88a62465a4363f187ca6de879e5854fc700589e2277820e37486fe3f1479f00593be4f1a4c280c879e92f64e738a9a1d938cc9a2f647ef90d91861fb64df2ab87020b264db30a880d935c2767f964d341b9199933c2760b364cb08fa4bd931c7c6223460b6e19b8218296157e0c0f268b5f771a0913e3af8d323c08a1a24a4a4b3478f3d182c0162aa8112182a4c66e28f862929b8d47cc27647c460b00593be4f189667e089726df9b7a067819208a8609292cde62c28a620058b5e8d4919608391860b082be2918a4a29486aa7dd8e71931c016044a4be930c23e00564bf1bf82bd92dc0a611c64b31f18dd22fa649f2938949924c77e0c6648b41b924a3c3648704880720c0454b1f28b1615289e1920da262796473096830191ac25a27c645f91f8ee1915e3a239f89e12d0cb4209a8e2a3f0924e3c04017005961590fc91e4238f0190ac1be7f963db465a43621763c329583198e9c1768dbc28e7f9632b2b28ee18c0c28e391877e1a662e701e8121879ce461df8f3d865c1760c9600302781214f0cf6e3af8e1e4f05b0727487ca35da339408d06e408579f34d8f094f0cd323c04e3f38f860e37353bb2b28f01467c812436514f217828715189dd082c28608250fb4539231426c6c28f65013209893d3b0c8b223e4e8f205892135dc07a20047ef3798c7a3a347cf3058ead005c7ce00587ee6de896e6dd8c332caa3c90a4c29243e47ef1f380165e78fb62a7894e0de9b822c98b762978a3228a8d726dd8b4a2589b7e22aa3ba24e817606981aa63e9b060999b8a6e38f9e3c58b020b587ee455901e0c487566d447ef3798b1a27989de083919d1f6e3a627747cf5e79b86005a3c235d460b2cd8cbe0c087ee8eb431f2cd9a2d031c1162a98ca292f401718280162679b7630c9b8a2669b7a2639b7e227979e2a0831e0f693c24ef93ba4f19b8e3458b1e33e909a4789b8203180e603e825a84d40c72a0889e2c78cfa4789b8203182aa0969f8d031ca822278b1e33e91e26e08a8a8c08f6e31e88164f093ba40491fa47f87da44f912e15b80c6247892223888ea3b8a43e34a8d221f38ec245f8fed426ccfa3db8b1e31e889e2058a820a8829e2169116446a4368f3913e44b91da482891e2388db639d8d3a34a8d221f38e1a42685d130cc60a005899a6de898e6df899e6dd8c326e351e31f289e223891364584c3333e8b1e2a7889e2058b2a8d88f423e59b923af8d32247914244b856e2388ee21f187ca3748bea6e040175e79b860cb98fa005a1965e79b860cb98fa182a0020c781160059b8629e9b8e30c9b7a27d9b8247889a1800d79e6e1832e63e8016800a1978db9b89850c92a4238f09800c0165e79b860cb98fa29e860a0c79b8e30ca2e66de9b864789b7a6df889e6e18b122688f7a2a98ca22d7918e464913e44ba4b229488128ca9fe5478cb12262a1426dd511f91589e130cdb8e2c482e61dc8a7a2ce93be4f18996260a0326dd9b7e2058f7a2d7918e46491961a0a3a290d8e5e44789f66e089b647889e630c90da374885a0ac8e1631c86aa0948eae0118a3a1a24c3329e9b8e2c48f7a2d7919a47791928e8918e44f88160b9a0322cd87724ef93c647889e21f1884630c825234c8d3a0119b926c1818e1e08c69005d79e6e1832e) (ReplayFast.packedGroup 6 0x7e4674f35c92919d2c75e7e267472a6898645667432a28b222fa493b1f08bc61ef8bba263893a24f48f71ee87c22c9899a23d673f1eea73b2a28b2291a67371ee87be2ee8baa2a6899e22088860458ca99cccde68d6672f265a6fd9cac7ba7e4672726688f99c8ceda2c0671f2998a7e550671b379a45d9c5cece3af94819c4c7ba1f0890524ec1aa35789399c3c99623e670b35789499bdcc7a7f365fb11483857ecd30a31e92e9109cb0e97e43f3109a6f60fca15e1029fb19c1c7ba1ef8aaa22366eb391a6e99c0e702255896a538670353e895e5375f932a59f919bfc7ba1ef81122aa88859bee6fa3e38f6a55a66fb5308f5a53666f71099fd286183e687566e32f6a6e29bccf7a3e494d19bbcaae27187be38da6eb09f8a599b9c28e1a866e32f694ba3df95599b7c32a4da66db16ca2199b5cf863db95599b4d49a1f294a97f3c9627fc9fce36d66cf06488ba24f66cb2988b5d917cb1a91789e52b3cb2227c49eb27a88091c4cf52193470f1c48ace1c364e3324a4e13b9cee62af8ef59b1ccfe36b65572a1a55642646732a18e2609a909a1b091fa42c86719b0c23e0b066bf1e483aa1a74c133168436304838600683cd9aede2a668832e61366ab12984aa007a6a99adc80a23e66b32ec84ad9abc35e12c8bc601166ab2e883859a9c3365cc66a30ca990d9a7c32a0cc97b19a6cc5a0f2449b36f84999a5c40e13481319a4dbee3da9bfd00bc02e13c53a74e993a2688445f304845e01d838599dc44e99d668f1cb996d9a2d0423fa80cd9a1cc620f44167059a4750f0cbba0f080459a0c0a6027859599fd9961f29989996e65a669667b1d79c9999dcc5a99cc0a60f4666f34c9c7502bc0ae0f1666b02983c5999cc5a0f3647b02380cd025e47a0254ff31d1873a1cb9941059cff205966631da8752659665f18f8ead996c74e75766573e48f663df9ee5991c0920e84097025852e99166530298045993c2aa033664b1b882cd991cc420e766431b7a2d97fbda9a6a489566a351073189fed0dac05e0da466b2ab8eb1199c66a28886651ecc0621ec910605a61273338c6224ca12598fcaa23ed663b34f8f0998dc816257892198ccd3a259892598bce1e3d58f0178fc972259897678f42b702882b6982662b1f2896e8cb5f8b3d19f8921ec87a303807a202662729c895e2d7662329c8b122d762933b3a291987ca7e31ea511986c96634c8a063c08a0a2868b5e934891d281d24a493906e2f7891e2818b5d985cd324738e2a922424b2a580f609282c1984c242485660f29c897690565ff3268ead7e9cdbe9165f9701e8c0e21e88057e4c24227c44277e5840e0fd84267e45f977e5841a0fa9fa57e5e5fe7e563e304c8c7e8f8660b01c812997eca7625ca5f953bd55231e94ed42ac03200d90a9811c06601b805e81165fb3e1a56586dc48a97e617385ca1b6130a18d981c1563399fae2c065639588e75980cce612a65ff100a15197ec5aa85865872c88a8a8d8655f3bea55e96162df387a2dd97dcb0e2d765f33b28ced97bcb0e97ac9722d765e70f58e423188f3d978caca2475027492906e47342570bca2d27d882e631a82560a2902507bca8e07b65df4618e7591bc2f291b88970bc832231a828a22565db42a8f39975c18e0668045974c2ee0baa5cf03e80e6011515f3628f373cc915e3cd65cb06981f1971cece90565c328e8a5222365bf135a1690bcc2f20a0831996ece721a58ef5470cfea47065b7227892596ccaf63cd601f0a2a01d473c96e227881647365af0688c69968cb2696865ab2638b757adca6a29f985d720deb634e9c8194fe53e39d65a72a6899e2de65a32668b75967ceca33e8eed408d0220c4659b45d9231965c1d226381c5902c74a122a23915ec4a612c857a3b58f3d3fce40a3fc65933418eed963ca3a8d84c5729d8c55962c1760c4658738a980543dd0f639d4c5729a8a866274c533158c522966583356859595fcb0a279657b2988a6e2999861905e4162d765773878e265a165731f289e195bcb1a2c79e8d95acbde2d7656739ca5631258b5d957ce1e389980d920ca6a3798b1a920655b83fa55743da411954c56e3ba63ab04686ea09fa3a91fcc7f2095836d905e416463654f3798e71952cc5a0f56547007812194ece6236951e329991e194dcd363c350234088929949c7c22c064c327787c623e4c4f3138d89901ca560c962931d6979d327cd8a3cb43af0eb846d1facc9e1fa8881849c5863585f771b48c7e39e5b933288eb13f1ccfa8a3460b8a489da84940171828fc63d080166e2caa263e53bf3538d462f64fc70058fc609093bd6e0c2f606c83154f1cd323af86827dd8f0a05d871e0c853bf6e28fc618280164ef93c62c88aa227c8cd63089b8220191b294982bd6e0cb222a88cd627c87f26e05b8f20e8a596e2d3c64ef80161828fc62c88aa233589f21fe9b832a89b7f84d827a6dec62e0b14fc7005860a2a88fc663ecb2a8d84fc70058fc663e860a6ddcb2a6d4c2e6)))) (q (q (q (ReplayFast.packedGroup 6 0x90650f738790f68a4692f3408db5a4ac87e32d66db1228d029b669272e88ba63b6692309691e9a47e26aa46e1a2134a0ad20dc83629669170f183ca02d816da44ca8a3eea3662b3480721c91b2201690f630982e61aa7e6625690b0558b0123bccda12c43af03983ad239c8e62ae88eda41e8f67fa637f120846e316a37d6accc7e6ac67839e0922da40ca6a4e05aaf30c898e6ab68ff31e918639e43b728e8a361a7a8460ed4dc33708ed99d4cebe9d4586f62a87ca61b4bc32e88bc238468f70a882aa7e367cf387a7cda34e8f6a3468fb3918f39585ceca95096159d4e7527e24a2f28b8b01a3dcba62f08d097fae12a0a79fe9a3ccc7aa2268ef391a84a3cf65432d1a541a3aca6a29f9e5da39cb1e0678e7234191fe2339bd9a38ccda12a68df2f7a8d5a36c25a67c68d7255a5f5a19cc564e0989d067e86639c4193064819da34cc1638468bb122a8b9a33dd6e3219a7da32cc862c587ca8fb68c73af9f8a341a7510edc3b601168c32cc89fd92de4b612068bf232916627768a7a2c848aa2968bb4318719a2dc75a90568b33b2a59192de4b6048420b0ba8209a2bc96a59a68ab0a8a45da29d0d61c668a31d7a2dda27db86806689b0699fe58c4c1762524deb2aa8fd5233c56e8e88b1e29a8de627788ce45b47db25a87ca1f68b5d26bc942252882626b4ddb3418ee50efc3be36248cf2338ee1229cdd242548a331c8891207c48a1c6481b2788216084916e44489de22888a6207881a37a8dda8c465c71d7a5c5a25c0c20838549a24c24289291b20b0688f1739605a22c69639b688716f872634e87ae36c91de43b6883379a819a1fc5be17297919e5cc7a31f95f172dc7361ca9cb53fccff29e59985a1ecdd2379a7ae5ff68771eb9a323b9687334ea5b5a1bdfde39d634717385ca04c613f8d1a13e276a32da1ace6aa19c6963b867e722788169f968630d7a1359fec23e9fe65832ef835e2f2a581a17c7be2718a59a16cd0236b63ef29aa3ed4e8d3de0cc93294c8d3220cc93a1a15d9fa0cc9ed1a14c5561538f3d892df922a5a3669fd621f28a8a460b0617385ca21e13584ba892621f8ad84ca887621388484da12fa23d884e28e133a211a13ca2a29182c592aca3692a43c30f083d1a12cade2bf830122ec2ee22e8159a11c3620d6869d7beca327be6843044a7729c167971caa795a0fc8922218c0e203683b08f9f922cc8a969fd8c2220191b2a0dc62e0af683369885c26d0682f0ba83621848bce8eb682b5c7a8270cc95dda08d5d2a07c3325c2516f26d8b1645b644729f8b1e1f28de60a1c2862134b9b093a811037e4462e640db0368002037664b09fa64939bce6e2828e79152c96e31e8549a06cb1629aa8199f5ce261ad8de69f5681b31e87ca8fbe3ee39e65430b6a541092df929fd824a8d9681709f810e1ba82cd9c6ca6a9c662db1de8e4609f86ea8b6533b1ca9339a04c6f68d441b706d9fe14cee66248d8ea61eba7e217381314cdd3364ce8045a03cb4659896725a0a59e3b282da227a599a02c72a1cd9661a01d3764de8045a00c27a03c82c19ffc0f6038a1359fec11a8fd67f709090a19fcc23e1bd82c59f6c72e9f6658f31a83222b8a58d147ce1e1d1851d9fbc7469f667eb2c78a762d7919215b8de63bd501326290119f9ce1e3b38d3290f430b2d1889e205884e445913e436830a248485f2a18b8e31e91fe482a3a28f389e20a7885d9f8c5ca1eb67c7256889e33e8c7a9f167c333ea7c23b967df33e8c7a25b889e205a3819f6ce1e2c58de614767d729aa5b99f4ca9a2618b6d9f3cb1e1f29a259f0ca7e25b922a48b9186477a7c19f2cdd29eb67c729f8b1e37987ca944913223867c333e8c7a39e87a636d4a4b205889e26d8b161f2884e445913e45c891e3ae8a499ebcb2a9eb67bf2c78de61f288629eee47e27767b726389469ecca322db494706a8d5625163d33358ace37487c639ea3d221367af2a2825a33567ab0a387767d867a734ca7a32568dad9e7c98e2db8a3228e893e2be831595ccb1695c679b2ef835a0d78bca35685915decc7e31e97799e5c7221cb99619e4d5760cc959d066c5d606680e607966632c7a59d15ec14a15e5f772a19f7505cca7205c454b2998549907ca6690751a330191a10f0c35a0f0509b1cea6611d9ce2a1d948232a190991edc7b6208678f3d7a78d9decb529de65ab2caa5a99b2cb0a9b249eb30889e91c4cebe1c45eb72a19eb53b0cb363b064930a3a4912b3ca8a2b3678f3b3872e9e265e334ca5e23c2678b3878f059e1d05225d919a9e0d1de36d4eb72708eb5689cde668989dd68dce1e68d83a53f6c89e2c78fd991ac7ba2cca4699dfc89e98d677b27187be2ab8e32296661b3b3a6199ddc7261c8940196bc2e696b67639d893f234095159dccbba2ea8ca99dbc10e32b676b2f18baa343a75d95ae56a48c67672988b1a3798f7215a89e53bdcb1e3bd676333e8cfe4f5675f2cda7119d6cb36241675708f87959d4d24215b8ee17e4cb32) (ReplayFast.packedGroup 6 0x28589ba26f913ea5a913a4618e6a2488d2a34888e223a8c7605e817e45e80623f367479d197cd967c7467e2632b1d1a7515f3cb1e1528cfaa74a32a5f3a59e617985a26d8de62279616605659f7ada59e608a7c6607659f31e8cfa2c7a59e9efa9ce622632b7ad8b1e566958e1f28de631e896e944a3295f3e9d2a60854a2ca8e5296a8f9e9ed97ce6059822379a7c15f3deb60b6872aa7697cea2997a1a76cb1e967922e4778cfa31e896e9ef8db616f97d9a74e982152a9daa74a9dda78c81614f69dfa708cfa605981e9f28a7e31ea9ce3b969d30de894ea708cfa2c7a59e48c913aa77985a227a9d1a77e7ca9f069db33e8b1e563896ea76a59e56169db5638c7a48b91de36da9d71729579a74c8e21f1a739a60c54a562a86b152984e2c78b2a30c983629f8cfa31ea86aa6097ca9ed983e9f19842a7398123b2a7ca3b869cf205889e25b921e48c922e44f912647789227fc8db605d80c216981e5a60c54a61398120b68756a60686b30c983629f984e3949852a6b8e1e3af9842379a869a72c5e289a482331e8821a6dccfa3409631a5fca8a3ee482f1ef882d92cc56e3b95feb3cb8b821e154cf3068c0622054c7461a43639ea4b2213454b0ca8549446ce461de8f3d217cc7a36d481b205a3d1152dfea75694ce5318a862ca96c630c9de2a5f9e1e2c587ca2069e3a25b854a31e885e286884e446a43644b91da0058d0236d88e216c889e712a7b6783481b1f28b1626d82da0998a862d18e1e206697f2ca88c69eba73a2a2825a0de8e0e2018016345862e340a905a20ceca2c796baa208de6148922a33e8ee1a20cb1e5ae96ae9d2cde646b632b44c922a8ca5feb7faa74a0a8a8825a2a97e5ae68830a88b2a30ca882a6d8015a5fcecaa5f69b70aa82a22a18d06a6da71a3b2854a75069b73419d4e775a98a25b8c7a48c922e44991de7fc8db678085b29ed9c3da20c016a6a8d069c69e22753875ea62851a9e2674b7fa8b1e2caa74aa6d968a5ae89b6379a8829f496b633ea9bf2279615a20d6baa2096ada6dcb2a30ca9be2c78a8623180163458d06a62923248a9166461a9b677589b637989de7dd9616a6ea0fe2329a8a2639cba1b7a2e1a6de9bea62922e477922a461921e3418b1e9f38de625b8c7a2e38db628585b29509c3e227a7b678067cf31e8e6d9d2dfeaa6aa74a5a296caa6d96b99d2dfea2a18c329f3a74a00567cf7539d5e9f39d419d2e98a48792321a09166a728de69d29e21a72cb1e68d9e2246b9de57facb2a231a7ae9ce8a8a096837a38388067fa82a20aa88c60058d163419f8d7fac8c62ca837a2a2a73a9eb8e0e201825a33e862e3459fe9a71c7c6374a741a70c98e0de69bf753a88275068ff3b8a71a48aa8fe77569bb2c7a5ba3b98a1648a918639ea9ba227961631e9d41a6ecc7a77469b7233875e490a789a6cc20e9c669af3e7a585a6acebe3b29d5d8f7e3de12969a7461a99f38986b639c696f31ea86d329cc06329456b083825a627a8663798569123e99e1239826a5498465eca96e62c69a317581e5a5bc2da3b2a8a6a6297de48792364318ea61c585eea5b98021ada7e1a5bc77a9f886aa1b2a96e1a4699f12397b2123982661198b69e3924215ba98a62c699b227916da65d252a64cea69f8698b2c7a8b1a61c7461cd9d31a57c72aa57697b16f85ca6c6696316f85ce692448f0ca848d8fec25a3755f133798ee9123df121235f6b26da5417c4de2aa619d523b28b1e1b09cca39482a2005a97a341a8b2490a71a4879e160968de21de8e46a628fae7c4a541378e9627e29e2d123de2a7da9cca1239d51375ce0e428448f3898b1e52d94ae0998a860b68eca1d38016341a8b296e921e48a8dd23798de2375901e42c90c64619e160c486761c688220968c3a12391ea3179dda4168c868fe5f6b78a9f6aa61698f3eb8f317dac01678a9d52a5e92423b282da2c78a862d18e52a2c9232a63a78a78b8e461dea98a45d8fae7da698f78a9d52a5e91fe3b282da2c78b46394871ea598e46a62917626d8a16a568e7239d825a37491ea31e9dd9a62c89e7818d563eb8f39a61dd520b6a94e710a983a298015a5fccfa9c668a73b28b1ea29697b3b28b1e15ba592005697734185aea1d48772628875a5ccc7a25b8db1a5bc3aa5e168732568182a1c65df0ca9d518e0cda28e091da286a5dda5ac89e44f91722849225a59e962754874676f69631ca875e78b695f1cd9ca9a56de161ca9da5a55c32a6096953611872a609694fa53873e1ca9c25a53dd521d59c413bdccfa3bd48330f588323188949a52cbba2f38e4ea1765830d6a5819c8cbce2f187c29c869472eb8bbe32969432ea8bba3294c533148ca59c2cbba1ef8bc61f0a709a4fcbae2ef8ca9a4ccbae2ef835a0d58ca611c68c72c79aeea318131233cb460b68eca23364db31ea931020c082936602b8bc82aa80a454b0a882aa152693b1f29821a4dd16e4904ad34448ad1206cece1d7a78a49092468e88819a4cce1e3b3875e)) (q (ReplayFast.packedGroup 6 0x5a28de633e86be6ada881067c48e1528b2a419817a29a89b62a88b6e253819e267898e005891a3799cd27789e0e38987ca31e8309246cd0229a8866a6e9de1067cb1629a96c6599968a3798cfa3898eca067417b12397ce05e8de608f891a1aa86ca1ad82be69a810e5a0491b123854a2ca8aa22db97ce05e823e3798a6a26d894e2d1891a39c898ea04a3464e58e261cd826e3bd8c7aa1ba53e34088166f44ef73bd9d754e5ca6a73a9d1272c9b4a1f28c7a205872a9f8a4422134e735f3817a2468de629a96daa02968231e8e2639d92123a9a7e258c491b1528b2a5f3817a3798a6a26da3ca9f48e72a0296a65c08e2609b891a58c4eb7205a53d05ed7ce152848e2a88b2a2db894e219823e05e86aa1ad82be39c943650ea7fe59a4e732c589b68f2a7d2a03417b123854a2ca823e2a88b6e25388665f38b1629a8e724e58cfa3ad817aa04a7d659a539739c848e1528b2a2a88b6e25388665f38a6a26d9cea75d96da389873609b898e3bdde562469ba939cc48e1528b2a5f38b1629a89b68f2a7fa9f4a80ea028e2639c91fe484856e3a98ef6a2387ad05ec48e1528aa22ca8b6e57c93964e69a7205e9aad3adc5ce31f8eb56adcb2a2c589b69fea7d269ba9be6a448672c587ca21957cf15290661234fcf29a8b162774eb77f78e79348c6ca1ad9a61280d01e09b82da1d3a5420c4889a8c4486731e8a01152c54a5af971e2c788665c28de65f395fe3ad848e37a8fcd219c54a5c78b1e1238fce2aa96be3489f92090a7f637497ce57f88663add67a1cd826e5a78e261b28862487922a48d90b24618ea619d8e6e0fd87ad219cb5209f8e461b88eb6219a3b15f3c48e9fe8fcd280ca7e2804fcf15296d25af848e5c797ce57f86ca3218fce5c28de6a324fcf5b48a7e2a5a7f63748fce39e57cf152971e5b48a7e5f3970a9ef969d5f3c54a5b48a7e5af848e2318b322a582429fda24a37491b25f3967a38986b639c8fcf47f856e3f3969d5f3c27e1ba82c9246c2da2568b469f885ca43890ee40790da4778312246a859418caaa09087f2a009f921ee8dd531dc5c21eb48577fa8f31152c48e152885631d86aa4184c77123823e12397ce0448aaa0b0827e8ca8a6aa048c766ba9d2e76e9bee170a43a43a918634acc7e9004c773798a6a1238aaa04482c209fa95e31d8e2639c91fe15b8ef531de8326d08d06a1d4857152848e34a88561aa86ca31d823e8d44c77a3a9ade6ad9aea9ef9a7d215c48e08fa8ea1238c768df8de6a049e6e6ba87ca6fb85c221590ea76ea43b1ca87ad215cc86461a4369008e7674b8a1a1b888558dfc48e8caded2a049bda6b785c2769a95aa62a0bb68c87ad31de8ea1238c7682e6243389a5b931dc48ea04a24279b8c7676e62438909d6e6e89ab61ca8d06170a875890cb161f2a7bea33a3ed82ee8ea7b49e5ea049bda6b78d063218ee61a58e7931dcb169ef87ca31d9ae9152c48e2d19e2a08fa8126a6854a2aaa50a3f586aa7328e2618ba7f67549e160b68eca29a8de6a39454b08f8b1e2319ddaa0ea8ea3219e1637987ca277854a8fb916228686aa8f38857943885568fe9969e3517b1baa351375e3ae9844d23348a242375971e5c8a7ee5c24dd71238dd6348a24268f8aaa08f8e523e88306231a50a3f58d16a6186261e3a32682ea1ae1379bf26fb917a6d96243348848e2a5a7f634a8dd25f3971e5c88b1e33ea3295f3ca969fd823e18ba509375cd22123883e34a8dd65f39db9348ce523e8848e0c188c678a96be78b8d2208f9dda33ea50a1b88d16732876a1e3a32568fde6e79ca7ee79757cf29f848e2c79dbe38787467e28ebe49092468e8856e4619a2a5f3a74a5c257cf08fa8126f68de65f35a2b2c7a5915f3ce721b2a8c5375c48e08f872a375a78e4948ea645e971ea049bee6ba923f17086ca1eb517b9e3924215b8b1e9f6a8b26f64fcf2c78861375ca7e7b9a7be7b54d2b231a839348c83e2319e2a5af9e2e2c78e1e08fa83aa049e166a68de61f28c861524c77321a3ed292da3e14e454b29a9a29123c54a1234a13172a85926fc3f204c49bb2c5a455152c54a05f95a6152817ea608c3261a89ba374a7ae62989be1ad980a1f2896e31e8a7e2d1982e0b68a123918c766258816292884e1de91165f9913ea1c4c7730c986a25b8b2a263a7b62db8a329b397e623197ba34584a6340848a8904a1330c986a25b8e523e7a5aaa4349bf1f2896e31e8a7e5ee8d02172a86e36d8a1a479912621349bb05f854a30c986a29fa98231e896e26e86ca5e389be6298b161f28a0327791628e8a3ce47f923d26fc9ba1aa8c3261a896e31e8a7e2ca88c63948a8a0dea7ae9ce825a37587c690e8806944a37e5ee91da169a92d26ecc3261a896e31e8a7e2caa81a6298a8aa70825a206989523acc7e39b417f5f38c32152925e49588ea5668de69d1817e56548eb5f38c32152a746565a7ca30c9256497817f561817b2568cfa2278b1e2d182da3b28862585921e48c922a2808a12) (ReplayFast.packedGroup 6 0x17087ae43a918610b9e8a29a8de6919442f418a83905fc0de10b832a0c1817e116958256492f21ad873635ca3e631ea9d676b445b10b8b2a0ca845a2668fb60de8a5e1f586b615a98aa930983115ac32a2ca8c323ed8a5e266837a3ff8c7a15aa4c51f5cb2a5faa87a89297fd15ac7a61729fde5eb445b10b832a0cca7d61f5442f0ca8332600817a38986b61cd987a6098eca15aa69e17287ae43a91862e3986207b8c56627818f379a99d037c0de419833203795e63948306063a8225c88b1a379969e58a82da1ca8eca218921e431845a1c6848a594418f0cc817a037827e1b8823e92aa8460af818e03d80e210b95620c79ea110bc6e20af80e203d917a0cc817a09fa4aaa1180c25798e526929c5e1b282da1ca8eca1eb90e243a90c6417845a1c585ee1a7838a0f3842e2e78bb60d987d33848645037e53a192832a0c1817e4bb925e495959235c95868f982da1ca8eca29f8c7a4bc977a56689b62c68862487923248a90c69509166461871a1c58cca27989de39a81fa1f48e2238680de0d4577b0dea73a25387c655ea61e33f922a3b952f33748de69eb95994bbe53a2ca817e063832a3948c324bba9ae9fb52ef30c8b2a0ca83325de86de1f5899a3ed837a28e8a5e3ff8c7a931879a4bb82da8dfa4c23b297ae33f97da122871a43391de36d8da69158d1e6ab52ef31e98225e68b1a3798cfe3b9923248b916647789de36d87c62588cbe6074fff605a4c261747d730c981a4bb92f261582da1ca8eca29f8c7a93e977e61d89b62c68862487923248a90c69509166461871a1c58cca27789e639a87d21f581fa3888e1a45f8ffd5dfcc326158c7a29f837a9ce894e1f1a5125e991da33f8db55decc322ca977e2668fb60de8a5e5dea4c61b297829309771931c99a0de8c322ca9fde60897ae0b6872a3b2a7e233f90e243b90c6477871a36d848a931577f5df981a6aa86ca1ca87ae43a918639ba4fb3748de69eba4f994ec18e0ca833239498b6391a95260982da3b2856aa12a69e95997de122871a43390ca43191de439921e1eb8fae3cb8cfe347a53a3b9456b096856a6bbcb1a627418f063906606386e20cc9aee091823e45e82be4a980ee99e5aef06383329f19aee1709bf19f1c33208f85ce692418f0caa9d68d1818e9f167ef62a9eb66218de6266a24a60c418f1b785a60ca8e5205f8c32a4ca7d626681f207d80fa027a76a84da87e08c818e01167d717297a59f1c5ca9a767c301584f169ac6ca1ad9a6993ce4f223e67bf16b96599eccd1e34e9aae625424704082460af67532668379116c77a959845a3ae85ee1c5674b69f9ade2c6a747379886199ec17a4aa831e5b95c5f51e831e7615a4b1b8827e391a8469d19a4aa53a67a3798b1a69f82da3b28862487a8ba04c5a4b1b882be5059a4a05e810203b831e7176747394a6bfa12a56599ed5e66b7a8125c265939af8699959ce461dea98d1cfc73e700651722a8982240650f1da9ca13ffcffe08663ef1f18c728fb44b71b884b593ec76a61d64c7915a7b65f664c3379a249915d85e25898893b8c8e2a718ee1910c95293e63d72e091198dfc3aa391877a1a8632b2c9a3298cccb1aa40632b3e79ef5147cb1a147631338986b694f45473798b1a2058a7e8c48e6e1aa82c60b3820e030a90215188598c4cb1a29f91fe482a3a28f3a9027fc820e03082c1892cb1a26d886248792329509feb459889a9305fdf3798b1a39ba3ee47f87c68e888faa408afa852482f9848a960909f920bb82ea1fe8046688a515206c37a2a28b22253882e5bb95a635c897e09096da206970120bc37a2538b222a28fb68f2898e6209e4a7a08242206ca7e31e881903ac7e62a3882e03a8885799c81626da53d76be44e39b5ab72c688616acd14624a5aab31f8c7a6aa5aaf2c9897e9eca3d56a2c97e2db5a7329da5653adca7e2d197125a0970226d8e2609b8eb55f3cdb28d2892950dc5ca9b1539b2c78eee2b288e14e5d1de48b4fcf204a4c53eec96e219448f1ad86ce602417b123854a05e8aa209088c67e48b2a2db8fba3088806a0d417b05e876a123854a2ca9d4e2a88b6e7878fce7758a7e33e8c7a5ae898e7808016a73a9894cec2be040a1353f3cb2a8f296b91dac48e1528aa22ca8b6e231823e1da9f923ee8e73a0e8872a0d476b123854a2ca906608f817a2a88b6e2538fce267a8124e5939a389876a8d194364ce9be23408e7150ddd6a76b8a7e33ea86d4e6dd224ce9ca54e5c6ca1ad9a5d3f3c48e152906605e9396123854a05e90663f3967638997125b3969a2e3869699853971ad96753f3c48e152906605e96761ad817a123a7fa5c4933a5a64e737998e727484ef7389a86d39cce26274ca7ea5b491b7e4a24a090807a0af476b31e9ab10c2c76a99e419f1f28fcd05ec9d2123854a2a88b2a2db88c6394817a08f906606786aa0af830a267a81203d80163458cb62008d0224687ca31ea331246dcba1af9a890c2c19e123854a419817a29a89d25b19666))) (q (q (ReplayFast.packedGroup 6 0x270825a42889f207ba03237487fa60d8ae60bba3ae3ba8cee48c8e163898bde5fba6260a4883660f4c57123885b0df98121528a762c78016206e8b248c8bde97a448f116837e147848e0cb881a2a1885a7548c56785481b123837e09690a23749d5273280160b68eca1d3a0fe47e91fe18e862e431856e1c68ee613284ce814448f0df832e1238a867549e162068c573b29dda2accde62c6a8f23ba448f0cb8a860df89c20968b3291a90a227c9df252c81ee80c87fa1238ae60bba3ae0a4862e1888e4643f869d216c32e77c9d527329e162658eca3898b1a379a48208387f5116c85a394845a2ac8a5e0df8c56388d812611983a6108eca2c4899637987f6083a7651fdcb361fda031315c85a116837e152981261088ce46489729b2485b394845a2ac8a5e0df851e206c81a083832e77c9d527858b362658eca26d8b1a379a33291788574558cf6950889a240481b0cb9df27549e162cda0322658eca2c68de61fdcafa23e8eea1f1a7b91f5c7c68fc451f0cb8549116c37e0968a8e297851e116881a60d8b3228d8e520c192e24b99812611983a5fb87d60b68eca389826e1d38ceea1290b637485ee27f8dce1fd8fae215481b2a3825a1478a360df8e520c180160cb9dda7549cca389a84a3eb8cfe2e38c7a47e920a1a091de3788f2e3cc8d1e1e1858a15781f22538da1147ca8e297837e147848e60d87d76049846a6a98522c48e1e1d7a60d123c37e123837e0cb9d529369e2d147c25a2a38a5e0df8e52116851e60da84a959801661197ca2c48cfe31e876b16ca785147c25a2a38a360df8e52123851e80ca84a0b5a566005832e7549c42a538eca1228fae1c68f2e33f8c7a16c90ce34791de369451f0cb9df1123c32e776445b0df8b1e152832e60d896a2d7919215b8016a6298110dfc3320ca80de0df840a5698aa24198b2a05e96822db96ee1ad897e264881a5b68c7a3ad440b0df80de0cc8b462ca817a30c840a08f8aa298f9066a048b6e6b29512792842e740898e1b28c8629f9e92389826e7999e81102c37e0cc817a037832a39498829688f9e0c18e520df80de0cc817a0ca988230c899a05f825208c820e60b97ba1ca986a29f8fb6172840a1aa86ca5e3848e0de98a628e8a320b6931a8df97e6122845a14790829ec8539147d0ca8e8871a1c38abe17b89e20ed87c63b0445b05d81828ee9895102cc7a0df8fb628c872a0b68a7e26680de0caa7e243890ea407918690d8e762888a1a0c4817607aa3ba0309896258885905fcfb628d899a0de8c322ca845a80ca84a2be82ee23e89023068d0e2028cce006807a6ab8f3e07d817e07a437f037832a0cc8306a0a876a555955a62c9e9e08f882ea04a03276ea8566fb9aea0bb82ea1ca8a6a1b285c268887ae0af9efa43a86e24619d2e386a40279b8c722aa899622440df102837e0378efa0cc8e522ca817a1478aa28ca906639c8b6d147c40a0df80de3be832a39492f2a6b851e566456b29aa54d102c3320df856a39480de3bea9ae0ca845a102456b4198e21116cf9e968440b05ea4fa14798750dfc0de96792523a9832a0cc83060dfa7924aa92a605e96e65a7962a33295fe1b285c290e437f39480de3be8fa2967924215ba3a21d1832a0cc830648f837e315845aa04a0329da8d221e382ee0ba87d68b3856a189882e688a1ae9d2840a7ff523f083823e096989e2c6a865315c33205e8e520378efa3e8a59e4948ea61d1837e1b8827e45e82be92a80f6038a846315a0329daa3ad315dbba48f9ac10dfc33205ea59e4948ea649090ca3af87460ca93024c1987a9a7a032172a9560b587ae1c686ca12297865f785d6066a09e8eb84c60dfa191074cde63ee417f15681d1037c17e3158aa203783323948b2a05e8b6e2538e22a028e7235c92564978e261ad92961eb90ea46192ee2e3928a4a38cc94bbc6b61eb90ea4618e264bb8b8e57c52ef9e586b61eb9dae43a8de64618e1a5b3529708f8aa235c85a68d186f69468246a4ca136172926d497d60e59a96761728cfe31e8de69e08ee5495caa22ca8b6e25f823e35c8e527e4909691a87fa18b82be0b180c209e812684da93249a928a4a585a633f8a7e9bd4e7359b969239c96e23ffca6a2c68de6a6786962184e7308f9f9239c9095388c17a08fa63e30ca812a0e9aaa3ff86b61cd92566afa346388525717386b61eb9dae43a8de64618e1a7904fff696a50e73d86ca8d1872a388cde676b4e1b29fa4e9315c17e03783320c1823e05e8c5659e92aa4a996e61ad873658a8cca57f85c21eb90ea4618e1aa088a6a0634e1b42581ee37496d229fa465332cb3608f86f60af824603b9a2d315c17e08f80de0cca812116a76a8d187d70cc8d2280c82d6a5783061f587ae4388c564078aaa04489960b081ea098a589315e8ea43990ea15b91869d28c562c68de6218a46672a4c57a3a9d1a93a9e5d1f5d09620b81ee374932253a86ca3219dad15ad32217093a1116c23ea04817a6b09cfa5419bba1b28736) (ReplayFast.packedGroup 5 0x8df801605f9c3e09485b293d9fce780403b3b2837e0668fb62a28d727758c7a394a5a23e7899a2c98a860998b460c1801605f8cfe083825293d9e02258881600e8eee2ad8aba336a3827318d1e34e9c3e4468af63b588fa2408c1a343403b48c922e00e91de0ac8db603085a607d454b0df819a0a6854a0df832e0668c3205e9dce31e8e0e3158de62a18eca39c91fe39e82a2378a71939cceca3798b1a9544e0f066837a263899e2538b222a2837e0cb8a8605e9dce77a8c7a2058e720668b222a2837a0df82a20aaa7ae9ce825a3788e0e2018d167e34e73096a3d1378ccfe0054cdb2a186c2389a53d315c17a77b454ba1a9d45081c982481419b0df8206152819a3949df252c94ba20b9e16379823e80c881a0058fae3154ca72ec8d0d2f4cb3680c82be2068afa03d8bae9ad48cf0b688373b28835206d14a80c47d3294a83d116c95e79f4207116819a0df8b36394823e80c80169da82ee0ba881a2338de63eb8c560af80f60389a220818bae0d58bd21f44c5718b8626830a1ba13784c68d7a2562b9ccda7eb48cf206823e80c82ea0bb8016a048b1229d9d4e5299a963b29a220af86aa1b89cc63898cfe31f8eee1a58e75206c23ea049096579882e374942e515938e38986be97c445b066837e2338b1229d823ea04881a379845a525949a7519a8e3b28eea48c922a2f791862d7a4662539cbe1b88fd6082a50a0af8a327739a22257a6ce77a445b379823e0058b1229d8d061f6845a9fa9d422538aaa044a50a7be888622486aa8fb481b0058b1229d9d4e2069ded287ce2669c48cf4258dd2090842ea0e95e6515a50a50b8eca1aaa0f5216cb362be8a1e8eb48371d5848a33f871a4358eed147cbde98944fb2f28d0d123c75634e9021066c19a0df848e604984660e8eca2c484fa60e984629d98123b28ae513ec25a07b98360058cfe3bb8e2248c448f0668859116ca762c789b637988ce464a6ca0058d06a2c9616a2f9231066c45a147837e066832e7549e163b28b1a3798eea48c91660a8a331066c6d21b0837e394830609680160cb9d5277c9cca52c94ba6a682da3b281eea129dda3eb8c7a33f819a3748ee648790c61a08de29599c42a53881d066e84a80c81ee2cc86aa42889fe28d87fa8eb80e68a5819aa3da02a1e484fa329445b123845a0df8c5620d4e232f7905120dd812611983a3b28a7620d8ae76108e2260d8de62c48a769d98eea08392321fd8bde253a62120dd83a2cd8b124b992e2)) (q (ReplayFast.packedGroup 2 0x215cfb62a28a3a2668d723949d427269a6e31e8de28df801605f9c1e09485b293d9fce75247f73798b1a26d9fde31e9d423b287f60839382215a8fd00ece52066854a9688f9e3ed8a8a0df8306315803a7534c573ed8a8a35c9dd631e8a3a2668a8639486aa1b086d20aa9cc66a58de2) (ReplayFast.packedGroup 1 0x60848d00ec54a00e8b1a26d8e52066a5a23e78fb62a2899a35c8b262a1837e0c187f61aa86c21b482a20aa938245588563b2a542480a719))))) (ReplayFast.packedGroup 0 0x54b0df803a0cb9e2a0a6a86a77e448f2588816))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(4,16172475043465),(5,32812),(11,21110311635460),(14,5110546854854169),(32,28507736741),(37,20149715357199),(43,12530342776463),(44,32130567823),(49,17138985554577),(54,18151616032777),(55,8812901990943),(58,515986545802140491084009092),(75,13766483845257),(76,44062760),(79,26757124263),(80,17626477194911),(85,104107),(89,3521465835328516),(91,8142874722520726),(92,13237654825243192),(94,8812358572575),(95,8741213716424849),(99,3470298135240010662455),(100,3735817411837107844),(102,7891280884724255),(103,11971017158466121),(109,16383070527115),(116,4512205824629321),(123,28642218644),(129,14252498297486),(130,48048275),(136,1145809835097247196164),(138,6836921314907270),(142,8774262013637265),(145,24740442757),(146,3898618394960014481),(149,7507628380734623),(161,548755403131451269745732),(164,6838365632402564),(173,13766483585673),(175,24736245896),(180,33468265096),(188,49888915),(194,12524007226911),(196,10066995192540174),(197,21381065870),(198,25543128214),(199,7226149638835332),(200,25543126158),(201,13078081645710),(210,10492233063878159),(211,10492233332577802),(212,21043474884114),(218,20072003291661),(219,28641167508),(220,17625670855352),(221,17626476948152),(222,59091664),(223,17211621919),(225,30645766788),(229,10347922430381574),(230,10351222040580135),(231,10351220965264902),(232,10351222039006726),(233,13378874565257308),(235,3320853823866610311),(237,1026546182058183462818948),(239,2356489518816870354594),(240,1681812152917024115844),(241,12530342776454),(242,15829952975015),(243,15828877659782),(244,15829951401606),(245,15829952974470),(252,8174891275718697),(258,9981535748639),(265,4265433515727416),(267,28641936537),(272,7050572180034180),(278,1959073022195156686921),(279,61164169),(291,1425710002177061910),(292,196417),(293,193377),(294,21043878585874),(295,219935),(297,45700746),(298,61430955),(299,31452649098),(300,61429386),(301,29039080084),(315,9024343486075576),(316,20079519484420),(317,195425),(318,62245027),(320,14868144796308),(323,64346858),(326,196477),(327,15102904762408521),(328,215893),(335,261619953289292855430646852),(337,267765689324264331350827376201),(338,7187593441852953),(346,6777926045398510136),(347,213885),(350,17556534023823),(352,67236577),(360,4477020783280695),(382,17625670340792),(383,13449243308617247),(384,20080728492565),(385,12527377609257),(386,2364720266179861850672),(388,32528492178),(396,34418825929),(403,13449243308622391),(409,10911423485731878),(410,9024343482921113),(412,2310107472457124889),(414,31319215759),(416,211839),(418,21380014731),(419,27971130564),(420,13081444705446),(421,195449),(451,21586252686378),(452,26267918565943),(463,3284747084706114591),(473,26268053302831),(474,1182540841609289031213),(476,41755271),(485,33468265108),(487,17626477228782),(490,17135885954196),(492,3523669570886154),(493,13693740617076230),(499,4494256902109507768),(500,1996074744839826903172),(501,15146255988293),(502,1182684710162629171785),(503,11406619797654020),(504,11406619798702596),(506,4132911404261149865),(507,1989299136972019497734664),(508,55939717),(511,15696548434117),(512,14595962014340),(513,2106899606564699736713),(514,15696547383940),(515,15696548432516),(518,3699790128796215441),(519,5660817893910927898),(520,13238136257932825),(523,7508384828437137),(524,3736100264967216262),(525,1182846661554097896986),(526,15833181032070),(534,3754221039612924550),(535,6633810580689949232),(536,13378874294450235),(537,2310108301125261897),(541,16383071298190),(542,31328406153),(546,15970888681608),(549,6838846670838916),(552,7614145052086377),(553,55915125),(558,27827707019),(560,16108059989642),(563,2310247385847847455),(569,11688643994617868),(570,13238136269205545),(571,62215818),(573,16248049338001),(575,31730014916),(578,8777776389260450),(582,14664681484441),(583,11759150178276422),(584,11757088458443790),(585,11759150178276366),(586,11759150178274318),(589,204577),(590,17485000443537),(591,14321487285390),(592,16383207117966),(593,8986336368877201),(594,16383071587470),(619,4295322396969738382),(622,7519755334946429508),(623,4185544470882750508),(628,1182775522125425176624),(631,11970670340647492),(632,11969020535539732),(633,11970670340647444),(634,16863167064708),(635,32805067465),(636,15147331848340),(637,127701),(638,16796599290004),(639,16797136160916),(640,999698563033873587408498207),(641,3534861210083680886346),(643,10913279717174822),(644,6633809821016818221),(647,1182775451002379202615),(649,7642263195390348310),(651,8811240487490714),(658,6903389177123722254),(684,2310249455763624504),(691,30254925972),(692,295536007888346133676176406),(697,62215835),(720,605636479688952568639001),(727,12393708111573072),(730,34289608370),(731,30256771280),(732,34418833609),(733,34418833616),(734,34418831568),(736,4602202692570930850),(737,16317849112744),(739,13238136269738552),(741,16797136956057),(742,28632756881),(752,33350342356),(756,1003063855753955754977425),(759,220001),(762,16797136956100),(772,16035440316069),(775,63822564),(780,59085457),(781,62248169),(787,4602519352599741602),(788,2291601657314299973782),(791,7335878509758284834),(794,25543128206),(797,5769115597763795497),(807,2365785584796439774370),(809,62246628),(813,33347178664),(814,8739490763428382),(815,27836909713),(818,14113575355545),(820,8354875116201114),(821,16797136956052),(822,605580814634194384466454),(823,2208537054542600690842),(824,2347050046295766572186),(827,2256100638004920888),(836,16796599294612),(837,121548),(838,14252096437905),(840,4041640382981767737),(842,13238136261865001),(857,34154060974),(858,32123737738),(860,59087561),(861,14595962014345),(866,8989294401258658),(880,34157226730),(881,7507624615810182),(883,17212950832818),(885,7507624616856708),(886,13378874294442541),(888,32823872),(890,52784793),(892,6705903566475282489),(902,13238136257932841),(904,29497860864073),(911,33618519735),(919,215833),(923,13238136269230136),(927,57750549),(928,8949980400001679),(931,11757088458445326),(935,13837351070865),(937,222017),(944,27971127435),(952,241265155160072067690461730478666),(953,26130613856364),(957,605580887044045802597936),(959,3898476276773102223),(960,13449243308649582),(961,13449243308649534),(962,13449243308645438),(963,13449243307596862),(970,1206236493492571726492822),(971,17626477227246),(972,17626477227198),(973,2365785724841891552930),(974,17626476174526),(975,17557085609150),(1004,7009925527627107332),(1005,30255717009),(1006,4511930275633737),(1007,14252499099281),(1008,7732335187937758230),(1009,4258306296592500784),(1010,204661),(1011,8177644745035333),(1012,191253),(1013,56716953),(1014,4405616276966468),(1015,193345),(1018,207625),(1020,8949358678801950),(1023,2310249382207059511),(1024,203541),(1025,204565),(1026,9058839049109166),(1028,14252096430734),(1029,168729),(1030,17625670316185),(1031,211743),(1033,26336625990217),(1035,199463),(1037,201509),(1038,16042292236455),(1042,14252499091089),(1044,24206461155401),(1045,48312968),(1047,215849),(1048,28641150105),(1049,59076249),(1050,310057506220127974107672598),(1051,217935),(1053,213805),(1054,217901),(1055,211759),(1057,217903),(1058,221999),(1059,196431),(1061,64072345),(1062,21239725623),(1063,199475),(1064,32805857940),(1065,203571),(1066,17556679805063),(1068,211767),(1070,160563),(1071,203577),(1072,204601),(1073,211771),(1077,195387),(1078,7444104811786046486),(1079,208751),(1085,1182883713795790499887),(1086,195407),(1087,4439367835572841607),(1088,201541),(1089,16447352950415),(1091,207685),(1092,7588219999861902358),(1094,17557083483823),(1095,4510276845343252),(1096,56966798),(1097,219977),(1099,213837),(1101,217933),(1102,219981),(1103,211791),(1107,548755403131451269744648),(1110,59093200),(1111,2365785021154449776290),(1113,219989),(1114,13449243309403679),(1115,7516303142908367898),(1116,7444245549811274778),(1117,7732475925962986522),(1118,12598387222673),(1119,7011619336587609122),(1120,208745),(1121,215929),(1122,7081983121665035268),(1127,7446956395999568918),(1128,4620463244386083017),(1130,4439367835568378503),(1131,6128983214411520585),(1132,15147331818117),(1133,12118157763208),(1134,17693033721006),(1136,185097),(1137,16040145817797),(1138,17488092180688),(1139,22969371630153),(1143,217969),(1144,997784500822728020500),(1146,32805065364),(1147,2292234987865408062),(1148,3898476965178192529),(1149,6697699689193129),(1157,55915668),(1158,13378874292353099),(1160,34425127644),(1161,11759150178277958),(1166,65389185),(1229,1681505132091699915806),(1230,2078759987163003431046),(1249,14661984791700),(1253,195441),(1254,3510866666514041313860),(1257,1059362380014865288052776),(1262,13449243307596875),(1263,4602202692574348450),(1264,26267918594639),(1265,3812122227053014851663),(1293,6633810855836287533),(1329,267113321419685982074741562051640),(1331,8354461990884038),(1339,8741144335536736),(1401,55930521),(1413,605617924788393936975391),(1497,4511425704499190426),(1499,6415121025106489),(1511,13449243308620847),(1523,1182576869236331274254),(1563,2346562597181833120280),(1585,13700725567154),(1598,67224280),(1670,13353360888966),(1671,13449243309435966),(1672,3500503712831706249),(1673,605618015212231013468216),(1674,13378874296015405),(1676,195393),(1677,1182883855705276723256),(1678,8317830994645566),(1679,1182883711112241246253),(1680,2861373215735853896214),(1681,17625670316183),(1690,6415117267010105),(1698,15491466895053),(1706,7191378381820492),(1707,32002907853),(1708,14785006177913870),(1709,13378874294446651),(1723,4042694815169690136),(1729,620086383308251663577684553),(1739,57750681),(1748,57753241),(1757,59063961),(1758,16865303014548),(1759,2263787001871786649732),(1760,27824827531),(1761,6836922121267857),(1762,67224217),(1763,1163827537165161588665478),(1764,4620463861112598697),(1824,4583130487890435668),(1837,8949354383834655),(1899,1182775451479786942512),(1935,14183645102673),(1965,14595412521561),(1981,34418833561),(1988,6849983639571445845),(2007,66940575),(2008,49888918),(2010,7444350964546958879),(2013,13238136269197849),(2016,16247378249867),(2018,26267918594622),(2020,55937177),(2021,31326309001),(2022,67224265),(2023,6777820214174445081),(2025,10774465837557287),(2026,56732277),(2027,61429403),(2028,8739494385734168),(2029,57753236),(2032,9024756205596856),(2035,1182540840989068910600),(2040,16383070510219),(2041,41757838),(2042,2027928117214855928261195),(2043,4042487288117362728),(2044,5912387943879447048),(2048,7047339143139972),(2054,13833995626641),(2055,6836922120737924),(2056,5912986078203381768),(2060,53818516),(2065,26345490949),(2094,13414050599301168),(2111,13238136269205017),(2121,16455819415183),(2125,7929837080611972),(2127,2254761506879107541584),(2128,605636479688402410175502),(2130,53818389),(2140,4403828865614538797),(2149,13078081645583),(2157,1626381700530844226084),(2167,49888921),(2169,17557083483807),(2175,57766559),(2180,4258306302629927437),(2183,28360124552),(2192,605618015142962318569527),(2203,10351428197436934),(2204,24607800974),(2212,26268053304879),(2215,14504772184875056),(2228,55918228),(2230,17548074373785),(2231,13449243308358715),(2233,7050432593597062),(2240,17548210693279),(2241,5984586550283639364),(2244,310057377092919457736846870),(2252,23381431069204),(2257,44073521),(2258,189263),(2260,12667106699409),(2264,34418833624),(2265,16863704746628),(2266,17072536498296),(2267,48053902),(2268,8736601314214465),(2269,17072536494200),(2270,109215),(2271,8984683874177686),(2273,8388202044153503),(2274,27836912270),(2275,171849),(2276,15967659050632),(2277,11759150178275854),(2278,1117778409225667760654),(2279,12185937715855),(2280,213845),(2281,48053775),(2282,27025822361),(2283,13353362459780),(2284,7084723748284552),(2285,17143959744641),(2286,15489719176334),(2287,16935246204054),(2288,33201667738),(2289,4474618582875257880),(2290,30256763537),(2291,217929),(2292,73156384049922096572839025935944760),(2293,2356471999337510821538),(2294,6362747906614921224),(2295,4511425704490522266),(2296,17069317870124),(2298,10877021214735),(2301,22722979976),(2302,60141781),(2303,17487424769198),(2304,6777925768231022121),(2305,16999253881998),(2306,2364611967298905595437),(2307,51728549),(2308,26268053304887),(2309,605636479971047367548990),(2310,605636480078045203430456),(2311,1876493624525753364),(2312,4042409485992235564),(2313,199467),(2314,27824827527),(2315,16792295066133),(2316,28506688165),(2317,215881),(2319,605636479971939107771462),(2320,22967089928777),(2321,1155104911853104697926),(2322,13484419343478832),(2323,13273313110945840),(2324,7498501710496714840),(2326,10774259679127079),(2327,1182847721010469317140),(2328,13273321179768924),(2329,6777925769841634857),(2330,56732355),(2331,6838846670840452),(2332,57780890),(2333,20079520532996),(2334,9291426235683332),(2335,195413),(2336,2310249386641485844),(2337,3970215149742133894),(2338,11795577819421758),(2339,8777846443307177),(2340,34273574554),(2341,150293),(2342,10462700011544),(2343,17005708940430),(2344,67501177),(2345,8777844836626549),(2346,33200091796),(2347,5588619561984085017),(2348,28673234495596),(2349,1097437019286539520254084),(2350,3073638001750519084570),(2351,17133872687249),(2354,65352328),(2355,14868144796296),(2356,181071),(2357,41759374),(2359,17133872687239),(2360,4494115958587740834),(2361,13449243309407287),(2363,3500961729889246852),(2364,3970641080187719812),(2365,3826385085903479428),(2367,16247379040923),(2368,33191962760),(2369,3811453721503374023194),(2370,13837351069841),(2373,16247378778769),(2374,14866129954951),(2375,16383207118025),(2376,136759407069905817814735867137266246),(2377,8811378329093786),(2378,55931545),(2379,16864779538629),(2380,3608801210791957124),(2381,13449243307572271),(2383,310057506400483478959845398),(2384,7444350964144305695),(2385,7047339142091398),(2386,16036111404678),(2389,2310319753499799065),(2390,2310319755110411801),(2391,8738251657244184),(2392,605581067188650991722552),(2393,8989228096646831),(2394,13414054902149200),(2395,8740320220344413),(2396,11968745252885012),(2397,17479212528247),(2398,15420046226005),(2399,11970671011736084),(2400,8951010391049870),(2401,67224277),(2403,17622434922126),(2404,2347174525918509350038),(2405,4060605176832922758),(2406,6867784797507851290),(2408,34418825873),(2409,34418823825),(2410,34418826897),(2411,25547325073),(2412,17626474059454),(2413,11759150178277902),(2414,605618015213882967109688),(2415,1755508912484799240746),(2416,15969947823752),(2417,605636407174237379393055),(2418,14321480449681),(2419,3500750621911618697),(2420,6837403560780425),(2421,3500961728144154244),(2422,2365785303046307806370),(2423,15406062911001),(2424,3529349439518450420798),(2425,4602480794114018950),(2427,24206461153357),(2429,12393708110520397),(2430,15691840557700),(2431,4494257382739767465),(2432,62741675),(2433,8812546831262891),(2434,7048439730082438),(2435,1182883749943451882046),(2436,55915673),(2437,2310316863661571127),(2438,2310318102626997307),(2440,12393711870976073),(2441,12393708111568457),(2442,4258729881167501897),(2443,26267917808238),(2444,11758256689536526),(2445,11758256689549838),(2446,6886012574018337839),(2447,30252806801),(2448,8668436842238614),(2449,10351222039006729),(2450,29039080072),(2451,9292596612697092),(2452,3500680253165605508),(2453,34150089281),(2454,8947705116130871),(2455,8777844836626581),(2456,26130613836347),(2457,16035036089990),(2458,12530342776457),(2459,7259954917465646),(2460,15829951401609),(2461,31320526473),(2463,3826100226458157086),(2464,8385998717784711),(2465,16448426692230),(2466,10311773024685060),(2467,3680505164315524638),(2468,8952241019978284),(2469,11558977817101),(2470,16036111405223),(2472,7892169927186457),(2473,5569589186680862),(2474,23398797477),(2475,11770662554756),(2476,31049995914),(2478,15414409099328),(2479,8989087425715860),(2480,29031214216),(2481,6633810855836278829),(2482,24206461151824),(2483,14321486209675),(2484,7473131847715392),(2485,30115955321),(2486,4257602190386683437),(2487,7894720877462041),(2488,4367733418503521409),(2489,8668436978551967),(2490,4601497422166322841),(2491,17140997254809),(2492,51184225),(2493,1182775168907180531720),(2494,17488084271713),(2495,14320680120977),(2496,7262026318266961),(2497,15969947562632),(2498,17482581367950),(2499,7754676517046417),(2500,31733160643),(2501,51183227),(2502,2310249455769659924),(2503,17070935552585),(2504,8952115817449114),(2505,7931629572556945),(2506,29583836825),(2507,14114521690769),(2508,2365586926258362830933),(2509,17072682010257),(2510,59091652),(2511,59091651),(2512,32808217284),(2513,6849983639429622331),(2515,15488911220812),(2516,30254930577),(2517,65367705),(2518,31729226948),(2519,61971139),(2520,53577325),(2521,4406446553082388),(2522,105155),(2523,4205462953214157449),(2524,33347176104),(2525,6873482873044539),(2526,17556937978518),(2527,11758256690336270),(2528,13414056381685808),(2529,2309650081268142640),(2530,13449243308651070),(2531,26267917517371),(2532,7892177464099352),(2533,13766481736297),(2534,8951012270366371),(2535,7931629829694094),(2536,6633809824775445040),(2537,6633810993006549552),(2538,48062111),(2539,64078549),(2541,8987506347171473),(2543,6131993008169517),(2544,20079519484425),(2546,59091573),(2547,13238136269214264),(2548,30256766665),(2550,2292234983700726331),(2551,2310249385566181961),(2552,11267803901882413),(2553,1182883712145319825979),(2556,29035410070),(2557,32805857945),(2558,52777625),(2559,4060076585948095113),(2561,2851421384130754590),(2562,12526289190431),(2564,22722979985),(2565,14868013200017),(2567,7895887226372639),(2568,7895889121159233),(2569,10877037232705),(2571,12531010440324),(2574,28641955993),(2575,1996074744839839223940),(2576,8739563109429905),(2577,16929735394966),(2578,128660),(2579,28368253588),(2580,8989227815886503),(2583,16934844335766),(2584,7929838288571524),(2587,605581067329868977434672),(2588,22962928639519),(2589,1182847509348702777392),(2591,11977607111192),(2593,1182467938349742845999),(2594,13414058129674296),(2595,11564231983665),(2596,3970782161138692758),(2597,5251902272215625),(2598,27824827537),(2599,7085412153373329),(2600,13449243308357151),(2601,1182846133996286138906),(2602,605618033157360290394649),(2603,3609293166261606966),(2605,310085877745176252185081391),(2608,32805062804),(2610,1182775450175730380841),(2612,17075375810764),(2613,12393708110519885),(2614,7892177048872990),(2615,15102904761359949),(2616,62217387),(2618,7895894752280665),(2619,17555460288148),(2621,8313700577473049),(2622,17626474052791),(2625,8316176096614425),(2626,8811378329081498),(2628,7931148401453188),(2629,4006810749039628455),(2630,4257883257206497837),(2631,4257884089370046509),(2632,64072393),(2633,66713317),(2634,17073757835401),(2635,6633809408699949101),(2636,8739492915663523),(2637,6903813593585980442),(2638,3824405809783403544),(2639,33347162275),(2640,33347178691),(2641,33347178659),(2642,4584398230452530326),(2648,7893279110627889),(2649,17484837060127),(2652,6633810580957598256),(2653,605617923695820287270445),(2654,15416541872689),(2655,32808217236),(2658,13378874284209709),(2659,8989228102435006),(2660,15243637947920429),(2661,13484419343478829),(2662,7516303142908893722),(2663,6777925769841639991),(2664,12048629308552),(2665,7588573702768329271),(2666,34124133952),(2667,34156430037),(2668,2688657583881115733),(2669,37804621),(2672,30254931601),(2674,4257883949246738480),(2680,261619953289292993272517188)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36457,get4 s36457 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36457 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20a888d22dc8b62525083256908180ac89e26da599808d8ea33e98d9804ca769585fff120847202983d539ad02e427a6462e48351125ca7631e90521258e697f7c14a1295f8f39f97797bec2da09b874e0c4447718984752e5ca962e5523f2d582e648f5e8332da3e217aa2794eed13e1a093b93aacaae3aa5e678119e6680f806a8165e67016806284143f785ea19e0fda155797c2e631a5b8f05b9b8d768ccea12a5cb72cf8b0e9415c5f38a8f6a905586f61b988570cc74294d5b273918f3d4eec92a2498a1a4ee5b13069a79e2b68ae224f8a520c554c709d83213eedb226c38b1e33e8f6e3ee9b160de8a8a2c8894e263899e6c49b0a0058426205889e29f8c7a5e4853e1b387c6531a74248a8dd23b94fbb3db9b0e3798fba30c9b0943ed60a6c99b223d49b2233e8b1e6c98ebe2a78b2a30c8b6e6c2898e43e5b072a78f968d850fb6c48eee43e91cd23ac0a611183cd109cf6e0059b0e2c784266c58de623a9aff47f856e2189b01109db0e5799afe2298e2600586b633e8b1e3db84266c68b2296e8a7e6c2a3ca58248eb3db8de629aa99e3ee88ea6bf9b0a8ea81316b0ca9e3e598f96a5cf7a7125a733de9cd1696c27e38d86f2a114c8f3258c8e3625a4b692875e1ca9e11692dd4a1d19da1690cd327574ff32c48f7a2d3437f0df8ff168bcf7e99851a32a991a1615ca6295f51bf29891bd5dfca76a3a577b299a5715d9ca7e94853c73d293c51fbca661fb56e720f9b054e9c10e4e956d33d8a60d453ca6645355f33d8a619541e49e3ce54eb21e807a2028c223ab54a73e49e1d525cc829e153a393884814e3cebe3bb538335592013c3cf0e286a5e14c8cf7a78c52f33d88f7a78e52ef3de8f627ba50b725d90b50ebc5d60eb52972c48b0a7b64d132a48d1130fcd1e25e454b391877a152a3d505fc98a05f47b730f87b54a2c7ca808525f1d59c99495cdda751523f271a52523ac6ca23a520f25d96ad481cb120e9520306a898222a894147ec6ce5fa510b401910946fcb0a27749cb27389ca1844b4f3b28cfe3bb49f32d397651fec7fa27c510344091bd082c232082497b22a897a9474e0f31f8e0d472e4d2989514b804a1b20f9a1f5451c77aa1486a1432cc7a9e150b72599dd1091c6f6091508334ca48a4895023451a436305501709c822e0b04fa31b7a37d3adc97625c9dcd39ec96a70c4e73a51a391383c5c6a4b4cd7374a99d315c6b61b39801287c7ca62749eb2a8a815221c07e27a473f1cd873d215c9f28d98cd5204ce1e90647d3260a4f5158e93a606454b0d8835a1a944b707981f605d894e248437f1d19cb5066c17a615417f209894500ec37e00e817e53494ca613819a78785627788c7a1f4a63e2a89dfa25b84b66a8810e1bda81209182ce083822e294827a90780462059e0e263a6cd12dc03a0df817e61387d22a885627788c7a12d9cd2389826e0669e1e29a89b63948b4638686be47ea53e42c8812205854a7839c4a263894647247d30df817e1589de212d9cd20669e1e00e984e78a8b0a41491964618e1a21545630df817e066803a61381122aa8a1e98f899e15887d26a845633948a1e9698f9e8f28ade267803a0df817e613a63e2aa811212d9cd2389826e0669e1e29a89b62d186be31fa40294f91fa20490b2221a83e152807e712a50207a81f61588b9b1568f3d287c17e0df9e2a05f837e0669e1e2c2803a613811212d9cd209b8a6a9fe9aa231fa40247e920e756901e2f782da1d383122d7817625381e9215daa2206c23ea0444b705f837e0669e1e00e984e206a63e2a89dfa2159de2992a89612d481b00e837e05f984e0669e1e78a88567788b0a29a94ca534823e1b8a81220682be6a89dfa0308c8625a87ca8f68b5d215c1122aaa649066c03a0df817e613819a2d6a63e151c17a77e419b00e837e05f984e78a8a9653294d22cc882e9fd9062a249dfa3749de2246827e2c3896a1aa8a1e734417f1518b9a00e837e21585460c1819a3949812005817e3b28cfea6c485715188562e6e63e0664857151803a0df98429d48199151c03a0df8b460668b9a215983a77b8aa226d8de629a8c327738c7a1519cbe09b8e2639a91fa436881677a898e456454731e8aa209f915a2a8894e263854677a47d31bd82461f48e9d305c81625488512e6c19a00e837e215983a0de899e773898e77a881629f8c7a2538b222a28b9a579824e6a39cbe1afa3d1215c19a2d681791b4cc7a227a9e1152c26e1d89a41127cc1a3058be900ec37e3948306099832e00e9e2a1528fb635c899a28e8a8a778849e31e8c561aa86c21b49cd26a8a37e005817e712825216ca4f6783896220581822154c5735c9de231e8a863948d727788fb62a2899a05f820e094a4f6783896220587f603080ca07d81ea6a885a61758176712885734e97cd1fdc2b24059ff1127c03a0df832e78a854a3ed8a8a78789b635c9de228c8a860999e3a7568e1e2d182da1d78ece9e29246493911212788160c49e0e05da3b9) (ReplayFast.packedGroup 6 0x83180522fca0c680d86168358626086a0ca40184de40fa4755bde0c6014899232d8616839a0d618b8626086a0f283290062f9841a40f84f1380c23e2a89b8a91a8e023c98d6a5bda52a0af56f72ca8b962a8823e46c9b7d380cb2a2e58e022a8a46a8fe823e5bd91b25b89b795bdcaa294082c23cf96e20088b815b8c27a500a8620d6858d20ec86a02a8839500c27a84d53ff2ffa7c135ac35a0d78595144d066144452b70799261d39c05144d6f67c28aa22ca85128339b2e2bf82fa5c345132ca9b2e6e296f68378b5a2a88b2a144a0ee14a94c62bf82fa0ba8f3e38ea502184a0d61989c0650093fe647a7fea024513837a0367c28f166cb82ee0be8d6a834970e83385125c2a0d618696e2832570f2d4a5e6946a9155c2c70a144866270056f75bd9fe61e156f709f82761e156e313190fb1099b193eecc8204c44273ee84269689609109cfba1099b1e2a796e1109cf423ee9b2200584266c5a752582442710997921b38fba35c9b0a31e8de62c69afe39b4fbb43e9b1e3ee9609109d60a98f84266c790fb6b090fa00544272a89b2210996e33ed960943ed0fa6c3514f768a6023cb510323c8d1542ec7ca45348471b690ba41647df0148be621189da1f7910232256cf44f86824898a1a3c044973d88e1e12556bb2c99a895a6cc7a204567715b8b4d05cc1725ae564f29c896aa6284f713da5f5589ceca2074b8f3af979d06bcd3e2278a0698e417305c97162e381ad574c1422bfa49105cd62657497122e382e692481725a65627a078b8f5668f422e39b52574559b5c4959a4eb9715566d69a2e395d23bea1ae589970e2a7832a3f59599589cb8e03795d14ebd7122e395d26b080de5c34b8f4eb970e3e296265c48b8e5a656274eb970e0a382e69ea9f62924964e1c797165a6a78e3d792523a9906656686ce16f87ad4ebd69a4eb971102ec0ba0f353af6b097163d4970a0a3872e2a793ae490924a15b906e68b96e22ca9fe62dba7aa35c8176253897e59396ce5bd8d368e553af3b38f0a8a48d3259393ae5bd4b8f59d970a5c386b61c88b8e5b89a2e84192352e3d6765c2970e1ad872258990ea46196765c2970e38986b605c8b8e35c96cd86bd71659d87225c2970e1ada4e6494a1073a996255c2d6761c8970a5c5a4e64948ea6841959a1ac96279f89625841d6761c8970a5c5a4e649291de490856e05c93ba2539a2e5b8897e5bd8d3250d96255c2dac205ce1065c28b123e096761c88ecaa0883365668276877823e0b1929e7f98a5e2aa970e5b386b6389a1ae593a1b21eb90ea461817186cc5ae58961af1e081c25c596f62579c5d841d70a1aa96760cd959a1bd95faa088f821c8a106864c5ce1eb610709d9fe605da1de1c890e241f868290497161e0964e16d838e14c848a5895cb73e59b894eecaa245652a309d929f08f86f31bf87a906bd7121bc96761ce81ad1bcd70a5c48b123af83365669cb61bc970e38796d237a96cd481d3ba46341af5c296763daa4e6490856e3bea8220cd959a09d9fe687782e64a8929e5a6878a68b81ae06e96e208aa0311bccefa3e997125c28f6a38da8220cda7aa566964e5a686f23aaa292374924215b920583dc28e7d85cb71c7874672d4493124a41172de1de5745b536e2832a5665b279018f3d215d1b22155af72c891b2a445ad73818c0617e5ac7255a5f672d918d3cece323ce52f34bc9e2e3d29e296aecc0e202413f2a88b7902dc13e0f480b629656035809aba7218f767105abb3e08f7271156037249c8a3e39c49025c09613c510b2379109180c4ca180434b132834941cc8169114cc33e3a011037cf76037434b2fda47640ca4263308349416cdbe0d44e6b2fb84f10e7c65239a434f0f884f1002d05a41c839e002834d4eac28e6c987f32bf832508dcf524e340eb26587f207b87e63b0823603a8dc510bd6024ea9ae610b978a6a7832a6398c326c49aba6b59b526b1a0f6254889e20591ce91089226bd8d3a05d9a4e1e09e5d83dd3aa6b9842e5e29a9e30c832a63982e62ca83020839b526b19aba450a3a25de825a6b85b534ea9ae610b978a6a7832a6398c321dc82e62668fb680c8a3a9829fe68e781f54eac42e5e283366a7442f10b9ae64ea98e60cc9a9d4ead60210b9ae66a793aa83d9ad53c3c68244f8d324ee830e3c3442f5808b2a6d498e62a88b6e2539af298fa3ca2639ac66ae9ad62c7889e33e842e6b889b61f288e244aa5426a053af070a2714ead3ae4ea83365e282e610b8276a279b866b89fe66aea0322c28a6205d895e6b1889e1f2a77e450913e44ba3a246388e2277a6263b79af183de0f65809b126b983368415b132639b11841e4d65e260f70699601830c22a0c0442f10b93aa4eb882e5804c230b1a5320af442f4ea842d201d0967e48c220908b322a582be2018379092ca96418882e0924fd358080dea23421f07e89da36f821e3f48df9442c21e44287e1827d57a816c32a56c421b07e8219811c0160cd962980fe792562482b)) (q (ReplayFast.packedGroup 6 0x8d141cb08f9b8a3d08b5a00581ca98fa812171830e63441cb08f8aa207286f69fea7f2091a9324a194010d2c5ce56b9b8a3d08fd10c3da9e05e9a8d087e34600581cb17195ed02dc782877400b0029cb602d81ca046810203b83da2ca829a419823e1bd8302a4c8afaa0ba1362ea8bce2f187baa508e123438646241843a9d8a1da8ada1228a8a25e89a81fa398865221141cb046810203b8aa291a824284d86f6a4c40b70128009021d5c205e96b1012c23e8fd400b2a88b2a72d93ba002823e0b082be09e82760c08afa0bb862618b9096012899298f897e32d81ca0878172021a11e5c291020f440879e5892d012c00a08f82be18b90961898b2a0c082ee1858aa20b0827609ea21e94090164199b8a3d09cb60a68b5a2d48d160c38c3232d83c201280861ff8b9e2e880b67eb83f20d2866232e430f002823e0af862e42586262ca83020bb86162a882c209d827a887a50240590666e28f4272d829a2d68b520c384425bda5c29c1880e2eba3ad110c00a2a8823e0b082762ca83020bb827a4ee8b522d6829a72d9b8a3d09066405a50288782be185862618b90960c38986072821e345808621b970a110859205e8c7e57d459331f95ad110caa208f800a0b0827672d95da0028aa208f82c209d8b2a0c082ee09e93ba2d48b5a0a69cb66e28f424199016940a21e0af8616189862e425830e26180861f182d62538b4605c962e5ba96a25c996fe26d8b1e2278d0292e88e10c3cd1632d83c202187fe2e780b60fc830e10b43c332da6ae2009e660d28cba164842e0fc83c2a45430f0c3817a57d436f1cf836e6508726647436f1c88732648434b847a1868a8a216896860292582190c3ccba808a2a10aecbca230405b2d4a6e9002d3ba0db820e00281061ec8d72016400b4ee800a076a63e016cd160d2400b0db820e2ca83020b98af26e29cb62a88b52002821e0168cba0c382ba0498c222438f22189a17e110859e7a042bb002821e6e2836e0838b2a0c082e672d805a32e830e2be8f422a88b5a46c807a24c8bf224182ba89d817227685128a0493305e892f10b8c825b5483b1f29ddd0aedb8a01e8aa22ca836e08383020b99cb6016800a08782ee2bea84a4ee897e241886a3c8807601e91b20068af22d4883a296827e2f0405b002821e0db820e2ca83022be8af24ee9cb66e2a92a2a8829a2d68b52823805a04e82ba231816a3fd89360cf830e89e8f22243812646c807a0f48171243c27a46a43d38a2890627685128aa42bb0839af605c8d768a289da8aa863aa349709002c36e0838b2a0c082e60bb8af24ee9cb66e2a92a3d08aa22d68b523be809e051a596049890e24c897e24b84ea01291b201e80760f48f2215c857e29682ba2f88c66823a266875a2a688583e23108cc61318d424378009319ccba2fc817a10b83ea105a1c92fcdaaa10b8c827914be3861a17a8548cba0ff866310b859305e9aa90f4c20ea12911a0ba829a3cf8e4238ea4aa0f48612164862e2b98662813a18e862a186860a1762f989da2f84663198a08e8aaa28a896a2a22768bfe2f8c1fa44246638f88662137a28e8ada1da27683ea57e4663826a08a821a06281f89da19883ea697473f1ca873d0dbd3ba72da92a2ca823e847836e1ec810601da3e2840830281084c6137a10e2b9a1211ecc1da0278b2a04989860c0814705182e6072436f2a89b8a72d8b2a419821e2fc93baa4a823e84783028108d6a110834a840a10e34584c6264a3e10d2cb2a08f83022a89b8a72d8b2a08790662fc823e4ee82ee0b982ea35a84425b8970e20f8c3203c887221f8d720db9e665c287b20b9834a89f8c668fa434b9d8a3ae0d68e0281b834a81847b3813a18a860813a2f888de1ec570f32d970a32ea3e2167830e85f56e31e18f26165a6820f044430bb8afe2bc823e4198b2a2d4a6061299fae1108bc65b8570b847a08e8a8a1860168e0304e816535ac23e2a8835618983860b18baa50041671378bf60594bf308f801a00791b204180f601e807632da84a0c08afa0b98bc2847a186823a28a05c89da8aa8512241a2a213788de5874bc332ea3e22fca04e840a18205c89da8638bc214484b28628ca7133a1612fccaf22d48bf231984de132a06e9818d6e8254c678a3a09284884c605ca21a2769fae2f0a2b52fccae616787863c985960f4886b2e78ca5167c59e131830e821459f0c3a20d144cbc2143421f2ca9cb608f8bf20878106091807632da0ca80d8302839a3e213784c683a8ae6834421f2fc823ea1290661449f0a4ee9b8a2a88b52087a7f21108d523558f1e20e8a59110caa26e28e024ee8b5235aa7fe1678f22296886a110459f3cf859e319a671380cb5200d8bbaa1783d23c88f1e167421f144823ea128e02831906672d829a09d82725b88baa2f387ba1848e12838a0d683c8bfa276806a08795424d880de52a56e36e296e25008f2635a56f79dca93e5004bf308f82be2fc862e83c4bf30a693ba72d823e7df82be1bd96f6345a0ea) (ReplayFast.packedGroup 6 0x191450f333850d0e7c1fa0e7503b1129039126c1fa126510301da5f9035cc8a47080d5088c9da01a81fa36f8221437ce7e7aa951e54690de6219b861e591023df9ead437c3367a887720b98b5639f9eaa547951a2ca8c322a7915a63e9b12793894e3d09e8620583024408e360a3a7aa7f9868a71a8d6605d81de0768dc616f8d3a7d397ce7a59b8e31c8c82437847e6b34abf0438abd440dd064409e9639f89f67aa510b36087ad440d10262186b27ab8b1a76487226f1873f1cfa7e1440c2e639f9eaa547951a2aba4d66e1910a98481a2140a4be7a89e9671a86aa6b385b6440510b2ca9b2d39fdeae3dd91367a580de6768e7e452910a7a8514b39f91367a580de67682767f98b1a3798f76547951a5bca89e0699e4e7a1a626464856e4524e7f03799da0b998860cd9ea22ca8e7e44d9e963798f768cc852248a914b6ad9d9144dce5244da9ae7a8513703799da0cd98862a5824294a8501442caa208f90de1405103877871e547951a1eb90f25bc8bdea2781a69b29e4e2579e85437d0de7a883360cc988667696f2877a4d606886e21e250df7ab9d921aa90de7aa8a6a3799ab615b91fea678e6e74186de6b38c864289e4d437c6fe621832a6768b2a87f50a32a68f9e63e46ef2a98e361bb9b91422cf8a00e4cc73319779415e4922bfa1e5405c1a289c4ff73e281793f4e01e2964abf2ab8abd3c8c81622784b53bdc10e0794e433bb851a3c24e3b34fa14135ad2069b24abf1c082cd2aecf5a29d895e2aea63644f906e463924a2d78abe9e24abb29d8e1e2b28aba9054d434229151344dfe62d5803600fa94a9ea81cd331d15644fa441319e5b25414bf33828d112f8ce329234bc32ab86fe0b24b9b3478f09274c612191498709690a124dcb3291c49336e2892f0028f9d201d0963a28805230caa63ac486f3038ea106bcb0e25581ad219cf426e2480f2cd82e66e183010d8c3620d68691100c80e8568402452480f0d9841a45247b31e081c23cf8af62bf894a29483251bccb1a37991ed179c27208b86f1164cf864c843d309ea429002dcb600283d2019823e2a885ea091a51a4ab92b284d43c31cd872a72b41bf22c8f1a2c0406701983d206f800a2a89cb608f85e60f080de17a824694692b64aea1350f0d0661699b8a3d085920f099d6a0e87b237999c90f0c23e1699b8a3d093ba2a8897e17a8246012a51a030880e0f093764dea1350f0ca7e31e83c284d935a21993290f0c3c24d7886733f9fcd203d3524d3a1351ecd96e65399aa1c886b6198cc7a76b4067231806694a8805110c2c211882c5019c7b24ee86622619b8a3d08b5a05e88c60f481be002894e2a88b2a72d906608f844217988461ad880e0f6a7f2012844611486f629585e23458cfa355a1a287ba12a8baa2f62fb8066025830283e8afe2e6480f0f485ea00247b36e28f422d6817a0f4800a2a895de179c27602da7f2179466300283d223193ba16489a5180cb1629a880d0f4c1be00285a64ee894e6e28f422a881de078a63e30c898e935a6c2098827e18083d200e866221186b638987b1211d952652995e37988651ecc03a1ec99fa66c8cfa27447b300e8a6a2c587b266f880f33e8de696e47b32c58a6a00e8c7a1f2a86e6898d02645466366a99c6672994e29f8c7a2058b3e26da3110f4dcb62a89b8a1808b2a3d093ba253800a06f81e298f8c3226381de935a6c209f85a60f499d27a99cfe1cda56e1989d8a6ef87ae1cfda322d343d30f486631aa9055180cc3298fa8390f4c27e08f85a60c082d60f49ec679d9eda6839d362278a661f288162c587361eb90e243990ea44f912e90da4422388d6e21343d316986620f499f6747860276a46636799d0e76686031cda0ba68b43d326d8b1e2cf889e0f491721808eca65f460344f889e26d8b1e33ea542a1c9d7270a8a661f28816175853e3209a810f4cb1e33e912a48788e268b87ca75c41bf00285a64ee894e6e28f422a89cb62d681be07781e298f8c32263a4d608f82be0b086aa09f83d278c9d5677d9e0a6678b1e998889ea0e921e7da9e190f4c03a0f4998e668994629f8c7a33e8ef506fc1be08f90660029cb600585ea1bda7fa012844611086020d88bae2f2948e532942e3438c7a33fa2c68ba865288046030029b8a17a804a0308aa29fc8272294823e94682469fe85e202d801606f85a63d09cb64ee8b5a18089a635581b6011934a05e9499180db8a3d08b2a4ee897e84da72a5349492528a71e167ccfe9bd41bf4198b2a0029b8a2a89cb64ee94be53081be33285e906fd4be1649cce7559e323d09df62c7a83a2699e1a06f89b6667801617885eaa628d569fc921e2948a01164e7fa17a444332d846611a82bd0f4ddce05e99890d2cb1e29987ca2779162148913648a93990c3c2760c541bf2d482e687782760c581b23c881bea17a0c1072d68203795b9002c00a2a88b2a72d823e0c082e6072830e0d286f69fe8246946a9328eb85ca0f0d3ea4fc80de4cb430f08fa812))) (q (q (ReplayFast.packedGroup 6 0x55c931a9bb944a904924e2f7868e25987ba9b29f9255154a31a092f948ecf82344923a4c6943f09da77948ecf6a2d58d124c7a6ee09da1de7f9878a06892bd344cbce2f58baa3448bc62ee923a9b850230a3803e00da7aa0739fe53bfc7ca29b8cc6910829e4084d131a38efe344943e528832a0cd92664da8a9e3ed93562c79519528c32a4df543f2f38efe2f18eda48f8b2a50f868e3bf8bce2f18d123b6923e2ca8b362c183365469509344cefe2f18bce0ca937a3b6923e2ca8d11248c9220a3a195519c6b29f8543f0cd95614becece34c8f093bfc32a3bf83366b093693bfcefe6b083364be535f7d7a7754bedf5e5114eff6b086b21c88efe0cd93e29da950aa62929ba6492353bfdac2344c336556468f34495364a6868e6b095291a3cd1254d929a3bf868e4be94a21ee86ce538935e51995327d7943e389a73a63f4d133449531538c68e4be832a5284d134a68efe1a392fa528952654894fa487922a1a091861c494e250f952a38d8a9e34454fb54995222c694a208d929a2ca8cf633ea71253e55271eea73a4a64d135d98d114a6c68e4be929a52854e31b38e1e15a4eff1a392fa5288efe4a6c3365494eff5288efe3d995353bfd4a26b0952a3dd9531344c32a4d7468f5c595365288d124d787461a395262a887ba2f18baa3bf9f92548929a30c8fb653894fa1f295323428cfa1e3a3093bfd71654d94a2344935e1a395262d2a6ee54a8f5e00e9299344d7161a395262a88b4a09da85e645943e38da0f67f98d1219f8efd645d7161a395262a882762d2864a4a8a94963fd52247fc56a37991fe15b9ab55c5c68e00295251a3d5321a3952a1ee9f9254894a237980de4d7a1de1c797161bc95355c5d4a2037935e7d7946650f8eca38986b633b468f528868e54da77a09d98fd1a3d5322ab94a21a3943e38d976663f468f3af87ba7e495222c28a6252887c21ce9c5e253929a1a3971563fc3324d749fb38289f92c8cb229ca49fb2a589f95eec7ba7e4579f38d97672d5828ea175717253a6fe9c040ff03f81f55c4d71213484c6883571382184ba81d43ab17883aa17a570f814a072132a0ad5c2dc8e1c99dbd44cde1234e9c4d212ccd230d40db21280d9214ca6e33e8b1e227895a20587ca47888e244ca4360a788513f6c8161f28fd932fcf6e9f74c1b3458cce3438b9e3068cbe35841d33db81d14e1e08281484ba81c51174ab8301305c8161f2889e305a38e2484f230939385289cb3e20589b61f290da289911641b8f213bfcaa23bf93b95bfc276a26563311ba54a1204abf09d8abd35ac96634c8d6957dc6b21ad97b5481cc7aa2150f70f8a26541acd668af423b08e97ba41a92066fb506b57d9bf62dc8a7e41a9b4a58c99166db823a5ee91529ea9f5e0059b226ff86ce31e90f558cc23a47b97b941ac23a5ee906a47b9915531c9b6336506b08e97ba09a94c66fb95f66fd8e261b0963257d9bf62dc8a7e4549b126f48b3e205a37a6f889b641a54c708e92065ee423b08e963127ec24e27e491b20b891908ec23a00551475d9924523ace4645188e94fcc78206894c54fbc81625485be34ea9728d292252fcc24e2fc423b4fc93ee5b89be25bf9bee0cc991609da89e935a89a203881a08e9baa05d9bd26f081328e69bf55bfd5f624c56e3418882ea0e55f758c8b722a791523ed9bc22ca915a0059b062639bfe6f495f634c91ce41b924a3c28ece6db55f71cb9b6d546c95a33e95194f2d6ce4874ef7966a6612dccef62dc800a30c96124f28c320058b2a4ee89329f4894e4a89636454962258c95b23c393cf4879a2d4f2cc3235c961d3bdcb7224c961a2dc9baa72d9bae3af93ba25380164f293ce2a8915298f91f22639b9663f9b9a33e874634c8f0a5b3924a474906e36ba5b6169a34605d8ef52dccb725868b726ea8b7200595f66e58fb62a79ba642298fe9d49b9e297a5a24548de63e79b567d79ab66cca9a648a55f72dc80162d691526ea8cfa57d96e263f9b126e6895a5bf90fa34e85be36b91d615b9a2e6d556ff2dc96e263f95f66ea80164059b566cc9a2e48786821c49bae5bdc78296b56e32dc91ee5e855f75868b732dc95f557eca6a379a24157dcc3255e55078de97ad2dcca9a2ca8b6e253a7d22dc8c3235c80164549632587a9b65888b1e5419636546cebe34c96ce4878235541c01682796324548f967d7962e58386ce38986028de93ad500c28e6cd537703797314d6c17a58b4f2330580c23c8534f1dfa8f943fd0fe6e3428729987ca25488160a151ab2c691a94c8c3365ed429700d80420a5a85d470ce322a98c8e3ac440f87a840e87251ab29989e5313ce323ce8c4e3cc515346a91526b091c14adcafe0c651c347080154abc07e20051533d0915216091a9454d15200552070cd801547bc32a00551c33df8f926fb51ab0058f8a0058f7e6fd51732ca8b75458cdca5ed51539a48f823d49bf1452d14a257a421452dba22559b9544dc3326444dcb0ca9911370cdc23b68dca) (ReplayFast.packedGroup 6 0x48f888a06884ae0f5935e2238f1a2dda5a207781da342a84a18d862a11b83f204c938a9b6939d223cb2a48f9f6228e915a07781daa12863618a846e45589bd219c68e205800a2ca80422cf803e00d8866408923e9cf888a07387827d88a3a09898fa4988f424ac817249e8c7a531488b7f99e5e28e8f1a63e486700292620ca92650c3c1a20c348530cd9309207c3364bf475b0cd931919cc3324994517096a8c104fc726207412b3f78e19009d2861458042530867252e875a009934a223803a53040274e494c21a380263d0a7362228c7e524943229f88162588e1a482a3ce7fc884e03292e698f8b229b440274e494c21ee80262ee8baa00d813e969a5a296192e65248cb204aa6d232180ca801475b01094c25368f561a38042530867252e94da1d68e1e3b38b4a1458852a10827698f8aa2524949aa528816254889e405a43e34f9405214c68e01094c219c94ba53685164e480262f18bba2ea80364b9a73632a8d5a31f8d32524812a032a0251d6d3aa4d2467301094c21a388669be896621486722c3949a0b9916d19cd4c25368e1e3b3a6fa29da4161d4875a19c486701094c229d8b5a14593921a3a6d625988664f58b5e465918634a9432222cbc62ee90163589055219d4c22d6a6d6214470b2a3a469145d286145881a4b9467350c9016501413f98f949a04fa5a6961894e52494aa5348c7a41c45174a180425308eea01094c222294321b0826a38988662a192861a38b3e1ee8bc600f94a25248816258851612b81a2538867294f89b62ad94aa804a73a52e46732f18bce2f58bba2ea8709145c68e4a180425308a86219888a50c8e261b094a25248816a50826a2cf8bc62f38bd62ee8baa145940606885d6538858e0e286721c2cf42963a6e119cc6c209a8e262a1a53e19c9f361c29f65538c71e1e094da3b38f5620445175309432389868e2f18bba00d84ea0f58d6214554a301094c21a3a73652ea6d6259a0124f5cb12534451734e8b3ea509492891a2067db881625885164449ab1222c8664a18042530868e2f1803e2ee888a20fa9423ba901650184ae3588d3a891848a00553ab3d580393bad34a00e888f3db94d1123c2da123488b01094c22a19286524a7369b5888a7d78851222c68e010a73652e89662f194c29b58bba5368d5a3ea8ece34ca62e8d3924e2658bde97d9499219d28601094c21a387ba2f187be2ee8c7231e94929cd811652ea6d6223a5c222289662a3899652a949a2c2a6ca227918e57c913e536886650c86de8df9406358832e98c934a05d877e4ea48679b291964619f9e534485300e93491fcceea15ba4511f6c77e050828e1fc41af29887d9010c1ae010868e2f18bce2f58bba2ea94ba4a193d6524895e214a75e9b88cf65348eca2c4a622464856e3bb48534f58042534949a1a3949221992e621489f652a53d721980424b981ae52e8a7a1a38bc62f38bd62ee8baa9b889665348b122d7919215b93ce99894994f3c7ba1f08b369c3516f2d589c62cda7213a0df623a09fe5455d71285fa16a12fa055219c1ae010868e53488669da9499219d4ba2f18bce2f58bba2eaa6e21ee9f9252a8a6226d8eca6b182da4a8934906bc04206b92d64d241af010868e21981ad344cd323f6486722782da2cf94d24a188664508b2a30c9b0652491ce53648673b287ba45ba73a52a41af010949a2a78fb64a1404345581ae52880420b6872a344868e4c688664f3889e2cf87ba7e4800a55194e255ca9364be53cf545a63e4ae486734481ae45588664c6515706b94a20108d121a391562a793ce4bd8fb649853cf3df8bc62ea88c62278b1e342951a68b8cfa4c7921e3e59f72950515706b8b4a9bb94a2010868e2f18bba455800a1e38d5a2ca800a1ca8bc62ea93ce33f8d0e8c88d329c4951d4f3d26e98f93d5455c89e2c7915626da5424f351571ee8f7e6e28f967e48b1e546954906bd4a201081ae344868e4c194fa22795225564edf2c789b61f28a66950912a45588e23b789dd548cb1e1ee9a2e4879f9295089b654f54fb06ba76a54254e33b38eca55c54a306b8d124a893064b5ca9e2d589c62ca82e663e8f969c8523b1aba191010c1ae4da8d124b08042009803600f8b4a9bb93361c897ba4d8803600f8026010a8062c693362d2868e1ee8bc62718bba2ca800a4df8d5a1e3a72234c85a28c389da0bea13106bc68e06b923a0cc92d64de544b1cb92f94b5d44a2c48f822ab8bce01083324df92661cb94a24b58fd618454a3528921d512cb123e08aae1ee8bce27180421ef805a18483324999f924d892d648c8bde989a6ca4d4894e9bf52d70098baa2188dd21bf823e2068386191523b06b8d120cc92c106bcd121a3923a06b943e4c68b123b2943e27d92fe248919215b8eee33d87ba1f09a2e9d692f5248c9669b241af48e8d121a38bc62f3944a3b28b123b692a24c7872e0b9923e2cc8b364bf92f6298895622781aea359c5e90592d246392d6286877644f8921512d23a2d58d12)) (q (ReplayFast.packedGroup 6 0x1a3cf7e50d467f3e190c9182c9c69c846032c591e10c2c7460c245872ec83d5103c4de131a2190fdc58644143ef2cb87f90fac60a8b043df0689fdd06ec3de06e83f60fb83fe86143df0f7840e101841687543df855a152108a15d06ec3de0fa90f5007c35e0bc801e9ab84a600d81ba225403f2d58b022918319007c35e007803e052889512ccba200784b10bddfde12982f631a452f3a189d1141c50613584de818a09614ba035141c506876a2b214ba0e9141c4d281a850682f456b6689996379999d073cf7e1d08b8d019cd561ec405b1e08d560708c661ec8f126c9404b3798e6d009c0263d0804a016803a21440270098066012947a5169b8a2674067009945a0cc804b016806600992de012947a2c882e62ca923e3ae945a1b381ce92494829cf942a3dd946a3898b1a0a5cde69188569073cb220b98026012947a2ca89c62d5a721063c18e1e687a689f418f89a87a28b240672c8804a016802651e80662ca8bba0168e5209d8b562a8a85e2f38e4e2db82e609d8b562a8a85e00f80360c683161dd867e07381da933404b009945a28180262c8945a0a5805a29d868e1ee82760b99f928779fe651a871e05d8b0a012945e9898aba465948a461a492520818e50a404b2c8805a3948aaa012805a394902229f429701680263e39459016cab600993422f5805a2d2860200982969bb899f0ca92dd0a5c02650a805a2ad8602009868e0a5948252287362a78f522ca8b6e49f899e3ed945e98594610a5ca9e2d28e323e59b8a0a5405b016802651e4bd700994592f1ca9e3ed4ab7016860200992d651e405b1808ab60168026522945a50f8a070cd92dd016c05a2f1868e9bc895634ca7162814bc700994612adcb220098ab52eac1128ec4b2300993412adc3325164a072c3889e28196ce3c0918e2828b5d016c05a18049ff34c8e2a3c0405b0168853009927d016c02601692de0cd9459016c0261a3945a2f38bd62ea8b5a2f18bba9b8a72e517895e1ee9f9251aa6ca463868244f8816016942a214948a50f83324d048531cea5e1016cbce2f58baa2d68bc62eea6e29cb945e25787ba7e4946a9b2918e2c28aae27187be5e7805a2148f0e52248532aba72e0b4a8164d480c24c98a72257a626465a436207cc827fc475b1a087111c2c7ba1f0899a2c988f9180c02651f45ab3878a763b38f5aa2d43f312280430e385aa86f402701080260fc88521c289fe3e2875a9cd8b2235c927a4a48e261ad90a29cf92ba18093ad1d6d36a4aa881e2d582e61d68ab6558475b3e29f5e1d6944648d86b61c88ea69f893e12c8e736408926527fcff6207a7369d3481f4aa93ce542475b9cd93ce5429a2e556470b0fc802601089fe1c2875a2aa8a7e19c475b0cd92611c2c85200983f2010868e4f3804a1c2896629d8f8e97d83364bd470b1d6870a207475b464856e3e38b0a9d18759012c112012a84127fccaa00983f201083362c889fe4c64cab21480263e383f2010868e2c480de0cd8b2227f92c20b99f5e45b931e54692f52c8d02219c4a7f00f80362d582768779fe629fa9491a5c6969d14ab755689c63bea7da9c88b3254f4a7f1e081cd27fcaaaa05a841223c2763a746971a58569214c042009888e554868e0fc88521c295422aa95521f08bc62f389c62f587be2ee8baa9b889669b2918e464868215b944a55a83324dc82e609da1de5598f2a68b8b3654349bf3d99449223c0420fc8c324ac43f30fc8042009868e2f18bce2f58bba2ea8fae223a6e226f955253c92965598966988919215b8b4e4fa49bf2f38bd62ea83f22f18bba01080263eb888e9b88e12a5089be53b955a9cc953d26fcbce2f58baa0fc8bc62ee80420098fae223a6e2384a9421ee89be53d954631ea3368d689da851823e1d649bf1a3804200983f23eb888e259977e2f38bd62ea8bc62eea6e22c48b5e464856e2188b4e37993d923dc28e3e8488f010868e2f18bce2f58bba2eaa6e2223955253c9566259a6223b28b12464856e68b8eee5438cf62cba711223cb322238bce2f58baa2f18bba9b88042a50868e9ca93064ba9fb2257a3429da89a1223cbce2f58baa2f18bba9b88042a5087ba1b38b3209689fe223862e8bc488f0cd94ed222cde6a229ab5219c26a33644af3b28b3e2278ef50fccb4a2718b2a0fc84ae0b9a72112bc3f200980421a384ae53c956a4dc8f66512924a41b91ce0ca950e4c2a63e4ac44af2f18bba0fc8d5a010a942009868e3e284ae4d4937e2588c7a34ca7e68cf9356266926512bc0260fc84ae422832a1a3926231e89622058f8a2cf87ba2a89f924af959a9e38e1e26d914512bcb5a3fd94de0ca92ea98f928d0fcc02601083f253c8f8a00292ea53c8a869cf94f6539832a3799ab64d4922a7d79186a6794390fcc042a5080261a3881621983f29cf896212b88f6222908a31e937a4d8a4464d5488b2cf95664dc95425438eca2c79a2e0b6a02912bcb2a1ee87c22f18baa9c98d090fccb2a2f1803e2ee8baa00d9f5e) (ReplayFast.packedGroup 6 0x8e80d7454873a939924a47781328d191523208db236d8d3233e9bb1034d2a21bf837e1e3a261033ccfa9e09a2d024c23ea5f808f08e800a4ee87962dc9b4e6cf960e98f898e6cd8d126ce408b1c0823e8d4a4de49a926e4ce408320084b21ff407f15c9fdd015c6fa97f405321c8d75013c6ce57d9795003c47206e8131000c0027c5804e11780027c586260009f16013863a7d180527cb9f3a0039f1e2708a4228a9f263ab842239886367c389da05c9ae204382a2628405327080027c5a4320138c2a7ce80762908a4628a838618e8626186843a0459f463ab9f267c8869e7c68e62194967d013c0027c580520139f3a7bc80027c586aa18d9f0e0a98a2a29182ca0039f1e2708a3e290863a7d18eae39898a22769f2e5ed808290c88927c088f21369f3d013def20009f161aa86367c382a628a8a460b2800e7c7841e2709f02013843e5e0863a7d189da9039f2d013df1a024804e0039f1e10782a60338fe20039f1e10780027c5861a0e79f21003c0027c5863a0009f167d186360009f1600380531899f25003c00e7bc9f0e01480027c589c22918a2a1aa82a60b280560f684361159f1a7ce809230e8be639887de7cba43220f80d5015c00e7bc82a60009f162bb8aea2708a3e290a40e7cb89da5e083fa10a9f1a7ce8c1219e8556a149f4225298aa34c9889003c0027c586367c380567c980027c5807611489c22908a2a440845e9038c267ce9f2e7d18eae2768e626b883fe7c6a84e003405700086267c540030009f2618a8055003c9c6273835a02980462bc8aea04781d605640030039f02017807e7bc84120009f3a39a90423fa80567ce9ef21aa8a422918a2a18f9f463ab8e620349f060b382aa03695a20779f31000c07e7bc84127c0805e00380027c6867a7c1808e04e808a034c2aa281408b0d18fe23f9903613c93fe2e29f463ec862218f9f2207e9f0d01fc00e0009f1a0d686aa2bc8aee2ba89c627089ce2908a462b580a6111807e1059f3a316867a21ea6760f3815a7cb88ea15380467ca83261a680721889f0e7d189da0228c0640e8d1621f88f9022df2e7c08aea2708ad67cf89062379d827a5875e672407f00380027c68446029835a2bc8aea27189ce015863e01c804601f867a056407f7d186aa2908a2a7ce8eae398842d015caf22b58301003c0027c69f1e10187a67c084d20da903642485d213a800e0159f3a3658d9a3608d9e7cf9f4a7d09f32318a1263339f06357850a3c99f29003df1e7c084d210187a60da903642485d213a90423fa903e430805e0009f1a1aa9ef20aa800e1b580ce316864a02283d5015df1e7c084d21138131003df3a7c79f020d984829a540030f889c201590423fa80023008bfe2fb9f2e7d19f3a21e9f027bc805e02480d2033883e0a988867c340037c083e2000805640c902e427904201f9f2e01b903e4018fca443800e7d186227c8863e7c382a2086400f1c7838a1aa9eee26c8a4229182267c3861e1a79f22194905a36f9fa607f800e08083a20e58c4231284ea0d38c467d089d63f090d21c68eca37c91ba7d2434f1f888d22368dfa37d8eca3958e662b442270a889da089407f4108fea7c0807e00089c20d3839a7bc887a21c8d767ce880a23c8b9e2e89f3e3639f4a35b8d967d09f1e15790090e6c05e0f88092993434f7c0805e0f8834e01fc07a01f9ef27c380920f9434f7cc904646090423fa8aea2708ad60d39f3a30e839a20fa4f2200439b3228d9235f8e627cf9f421439f450d3c9c221e9aba7bc883e02480d1015c056270834d000c9c2000834f3008bf62ff8bee7cb9f3e7d19f3a34588c614488f27d08e867cc8d867d24003000904e40d80570d3805e7c040037ca865e0f889c20e6909e40c800289b83a27ce8b7e0d3806e0159f2e21e9ef1000c3e22708002024834e39a9ef23009f3a21e9f2d0e6df2a1978a421aa8a460e286a20f889ca0e6a64613f85267bc9f1e7c181d61e69665272df2a1978a421aa8a460e286a20f88b922729f220d4a45a00383961c987562bc8a460c69945272ca421aa8a460e286a22724a2f28a8a2d0f9c3e601582a69a2834d12fcd3e13484da12fa16d34fcd3e81784ba81e4d3f13084d68124bfb2fe9dfd342ca6e9174cdb1b286b66324cb329991ad32acf663df9ee9319de763e09e6930dcb3693c4bfb39f9ea92f5d7263d497292f3de9e3dd9df12e3dde21f29e1d2c8d3862c8a17a12fa1652c8c4d2131a20921bc7fe94b886d067cde60674b0f2c38b22503870a49c4b232c380265088b225068b2a9cfa7d250481d25024b232c89ac22c34b232c387fa49c4b0f505927250180260cd83324b496fe4cc4abb4a185be49c452b0db8529059c05e0594ab70178e0129fc6fe40647ef25b87ed281c04e91e40ff26580fd088cbfa08842872c58285274ca8a6bd499f391914d24ecf6670c40eb4f380e906bcb0e06b48c73338c35214e70a00947fb24e80251fdca821fd47ef29a92891eccf6e1fb47a323196e5)))) (q (q (ReplayFast.packedGroup 6 0x295832119eca3628e92b63cc464335580262e045d3362879d173d6621c9963916dd08643b458716f963915ccaa63a845635fd97f241297f9115cc821b643b7194a1c5081c1a6081422f2588455065c94e25040bfa058a3245e86ea043827e1a2824608ba46e0ed80461a1819602f455736b91d2475913e15b921a249454f25e88261fa93bd02cc77e0a38e462d4899292490560c88af22bf80b20508b66296452b3408239149c51a8a4451f7208d3234d9c6d0e5ceca0e5450b59d924113fca763e48b123b287ae43990ea43c856e4618bde3bb8e763648b5d13dc1129db44db2d384cf4359625132cdd23aa445b3d887650b0cf7a529418377b82c27a584ce77b84da67282c27a581827a28f6a73d8e2a7a48b120cd987605ca1de1c782760b09e967608ece0609e8a54094fe13da89ea26845a90542c30b099ca1369ded0b0c4ca61d827677b82c27a381827a2a1de1df9cf638986b67a48b1208f8172a04a01aa269abe7909e7e321895e33042c377b81827a29f5e73d950253f833661d817209da4d62ab8abe02da89e6e191f2a269abe02b9c5a79082c279f838e16d895e075a1d1132c1827a2833677b4183132850a3e59e8e77b8f4206099ca002987676086ce05c9b1230c96f679f9e4213f9c59132ddee7a49e961479e8e14984ca61d45270609b76672451f9288509144c5d606881f1142c182672950253f8b2a63e8a3a0e78171060c18277b44ff258920513dd50253f8a7229e9e42a279875116c45a79044db06083327a2418306084da7a341830609ac27a541831d18f661339cf60ca987605c9e9206093ba30c8712716894e2639e42492925279f906e3a98d32205923a24a9abe05d810ea6844cf1339e91136d08a05c44cf133818271644cf133987605c8f5240599ca0cc9e8a4ee89ea30c894e2639abe7909e7e1738c8234c8f0e8a744cf0ca817240599c9132cb2a2a78b6e05c898e79f8d32132832a6724183136987613399ca0cc8181133c4ce05c41830609e89136c32a05c84ce67241833d48ebe6dd99ca05c93ba30c894e2639e4279f881606044cf34d84cb13384ca7a244cf54094fe13398762a891f24ee44cf6c49e7e30c9e4220584f6492906e3d48ebe2a084da25384cd13dcf523af87123c29cf61c7a0f5132cf523af950253f8b120cd987609d84caa27a89a3c29e4279f851e49344db247892a2b181762d09fe60a39cf5133cefa2ca8399132c72e76044c38f7834d12fdda28f741831db818238e44bb90f8ac62d044b334c8ebe2c78cfa22796ce44a921e3b844831d792f9115ca82032881d114c4527b28d3a725445334da66d111cd3a32f443f2f28bae3434243090a22a5c384c6868443b2c58cb110dc562605442b3008095108d14a6f29bb225a9b99107cb3ea6643ff93b88950f9c3e60ff441725b87ca2394413104829e0a89fbd104df860aaa111101c58612a434f12f834d0c5c4a67f781520c5434f0d384061378ca5101e04e132a06d0ffe17e89f84ca88343f7136a1a10f9c3e686a84ba88d43e7130a5bd0f8c89e18043cf38c88c10f0d0560fd832106cc1b27f843a32eda3fd0e7c2e61dc868a68683010e6cb6e2dd8a9e3e743975898cfe431921e3bc436f2538bd10dad18a3fe434f12fa18a88684c682442972c68ebe3d486ce38782950d1c3c2656872265f43277eba9090b3c36e14a82ce1d2876265942cf49799450b2c2ca0b3a16a133a0550b3c4de132a0750b2e0b686a84c688d420304e976e080404f01395f66d142435c384ce137a165089e22e88c8e5a88942031b186ae60141ff16d87ad07ee03e07e83360ca95d507ed6be0cb95c104ec13a5dd976e5e2413b04e9a561b09a9d04ec6b25db9a65047cf926a540db0098d624578d59034cf7a03440d73b48ed62e0a5d9034c97213da661024c3ba1a8408f3038c0a2fa408b0a381a20c9407b0028092022807a2dca63e08e93ba6e2894e2638e863a2880602380d692f8642036408f08f808d024db72022807a1fe809208ea63e3458dd2454886248c916603485a60479bc633ea3461c08abe27a878e063411f01e8b7298f808a374823a168813a9d58e0a6cf40d30228dd208e915201e87fa024886248b91de48c91662dca63e03485a2047813a6cf9bb633e896e36d89ea3ee413b46a8cb208387966cd411f3828089036c10e1758481034cdd2454886248c91666f18cb23829be5024cb7220fa63e08e8b062c68b1e7bd93d26ed8e8a246407b2ab807a38c8f962dc9b062de883e2b78b263cb8d56269407b58d807a04c870249a926e08fa4de4ce407b0f6808a2ab80926e282427e488063a282c60af807a1f980a2049409302483da17a821e0229b8a4198b723a18e8a6cf8c821aba265024c092419960d024c23a2c6808a37485a1022c08a04c809219286ae00280da08785ea03440db4ee894e425800a02281322dc823a98f898e0369bc66f59be633e8b1e32088162278a661f2853d036d3ba263a63e25380920228b72) (ReplayFast.packedGroup 4 0x27bc1ee18f89ed28fc32a685476f1db9c961c99dc9281c7221cc963d023c08e31449fb1e080d527ac61e188a97d0fbc62a27a425f09783ed27ac62ea5f49d740989bd273d1ca264c89e26449cb62e86b274d40d70358f35271c48a6fa49b33ea906923ae58605c424f1bf8aae382824e2fc89fa0afa4aa23a49932548e8d247c6fe382891d24fc77a4468362190491f691891d249cd0233e823902ec62202e491f382824e27e86fe2fc8bc27e585f9246cb6a19048eb7e58ead239c72e40992f91dbc7421db48df38d86e63ab48db7199d020e39ac9230c93e00948971ac86c6698489376f9c8e1229bf10dcce361b98371221ccd234348272998952305481f34c8cc5200cb3e94147eb1ce872e72a47e758d85ae59747e31d0872e70940bb02e869d1f7d202678416f65a87ca65b40bb296816e02e476f1cb9c2d124c49248e47671c892391d8c35a0d5846d1d6c75a48740bf09f86e2391a8461df83fe0c883c2069802602f470334ea7a11bac7ca66e46db05d85311b5c5ae1709a4d1a8c6a272b873270a46a759f87225a8446764e872665f444b119844a0ff46a31c98722705468718586a50ffce461dfa6e50bcc7821a182f200983fd1a1c78201981c2)) (q (ReplayFast.packedGroup 3 0x4618e19214c0260698851173ca061734b931c887327094b8b3798b792cbcb2e2e547431d0872e6484b831ad91f907fc6ca07f4b7f3e28d2a3f79239217c9622174b7b1ada44ea67468722ca4f10ffc6860ff4b431ad86952c1d5be2b495dd24ec5be24e87429124a4b16f893a34d8a491a5cb1a1a54ad72c78ad5015ce06015440f134840d2b4cb1a2b44aef99592f115ec07e15e408b1dd80891d8c7624e846973dd86952bacb1a57e4ad73d495191f8c7e25c24ad33dda7452b1cf8a4fb440303084012afd5a6037957529ccb4a35c96ba43f4a5b2e5862e3c84a4332e8e6d) (ReplayFast.packedGroup 2 0x301da427524bf325884bb2a08e2a12e44b325684b112ecd3220584b92fbd3963bb4beb68599da07499c12f9ccfa77d409339280910ffc28e1df8e460ff4bd320899b52f2ce261ad8e752f0c5ca6464b9734b8d2645f4a07))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,66962073),(3,8175442374248492),(7,25546276484),(9,105667),(14,19495186975),(15,8811238468959898),(16,1626381770624710497321),(18,6777926045394840120),(19,8738251640959532),(20,14596634151561),(21,17144227410089),(22,17551295594138),(25,17556538482335),(30,8776394060628524),(31,50157199),(32,14595962014379),(33,3680506339540648000),(34,12599194104977),(35,1173299940388162190807190),(36,8140671397221014),(37,2003119425784651268),(44,8987504870256287),(45,34271477401),(46,595950534525804263971049622),(47,17548070171281),(51,1182847085213703763504),(52,8602976819771),(53,4620673727438872226),(54,2365496931657792978082),(55,16808968735),(58,14664815953041),(63,14114516705925),(71,23387750958),(74,11302995793047081),(78,8738253811249704),(79,5660818100069358106),(81,14177053777542),(89,14639438346),(91,3681985039456039966),(92,55648340),(95,17551302418065),(96,28507678796),(99,8316593255798849),(101,16383071558737),(102,965210179613279607864856),(103,11971292707461705),(107,4511584128113225),(108,16383070518923),(110,8175442374248489),(111,1216004152918386407191691),(114,6414432756597302),(115,26267918565935),(116,8606197258825),(126,30106267792),(127,5769119446458719785),(128,8738253811253817),(129,14252498304657),(130,93843),(134,18973426985476),(135,44113969),(136,8536936703509),(137,2365586930112693301290),(139,22550610727449),(141,13378805572876353),(142,63532),(144,8316179056717869),(145,44380805),(146,7507624616864913),(147,65383065),(151,29046971013),(161,4088545417140809),(165,4477021452534297),(174,14183645922954),(176,28488024660),(178,8316591373581357),(179,24473320511),(188,17546997218948),(189,25547069087),(194,24460951071),(195,12047289496209),(197,23398792854),(201,8812203233879211),(209,8738252460687935),(210,1182847509351391861321),(211,16241463478317),(216,25549696675),(218,4884226503508233220),(219,1003036095354055053877841),(220,34425121463),(223,17479216169535),(229,1155014416064717806106),(230,34150398160),(231,7753915223059601),(232,34155126446),(234,24608329360),(235,6485973098635911),(237,2364251538590959167018),(240,4600369248871464598),(243,9024756202443448),(244,27824829063),(247,22992986767),(248,1948551218833166868),(249,4258095196422569005),(250,2365585662922591349296),(251,59091641),(252,1626381770900662671913),(253,2180036224115373525005),(255,34273578143),(256,4186670233060135433),(257,12530343562886),(259,8315629269699085),(260,6485626675287065),(261,11688644665709068),(263,14680278366460442),(264,7895482992992812),(265,30244625452),(266,2002028710249897476),(267,33330098216),(269,3826243860230861848),(270,23380213668425),(271,121507),(272,7612010441550996),(273,4406372191212079),(274,8988051129062047),(276,17482441619567),(277,5624721684966960152),(278,26267911220783),(281,4473703784895512094),(285,8175511094512776),(288,13449243297347103),(291,2784589848002070),(292,2310315899571957289),(293,4476745906698313),(294,21043878585877),(295,16317309628629),(299,1182846663138949232154),(300,4060742749059849805),(301,6023011534253102150),(302,1182883747329690856985),(303,7826077120026266),(304,605579439856432513633301549),(306,9024343470322293),(307,6867888147162487322),(310,1182846661761867471386),(317,8213794818171529),(319,591413967491548394057776),(321,2199420146695666424357),(322,13484427404408365),(323,64347885),(324,14317183647377),(325,64072388),(327,8951426734153300),(329,26199333828143),(330,32561741),(331,1215949173429742504847506),(337,3679449433042354207),(338,2356471999337510821526),(339,617696976694967463389516450),(341,605617816702002612953102),(344,860939959331813071023128),(346,8740314044203038),(348,9024343486091465),(350,34290095759),(353,6415532253539377),(356,33319862848),(359,605618014155804474628616),(362,2292092597885236783),(365,164655),(371,12530336432703),(372,2365785690349556040866),(377,65352339),(384,1948551218563944980),(386,17484601198234),(400,8988677133917858),(408,1182775449349483163696),(412,13421542163009),(414,17626468547743),(415,4264743769510448),(417,3970641080187164292),(419,12956453648237101),(421,2256065243031828024),(424,8738254608171583),(425,8738250581639743),(436,572404129033603184366148),(437,4473704472090272301),(438,5445383982134613030),(442,2291004712230436768286),(443,17625659043497),(444,4477021452534334),(448,6633809683443638319),(450,30252828305),(463,1182846661968431706157),(464,6132955483504158),(470,26199199089207),(472,1178105532475147968399496),(473,11267803901095465),(475,17478133514815),(488,2365439468552647383625),(492,7588468145489220104),(493,13694359092366854),(500,7473339381654148),(502,17626459618958),(503,1125992957379067754093598),(504,8952247052436031),(505,8948807059931697),(506,7893823363514943),(507,11548800530551304),(508,605618033333973108701272),(509,491865409691184547768328),(510,34150385297),(512,7444245411029359130),(513,9059525031467161),(515,7226149641728657),(516,1182883750150548782136),(518,44380817),(519,4474267034227220),(521,2996110820121608),(522,8178677567555720),(526,4474615962535234112),(529,513530702317674296627194910),(530,8354737677247642),(532,17480965242513),(533,3970782161138690185),(535,6633810580689687088),(537,1182775028582410907161),(538,121575),(539,2365677496891132186821),(545,8354394079863962),(546,2310249384762439224),(547,13837352645265),(548,8952247060316203),(549,4041640379618193945),(557,16386830994574),(560,14320815146638),(561,62773993),(566,3681352831424567335),(567,17143959761079),(569,2310316863661572667),(570,34418794580),(573,17548074373791),(579,4439367835569164935),(582,4602273061310914210),(583,34425121433),(584,24206461151823),(585,55885),(587,34559083161),(588,65127065),(589,109210),(590,4512342855675951),(591,4602484373703454383),(606,31998188233),(609,64073941),(612,22962928652814),(615,17626459626667),(620,1201772525399394658343984),(623,26267906507323),(625,4475460388937031211),(626,4473984848106652217),(627,2309262226121593358),(628,7931148401453193),(629,4473854447878715),(634,59091635),(635,55941833),(636,8811239547181722),(638,4620673727434933407),(639,13449243308629559),(641,14821433001930281),(647,2069859743371461167640),(649,832476018731502141739542),(651,17209454072986),(655,8947705131860505),(656,910285210944347075094016030),(658,2291984841710523406),(662,29583815318),(668,4439473388699078294),(671,34425137305),(685,14639439373),(686,26218143793),(687,5569595509604888),(689,4262748215345711),(692,13378667591008827),(693,8744171510337),(698,2310249385299308599),(699,66699393),(705,6851040476260499998),(707,51207214),(712,6486041952284717),(715,32805067417),(720,2256065243031828023),(723,13378874288141869),(732,59019308),(734,1182775450380275314224),(735,4263365077134889),(736,6414017338045497),(738,605618014156215721422384),(739,7472847441398336),(740,7893269438823991),(741,7011619679907634722),(742,13456871306097726),(746,7084723748284561),(752,8947705116385822),(753,33479301777),(754,6777925768231027255),(755,7895335467008076),(756,910171873967558202943618073),(757,8953892302024769),(760,8989158834270377),(761,8739759860013632),(762,2346418482406085667358),(763,12991846203054172),(764,2310319818867502617),(766,17488086629452),(769,17482425073722),(774,32140254353),(776,1995857725152438591620),(781,7473408101683332),(783,27836912239),(787,2365785690005681306786),(789,4041639283470139961),(793,4475465890940358721),(803,4602520039787431074),(810,17488066965569),(817,3876132708717076),(821,6782042823083459127),(822,3284542377171382814),(834,1182847721010468499988),(836,4477016619129417),(848,171823),(858,4512340042358286),(880,8954110554491028),(882,8736598078543897),(899,6633810576931052073),(912,1182883855773195089982),(924,8739492913825416),(926,3609008459320950830),(928,17479216475281),(938,9024343486066841),(941,14045642269248),(951,610339731838715503605279),(959,3876132708717081),(963,14539958832373279),(974,17626476960958),(1000,17548074373782),(1012,595841864647958121852769412),(1014,4405617082800713),(1020,26130203833901),(1021,8327961805343),(1046,21043877537298),(1056,2310319543990651966),(1058,19493323295),(1069,14183081222720),(1070,1071787896534285455880),(1079,4582845779205986369),(1086,23379074092),(1087,2272956331818542517910),(1090,5769118764633455672),(1093,7755157821557402),(1100,8951010109742656),(1101,8736598086943276),(1108,66092),(1109,6697148184820781),(1112,8736602387939884),(1116,67224272),(1128,9024342274187465),(1135,23380216818244),(1136,2365785761470313230498),(1147,11550233),(1151,2310249386641487416),(1152,16383072362129),(1155,13763248169536),(1166,11267803901881897),(1173,3508560823505897157677),(1190,13414050599301165),(1191,65352342),(1192,65355417),(1195,14595962014357),(1211,17488066965601),(1214,13449243297348667),(1224,8736185770082860),(1235,17626474049183),(1238,4472646188930455583),(1245,2851631595247654936),(1248,17551303466641),(1251,13378874565253212),(1257,2068796686128627630120),(1262,59089049),(1265,7445551224578154575),(1266,3516415065864699682381),(1276,17546996429457),(1280,7188558589750316),(1305,5769115597763533337),(1317,2309649599555723305),(1338,2301058793629967282313),(1345,10946819938328),(1396,34426678943),(1408,17072540680750),(1417,5660923447027194394),(1420,1700385279739406913670),(1427,2310247731867973165),(1446,1182883750148397366328),(1454,30255718093),(1459,3811562971044052508237),(1460,2292129226040578622),(1464,14663329329809),(1469,34271477393),(1497,16934033518239),(1502,23376050819604),(1503,15421669438041),(1557,23380216818196),(1563,2346562741221358864920),(1675,26130198594107),(1682,17482416422431),(1686,33468270233),(1692,12524284313654),(1710,16040144767620),(1712,66974433),(1717,17625668504248),(1729,34290909916),(1732,30253334161),(1896,65887403),(1943,49888910),(1982,19661703626254),(2019,11977825486936649),(2047,2143972110662565974692),(2056,7189178013208606),(2065,30102542361),(2070,10877021739033),(2087,10878116201004),(2109,49901215)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a913e90da44212d822e11485d66be4cc32ca82e62d2860a3ba8c326c48bc6331876e33090e247487ae1ac82aa371952e7448f3b0a3839d371cbc66c48b2a0e6894e34c8dae3718d667f69ffa077a36e1e24dc79ea89267404cc71dc82e616985be0c081e608381a20629c5671d941e1149c663718cc671f4cc31a08f3a767a2929048cc13bad72e5a98f524948ea63e186b20aa87a65a0828e9ea823a17883163ba96593d4e2929048f513e1c72e9f882391dbc71e96b876d3ced13e1a089be75d91ce7634cc371da7aa7444a3f303840228f8f963bd4a4b3408a4928fcc0e28f8f9e2a78c0e2ca8f420e68f3a30c8fb626388e70ca998266f99d623999e9303c4023d098ba3e58a19292d1ce8d2a7a5286d8c22a7982e2868a4a6208c0e492906e5698c326c4986a4739895303e4128a4980a9ea97e5292ca9e3ed95a5286d75e5698c323ed915a61a98822638c0e62547031228a49100c4023948f423e7823a3ee8c3200e85ca3dc8a861b3884e7d79b125bd8a1a3ea87ae43a90ee46191de2089e4a7959c563408701286dcea7409d122b19c19213d9d666f8d0231e896e36da86e4798a1a449884e1f1a73a3304f7330c8b5a6208f863dc4fbb1008e523e795a63b482e624d9f5e08e8f423d89f5e0b9823a2ca8f422a6a7d22db894e1b38a8617296ee5a097025a98172a6d8e2609a87222cf89b6a1ba7e231c90e243990da3f389b93eac7221cc9c2d3e1db125bd986a6258ac65f94f736208ff65d74f6b1cb9a3d100c4022a2825a3eda2d23b4440308ea4a23948f4210082e635c8f6626696f61c2a0323cd81f639cc5de18a8e713d9df5e5698f631b396a65b696822088722a649211100c23a9288e523d08d723b4803a26681ea5d7998267e99be07d817617286ce26d8c7a3d799ea2cf896220588665f3a8866578d1e64f911a1758006154a84a32d98ea18d84013d7cb269eda5163069aad3d6c03a5b2454715199a1067c03a316998a665998e3af819d3bac48a7ee48131d796891f9c47e05c457f15f81725aaa0f695d869515fc1723ba96aa1f986969eaa57511fcb2a91c44771c795a65a98ee21b38ece17085ae20496065968c7215f847611f4f535a0a7aa596419f0678ea90a5cebe0a5872e9e386f2490990a060856e68a42975cf829665d4f472c781813cec32a5774f372ca839e28e91593ccd6c605c8ebe7e2851a3aa4f2f669817a77f4d5f35797413cacb1a1fc4f23a11839d3c4d8be0ca9a113bdc32a6834eeb1c795aa05c86ce1eb90e615b8ad25aa4ee305c86f256986ce1eb90e21a0a78e5a94edb2ca9f6228e8b6d3b4d5de0ca95a53aacb1a7c44ea32ca91222db4e8f568832a5764e8b57882965774d5b356957539ecb1a3798a6a68d483b20e8e6539dce7625a89567744e136b585d1353dc3639e9c41230cc663538e010d7cd56009835e38447c361186c2732457338c85711efc7be1f088c100ac02a9514e7f37f8ea939dddda2549e0539acf3a37c4ae32b8a4fd399ddfa77c8f7277d4e633b58ed29b84e5b3968f7e3e49ae9396da9a3de9aa1395cb369454e4f38c8e3937dcdf64bb9ee23d29edd37dcf563e18f6e7b9455f3248c9a313855e1744df337d8df27898f7e7b74df33e28df1319cc663df8f925554c6752c8f7a5324b9f3198f8e3dd9e6d0e1c3ca0f18b9e0068385392c3c60f2802a9ac4e3b7688f2d2f3cbce7a64e1315d80d5367cd9e2f5cbd63dd8f5e5cb4e03351a6e137edec67828f827ae4df73e4859137ccf6e78a4dc3692999136fcb563f44db38079fe5367d6ca5b18f465b04c6311c8c627ff4d9b0a4869d0eeced6362a5da0ee83b21e14d97294a591364c77aa3e4c9f28c8a3631b8c9d363cd8e6b98f826bc4d8f3dd8f8e6ba406f01b8095361dcca710838e6a64a671bc8171289ca6628945bba589a9a16e9c4135fddf278587ca7764d6f2b88ade1e0a3c23cc47eb1fa9dbe1c89d31134cd6e34d84d135bdec234e9c8d066c19a6194a1f61e8a1e61846eb67486ea67d416f05b9975358d5ca05c87ca5714d5f60e817a6124d5b568817a5644d3f5718c7a5764d2f5f4817a5f84d2767699fe1f299c1271ddb62719c8533ac2da12b4cd39c6a8d9330d9be1f299f932fcde6a224cb30ca8abe6b095a12facbea67f4b631cb95bd243cb1e4e3452b9a399d909ccbfa09c996e1cb998d0b1c75e1d19d5909cc7461d79d45054c15214a9e9d054ccfe33e9bb9052caa22d2a84e92a82be0b1890e09c8b4a0d381569ab814a05481f22d88b0233a8dc12facbea68448f323ca7412b3cace23cc8f20de4c1f2e98c1d329ccea3b64c8b755803a6594c5b78c803a6684c5300e9741312e67e6634c4763486be651441f3b3841e4908481310ca8a5ae4a7329c869d30ed842379984923fdd4e7558de675648fb23f88fa2be8885127c49e22144d334c9c710fdc4d20fd4c2b33f8d02620419f91f819d309d6ba5ad4c1733f8d0277e4c1334083e1303d1ce4238481302cd3634c9c39) (ReplayFast.packedGroup 6 0x3b2893230c894e26380ce8f1803a0b698a262489b62004daf61f908a5d24a4324c8c329cea7aea70837a1f18dd22538ee648c922e44e91de36da3c600e987e6248b1e8c148473458cfe1728c322d88dae211915a28d8a3a39ca98a0ca923248a923645991863a9900a1b3a7e21c787261c8903e66c992a6528de69908a4140fcc7a406c96e033500b67d99ba5de896e3c8c29e8054e730608b1a2d3922a461832a67499aa1b38de69f348473b28cfe172894e2638e722c7a98a0ca80ce48c923632e913a3a98f221b38c7a9f899b21c8a71a211820e4064f2367986ea8c14e7333f85ca0608b1a2d3922e477832a36d99d231e99a936bcc322fb8c0e422996a0749975303c32a65f4bef65b803a762451f26681f630c82e65bd8f3639ca03112ec04a2ca84023d08f962a7a4ca1fe839a3ed898e1478b7212e8fba5ef44bb2fb8eca27d8c0e0b984ba68b833e48792321a0916636b9f8e6f94daf2b5864e6ce44bb2539bc64f49bb212e94020e74c0f0ca8faa6464bef6dc9b5a2b59b5d147cb2a0e6898e2538a9e3ed87fa93289f630c85ca1478bee3048cc23034c133b28cfe1728b1ea6280ce487923231c868244e9166304986e8c19899304cad6193985a62297fa10e8dd22374c0f621974a37198712fbca3e60c451f33f8d1625389f630382e60cf8e822958c123b2851e2c68b4e48792361a08ea636b8ffa3c88bee73b4f232b5864e7374daf437872e4be864e73c451f33f85ca34589f6060a98a033922e48d8c724778ea636b851e96b871e9f886aa997a8f5304c2e63048f223fe9d7a2b59d653c8d0de7589d7e7288ebe12e4c0f33f894e3038f222c68b4e48792321a0913a0ca903e40299ee349a305402cb1a2d3832a48d8ea648c91662b5872e66b900a9f8503f676852a4be99c53c8c1820ca99fe2b599dd303c32a3039985304cc1276c433f1b9828e38d8f21012c4020cf89323e78f42012958655e95a23f985ca33f82e692495821ad87222baa8769f2817140ec2520c047e760a80de5cf404b100833e24c8f9e3d0804a0b9a49240d962e584960e0138e261a587e540dccfe40b8d1635c847e05c8b1a4098b4e48a92364618ea61a986ce3798aea39b8c7a59a502f33f8b6205c8b1a4098eca2d392363a986a6379a71a083829ea41862e80b46a759f86a651950275a896623f7c6ce2ba404b0cf84023d0a05a3f78d724058cfe40881722c68b4e48a91860ca95da34f86ce01250230968ace2d84fdf4058eca2d68d161428fde2d881722c68a6e2d3922a461832a5768de69c6a99e7dd820e07295ae406c6dea4150175a880de56f500763d80de6da4fcf18a861e47d4b63096a7ae18ba905142ccfa33f99020379bbd0cfc4023d08f960cf89f62a78b2a932839a5ae8b623f3817256a958655e8b1a1428e153f3cb2a0e6894e27d81722c6892a58d96aa5c185ca33f8b4e48b92364778ea636b8d3a597a7aa5a18bef1ac87229f8492b3af8bee3859242492856e41b8b4e2dc96222058d3212e892a8e9960d385c72e3af81ce19392fa59ca7aa5924bef3af96965848d3233f8bee1a34b63253a4ca2d895aa55e957656585ca3714b6327d81722c68fce115c4562d8a05a2d3921e0ca86824be95cd2d8c32a56f475b2c68b4d0cfcf961008f420cf44571d18b610cfc9f63948b2a2d6a4ca0e6894e1d6879a0c18cc256a958655e833e3af890e2b5872e172902a487923656580ce42f86823a9a7d219387ae115958d330d8865e9981a0608ebe33f8b1a3bb921e1a0a29219397d29ea97f51e6c94e2a7959282785ca05c95aa56195762438ad61ca80ce487923248d959631c86824598ea69f49a1e9f8958e38586aa92984391d6cb2a34589f640182e64058cfa05c8ffa2dc85ca198a8f61e682aa18d9ff67f59f7a7e885e213185427f146632dc85ca33e8d162ca901a9f486621b9a7aaa7246631d696aa19896851d6c90e1d68cc1406d68e5b79a2e1cb92993fec83e1f2911680282aa3fe501740189f60608b1a5bc961e5a48ebe2d3921e1a0a29219396469ea966d401e4ca27d8b2a401a09e0ca8fce56f890e2b581721cb923248d95ce4598ea69f4a7e2571900b0a89779401c32a5724ffb8b5829e18aa139198e6621c8a0b90f8dcee74983e2745458759f966a16186613fad12e15b93993f9cabe5684fe34dd97b53f7d61e4d695b13f4d5aa3f3c32a5784fcb0a387893eed7aa2b597a53ead9022b599053e1c7121ce86b29124f3b0958171371cd323c391d29b1490f33e890d331d5820ca95b9330d6722b5966d304dd962b58181303d9722b5996d28fd81e2b59819272c3560d3476f650a78e6564403100a4ca24c44b77489d0273a8c12744440328f8c0e1008f4212d8f967d79dc274d89ca1c8972630c9b125bd9e767b19c92205896216f8d3a1eb90e244f892a91081767a9899a3a844b70b98b2a3d08b4a3e7860a3ba8c326c48bc61db8cc6330956e79e9eae12d87ae1ac8f3a74f44b77b2889e20590e2)) (q (ReplayFast.packedGroup 6 0x93289f60058b2a0e6894e56296c605c968a5b296ae5ada9aa2c68bf22d39666487828e4f1429327d80162ca839a5b182c62b396c9097c01e1aa804a3e78c263918ab22708a8a91a89ea097847e29c82ee4a082912acc9322ac8d727ad804a005801e3d0958a5b18cfe05c968a3798ecaa2a4c270128ab2309801d30edeb661398366048c3a5fb98423b28c7a3898f29309c9325628b031b096652acc04a5b041f726681f51a4c88624143bf0ef8691181c29a18186ba73348470aa9f79200d81290497ed1f3caa2933401f2c0801e3e5804a3d087ce20082e611f48039d4800a3168c0a2178cfa2118b611f3cb020078f960128f422ca8b4a00588020b996f66c480261478d1630584bf0c0862a7d684be1f348030058c320028c5a3228cfe3b28c0a2ac999e7869dde0b689b62c68b4e487923245980062178d1625b88025de9e0a2638f21001cc322668f5e00181f52accc3200e998a2ac9995001d99e7779e0a09989621239c4617580060329a9d302cc526124b032c0801e7d78f960128f425b196c25998b668de81712d9cde22ba4b030078f963d0804a00280162d696c65b0958a021968a3b28cfe35c90225ab8ab205c446f32f8ea9007c46e2caa1fe0074ae73cb9e35212d5c25b296c6599817245a8b1a212449f302913111bc01e3e78e9601280162ca839a11ba4ca1b986fa189862a0b1830a0c0849e3458ae626685ea455449f7fda31a84ba1aa0a7841a5dd446f1b9878d0b1cc1633f8b65007c2c6007804a3d08f9e2ca839a0b9871e127846d150d6c65628cfea41449f2a78b4a33d8d161278bc625f96ca5b181725ad8ebe2c68d32390446f0b98b2a0c080162a78b4a1f3863618f815601f9fe62918a560a38b023ab878aa498ca60b485661508bb6305846e35c8cad217ddf600e998d021c0865b042c701282c675799a60b6804a78e8b2a3d0839a5b2898e2669e1277f8cfa2c784ae3459f550b1c01e3e787922ca804a3d0839a0b18b2a005885e2d98d1630582d1217c01627d8b2a33f8ace34582d30c087ce217854289a42c72ca839a007878e3e7804a3d082fa0b489f600582c66138b66303cd16305a9052d9c99a5b142c700582fa33f82c63458acf25f899a23cd5c25a281725ad8b1a120884b146938d0b1e9067d5958a263899a303401f0b19f622958a463b68b662ca804a2d28f9e00582e60c0825218d863e00782422128ead1f3c30218d82410c2c30a9969cd51a6c8125b243ab21287ce22142c73e789f601282c66699d5e3d08ace3e783aa735874e78e8a9e005869a33f8fb6345a2c90eade3a7888b1a7578b2a0e6894e2a785a60b498520058cfe0ea8b4d0b1cf9e27d8f9e2a78ace0128f420b1869a3ed8d168b28c16005469b2ca839a2538a9e23c42c72ca839a2538a9e169830a1a682d229080160b18cfe2c6938e0ead22e4778db631c88de18f8622a418692345899a0ea449f270849d2b3cace27d8f9d204c8125704c0f61398125d0984260e983e2c68ce90b1c2c6668469b665875e753430b0c286992b3cb2a0128f423e7839a0058a9e932894e23c899a3458c1689aa2ca217a9066148a43604875e5d048f300596c65b295c205c968aa6a8cfe2c6875e3bba2ca4878d163c38c25217c636a4648473458ace18f88f11a6d09a65145575de9ddd12ec9b612b4403389a4ad07ac62a1878699012c4023d0804a12e8f9e24c81ea2dc85529d4870a1478fe24018dca42286ce31e888a642455307a8b7224c8b2a34585520b9a4925bd847e01384261f585565ed47d716f8c7a1f5872640f9dae37981811f5db620749b59155dbde6ef8cfa3fe45532dc850a3f88b62372908a64083fb074990907ac93230c85ca33f8846266a7521c28f5e14781ea07d85561f983fa42297465d3975221793962b443fb619975a62898920b6872a2c689621368b4e5f8923600185d6154855a3a9978a87c83fa9f8455726681ea05d81f63ed8a5e9d48cfe1728c322ca85564228a423b28c0e2c68de62b4a71a48c820e459a0321f589dd303c6ce67799b22588c7a7f3a886032993217598dd290d96a65c99762178de692c91d5155ccfe1728c0e0ca99f666e99e62c689621558b4e34e923264e9126175822e639484733f85ca24c8c3203382e69249b125bd847e2118d2e2908fda40f97f22b1985d3f6d8160749821290d866628989229097e134bd87e06097f62b1c6b62ba484733f85ca2118ac6a6292363a98d2e1b3903e9f887261c89c0934be98a48d8ea648c916617286a21eb86b20a89ce65de9d1d2b1c5ca0608b1a2d3922a48d91863a98ac61b38de683fa7e21c99c0d2b1c6a273f86b21eb48472118d2e1b38ac60748aea7274ac775a9d962b19c2134bdd7276a9d9a70a8a4334e8fd9211c1827628fde72840cf3458cfe172893230c8b5a21187e62908daea62921e40280ce422868f40f9745033e98a48b91de48790c63b28cfe17298665d6896e0b6872a8a680ce1a3813e68e81ea1568d2d402cb1e) (ReplayFast.packedGroup 6 0x52800d00dc03601e8efa2ca839a263899a01b8d1600181e23e789f63d081ba1e3809604d818e07d862605941bb00d807a3be8b2a0e6898e266806e345800607681e22538f9e27d8a9e1fe8c323d08e361b9812602582ca1e481ba06381f73af834e121832a30a84b248790c628f82da1c641bb3bea5823ea8e361b9812634589f60d3856615d81ba187863e1a782b60f681f61e9845507dcd1607d41bb0c0a5d27eb8ba22ec8cae3ab81ba37498de63598da80883490b2cd1604d8166063c32a3ee41670ca8c2a06341371808fa9025c07a3be8b2a0e6899a2638f9e00d8c323d088e6286406f3be87461cb852a65c8ad6660402380c8afa216802230d40370b9807a2ca800607180363be839a0c0833e0769fe60a3861e30c877298283da2958a5229180720788bc62a79b120098b4a345878a27d862a18d863e96092ae3ab8dbe99d8c9204d8ce20b2809601b87a6018e2d683ea2f687ba1a282b806210a406f1e9806e35ea1a501bcbf6059a0b2828a03a01ba065025cd160e880960fda15285d86522499b350fdcbf6059a036825a08a01ba0610e8e0da85ea0822ada2690b2c2e601e8b2a00180363be839a0c0863618a81da7f9828e0cf878a2f18d160b287a60b483f6135a0510b2c2e601e800607180363be8b2a0e681da7f98a466c48b4a30c87720c0a60a18f8a562a7862a3ab8c9233880722948026078828e0cf878a9608dbe04da67618d8bc634583da0b283a2115ccfe025e092862a0ea8aca2b6876805e2ff80950e8c00601e81c600d89f63be8b2a0e681da7f9828e0b98302083894e2f19b1230c8f4228686b212d42cb0c0863618a82d285e816682041c74ee81da93541033b3871902ac55a178407b3be845615080aa01dc0062ca8aa23e7a7d23f5878e0df96ba4a7823e17986fe3458a5229580a20c08afa0bb812601d807a17881c625288320e8852e00340770b2a6ae04085ea01d412718e845d01dc1268d18076821a27e137a17d117c45e3ab40ab115823e11593ba00180aa269887e03c8106046883e0098efa3e785421e5837e1e382932a8929e1bf8d162dc85ea295a8620a48ead02ac45608f85423be845605180aa1e4802610fcf9e1e58d722a88b2a00185e24a789f61bf8a5602894ea10f8afa0bb8906129886a0f5858e308a13601584f9163c07604091562e1800d10fcb2a0c0414735c8f9e2a88b2a001929e41989f61bf8a561e394ea3e7929e028823e00983022be82ee051890623b858e17a843e332458f009a79a166858e332a685180c5ca33fa27d150c4563be92a23e744571158efa1508ed23e78a9e2ca8b6e2538f4227da09e17286025ae95963719575180ca9e1e68b6d115c32a3be85423b48ebe3e78a9e2ca8b6e0018f4227da09e05c8cfe2c68a6e1158eee5aea7d248c8d16014812e35891661bea2d60a889e1150c5422ca800600a8efa3e7a7d235c883e3d089f62dc860230a84b248786823858a3d180c9f62ca8a9a2db894e9f481722c68929150cb2a001802a2a68b6e253a7d235c8f425a996ee5c08f5234c924a4778a1208e40ab1d18741027c0a202aa3bd00dcefa3e7402b0b9802a00da48500cce820e7830218aa84500ac2e6921802a00680320278db1148c682939437b21c8379147c6ca3da44b33af9a2a27a441f1ec8eca48a8ea90cfde5e0768ed90a4c63a0f9408f46c89c204b812292d80a2023425f0b6841d07dccfea47413b7888ebe0a4404b2c7977a18085222b2922a3bb401f614984e60e983e12c81f5001c25e30c8b2a00786aa0128f4200580063458c1604e8f962a7a4ca27d839a1fe894e26381f6150a8f6083863e207a9aa14782920cf8b1a3a08eee295922e3ab91de31c8da236d849e16991b5207de3a7879de2783881e77e451fa6a82922c68a6e3bb921e48c8556459851e31289e1155dd5e7518c065b39d490a4de220608292780451f26d8b1a29b8b4e48792321a0a54245989e223482fb77f848277a41f7614984e60e98366108d1260f413b01280163d0801e09780063058d162ca86aa2d289323e781f6150a8f62d8820e0be863614787725bd9f5e181813a58c85563c68eda0779e5d155ca728f782aa7f184c67e8451f30c8c8a316885e998923245984ba00e855678644bb662999e074999511fcb1e00e82da78684ba78241f730c8b5a357984a0b99f5e11f8c39001c01630c8b2a2668fb698f870a9d481f60e68a5e2a785a63d7851e3028c8a31680063b28cfe00e9992665998a9c68c7a0a99fcd1f3ceca26d8b1a3798eaa5859fea48c42c733f88f1097c01e012825e0b18f961aa87ce7d7958a2c096c129cc2aa7bf49eb4e38b1a06048475b1968a243921e1a0a29290496429ea9665150c0163058d16211425f097804a3d08b5a0b18f9602142c70978b2a007804a3d0839a3e782c69f4a4ca345801630586aa27d96ae56296b215081720be8ff90b1c94e5b196ca5ad96b23af829334c93ca243425f0978f960128f422a796ba35c8292))) (q (q (ReplayFast.packedGroup 6 0x5c968a212881223c89b60b6a54238d86e61c58f0a0c4889a17b8d1e05da7d22528d9604b415700380863e58f4202396ca5ac884657040fb2c68f45027ddfe9049cbd021c0623e7808e0038f422d696c205c80867d796661b08b65023c0060a68022018800e3d080160238f962a789f65ae82c65b2408f0038016018829a2ca80060308f422d28f9e03e8a8a096a7ae9cea3fa46c83ee27b809e18ea2e642aa0020238a4e3c788b616996c22a196ae16796b503ec00e5b0806200380060308f4235c80fa253814f5a296ae107817103ec0fa2a1806200380162ca8f425a2817233f87cd048ccfe3b940fb00380060a6802257040e715a999610e998901dc98e8cb4063003807677e806230c9de225b8a82001810a0058d167878d763058b161f2a32e078898e8a39e0e22788163bf8d8214f407700380063d0806230c8fb69d4899a1c2801a2a780721f48c322ca839a7789e1e78c8c5a783881631e89b67d78b3e2199cd1018c00e5b140232ca8d7200a400f008807630c800e2ca80063d0810a0188f962a787fa0e68fb625381e22638d1603980fa048906608f878e0dfa7fe18093f5048d8325ef8c1262140fb2a78fb60428c320718cc260c8c125ef40e7630956e08fa7fd018c00601d810a0088c323d08b5a24c8f9e0188d1635d807a0398dae3f887e614285caa62921e40280fa422819a98a98a103ec68e5d640e701d802224c8f9e018807a001810a3d096f67d7818e5e497b62dc804e1f5407b3dc98b9018cf9e24c800601d810a0088c322ca80c23d08b4a3ed899a1c281220068f5e28a8a3628e8a5e01c823218a8636187863e30d868608881ee0558bae973a34608080623f88cfe01e908a61998925e28c827f3407b07d9759018d75e42298b9008c07630c800e2ca80062d2832a06e80223e58a9e0e68fb626381da078894e27d8d1601480622f099da3498fc5018cd1627d829a0b987727f983029828a46295828e083862a18d863e0f68eae99d8c9233890de33e83e21ac8061008c14e06e832a0a6807630c80063d0810a08a850a3458d7601e86ce039862a18fa2d68be816e379818266c8022642407b35d91621ba85ca01e81e28a340e706e822a34580760ca814e001850a30c8b2a0c0a84a0bb82ea0ac81e226380260ae80e603ea5d29ab89ca4ca42bba4aa34632ea2a10acc6ce00180760428c3208a8d7606e8d160ca814e1428f9e0a68f424568a3a0aca0ae8b5a2e2235816e39c99010acc62e18586262da82b21c180e603e84624cda6ae2ba834e64242b31b78cb68d18cba8a88c2e07585de1ef854908ac00601d810a05381ba0ca829a30c8b2a2d28fb6266870a0068a2a28d8a3a01c823218a8636187863e30d868605581ee0888bae9738cb632e8202889a0aa86781f61319161088c80a23e41f732d8cba889a2ee82aa19e37984c664241efa11a652366410b30c8b2a042414f3e7800601d833e3c69f5e5bd82e60a68b2a06381220538d16013842607881da0c0862a18d85be0e841bb0ca807630c800e2ca80060308f4206e8f962a79e7a0e69a163ed8a82253898e07682e60cf9eae0c09eca7f9871e0838816098828e74f86b20ac87f64038e5e44f90ea442922506ec32a0a6807630c80060308f423e7823a0639a0e66f937a17286ce2a18c7a213899a9d48f5e00699ea18a86362589fce82984de866418f3e780762ca80062d282e60cf81225bd8f1a345816705381e207683027f9863629184c1053db1200982e62ca915a3a88a3a28b814e0ae839d04dcc322fb8e726ef4023172903d006e0320088afa0068c35048c0766c480261dc82e630c8006266a0323a88f36982862a075a931042ca8a096a752215407701d8f96002810a3f9810a01d800a3e58e8e01d800a0428ed21b38a8601d810a0028cb23e58b2a00180c23d0a09e40585ca33f8eca04d95caa62903e48b923657191de3a98a9a9f88b6e1c787221c9894e33195b63838a1204895ad04dcd725718d3e7f3846e5738c4205c41233f38d1ea3b409f46c81ee0278121042cb2a0018076002802a2a68b6e2538d7220f9f5e0b98f960308f428de8b7205c813633f810a5688ac6560410b2c68cfe17290262d3922e48d91de3a98db61a98c7e1b3a7e22ba85ce49d95ea04282f104dc5ca56996825a997265bb8a6e09a86b238987229f88b7a43890e643a90b226e8e5e19b82220ac40a3935a1de26980a20709a5a1e240a309d89a67ed9b8208a40770018f9e04d93ba4a8906608f80764a7837e1e380260288166269883e046810621f8291059cf9e04d92a201d8026419878e0df823e051843d04dc1363e7800e0018f423f48b2a0e689f62a7802a20f8d7221f8b7233f95aa5aa96f219886b23b282a25a188de3748d0a05c4137003972d025dbfa037991901ed9ba67486ea25b8d028cb406f65f99ba67989d6674403766f99ea67585ca292400f3be807a1fe8b2a0018f9e0e681e22668d1600d80f608f86fe9ff8bae2ef835a0d584f6) (ReplayFast.packedGroup 6 0x3458b2a0019b8a00ca58645c9f9a6c1817225381063a395a2574802a3df902d041cf76379a35e18ba2fe0d286ce56340f35b18b2a00c9b060019f9a6e28b5a5c995a63fd8f8a57795d23d840b30e3a1d9028c78235b867a8d8409f00c8022001a5866e28b2a6c1809e0c180a202c80f277d8f6e21740f30c180de61f8f7e04d40b37a9908a77e40a36e296b20c18cb1027c0062caa36228e80326c19f9a45c9b8a9618022027898e00980a202c99d25d2990265b998e3dd8e7102cd17226380262caa36228e9f621e0831603593d20e740a3544839e675409f001803200896ee5ac8b2a8d88a5e28e9b06961818257295d27d887821c7808758796ea59b96463798f7601dc5ae2de407338991fd01be52e47185f9018daa21ae9cd1012cf4a2434033001858200c403722789523b7403300c80220018b5a6e280360128c3296aa5860188caa02740630188ae6782999e77d9d560979e19018cf1201b832a61f982a624825e628404b001802200d9b8a3a396c100dcb2a6e28b4a45c98fa0b9894e28e8a8a2a6860a7d89fe601f803601280d64f9839d012c2e644596ea36795a258b817200a96d634187ca012829e80340375c980d608e403300c800600da5860019b8a0088b5a0188c323db803a2fa829605540630019b8a0088b5a01c8d9e01d8d5900dc03200880066e2823a00d8ed201c403796a808630c8b5a00e854600d9a1500cc00696180a20018b4a2ca98fa0b9860a28d8a3a00c98fa28e9f621c79b8a05c807236786f201895a9028c0a202c80873e2808502cc0220018b4a2ca98fa0b9823a28e8a5e2a6860a7d89fe601f80d602c972d035d8fa28e9fe645c8b2a0778d16272839d02cc71e5b1802a3b885a611d40a30019b89008c0062c99ef6008409f78d8f4a78c40873db8f5678e4023001a5a22c9800648880225b0958a5b18b2600186320058b76961894e33f96ae31e8f6e5a28eca05c814e11b82a69c640735b096ca36780721a6a5863cc407363e82e628e8a8a0c6871e3cc40232c9800648880225688abe00895a25698f760018632563917263e82e628e8a8a0c6958605c871e3b28c7a1bc846e56a86b602c9581008c02201c8ed23dd8e8d01cc0223b4800618c8e8e00188ea1b380de4058d3e22240230088f7e3e29725008c07200198fa28e82e60c687821c78a8a05c8a5e45c80b20088632021809e40d962d027c6ce3799036161960a16f8b79021d7263d9823901cc072001a58601dc1720ca8e8a5764073001917263e8a8a25f894e0088bd63ba81722c6892a5ca80631b3857d007d6da5b586f25b7400f0ee8c9d002c77a0354007001800e01c8076018801e4ee81e202180f60028aa208f929e1bf80163458a560498149021c07601c8006003806224b801f30c8b2a3d080863e5839a263801d021cc3260d983a3d08b5a357984a0cf9b121c7983e20580865bd984e11197c9021db1260f8f426148e1e4204077018800e01d8072021809e2018f9d027c0864ee8aa201c800e2ca8f422d2809e03c80a23f580163058849028c9a60b983d218280a103cc006003807202193ba027811a0418b2a9f4887e4a8802603c883e419823e1e3830a0a441037e2a4e673340e77879de2783882677e409f24c8085023c0e66634087018800e5624073018800e2ca8f4201ca63e3ed870a4b88a3a2a7839e3024073018800e01c8077002958901cc0720c1800e0188f9e2a796ba009958a419823e051830a1e3843d01cc062003800601d800a01c4077008974101cc00e0018f9e57092a200840633d0800e01c808e3e5808602783062178c3200e9dde25b80622f980060428d163228d76786847e1f28075027c0720238f960218c32018800e0018f42042809e12e885d027c08e01c8d1600380160218b2a0018b4a0b9833e5bd8f1a05940730238f960218c32018800e0018f429d4899a1c2801a01c8c36226809e00e9e1a26d8b1a2d183060058c8a3b282da9668b4d027c0862668c329d480061c2801a01c8c3622b8af62ca86861878fb628e8a3628a808e3e580620038b4a08c862a18d863e088832607b8bae3cda5ce6678c4607d408f3e789f602180622ca839a2638006078894e0238c320038f4203e8d760278016345a9aa0c18c163bb921e48c90c61a0855644e82da0be813a26d84ae7849dd237081021f28416121a211027c06202380fa0218b2a0e6898e30c800e3d08016a6a8c163bb921e44f809e66399a666491ce662409f3d08062003a9aa0218b2a0e6898e253808e03e80163058eee48785561a090c6345800607681e23e78a9e1fe8c322d682e60cf87727f983021c78262295828e0a082b601c862a18d863e027878a0d38eae0b4a5820d084869ab84a2938902a1c6870e36e90a60b78352939865a7889de62899e11055cae6067999d023c0862ca899a0e640870238006021825a9ce837a2744087018800e0238016305829a2ca80063d080863e5a9aa03e8eee487901e4318682055830609996ca)) (q (ReplayFast.packedGroup 6 0x2c48de604f92322f791662d789de067831e066816d067c9764d4419b29d8b1248c8bde2d7894e48d8ea603d80e20379a220c7a6ce066964ea3599ad066d92e636872607f413f6ad8dda4d0831e65b408f01c80de0168032041800602395be0728eca1ad8e2647f8cee229a821023c072037805a00c81060018fd6391827e1b895e603ca8462aa8672a0895be56d95c62c1872659392365728ea607f8cca56b40730168a762c48032041813e206803a634807248c922a2f791664618b5e253808e651a466374909615a408f4d2823e3f586e25798aaa0af801a023413f0168032041813e05ec17a063c23e05c92824a18b322a59096051862e09e82be46c8dd505ed5c237989b608f8a762c48b3a5a296664a092863b288620b68e2609b8cee1fc923245d8fc21aa86be2f791660af95ee2d789de0468cca21088ca773413f0168032041800657980f2570810a3798171042cb12590968a1d588620b684cd033d196461919215b8de66ada99e6504073659a98a21880ce663405b00c8106001805a09d9f6208f80b67d7871e042814604f881a806a962348977e01c9caa2e29da504fc00604f969d051cb32296413f05c8eca0018a6a3798b1a7c4922a461a99e59e410b09d823e00194b252e80d6732810a206a01a203824a6a69dda77c9e161afa8c9042c0065af405b00c8106001823e04f805a037997a64d8726042881a63881fe43890e6431856e589a98a0b5a032673410b001810904fc00600c810601680de4da936665e813e20698e21b285c203c99561c88e261eb869643999f215b882ea6299cd04fc006041810b01680de57540f308fa6bd016c006666800600e96bd00cc10603c80320b9810a2c48a760169f5e04f8b820cd97c65fa85ae1cc8b7a1eb8dd237990f26088bde09691ea2d7a032605896a606413f00c810603c810a0169f5e0b9833604f89360b981465f697fe1c985ae38984fd051ceca379a76647f820e389a0325f097f61c9a97504fc3363b282e61ad87a65f0848a04f89365ff413f29d8b12379a7667c4820e48c922e80c8bde459907a5fd8b5e46f8d0623584e5016c10a00c82e603c81065bd878201680267d7813e0cd958504fc33649695821ad8e2647f8f39042c0320b980f204180060429f5e04f98267099caa2a185ae2e48b7a3798936769413f0019f5e31582e624d80733b280721c985ae1eb90e243990c615b813e04ecac22d340730019c7a01c9c11042c03200196f65a780321e080f20019f5e31582e601680265bd92a659e8256389869605c403303c8106042803204e8a762c480de0cd87e6a1f8cfe034814a19f974a5d397463958c1a25e413b00c810a03c810604e83361f9413b29d80de0cd80d2052807900cc0f2041800600c80de65e975664d8eca1b3872616b848a1eb90e243990c615b871aa628ad20b599ce67c825a80c403303c800603797561b3997a3b281063eb85ca33f814604e99561c88aea9f8a87667c90ea374918647a803104ee5661dea8fa0088afe34799e280c813a67341470838cd104ee98a256922e4778a1103cc10600180f2051813a0b99f5e05ea032083825a18a819a3eb8156063419b6049c9a7538e261b0a481063ceca9d99c3e6109cc612286c288c417b04e9f5e0b9814603c8a7604180063eb8d163058156893817a6049c9a1b08aea8bf9d4e18a921505ec48a0349c35055e6020c58a5638e413b051813a03c8106322815629d8b1200e992633f814a16c999219f88aa2608e566628167306a51d055ca7600e80d2663414f40e8045051c13a03c8a7604196f632281464e0803a664814b2c48ff2259a569051d6f629d803a663964ea62998a48c817e2f7a8d6664413b03c8106042968a04e8b360b99f5e562966638986c247fa47205c413b5a28eca7d7958a59996b238986c2341964e2ba8cee5ab8172374a92104dd68a29d80d25ac40f30418006754813600e80f266641370019d5204181fa03cc2e67d79cca1f08e2647f80f1042c00607e41070018df103cc93678540d73748de64259e15033cdd22cb8569028c2a288a409f1d5962501ed74a4e0974d00ccbd2655402b1229c11008cd56364400700c8022001809e00aa5861608d1601e823a45480162dc80a26f78cfa1e88551028cb7208ea58603783fa2dc915208e85829619b8a57480a201387d6109407b001a5aa9698582961803200880d6033807a7869dde6679e0a78c9d5600d847d01ec0ce001802200c80d645c8d161609b8a01e8d063df85ca042855101ecef601e40cf001802200c80d645c894e63e8a5e96aa5a6160a5862d680ce30581067878b8e7789e0e2c586d1033c0060088032035917234598fa297a5a61609b8a03c8d063dd80ce172810b078a2b903cc07a1b3908a1728f8a21340d796a802663e8a3a0288316035402b2ca8006027803200a823a9619b062dc8172074962d00acb2a027803200180f200aa5867e69b0605c96ae07496c1041c4ba3db817900ac0f23418022) (ReplayFast.packedGroup 6 0x2f780a6066848a14c838e236a8d66b6419b6948e1a71540a773a9d122649d01004d98263a993e1c9848a1b281fe43890c61c385ee0048b7e657401363a8e4609f86e21a78e9e0af8012029a66666f84aa321a225039c12a03380b6016803200195565569c8a20685ae76e9aea1c9848a039827602fa4d6203a89ea269d2e05d9e9e79b9ebe0e38532350899104ac0ce02d805a00c80064fc812a29d8f8e102881a66080f263a995e1c88b7d04ad3f200180e76818df210240cf016803203980ce04a85ae0cd97e504ac03201680ce04a813b0cd982d04ac03201680b603980ce04a9f5e3e38a760cd97e6602872612286b62de87ae37490ea43c91862f78bca31c805a00c80b603980ce04a9f5e60286b60b98f8e29d80063eb8156089a5ee18aa03262040cf039805a00c800662c9c8a2a186ce16b9dba1c9848a0ca9a067d79d2e04187ae2de90e243a8dd242c91861008bca0e38c726ba8fae05580ce08940e702d805a00c80e65bd812b3e3803a0cd975d039c0b601680325bd80e502dc05a00c800604e80b69ef812a3e3a82609d83165a9965a12280ad02dc13a02d812a00ca826016416f1df828e0ff83220e286d904ec032569812a0cd805904ac032001971d039c00662c80770ca9a05016c0320019e2a53294d201d82e601680e608f8276935a812203a89e984a89a05d9aa277e9de2787a39a78340e700c807601696f67d79cd261386c204180327569c4a12280063eb815688c85b206380cf18aa22284684620a79fc902bcfae0334087030817680c80e501dc032001805a37c8c5901cc0069ae405b5b18033001803201d805a0b980ae08f8276935814605d807276d9daa3e096a2806a032a269d727629d9a25a8d0626487ca3fa914101cc07602ba1de1c7a4d605d80b609d831608f9f5e0b9805a00c80060218772206a01a80ca89a0f1812a04e86d610b816e122819a1ab838e01c87ad066dce65939cfd063cfae177a22105bdc625939c5104edd2a2719c866b985de010412b3e096023638b9e2f38dfa74a89c60e3804225481de870408701d80ae02d82760c5a4d608f9f5e0b9805a00c8f7e04a967e595848a021a7fa5b5964e80c96e904ac0065c640cf178a22102bc05a00c800602b9db60cd982902bc0767d7805a00c80ae5bd877204180ce0cd97e212285ae60186a20018fae0558cfe3fca24e487923621a90c63a983d61c383b61eb40cf1a8800674a98ae72186b216b87ae43890e6431856e04e962502bc05a00c80065c68336568405b01d80320019e2652f94c275580ae0338276a27880e935a89a7779df605d9e0a341805a59340cf01d803202b9d560019e266128a7a04180ce48c8bde2c4814a03490527829df64129ddd033dd560018ff2789405b0018e662279e262559d563b28b127778992450912e15b88e20168ef102bc0325b0408702b842d01dc03200180760218f828dc83328da997e206842e170812a11980ce08f93724db8fd61b88aaa0af99ba03880f6593831e674412b021803201da372001a36a206842e170833265f8f8203c8346033d95a1ab87ae439808f15b8ff1021c0762c48032001999e75582da041a36a8dd808620d9c45021d4be2c48ff248c8bde4149dde418817e7868922782407700c80067899db6554954e680872a0b681068daa3762069ae6170807674a86ae1eb90e615ba98a7a6882e1d69ecd01dc23e553955203c86e272182bea2980e203d831e7a6407316d8531016c7c620e8dd21459e1900cc10600c805a29d807209d9f62051823e0b980b67d7871e01d881a806a89a80c808602381820339ca67089a7a75a812a07f40cf593a98a794a8de48c408f29d8de602380ce37681ae48ca8de75940cf7289a761708b79023cde629d8b122b4923248a8bde4618b5ea67808e593a8d6737408f736895e73c40870218de623f816e77540872c480060218862495408729d923248a8bde4618b5e7fb8e769199cbd01dc07200c82767d8871e7d780b6051805a29d810602381723798086598807658f40873798a762c48ad248c922a48d8bde4618ea62d7a99e49e963a49d81fe57aa7fa332a8ae021408f023818d02bc0ae1768041023d68a09d9fe608f82e602d808e48c91668cc8a762c48de6277806a2f78b5e48790c67d8807e033a7fa48340cf09d9f621c782e608f85da80c83060a680060338d4e122870e04fc21a400902a0ce40cf379823e2aa850218b8626345a171023cde62c488623b98d0680c9d4501cc05a29d8b1200c810608f8072037808e206813e033819a2d3881a336823e48a92364618ea60679096374862ea678e6e94298ca3219949067d952637872231d419b4d0933e5b89975033c0de3368a762c48de60338b5e253819a48a9186a678e6e31f98c9066dab63768ee665b8cf62b8a03104fc032023881a01c80de08f805a04180063f58e46082827e1b895e6a118a322aa82be03880f603c813e65d936266c831e05bd64e060413f03d80e20378a76)))) (q (q (q (ReplayFast.packedGroup 6 0x7858b1a00085fa3ac8dd237f8e06028999a4549d520b6874e00386420e59c41003c00e1e740a3001805a0049e261be806a3d0800217e863a18f915252c86fa17e8e0652e89fa7109d52122984678a81ae33fa60214380a2845400301680060049e2601a8f4238c94ba52c8c923268c4e36285d200091522318786157835e1908dfe373861a0d34003001805a0049e2601a8f4232694b252e8c921748d8a32886fa0dd9e2a2d489fa7549c420b99152231a60233f848a00080e635f87fe88f405b016806a047cf7a756405b01a800601680873dea6b9016c06a926806a0168006067863e18e8e0637f8dd20b991523d086fa0dd8e320b08c663de94d227e811e12281c63ac83ce06b8a3a98088c21439fe680c824202181b9071d4d22d48c723248ca29388d8a1749de23518ce678380020a180e677e41bb305a8f506bc6fa38c8eb228e89fa174879e393886a2b7834e0e785e1067c2e64548f421be83762d4800617e9fc22f882c23198c923268a2a3de94d277889fa36285d2047a602231848a0399dfa1ff8c161f2a23d039cb3627c8cdd016c05a01ac06a00480067899e2a6119cca1be89f60059d527858eca29b8b1a0678dd218e8862487923248b90c6459907a27989de085821206b80e6666874e0b6871a07e82a212185d62c841af431907e005800652b94b60f69c421d2848a589870e0b885f633f85b21388c0213c90323ec83922e58535067c00678a801278989f67858b1a26d9d523b280161be94ba52c8b4e487901e431819e666874e0b6a5427be87161c684da226817607e85ee1219c422da85d606b8ba20e087620eb864697482fe08c815a05341af1758e3219085960ec8d8a2f68cf23458b36079a5d21138a2e3ab419f0019e2a0049e2627d9e162c680167548b4e48b907a48c916648790c633f8e321bea48e6118a6e52e94b22d480e6710874a16c848a1c384e217b8366191820e2788d7e03c96bd039c0065bd96bd01ac06a756806a604806a00580320398dd218f819e0b9813d067ca7a2c4812248c8bde2d7905297b896675081ba5a240e72c48e321bea48e750897633f9052464919a15b91de3bb8eba0399c1e16ca6c636d8d1e34e8c723cf9d4a3ab878628ea89a5a240e7039813f0cb9965039d6f65a2406b00580321be800627d806a734984e78780e604f8dd218fa6ba5b182e680c9dfa06b9de20458c0d04fdc4a1d2801612289f67878b0a29e94ca5348e321be8b529239de241485b246391920cb90c641da3a2668870e17b96c603c8c1677e84e290b911d03cc7720b98b3680c820e08c839e278814e28e8a461f188b20158691039c0069ae96f65b1406b005803227d8b123b280e606797ca5fb98423fc848a1d28a6248792324318bde459871a1c38b5e0b680f23749856277806a04f419f00580322c48a7a0678dd237f863e21892322f7832e2d7894e29e80d2052819a2a981c603181ba0b99991071d2864a096b215396b506ee0320319de9067ce321be8016923819b29e8b123fc92322f7832e2d7905248390b63ad998aa268a5208140e72c489f603992e26108a623fc92322f78b5e03c8dfe3818642041c0d2052983a562920260f40f338c86fa923897660d40e70018a7a0cb80ba07e80bf034814a663938266440bb38c96f6019814a5ad40132d48006394801202f80f20399152041819a0678e461b8827e43e823aa5881326d986ca1c987ae439856e2b49bda2708a9602e9095067c19a0418e5200480e645480f202f800634890fa08e9b42a5881322e48e261eb838e6d9869643890ea6f690b246190962838cd5066c106394801203c8006063c81a58a412b1df828e0f083fd041ce5200480e603c800604197b20ca9f5e02d4107039800603c8c5639480125ec823a6d08e266d986960ca9bda8de80b503cc0be3948012005915208e80de2c480f204a98f663b95b20418726206886204c92363a981fd04ad1527d78276051812a58396123ff817104ac276051a1de1c7a4d60b9823e2c4915229d800620680ce80c81a604c84222d79192469856e3a981fe6c08ad26c540f30cd80de39497325e69f5e0139796389869654140cf806862a22340bf394801203380be08e40cf394801203c878200180ce068a1de81197b103cc0e61e08e5200480060cd80ce068a1de55e40e7394801200540cf1e08c6a0c88afe295a98d02fc032001805a02980be2c48a7603380e663d8106218922a461a99e03c98f1041cdd2379909664240e700c80a60cc80bd033c03202980be037a6a502fc0de02dc00664340a700c8015016d15200cc00600c801278c9dc201680a65bd9c9216b848a04180b620682760c5818d02dc0067b7833662e40a700480320019ede78c8332683405b00480325c9401300c805a02d80ce04a80e629d8f8e08f881a102801209d80be935a1de0b9a01aa269a6a05d871e80c819a1eb80a643a9cb26a18a0675d419b17085ae69440a769a8f8e29d87ae43890ea43c907e44f9186) (ReplayFast.packedGroup 6 0x93281264a78a52093805600180ba3ab80be37f86423cf80a236240bb1bd8e322ab94ea005823e2068056324844e36280e602e85d206d8e8626a8ec23458c1684f8171039c01638c8f3e3138d562318e8626a8ec2305a1fa8b8a31684f865e73140bf0008aae38c86f63ab866a3c6805602e823e02f890a0ec8c6e29487a902fc23e93785e60918cca0118d1622f84a233c40bb38c8f2639f864102ccc627ff8f3e21a9da20f940a32ab83b231b8472294844101cc0024a880a5018cef2008cf42132400b5d38f7a052400300180627548006018800a0049e261b994ba52c9e2a000802266682da01c9c4216e875627d80161779e1633f808607e848a2c690ce136907a3d084e6138899e103886a3068e1101cc0060188022666984652e9e2a0049e26002800203689f678589b62c68a6e0249a9a00585c678a8cfe6119dda02880ca32080ba02c8f4236440630029f5e01c800200280167d7803227d80be613977692698425d08b1233f85c629882da525814a018983660f958a1d5817e5f240bf000800a0059f5e082800629ea6ba07e832e4d1934a3de80d2052819a02f998e66485de8e280fe06440932a9809223740db1b9877a0d88e0618883be00d40931b9877a0d88c9632380371b9809224f4023002800204a400b0008006029800a61180220019cca6669d521d380166a69e2a33f85c600d878671085de89f848aa38a20d00dc01600185c627d9e1675486ba5af9e2a2c689b609a94ba52c80362a9817e78180523d080da1e78d52352890a15c9fc2325861624640db32391c218b8571014cb4e487922e407a5424779efa24489169b1403700585c678a8cfe7858a6e2c689b638c9dda0328c8202c8f4202e8e6a1e780522bd8afe1568036781938225289423458d7e28c81e221ba00902ecc823478d56781822e258a4364768da9014de2a0059e1626d8b1a29b85c677680ca32080b23d08cfe1e78af62bf8036781938206a8d1635f89428a380527f5403732080ca25880361fda14a77c40b333f8b4e7f3921e48b9e0695091de35581aa226819636d4023001800a7548002001800a78a801633f80225af40a317a9a9a00585c678a8cfe6119dda0328c8204b9fd67f4886a2e140236a680161719cca5bd87721779c4236183c6876848aa388041003c00e842400b02989f600580225fb98126108a6200297420b6874e018d84e2c4a49a034814a136983a562983e4e097c9002c0a627d80226108a6260480025dd80166138b129268cfe17180d2052949660e800a5624023008813e001a6ba00580623de8a7a005832e034814a66395c26648b3602f897a306a515018cf7a0664023029800200580060088f4269c8e5a0478f7a5b196f61dc9c4a17781560f183f1008c01600880626a89cd275685c65b196f61dc9c4a17783c60e3874a122a1ca873a1e201086263c9a8e201f8027141a151008ca7a0058022726819a034814a72f966602e9cc226585de972402329e8016028802200980b22c482e60058b523fc8cfe171923202e8bde1778b5e8ae9f5225391a23458b3622140b30348069028cb120059a6e515945a33f85c61ae94967508aa65a296f61dc803e70785de0f18d1602c403f2cd82e62d496f6265839e12f8a4629494ce221402729e80220348a7a005802605296b202e9dea177898a97240270058a7a0b98b3602e85de00f814a5ad8996009403f22a897a3c58f2600f40272cd80265ad949e07c80fe062a01e0e7406b6a3814a57b904a6a440230668015003c62a872400b60d904a60f400300086de001800a029802201a9e1678a8b1a0279c42003999a0059d520b687560e584da374a3b5027c6de3918fa21de80a1021c2da027406b001800e021800e01a807304f981101ac016000800a029802201a984e6108ff22c48a6248c814a2f7958a60f9052031983501ac0a6003806a01c40a347d8a3a1888ead01aca7a005800607e832e066814a0319991008ce0a2a488dd003df5e000400b0008012001800e3d0802278994b252e98467548c923288c9a1748d8a776800a0288092710999a38082661239e05008c002003800601a8c9232680a2021400b002802200940a33198f42398814101ac592003c0021b78012001806a7899e2a52c94ba3248c9a362800e66689f60059d5278582da2c6809224f8836710409337f8e3d01acc720008006003806a3288c9a03980da005809200280a1039d2e20cb9345036c00e01a8e863268ca23248c7200086de00180160248d8a38f893e028c0da028984e5d097ca2c488cd036dd5a7079d422c48cfe1da40a3066a6b9024d2e6516819a534406b004805b001a369003c0021b78e461df828e8c088f611281ea0248362188860e003934e05087da3b580a60dc8c9a93880da1ee94aa0698aba0fa400f00086de8c0860e0ff877e0d8828e0248e462d480063eb8ca23268e925d98d8a938a1e635190fe2bca491000c05a01a8f4200480067899e2a52c94ba73286fa38c8376)) (q (ReplayFast.packedGroup 6 0x26832a07e80b667c98e233f8b1a1b18eee48c922e48d91264778ea61eb872664d80da02499b6320822e36d99e225b9382673402f0f680063df8072192809a0ca80b64d999f21728cfe00d8a6e2c699362d3872612284da487923248b807a0b790c6459907a1eb870e13984e20a8805e2798dee00b9059026c0069b740733df80069a8832a67c99562c687221ac873d00cceca004800a000800600c89f64a897b26278cfe2c68f7e3bb921e48d907e4318ea602680725f7409b3df80065ec85ca4c093060b9872612287ae05b870e600865214c853605d8d1e34e9fe66238a520a28282021c1b22528ada0534073004800600c800a4a896f656740330008f7e00c82e600489f60028002001a3467d780665bd877217780720f1808633f807a22587ad021e34600190fa6d081321ac87660e390e6003856e0839a2e80c9bb900cc0023df9f5e00486fa27d8eca38c800a0008b5200180665bda97a01c803233f807a1eb86b20ab82a25109446746a45e2c68dd22d3a48e48c9ce2459977a03c9cf901ececa00190e243990c615b8eee2b08b1a5899c7900cc006000800a7d7801227d80665bd8072a5e9b421ac87ae439a3a215b9a2e00c40731c8872670440673b28006811967a008817233f87221ac8b1a82e8eed00cc01227d8e320028b5200193de4f89bda6ee803229b80632c680f100cc00658a40231729629006cc820328431004c00a004800600c9be9002c022000800a00680570cc9981006c0023e4800a008801a27d80020cc8336a0999fa5d7881a2c28aae1bf823e3f598ea942995e1d999be38890f1002c02200680022c48f8200283320cd98f65cf85ca56f8cfe1bf823e206a50a633949665a400b0008f82008801a27d83360cc80420028aae1bfa4ca3f5804708f8f822c48ff248c92362f78ea64148046015876656ea50a652405756ba50a6354047206811a571400b2c4800607e97523fc8a6248c80d2002814a2f7974a26088aa01e90522cd89020599745010c9f64ca97324cb990a56c823e4a7a4ca298827a03d80d20c7990100dc09e3248c9a362803500fc2e61a2814d008c02208e801a4a88e320008b5217283367d7931a60b95a660296f61dc97e612280465e385de0f1838e00f8041011d2a227d98a62c28a625698f922ce8046414a6ca61a89660319895011c23a122872227d98a626d95a64c4930e4c585ca0c1918e4649196469907e43190768e88ea61c380f21eb85f2195865a1948c2a620911214d85321398162057809a34e836a061403f980a6aa009e8e215e8025008df5e00083363e08b1200692a227d8e322d48046008805633f80625fa97c656192da4b7877201985de0f197721ab838e525a1ca878a1da6058e9a00f8d15019d2a227d98222c4806646490529b2981625980c660740671be92a227d982229892de4b68b1238c8b5244ba3a215b80f23b9981a37489722f884364e640633e08b124a889f62ce8b4e48c92362f78ea641480661eb8062560817255f89b6298814a0348085018d2a20198b123e08b4e48c8bde41492363a9921e431907e27d8b3a0188a6205280d215889b62d392363a987ae48c916648e808601c9769021cb4e48b907a48790c641f923233f848a13684e6138870e0b8805e195865a194816a3f0853614c8fee02687b501ccb0e4b380f25f440671c887265f040635ff97da6178722122923a1eb870e5e08652031853634e9889015c3360b992a227d8b524b197ae5e692ca55e8a6203487725e98b3680c839e18f862a08c82522919a4605381be91b40470cd8f825bd806655e817256195962988149008c336a1f401b000801200c9152006823a2c4913658ba4d605d82764f993eaa26880e0339bce6ef89ce6e9401b00080320049321000c002006827e005929e00c401b01c800200480060069e2678a94b252e9cca66686fe38c823e27d80167549e163b282da1d389b62c6806248790c695080861c59c4217b80564a7a4ca1918a5209e8dfe38186422809e0622796be77c80f60c7401b011800202986fe38c823e27d801600694d25329aa278785c62c280a24a7a4ca5b1827a030a50a03d831e7788c1677e8c82525802242e40a325d96c69429de1006c0020298e321bf804601c80563de86fe08f89f6005929e294a4ca2c48e322ab80a23ab8dd204892322f7916641480b29b291be25387c62208eb6524801902cddd69428171028c01633f86fe08f89f6028a4ca1798b1202c8dd237f8e063a1812248c8bde41480be02e87860428c4e2ee84f502fd48e942928102ec642a12879d02cc87a19186122e98bb630784f617a821e05ca1228a389da8ad40a32c498d233f85c6525998a94295c1011c002001804620696bd018ceca33f80622d340572ab863604982bd011c0022069282000881a4a180021bd80a638c8aae01ca4ca0498016206805601187860b385e202c8e323248d8a3cf88c698083e5011c0020298aae179823e9378246011881a9fe920e1bd8e32) (ReplayFast.packedGroup 6 0x1ac72e011833601a82760518e82299967d01ae55e5e5802668740471cb8b123b2833638aa41212496d2490856e3fc9a2e04c8012206a7fa58640135ed957a5e897a64b186f203a97ad003c00e00483360cc991a5d8801b1bf8046932401327d92a20cd98aa5ef95aa2988e82034814a29498860819899003c00e0df80963fc85ca48d83323a99a121eb86b6658400f2c4800e51394526d39d3a33f85ca19f833673b9686a27980d003c00e09d81463a0972a95d8b4205c400f0cd872262f97be1ad8e2617284fd002c00200280062bb9d5e3af800e2c49c9a0058cfe4e3921e1a085fe659400f7579c9a2c4801633f938e4878682116a4e61c79c1e96b9689002c00e00080063e98aee002878e0c2801a0058b120048ff233f86fe48792328c986822f78d166b58d0e90492fa4148cce730897a72e401b53594da669832e614891e7888a620349dfe5b285e62cd823e93283020bb9a21002c0060008aee00389f64a8801600280133fc921e1a0a4128a488027018a7a004400b78898520028a62066a5ee05296ca77f904a784400f006800e000800637d9966755803a0cb817a561401b00380020018df60c280160068102009c08e490401b78d8f5a669400f00380020018df62c480167579d56a6a9c9a33f8e2a29d938e48792321a08bde27f845a3c090522d79d4a7078d1e750894e8e1400f000800637d800e005801a5fb9cd63fca1de487871e1a08101006c0160098ff2487922a1a091869049e360069aa5009c00a2c48ff2414921e1a0a412614a7fa779401b29d8d29003c0020018df629e800e005801a6959cd6733942e06680d21818e1e47f9cbe59980ea731401b0058a7a06680d23fc806a487922a1a091869048d2a78d400f000800637d8f9a005800e1e2801a7359c061498ff1006c0160b98a7a2c4800a2d7894e0bd831a9028a3a2949c467139642955819a04588a1003c01629e80020018df6003801306680d20529cbe5998fbe730400f0058a7a000800637d8b120028b5e003920e5b296c21d48f3227b8135003ca7a2c48b5e2538511002c08e4644003002800e001801200698b29d5800a003800600698b274b8002008c0226ba4003000800a0038006004801a62c8e321ab971e08f86fe2ab89f67b4955a555a50a4a7a4ca79b827a03d94ea0c781527a78d161f2a2d5008c81a5c7401b0038006002800201d9f5e0038006002800208e85ca76e801238c9d2e1ac801a722848a0089aea177838e009838699aa69a392a1b67ee841a8854027872a1be189a60200940230038006002971e00486fa0038006002800208e9dba74b801a722848a1ac87720088be20458ca218f863a11e84061044023001800a00387720b9801227d955a5558e322d480222cda0320e7863e08c825228e8a463ab814e6ae83aa7e0402379b9ed20549e9e34587ca88a80828b5401b002800e00196f65c7400f000800a0088012001800e006982665e803700da75672a403700c8cfe3df823e00189f6769947a51c87364a7a4ca5a7827a043811203d9a7e75b831e48e9d8602490e5006c00e000800a00880060ca9979003c022004800a001800e4a89825003df5e008800a0018036709801227d9da62c68a6e000803233f85ca3df947651b9caa09a86b22e4a8761eb8dde37b90e243990ea42ca3a215b905e3bb8ec60269a7e177838e006866619d9d6e38b8aa631790ae126800e278a69a99a83ca1f18829026c002002802200c80061728f7e1ac80362e487ae439a3a233fa876374801227d9da62c68a6e51e947238c8b521bea48e75b969e03c9d86024c96e1f28fe900dc006008800a5bd969d00cc0066d9402f6f6848a71e4023004800a000803200b89f63b280063df80228d180361ca82da0178cfe01486e69d59306627959e5e18b1a2d384da487922e5f790c6477877a036871602485ee61898c63208db62538962251988d014c00600d805e0b6872a3df8eca02689b62c68b4e48790c6950871a22684860149442600944659e929e93285e603d9a2209ea3ae05684da9759c11014e3463df872a001805e2c68b4e48d8ea63b282da48790c61c6848640789b61d980527be978657f9ad205da4ca17988ba4e9409b3df89f6001953a6279d1aa089ade54f823e4a7a4ca1d980f609e90e60c7856e68b8181017e3463df97b24f793e204c962a1bf823e4a7a4ca94280f609e9ba20c78c824069bb900dcf7e27d80065d580b667c98e22ab8fd62c699562d39a321d940233df89f63b28006008805e1ca82da01c809a2c68b4e136921e48d90c63a987161eb80b200d809e02940b35f7881a59440a7600881a59e409f27d809a26d8b1a3df8b4e487a542226901e7be865a0148176027a7924a992aa5be8cca35589ad027c26e2c689b62d1881a62380c6355a57a4678a01026d89e206a82101cc18e5ec405f001975620695d500dc0068b693064c08035008c5ca008881a5ec402f00c8012002800227d802e0a68eca0018f7e01ca346))) (q (q (ReplayFast.packedGroup 6 0xb99e2600f808a5af403f6118a863af802673287c20968752956969a37491ea776401300380060008aee3e982e6002802aa5e872e01280121e29e5e0bd817688e803e01189c5012c0065ec90fa6fa8e1e1b38939004c28e0b9802a24d8011011c6ce3da403f1cb98ae5f78e1e1c0401333f83167f9872e001801201e87ae1b382aa5c689c67f281d6888402b0018936006dc42149801d003c9f600180022bb8fa60028012006a7aa00980660688e82294828200a87123e19242172a34615b9bda1be800e6ad402b1dc8006009872e0b98ebe6d09d1a510944633f8b1a4e3921e1a089be3c29d0a3478085009c01e732921e1d48521006c00a00180022bb89f60048fa6006878a0bd8026a5e872e3e1a23a00a9b41009c016710a40a732401b00280060008aee27d80123e98b560a3820a1b98e367d89fe6a11871e05d801a8a48d36490924a494a3a215b90863a9804a007a97a14e87ae12286c60ab93e26f6a0466ee806204c401f005875a785401b7d8871e0019c4243e96522c38cfe01e8772a26a7e200f8d6613482a20bfa14d004c0065ec989e6118cfe2c6938e48786821c4a292600a7aa5f7400b000800a004801a685833278e401b00480060008aee3e9800a006823a00780561cb823e0cca826a0498ea124995e9d5851e683401f08f99a275696c6316879624786fe7349e1e0288e2a2988b0a971401b0048006002a6ba0cd83325d74013000800a004801a630801e5cb401b0028002004833678e40130028012006801e5a9401b004800a04e9d59004c0060008aee3e9800a00682764a8a4d6877823a051817601f801e02a802613a81c21628046172a2be34c8011009c23e1e286e200985ca888848a59640277879c4a78c80a22c285a9007c23e0b9827600180022bb8fa600280cea26830e80c84523599e3e268a34d006c00a00180022bb801a0078025011de1e35a9e0d007c2e624d801d006c0062bb8fa6009823a01183de0698452359a2521228019011dfe63f29e5d009d5a60cd96c5007e7aa96b871e3b3801e38aa4124938bde0098b0a787833662940275b480262d7a6ca29e98a5009c97225980260cd9de277e8fbe783402761a98823ef9895007dcd20cd9809006d7e60cd9c49004d65a0709701002c01a00280020018fa6004827e08f86e20828b129d58fd657982be92a8aaaa11801e0098332011997e65d996a3798495011c27e877a7aa1c7804205c86f25a8402775588fe1259d41007c6e209f823e92aa8463f58aaa29795e69d58f4e2c480d200983321cb801e3fc8046206a34632d81328f8a2ae8bca31e17786ca1dd9911011ca6658b40431a28852688401f1cb833248792321a08bde9e3905253c9e6200799ba2039e45009cb120058ff248c8bde4148b5e77394920db96ad004c20a00480260cc83364b692de5cf95860a38772a26803e2cd8a3d009cebe3d38b12005981233f832e4e399665a2921e0a3a7aa7d8a89a1a0871e1278f09004cf4e00180420098336004a78e011a369004c72e3d38b12490924e15b8bde3fc9a2e4148011009cebe3d380060058ff248786828a480268da81fa00e8a7698b93c28b799260348d1e664920209c40433af8f4e0018e3627d86e601083321cb833601aa29226f9a1e3c28a0a34780d201181fa5cd974e4809749011c28e9ea804501acf4e2c49242493856e2f783a63fc905237484ee5e840478a489be55fa89a5f540433d380060058ff248786828a4802607e804229e832e06680d205299266638fbe66440433d38ff248786828a48ebe61097ca2908a622e68105009e2920a3a7aa7d8871e4be9642a269c39006c00a00080063e9801a01080260cda75660c402727da7563de83320cd97625ef98aa56a828e2988025010cb120109b727718cfe172867e0cd9d7a37a9831010cf7a2c483320cd80421b8823e09f8fd692a8a5e2aaa8460348bfa0118ff205292322f790525b799c2a269e59011d3fa025880e58d40433de976262f97be56a828e29d8027a26814a626401b3de8b120059d5e3fc8cfe48c922e2f791de4149de60069e3638d89f61b98aa61bb9e223ac9aa62988c7217180d20528da677f8c3e784401b2c48f7a3fc92322f790527798a76034814a77f96ca784803a22a8d1a669400f3749a45002c002001800a9958fa6003801a00980420cc833665092a25fa40433af8b120cd864e1689242374856e08d8cfe29f9799009cb120099b2a50a942672b8cfe17280de19f99420cd9c9e5faa89e59840273af8b1238a8336193873a5b4924215b82360128cfe6d6801240196124ec93b6203401b00380020029b7233f85ca0cd98320069dc64a88332661401b52294862c480de19f998675ea89e5aa400f0028002001a65600383323e980260cd89f6010804663c801a5ce40474a8979656097fe3a08a6229480d205297f608197f9010c72e0cd8b120cca41216884924908dd215b8ff204c804229f86fa55e9a463a040270cc806a011876e00998f1) (ReplayFast.packedGroup 5 0x1832a68286ce6fc80129ea907e1f890e29f840170019e2e6fc89f67b58b1a2d3921e48d907e3a9832a682801674c87ea51940170019e2e004c28e6fc85ca9ea9fe65c89c8e1f8889205d81a61348539003c0060008aee3e9800e00280120068016009801e0379db5009c00a005800e00180023e98aee004801a00d801f0019d51005c00a00380060008fa62bb8012006801e00580266fa840a58a4027004800a00380060008aee3e9801a007823e005875e33f80de8dd954e554881a6b9849274a86e209f8baa0af9e6a32d80e203d8c820c78d168d540170019e2600580d6a288cfe1468ee5007c00a00180120a6801e0058072017401f00486fe002800e00180023e98aee006875e0a6823e00785ca9d5a4ca92a878e014866a11aa285007c01200180023e9891e0028aee9d58025006c006666801a1cb80b60079a021bc8f6a67c86b65799955007c91e67c8b1a2d3921e1a0a75600a4013002800e004801a001a5de0019825006c00665e401300180022bb800e00280120068006016803a07e401b001999a680975601180b5004c00a00380060008aee004801a47b97b1006c002002800e0018aee00489f6006924215b801e2d3832a6bb401b000800a00380063e98aee00489f6a598ebe8a4848245a8f063c28a222858d1e00c801a01281fa00f802d012c6e60ca802500fcb1a03e92027ac402f33f82da2d3921e407a5420ca83122269e0605d90124808d7e00b401b0ca801900cccfe00180022bb8fa6003800a61197de62398029e481aa21d92021b98a1e00bcd1601ba339004cebe001999a5d580b61cb89f667c8b1a29b8b4e07e921e48c92361a091663a9a29226f8f0a9f899366788d1e0a8801206a887627899ce1f299b500ae41265540133478d321f7400f003827600282e64a8a4d687781461c7803200aa7aa0c381c2004817100ac00a00392a209d8146877871e00ca4d601f82e63d28002001802a00ba97a206a89a17784d226c40330019d5276986f276d402f3d2800a001802aa5e80ae27186f200b40132c68f4a3af800600c924215b801100ccf4a9049d2a4f09d09004cb4e7c49be9003c0060008aee0b9800a0039d5260980321728f8672a801276d8e1e1b3893a709808a5a7401300c8cfe0019d5227d9da62c6938e4878682073a7aa709400f00180022bb800a0038012001803e9ea804a5eca0460139b426fa8e8239ea55a28e9faa6f6404b00185ca01298ae3e19d29012cc563da403f)) (q (ReplayFast.packedGroup 3 0x78a823a0009ee61cb8aee3b398b20049d2e1aca9961934013003800600280022bb9e2a08e98b27b980060ca9a06004a7aa722401317280061cb8d368a4848a492832a4219a068e98539003c00a00080060039dbe0008006002800e0048aee78b823e6fc8cfe17280167b880de682a1de09d81461c79ed63798a6aa1d8b7a1aa9d32082827e78b9bf21728aee557a4d6877a7aa0af807e224804202b4017001829a4a8a75693297220438051004c002001800a00398b62bb9e2e6fc8cfe17280167b886ce2a1801274c87ea2de8aea9f88dd27b590ea26191862a3882279c4013) (ReplayFast.packedGroup 2 0x1800a0039dba001800a00380027b98aee78a872e004801674b84920084017001800a0039e2a004827e1b8823e08e80022bb955a5559ee64a781463f582be7b79ed22aa80c29e38f6a79b92461b2a4366ba87ee09180ee0c79e9d004c00e001800a))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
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
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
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
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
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
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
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
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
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
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  intro h8 h16 h56 h70 h78 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u94 (R u90 (R u78 (zu 29 1 [28,25,13] (by decide)) 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 (zu 29 1 [31,25,13] (by decide)) 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 (zu 29 1 [25,21,13] (by decide)) 78) 90) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s36457 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 2 (by decide)),(zp false [3,33,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z999,(zp true [22,26] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1779,(zp true [11,26,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z181,(zb 33 1 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),Z181⟩,⟨Z1154,(zp true [37,41] [32] 0 1 (by decide)),Z1154,Z1154⟩,⟨(R Z1993 u70 70),(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2750 56),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 59 2 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.1⟩,⟨(R Z1278 u26 26),(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.1.2.2.2.2.1,(zp true [14,47,59] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u90 Z2982 90),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(zp true [11,47] [16] 1 0 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1459,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u126 126),Z1459,Z1459⟩,⟨(R u109 Z2328 109),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 4 (by decide)),(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.1⟩,⟨Z1020,(zp true [26,47] [16] 1 0 (by decide)),Z1020,Z1020⟩,⟨Z1843,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1843,Z1843⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 1 (by decide)),(zp false [9,39,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1176,(zp true [41,59] [32] 0 1 (by decide)),Z1176,Z1176⟩,⟨Z2046,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z2046,Z2046⟩,⟨Z2813,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),Z2813,Z2813⟩⟩,⟨⟨(R u78 Z498 78),(zb 62 1 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨(R u90 Z1353 90),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u86 86) u126 126),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp true [35,37,41] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(zp false [39,51,63] [] 0 0 (by decide)),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1581,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1581,Z1581⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3264,(zp false [20,54] [40] 1 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 22 1 (by decide)),(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.2.1⟩,⟨Z1041,(R (R (zp true [28,61] [32] 0 1 (by decide)) u93 93) u126 126),Z1041,Z1041⟩,⟨Z1884,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨(R u56 Z2647 56),(zp true [22,41,62] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z320,(zb 44 2 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),Z320⟩,⟨Z1192,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),Z1192,Z1192⟩,⟨Z2079,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z2079,Z2079⟩,⟨(R u56 Z2847 56),(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u96 96),(zp false [23,30,57] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1394,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u126 126),Z1394,Z1394⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3087,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z3087,Z3087⟩⟩,⟨⟨(R u90 Z924 90),(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1618,(zp true [11,19,41] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk49.1.1.1.2.1,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3280,(zp false [3,6,39] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z141,(zb 27 3 (by decide)),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),Z141⟩,⟨Z1099,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z1099,Z1099⟩,⟨Z1939,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1939,Z1939⟩,⟨bk49.2.1.2.2.2.2,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z346,(zb 51 4 (by decide)),(zp false [18,20,39] [] 0 0 (by decide)),Z346⟩,⟨Z1212,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u96 96),Z1212,Z1212⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [14,35,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u93 93) u126 126),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,14] [32] 0 1 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨Z1423,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u96 96),Z1423,Z1423⟩,⟨bk45.1.2.2.1.2.2,(zp true [19,37,47] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.1.2.2,(zp true [38,47,62] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z981,(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),Z981,Z981⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [11,22,26] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u86 86) u126 126),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3321,(zp false [3,20,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 11 2 (by decide)),(zp false [3,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z1003,(zp true [22,41] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1784,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.1,(zp true [22,26,47] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z185,(zb 34 0 (by decide)),(zp false [9,20,27] [] 0 0 (by decide)),Z185⟩,⟨Z1159,(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),Z1159,Z1159⟩,⟨Z2000,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z2000,Z2000⟩,⟨(R (R Z2783 u86 86) u120 120),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z463,(zb 59 5 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z463⟩,⟨(R Z1306 u93 93),(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u86 86) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk43.1.2.2.1.2.1,(zp true [14,59,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R Z2993 u126 126),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z750,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(zp false [30,39,51] [] 0 0 (by decide)),Z750⟩,⟨(R Z1488 u30 30),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3238,(zp false [9,63] [40] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 2 (by decide)),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk1.1.2.1.2.2.1⟩,⟨Z1027,(zp true [26,62] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1859,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1859,Z1859⟩,⟨bk113.2.1.2.2.1,(zp true [22,35,59] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 5 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1180,(zp true [47,59] [32] 0 1 (by decide)),Z1180,Z1180⟩,⟨Z2050,(zp true [14,26,41] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2831,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96),Z2831,Z2831⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 62 5 (by decide)),(zp false [20,54,63] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1362,(R (zp true [7,22,47] [] 0 0 (by decide)) u8 8),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3052,(zp true [35,38,41] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,35] [32] 0 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1585,(zp true [11,14,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u93 93) u96 96),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3268,(zp false [23,63] [40] 1 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 1 (by decide)),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk1.2.1.2.1.1⟩,⟨Z1063,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z1063,Z1063⟩,⟨Z1888,(zp true [11,38,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2663,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z2663,Z2663⟩⟩,⟨⟨Z330,(zb 47 1 (by decide)),(zp false [17,23,63] [] 0 0 (by decide)),Z330⟩,⟨Z1196,(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),Z1196,Z1196⟩,⟨Z2086,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z2086,Z2086⟩,⟨(R u56 Z2852 56),(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),(zp false [23,33,63] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1407,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u93 93),Z1407,Z1407⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3095,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z3095,Z3095⟩⟩,⟨⟨Z953,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z953,Z953⟩,⟨(R (R Z1622 u93 93) u96 96),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u56 Z3284 56),(zp false [3,17,18] [] 0 0 (by decide)),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 28 4 (by decide)),(zp false [6,20,23] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨Z1107,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z1107,Z1107⟩,⟨Z1950,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1950,Z1950⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z352,(zb 55 0 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z352⟩,⟨(R Z1222 u8 8),(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2155,(zp true [14,37,59] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2946,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u80 80),(zp true [11,22] [32] 0 1 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),(R Z617 u80 80)⟩,⟨Z1433,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z1433,Z1433⟩,⟨(R u45 Z2312 45),(zp true [19,38,47] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.2.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z986,(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),Z986,Z986⟩,⟨Z1745,(zp true [11,22,37] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u86 86) u126 126),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3326,(zp false [3,23,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 3 (by decide)),(zp false [3,39,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1007,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z1007,Z1007⟩,⟨Z1807,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1807,Z1807⟩,⟨bk113.2.1.1.1.1,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z189,(zb 35 3 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),Z189⟩,⟨Z1164,(zp true [38,41] [32] 0 1 (by decide)),Z1164,Z1164⟩,⟨Z2018,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z2018,Z2018⟩,⟨(R u56 Z2790 56),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 61 1 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u86 86),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u86 86) u93 93),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.2.2,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R Z775 u80 80),(zp true [14,19] [16] 1 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨Z1573,(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),Z1573,Z1573⟩,⟨bk109.2.2.1.1.1,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u86 86) u126 126),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3244,(zp false [20,24] [40] 1 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 0 (by decide)),(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk1.1.2.2.1.1⟩,⟨Z1032,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z1032,Z1032⟩,⟨Z1866,(zp true [11,35,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.1.1.2.2,(zp true [22,37,59] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z266,(zb 41 3 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),Z266⟩,⟨Z1184,(zp true [47,62] [32] 0 1 (by decide)),Z1184,Z1184⟩,⟨(R u56 Z2055 56),(zp true [14,26,62] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2836 u120 120),(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z512,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(zp false [23,27,30] [] 0 0 (by decide)),Z512⟩,⟨Z1371,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u93 93),Z1371,Z1371⟩,⟨bk43.2.1.2.1.2.2,(zp true [19,26,47] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3067,(zp true [35,41,59] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,41] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1589,(zp true [11,14,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨Z2475,(R (R (zp true [21,28,41] [] 0 0 (by decide)) u86 86) u93 93),Z2475,Z2475⟩,⟨(R u56 Z3272 56),(zp false [27,63] [46] 0 1 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 1 (by decide)),(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.2.2⟩,⟨Z1084,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z1084,Z1084⟩,⟨bk45.1.1.2.2.2.2,(zp true [11,41,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2674,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),Z2674,Z2674⟩⟩,⟨⟨Z334,(m.conC 10 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),Z334⟩,⟨Z1200,(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),Z1200,Z1200⟩,⟨(R Z2096 u120 120),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2861 56),(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),(zp false [23,51,53] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1411,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u93 93),Z1411,Z1411⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3099,(zp true [37,47,62] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z960,(zp true [19,47] [16] 1 0 (by decide)),Z960,Z960⟩,⟨(R u16 Z1633 16),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R (R Z3313 u96 96) u126 126),(zp false [3,17,53] [] 0 0 (by decide)),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z172,(zb 31 0 (by decide)),(zp false [6,23,33] [] 0 0 (by decide)),Z172⟩,⟨(R Z1117 u30 30),(zp true [35,38] [32] 0 1 (by decide)),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1964,(zp true [14,19,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.2,(zp true [26,35,47] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z398,(m.conC 9 (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),Z398⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨Z2177,(zp true [14,38,47] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2957,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z2957,Z2957⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(zp false [27,39,53] [] 0 0 (by decide)),bk45.1.1.2.1.2.1⟩,⟨(R u90 Z1442 90),(R (zp true [7,37,41] [] 0 0 (by decide)) u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk109.1.2.2.1.2,(zp true [19,41,59] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3179,(zp true [47,59,62] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z991,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),Z991,Z991⟩,⟨Z1756,(zp true [11,22,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u86 86) u126 126),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3351,(zp false [3,27,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 0 (by decide)),(zp false [3,53,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1014,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z1014,Z1014⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2575,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z2575,Z2575⟩⟩,⟨⟨Z193,(zb 37 2 (by decide)),(zp false [9,30,54] [] 0 0 (by decide)),Z193⟩,⟨Z1169,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z1169,Z1169⟩,⟨Z2032,(zp true [14,22,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2795 56),(zp true [26,47,62] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zb 61 4 (by decide)),(zp false [20,27,63] [] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u86 86) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z787 16),(zp true [14,22] [32] 0 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),(R u16 Z787 16)⟩,⟨Z1577,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3260,(zp false [20,39] [40] 1 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 5 (by decide)),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk65.1.2.1.2.2.1⟩,⟨Z1037,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z1037,Z1037⟩,⟨Z1876,(zp true [11,37,38] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2628,(zp true [22,38,47] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z272 u14 14),(zb 42 3 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1188,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1188,Z1188⟩,⟨(R u56 Z2063 56),(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2842 56),(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,22] [32] 0 1 (by decide)) u8 8),(zp false [23,27,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1384,(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),Z1384,Z1384⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3075,(zp true [35,47,62] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z906,(zp true [14,59] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1594,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z1594,Z1594⟩,⟨(R Z2484 u80 80),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u93 93),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3276,(zp false [53,63] [40] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 0 (by decide)),(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.2.1⟩,⟨(R (R Z1093 u86 86) u93 93),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨bk109.1.1.2.1.2,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2678,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z2678,Z2678⟩⟩,⟨⟨Z341,(zb 48 3 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z341⟩,⟨(R u56 Z1205 56),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2102,(zp true [14,35,41] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R u56 Z2865 56),(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z589,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),(zp false [23,53,54] [] 0 0 (by decide)),Z589⟩,⟨Z1419,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u96 96),Z1419,Z1419⟩,⟨Z2294,(zp true [19,35,41] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨Z3103,(zp true [38,41,47] [] 0 0 (by decide)),Z3103,Z3103⟩⟩,⟨⟨Z969,(R (R (zp true [21,28] [16] 1 0 (by decide)) u86 86) u93 93),Z969,Z969⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3317,(zp false [3,18,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z176,(zb 31 4 (by decide)),(zp false [6,23,57] [] 0 0 (by decide)),Z176⟩,⟨Z1150,(zp true [35,59] [32] 0 1 (by decide)),Z1150,Z1150⟩,⟨Z1981,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1981,Z1981⟩,⟨Z2731,(zp true [26,37,38] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zb 57 4 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),(R (R Z403 u70 70) u80 80)⟩,⟨Z1266,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z1266,Z1266⟩,⟨Z2203,(zp true [14,41,47] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R Z2968 u26 26),(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,37] [32] 0 0 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1449,(R (zp true [7,37,62] [] 0 0 (by decide)) u8 8),Z1449,Z1449⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3183 u30 30),(zp false [3,20] [40] 1 0 (by decide)),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z995,(R (R (zp true [21,61] [32] 0 1 (by decide)) u86 86) u126 126),Z995,Z995⟩,⟨Z1772,(zp true [11,26,35] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.2.1,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3375,(zp false [3,30,39] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 9 3 (by decide)),(zp false [3,33,51] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1000,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z1000,Z1000⟩,⟨Z1780,(zp true [11,26,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.1,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z182,(zb 33 2 (by decide)),(zp false [9,17,33] [] 0 0 (by decide)),Z182⟩,⟨Z1155,(zp true [37,47] [16] 1 0 (by decide)),Z1155,Z1155⟩,⟨(R Z1994 u70 70),(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2754,(zp true [26,37,62] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 8 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R Z1279 u26 26),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2987 90),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z724,(zp true [11,47] [32] 0 1 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),Z724⟩,⟨(R Z1464 u96 96),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨Z2329,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u96 96),Z2329,Z2329⟩,⟨Z3234,(zp false [6,20] [40] 1 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 5 (by decide)),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R u65 Z34 65)⟩,⟨Z1021,(zp true [26,47] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1853,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1853,Z1853⟩,⟨bk49.2.1.1.2.2.1,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 38 2 (by decide)),(zp false [9,51,63] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1177,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1177,Z1177⟩,⟨Z2047,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z2047,Z2047⟩,⟨Z2827,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),Z2827,Z2827⟩⟩,⟨⟨(R u90 Z499 90),(zb 62 2 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),(R u90 Z499 90)⟩,⟨(R u90 Z1357 90),(R (zp true [7,22,37] [] 0 0 (by decide)) u8 8),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨bk107.1.2.2.1.1,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp true [35,37,59] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(zp false [39,53,57] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1582,(zp true [11,14,35] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3265,(zp false [20,57] [40] 1 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 22 3 (by decide)),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R Z87 u70 70)⟩,⟨Z1042,(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),Z1042,Z1042⟩,⟨Z1885,(zp true [11,37,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2648,(zp true [22,47,59] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z322 u8 8),(zb 44 4 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),(R Z322 u8 8)⟩,⟨Z1193,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u93 93),Z1193,Z1193⟩,⟨Z2080,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z2080,Z2080⟩,⟨(R u56 Z2848 56),(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u96 96),(zp false [23,30,63] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1397,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1397,Z1397⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u93 93) u126 126),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3089,(zp true [37,38,62] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R Z932 u86 86),(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1619 u93 93) u96 96),(zp true [11,19,47] [] 0 0 (by decide)),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u56 Z3281 56),(zp false [3,9,20] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z156,(zb 28 0 (by decide)),(zp false [6,9,23] [] 0 0 (by decide)),Z156⟩,⟨Z1101,(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),Z1101,Z1101⟩,⟨Z1943,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1943,Z1943⟩,⟨bk49.2.2.1.2.1,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z347,(zb 51 5 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),Z347⟩,⟨(R u56 Z1214 56),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [14,37,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.2,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [24,51,53] [] 0 0 (by decide)),(R Z614 u80 80)⟩,⟨Z1430,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u96 96) u126 126),Z1430,Z1430⟩,⟨bk45.1.2.2.1.1,(zp true [19,37,59] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk45.2.2.2.1.2.1,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩,⟨⟨Z983,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),Z983,Z983⟩,⟨Z1731,(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3322,(zp false [3,20,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 3 (by decide)),(zp false [3,39,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1004,(zp true [22,47] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp true [22,26,59] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z186,(zb 35 0 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),Z186⟩,⟨Z1160,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z1160,Z1160⟩,⟨Z2012,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u86 86) u126 126),Z2012,Z2012⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(zp true [26,38,62] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z474,(m.conC 0 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z474⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u86 86) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨bk43.1.2.2.1.2.2,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2999,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),(zp false [30,39,53] [] 0 0 (by decide)),(R Z772 u80 80)⟩,⟨(R Z1489 u30 30),(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk45.2.1.2.2.1,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3239,(zp false [17,20] [40] 1 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 3 (by decide)),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk1.1.2.1.1.2.2⟩,⟨Z1028,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),Z1028,Z1028⟩,⟨Z1861,(zp true [11,35,37] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 0 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1181,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1181,Z1181⟩,⟨Z2051,(zp true [14,26,47] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2833,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,11] [16] 0 0 (by decide)) u8 8),(zp false [20,57,63] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1363,(R (zp true [7,22,59] [] 0 0 (by decide)) u8 8),Z1363,Z1363⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3056,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z3056,Z3056⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,37] [32] 0 1 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1586,(zp true [11,14,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp true [21,28,35] [] 0 0 (by decide)) u86 86) u93 93),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u56 Z3269 56),(zp false [27,53] [40] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 2 (by decide)),(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk1.2.1.1.2.1.2⟩,⟨Z1064,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z1064,Z1064⟩,⟨Z1889,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1889,Z1889⟩,⟨Z2668,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z2668,Z2668⟩⟩,⟨⟨Z331,(zb 47 2 (by decide)),(zp false [17,27,33] [] 0 0 (by decide)),Z331⟩,⟨Z1197,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z1197,Z1197⟩,⟨Z2088,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z2088,Z2088⟩,⟨(R u56 Z2853 56),(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z559,(R (zp true [7,38] [16] 1 0 (by decide)) u8 8),(zp false [23,39,51] [] 0 0 (by decide)),Z559⟩,⟨Z1408,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u93 93),Z1408,Z1408⟩,⟨bk107.2.1.2.1.1,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3096,(zp true [37,41,62] [] 0 0 (by decide)),Z3096,Z3096⟩⟩,⟨⟨Z957,(zp true [19,35] [16] 0 0 (by decide)),Z957,Z957⟩,⟨Z1630,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1630,Z1630⟩,⟨bk49.1.1.2.2.2.1,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3296,(zp false [3,17,23] [] 0 0 (by decide)),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z165,(zb 28 5 (by decide)),(zp false [6,23,24] [] 0 0 (by decide)),Z165⟩,⟨Z1108,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z1108,Z1108⟩,⟨Z1956,(zp true [14,19,35] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.2.1,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z385,(zb 55 1 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z385⟩,⟨Z1233,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z1233,Z1233⟩,⟨Z2169,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z2169,Z2169⟩,⟨Z2947,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2947,Z2947⟩⟩,⟨⟨Z618,(zp true [11,26] [32] 0 1 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),Z618⟩,⟨(R Z1434 u26 26),(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk109.1.2.2.2.2.1,(zp true [19,38,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z988,(R (zp true [21,37] [32] 0 1 (by decide)) u86 86),Z988,Z988⟩,⟨Z1746,(zp true [11,22,38] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.1.1.1.1,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3328,(zp false [3,23,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 4 (by decide)),(zp false [3,51,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1008,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),Z1008,Z1008⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [22,28,47] [] 0 0 (by decide)) u93 93),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z190,(zb 35 4 (by decide)),(zp false [9,23,63] [] 0 0 (by decide)),Z190⟩,⟨Z1165,(zp true [38,47] [32] 0 1 (by decide)),Z1165,Z1165⟩,⟨Z2020,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z2020,Z2020⟩,⟨(R u56 Z2791 56),(zp true [26,41,62] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(m.conC 7 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u86 86),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u43 Z2225 43),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.1.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z776,(zp true [14,19] [32] 0 1 (by decide)),(zp false [30,53,63] [] 0 0 (by decide)),Z776⟩,⟨Z1574,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u126 126),Z1574,Z1574⟩,⟨bk109.2.1.2.2.2.2,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3246,(zp false [20,27] [40] 1 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 1 (by decide)),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk1.1.2.2.1.2.2⟩,⟨Z1033,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z1033,Z1033⟩,⟨Z1867,(zp true [11,35,59] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(zb 41 4 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Z268 u8 8) u14 14)⟩,⟨Z1185,(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),Z1185,Z1185⟩,⟨(R u56 Z2057 56),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2837 u120 120),(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(zp false [23,27,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1381,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u96 96),Z1381,Z1381⟩,⟨bk43.2.1.2.1.2.1,(zp true [19,26,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3068,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z3068,Z3068⟩⟩,⟨⟨Z883,(zp true [14,47] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1590,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z1590,Z1590⟩,⟨Z2478,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u93 93),Z2478,Z2478⟩,⟨(R u56 Z3273 56),(zp false [30,51] [40] 0 0 (by decide)),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 2 (by decide)),(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),bk65.2.1.2.1.1⟩,⟨(R (R Z1089 u86 86) u93 93),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2675 u120 120),(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z335,(zb 47 5 (by decide)),(zp false [17,27,54] [] 0 0 (by decide)),Z335⟩,⟨Z1201,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),Z1201,Z1201⟩,⟨(R Z2098 u120 120),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u56 Z2862 56),(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z579,(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),(zp false [23,51,54] [] 0 0 (by decide)),Z579⟩,⟨Z1412,(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u93 93) u126 126),Z1412,Z1412⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3100,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z3100,Z3100⟩⟩,⟨⟨Z962,(zp true [19,47] [32] 0 1 (by decide)),Z962,Z962⟩,⟨(R u16 Z1642 16),(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(zp false [3,18,23] [] 0 0 (by decide)),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z173,(zb 31 1 (by decide)),(zp false [6,23,51] [] 0 0 (by decide)),Z173⟩,⟨(R Z1119 u30 30),(zp true [35,41] [32] 0 1 (by decide)),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1966,(zp true [14,19,59] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.1.2.2.1,(zp true [26,35,59] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zb 55 4 (by decide)),(zp false [18,27,33] [] 0 0 (by decide)),(R (R Z400 u70 70) u80 80)⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u86 86),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2178,(zp true [14,38,59] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2958,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(zp false [27,39,63] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1443 90),(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk109.2.1.1.1.2,(zp true [19,47,59] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3180 u30 30),(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z992,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),Z992,Z992⟩,⟨Z1768,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk49.1.2.2.1.1,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3352,(zp false [3,27,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 1 (by decide)),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk65.1.1.2.1.1⟩,⟨Z1016,(zp true [26,35] [16] 1 0 (by decide)),Z1016,Z1016⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z194,(zb 37 3 (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),Z194⟩,⟨Z1170,(zp true [38,62] [32] 0 1 (by decide)),Z1170,Z1170⟩,⟨Z2041,(zp true [14,22,47] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2796 56),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u78 Z492 78),(zb 61 5 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u86 86),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨bk107.2.1.1.1.1,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z796 16),(zp true [14,26] [16] 1 0 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),(R u16 Z796 16)⟩,⟨Z1578,(zp true [11,14,22] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3261,(zp false [20,51] [40] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 21 1 (by decide)),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk65.1.2.1.1.2.2⟩,⟨Z1038,(R (zp true [28,47] [32] 0 0 (by decide)) u93 93),Z1038,Z1038⟩,⟨Z1877,(zp true [11,37,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u56 Z2639 56),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z300,(zb 42 4 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),Z300⟩,⟨Z1189,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),Z1189,Z1189⟩,⟨(R u56 Z2066 56),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2843 56),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u93 93) u126 126),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),(zp false [23,30,33] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1385,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z1385,Z1385⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3077,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z3077,Z3077⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1615,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1615,Z1615⟩,⟨(R Z2485 u80 80),(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3277,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 1 (by decide)),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk65.2.1.1.1.2.1⟩,⟨(R Z1094 u93 93),(R (zp true [31,47] [32] 0 0 (by decide)) u96 96),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨bk109.1.1.2.2.2.2,(zp true [11,47,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2679 u120 120),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z342,(zb 48 4 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),Z342⟩,⟨Z1206,(R (zp true [7,14,22] [] 0 0 (by decide)) u8 8),Z1206,Z1206⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [14,35,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u56 Z2866 56),(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z593,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u126 126),(zp false [23,53,57] [] 0 0 (by decide)),Z593⟩,⟨Z1420,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u96 96),Z1420,Z1420⟩,⟨bk45.1.2.2.2.2.1,(zp true [19,35,47] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3104,(zp true [38,41,62] [] 0 0 (by decide)),Z3104,Z3104⟩⟩,⟨⟨Z970,(R (R (zp true [21,28] [32] 0 1 (by decide)) u86 86) u93 93),Z970,Z970⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.2.1,(R (zp true [21,37,41] [] 0 0 (by decide)) u86 86),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3318,(zp false [3,18,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z178,(zb 31 5 (by decide)),(zp false [6,27,33] [] 0 0 (by decide)),Z178⟩,⟨Z1151,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z1151,Z1151⟩,⟨Z1990,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1990,Z1990⟩,⟨Z2734,(zp true [26,37,41] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(m.conC 2 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R (R Z405 u70 70) u80 80)⟩,⟨Z1267,(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),Z1267,Z1267⟩,⟨Z2204,(zp true [14,41,59] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R Z2970 u26 26),(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,37] [32] 0 1 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨(R u90 Z1453 90),(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk109.1.2.1.2.1,(zp true [19,59,62] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3184 u30 30),(zp false [3,39] [40] 1 0 (by decide)),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z996,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),Z996,Z996⟩,⟨Z1774,(zp true [11,26,37] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u86 86) u126 126),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3376,(zp false [3,30,53] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 4 (by decide)),(zp false [3,33,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1001,(zp true [22,35] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1781,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.1,(zp true [22,26,35] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z183,(zb 33 3 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),Z183⟩,⟨Z1156,(zp true [37,47] [32] 0 1 (by decide)),Z1156,Z1156⟩,⟨(R Z1995 u70 70),(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2781 u120 120) u126 126),(zp true [26,38,47] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z455,(zb 59 3 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),Z455⟩,⟨(R u90 Z1283 90),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.2.1.1.1.1,(zp true [14,47,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u90 Z2988 90),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 Z729 16),(zp true [11,59] [32] 0 1 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),(R u16 Z729 16)⟩,⟨Z1477,(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),Z1477,Z1477⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3235,(zp false [6,23] [40] 1 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z35,(zb 18 0 (by decide)),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z35⟩,⟨Z1022,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z1022,Z1022⟩,⟨Z1856,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1856,Z1856⟩,⟨bk49.2.1.1.1.1,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 3 (by decide)),(zp false [9,53,63] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1178,(zp true [41,62] [32] 0 1 (by decide)),Z1178,Z1178⟩,⟨Z2048,(zp true [14,26,35] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2828,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),Z2828,Z2828⟩⟩,⟨⟨Z500,(zb 62 3 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z500⟩,⟨Z1360,(R (zp true [7,22,38] [] 0 0 (by decide)) u8 8),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(zp true [19,22,47] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(zp false [39,53,63] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1583,(zp true [11,14,37] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u86 86) u126 126),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u56 Z3266 56),(zp false [20,63] [40] 1 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z88,(zb 22 5 (by decide)),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z88⟩,⟨Z1044,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z1044,Z1044⟩,⟨Z1886,(zp true [11,38,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2652,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z2652,Z2652⟩⟩,⟨⟨Z328,(m.conC 4 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),Z328⟩,⟨Z1194,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u96 96),Z1194,Z1194⟩,⟨Z2082,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z2082,Z2082⟩,⟨(R u56 Z2849 56),(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,35] [16] 1 0 (by decide)) u8 8),(zp false [23,33,51] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1400,(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u93 93) u96 96),Z1400,Z1400⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3091,(zp true [37,41,47] [] 0 0 (by decide)),Z3091,Z3091⟩⟩,⟨⟨Z936,(zp true [19,22] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R (R Z1620 u93 93) u96 96),(zp true [11,19,59] [] 0 0 (by decide)),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨bk49.1.1.1.1.2.1,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨(R u56 Z3282 56),(zp false [3,9,39] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z161,(zb 28 1 (by decide)),(zp false [6,17,23] [] 0 0 (by decide)),Z161⟩,⟨Z1102,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),Z1102,Z1102⟩,⟨Z1944,(zp true [14,19,26] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨bk49.2.1.2.2.1,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z348,(m.conC 3 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),Z348⟩,⟨(R u56 Z1216 56),(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [14,37,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u93 93) u126 126),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z615,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(zp false [27,30,53] [] 0 0 (by decide)),Z615⟩,⟨Z1431,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u96 96),Z1431,Z1431⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z984,(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),Z984,Z984⟩,⟨Z1742,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3324,(zp false [3,20,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 4 (by decide)),(zp false [3,39,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1005,(zp true [22,59] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.1,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z187,(zb 35 1 (by decide)),(zp false [9,20,63] [] 0 0 (by decide)),Z187⟩,⟨Z1161,(zp true [37,62] [16] 1 0 (by decide)),Z1161,Z1161⟩,⟨Z2015,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z2015,Z2015⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(zp true [26,41,47] [] 0 0 (by decide)),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(m.conC 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u86 86),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(zp false [30,51,53] [] 0 0 (by decide)),(R Z773 u80 80)⟩,⟨(R Z1490 u30 30),(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3241,(zp false [18,20] [40] 1 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 5 (by decide)),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),bk1.1.2.2.1.2.1⟩,⟨Z1030,(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),Z1030,Z1030⟩,⟨Z1862,(zp true [11,35,38] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.1,(zp true [22,37,41] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 41 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1182,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1182,Z1182⟩,⟨(R u56 Z2052 56),(zp true [14,26,59] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u93 93) u96 96) u126 126),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),(zp false [23,24,51] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1364,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u126 126),Z1364,Z1364⟩,⟨(R u107 Z2241 107),(zp true [19,26,37] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3063,(zp true [35,38,62] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,38] [16] 1 0 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1587,(zp true [11,14,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2435,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u86 86) u93 93),Z2435,Z2435⟩,⟨Z3270,(zp false [27,53] [40] 1 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 23 5 (by decide)),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),bk1.2.1.1.2.2.1⟩,⟨Z1065,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z1065,Z1065⟩,⟨Z1890,(zp true [11,38,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2669,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z2669,Z2669⟩⟩,⟨⟨Z332,(zb 47 3 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),Z332⟩,⟨Z1198,(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),Z1198,Z1198⟩,⟨Z2090,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z2090,Z2090⟩,⟨(R u56 Z2858 56),(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z565,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),(zp false [23,39,53] [] 0 0 (by decide)),Z565⟩,⟨Z1409,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u93 93),Z1409,Z1409⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3097,(zp true [37,47,59] [] 0 0 (by decide)),Z3097,Z3097⟩⟩,⟨⟨Z958,(zp true [19,35] [32] 0 0 (by decide)),Z958,Z958⟩,⟨(R u16 Z1631 16),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3311 u120 120) u126 126),(zp false [3,17,39] [] 0 0 (by decide)),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 30 1 (by decide)),(zp false [6,23,27] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨Z1111,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z1111,Z1111⟩,⟨Z1961,(zp true [14,19,37] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨bk113.2.2.1.1.1,(zp true [26,35,37] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z386,(zb 55 2 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),Z386⟩,⟨(R (R Z1248 u86 86) u96 96),(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2175,(zp true [14,37,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2949,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z2949,Z2949⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(zp false [27,33,63] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨(R Z1437 u26 26),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk109.1.2.2.2.1,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z989,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),Z989,Z989⟩,⟨Z1754,(zp true [11,22,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3335,(zp false [3,23,54] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 15 2 (by decide)),(zp false [3,51,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1009,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z1009,Z1009⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.1,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z191,(zb 37 0 (by decide)),(zp false [9,27,53] [] 0 0 (by decide)),Z191⟩,⟨Z1166,(zp true [38,59] [32] 0 1 (by decide)),Z1166,Z1166⟩,⟨Z2021,(zp true [14,22,35] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2793 56),(zp true [26,47,59] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u78 Z486 78),(zb 61 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u86 86),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),(zp false [33,39,51] [] 0 0 (by decide)),(R u16 Z783 16)⟩,⟨Z1575,(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp true [21,26,28] [] 0 0 (by decide)) u86 86) u93 93),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3250,(zp false [20,30] [40] 1 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 2 (by decide)),(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk1.1.2.2.2.1.1⟩,⟨Z1034,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z1034,Z1034⟩,⟨Z1870,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1870,Z1870⟩,⟨bk113.2.1.1.1.2.1,(zp true [22,37,62] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zb 42 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z269 u8 8) u14 14)⟩,⟨Z1186,(zp true [59,62] [32] 0 1 (by decide)),Z1186,Z1186⟩,⟨Z2060,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Z2060,Z2060⟩,⟨(R Z2838 u120 120),(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u86 86),(zp false [23,27,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1382,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z1382,Z1382⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3073,(zp true [35,47,59] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R Z904 u26 26),(zp true [14,47] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1591,(zp true [11,19,22] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2482,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u93 93),Z2482,Z2482⟩,⟨Z3274,(zp false [30,63] [40] 0 0 (by decide)),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 3 (by decide)),(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),bk65.2.1.2.1.2.1⟩,⟨(R (R Z1090 u86 86) u93 93),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨bk109.1.1.2.1.1,(zp true [11,41,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2676 u120 120),(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z336,(zb 48 0 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Z336⟩,⟨Z1202,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z1202,Z1202⟩,⟨(R Z2100 u120 120),(zp true [14,35,37] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u56 Z2863 56),(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(zp false [23,51,57] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1413,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u93 93),Z1413,Z1413⟩,⟨bk107.2.1.1.2.2.1,(zp true [19,35,37] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3101,(zp true [37,59,62] [] 0 0 (by decide)),Z3101,Z3101⟩⟩,⟨⟨Z967,(zp true [19,59] [16] 1 0 (by decide)),Z967,Z967⟩,⟨Z1643,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1643,Z1643⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u86 86) u126 126),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R (R Z3315 u96 96) u120 120),(zp false [3,18,27] [] 0 0 (by decide)),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z174,(zb 31 2 (by decide)),(zp false [6,23,53] [] 0 0 (by decide)),Z174⟩,⟨Z1148,(zp true [35,47] [16] 1 0 (by decide)),Z1148,Z1148⟩,⟨Z1967,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.2,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 57 0 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2201,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z2201,Z2201⟩,⟨Z2960,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [11,35] [32] 0 1 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1447,(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),Z1447,Z1447⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3181 u30 30),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z993,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),Z993,Z993⟩,⟨Z1769,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3357,(zp false [3,27,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 2 (by decide)),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.2.1⟩,⟨Z1018,(zp true [26,35] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1833,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 4 (by decide)),(zp false [9,33,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1172,(zp true [41,47] [16] 1 0 (by decide)),Z1172,Z1172⟩,⟨Z2043,(zp true [14,22,59] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2797 56),(zp true [26,59,62] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 Z496 78),(zb 62 0 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(zp true [14,26] [32] 0 1 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1579,(zp true [11,14,26] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3262,(zp false [20,51] [40] 1 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 21 3 (by decide)),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk65.1.2.1.2.1.1⟩,⟨Z1039,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),Z1039,Z1039⟩,⟨Z1879,(zp true [11,37,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u56 Z2645 56),(zp true [22,41,47] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z315,(zb 44 0 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),Z315⟩,⟨Z1190,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u86 86),Z1190,Z1190⟩,⟨Z2076,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z2076,Z2076⟩,⟨(R u56 Z2844 56),(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(zp false [23,30,51] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1387,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1387,Z1387⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3078,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z3078,Z3078⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1616,(zp true [11,19,35] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R Z2486 u80 80),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u56 Z3278 56),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 27 0 (by decide)),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),bk65.2.1.1.1.2.2⟩,⟨Z1096,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z1096,Z1096⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2680 u120 120),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z343,(zb 48 5 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),Z343⟩,⟨(R u56 Z1208 56),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [14,35,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2893,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u126 126),Z2893,Z2893⟩⟩,⟨⟨Z599,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u126 126),(zp false [23,53,63] [] 0 0 (by decide)),Z599⟩,⟨Z1421,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u96 96),Z1421,Z1421⟩,⟨bk45.1.2.2.2.1,(zp true [19,35,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3105,(zp true [38,47,59] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z971,(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),Z971,Z971⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u86 86) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3319,(zp false [3,20,23] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z179,(m.conC 11 (by decide)),(zp false [6,27,53] [] 0 0 (by decide)),Z179⟩,⟨Z1152,(zp true [37,38] [32] 0 1 (by decide)),Z1152,Z1152⟩,⟨(R Z1991 u70 70),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2748 56),(zp true [26,37,47] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 59 0 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R Z1275 u26 26),(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2205,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z2205,Z2205⟩,⟨(R Z2971 u26 26),(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(zp true [11,38] [32] 0 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),(R u94 (R u78 Z703 78) 94)⟩,⟨(R u90 Z1454 90),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk109.1.2.1.1.2,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3211,(zp false [3,39] [46] 0 1 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z997,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),Z997,Z997⟩,⟨Z1775,(zp true [11,26,38] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3384,(zp false [3,30,54] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 0 (by decide)),(zp false [3,33,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1002,(zp true [22,37] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1782,(zp true [11,26,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.2,(zp true [22,26,37] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z184,(zb 33 4 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),Z184⟩,⟨Z1157,(zp true [37,59] [32] 0 1 (by decide)),Z1157,Z1157⟩,⟨Z1996,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1996,Z1996⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(zp true [26,38,59] [] 0 0 (by decide)),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z459,(zb 59 4 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z459⟩,⟨(R u90 Z1284 90),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u90 Z2992 90),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,61] [16] 0 0 (by decide)) u126 126),(zp false [30,33,54] [] 0 0 (by decide)),(R u16 Z732 16)⟩,⟨(R Z1487 u30 30),(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk45.2.2.1.1.1,(R (zp true [21,22,37] [] 0 0 (by decide)) u86 86),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3236,(zp false [9,20] [40] 1 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 1 (by decide)),(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk1.1.2.1.2.1.2⟩,⟨Z1025,(zp true [26,62] [16] 1 0 (by decide)),Z1025,Z1025⟩,⟨Z1858,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1858,Z1858⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 4 (by decide)),(zp false [9,54,63] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1179,(zp true [47,59] [16] 1 0 (by decide)),Z1179,Z1179⟩,⟨Z2049,(zp true [14,26,37] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2830,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),Z2830,Z2830⟩⟩,⟨⟨(R u90 Z501 90),(zb 62 4 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),(R u90 Z501 90)⟩,⟨Z1361,(R (zp true [7,22,41] [] 0 0 (by decide)) u8 8),Z1361,Z1361⟩,⟨bk107.1.2.1.2.2.2,(zp true [19,22,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3047,(zp true [35,37,62] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,35] [16] 1 0 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1584,(zp true [11,14,38] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3267,(zp false [23,54] [40] 1 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 23 0 (by decide)),(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk1.2.1.2.1.2.2⟩,⟨Z1051,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z1051,Z1051⟩,⟨Z1887,(zp true [11,38,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2662,(zp true [22,47,62] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z329,(zb 47 0 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),Z329⟩,⟨Z1195,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z1195,Z1195⟩,⟨Z2084,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z2084,Z2084⟩,⟨(R u56 Z2851 56),(R (R (zp true [28,37,61] [] 0 0 (by decide)) u93 93) u126 126),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(zp false [23,33,53] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1401,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u93 93),Z1401,Z1401⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3093,(zp true [37,41,59] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z941,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z941,Z941⟩,⟨(R (R Z1621 u93 93) u96 96),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk49.1.1.2.1.2.1,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u86 86) u96 96) u126 126),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3283,(zp false [3,9,53] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 28 3 (by decide)),(zp false [6,18,23] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1105,(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),Z1105,Z1105⟩,⟨Z1949,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1949,Z1949⟩,⟨bk113.2.2.1.2.1,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z349,(zb 54 5 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),Z349⟩,⟨(R u56 Z1219 56),(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [14,37,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2942,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z2942,Z2942⟩⟩,⟨⟨(R Z616 u80 80),(zp true [11,22] [16] 1 0 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),(R Z616 u80 80)⟩,⟨Z1432,(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),Z1432,Z1432⟩,⟨bk45.2.1.1.2.2.2,(zp true [19,37,62] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(zp true [41,47,59] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z985,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),Z985,Z985⟩,⟨Z1743,(zp true [11,22,35] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3325,(zp false [3,23,39] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 0 (by decide)),(zp false [3,39,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1006,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z1006,Z1006⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u93 93) u96 96),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z188,(zb 35 2 (by decide)),(zp false [9,23,51] [] 0 0 (by decide)),Z188⟩,⟨Z1162,(zp true [37,62] [32] 0 1 (by decide)),Z1162,Z1162⟩,⟨Z2017,(zp true [14,22,26] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2787,(zp true [26,41,59] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z483 u26 26),(zb 61 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u86 86),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z774 u80 80),(zp true [11,62] [32] 0 1 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),(R Z774 u80 80)⟩,⟨Z1572,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u126 126),Z1572,Z1572⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3242,(zp false [20,23] [40] 1 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 19 2 (by decide)),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk1.1.2.1.2.2.2⟩,⟨Z1031,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z1031,Z1031⟩,⟨Z1863,(zp true [11,35,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.1.2.1,(zp true [22,37,47] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z257,(zb 41 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z257⟩,⟨Z1183,(zp true [47,62] [16] 1 0 (by decide)),Z1183,Z1183⟩,⟨Z2054,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z2054,Z2054⟩,⟨(R Z2835 u120 120),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(zp false [23,24,53] [] 0 0 (by decide)),(R u90 Z505 90)⟩,⟨Z1365,(R (zp true [7,22,62] [] 0 0 (by decide)) u8 8),Z1365,Z1365⟩,⟨Z2242,(zp true [19,26,41] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3065,(zp true [35,41,47] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,38] [32] 0 1 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1588,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨Z2456,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u86 86) u93 93),Z2456,Z2456⟩,⟨Z3271,(zp false [27,63] [40] 1 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 0 (by decide)),(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),bk65.2.1.2.1.2.2⟩,⟨Z1068,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨bk45.1.1.2.2.1,(zp true [11,41,47] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2670,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),Z2670,Z2670⟩⟩,⟨⟨Z333,(zb 47 4 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),Z333⟩,⟨Z1199,(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),Z1199,Z1199⟩,⟨Z2093,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z2093,Z2093⟩,⟨(R u56 Z2859 56),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u93 93) u126 126),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),(zp false [23,39,54] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨Z1410,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u93 93),Z1410,Z1410⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3098,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z3098,Z3098⟩⟩,⟨⟨Z959,(zp true [19,37] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1632,(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1632,Z1632⟩,⟨bk113.1.1.1.2.1,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),(zp false [3,17,51] [] 0 0 (by decide)),(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(m.conC 5 (by decide)),(zp false [6,23,30] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1114,(zp true [35,37] [32] 0 1 (by decide)),Z1114,Z1114⟩,⟨Z1962,(zp true [14,19,41] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.2.1.1,(zp true [26,35,38] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z389,(zb 55 3 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),Z389⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨Z2176,(zp true [14,38,41] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2952,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2952,Z2952⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(zp false [27,39,51] [] 0 0 (by decide)),bk45.1.1.2.1.2.2⟩,⟨(R u90 Z1441 90),(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk109.2.1.1.1.1,(zp true [19,41,47] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3169,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z3169,Z3169⟩⟩,⟨⟨Z990,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z990,Z990⟩,⟨Z1755,(zp true [11,22,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2522,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z2522,Z2522⟩,⟨Z3337,(zp false [3,24,39] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 15 3 (by decide)),(zp false [3,53,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1010,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z1010,Z1010⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u93 93) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2574,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z2574,Z2574⟩⟩,⟨⟨Z192,(zb 37 1 (by decide)),(zp false [9,30,53] [] 0 0 (by decide)),Z192⟩,⟨Z1167,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨Z2029,(zp true [14,22,37] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u56 Z2794 56),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u90 Z488 90),(zb 61 3 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u86 86),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [19,21,37] [] 0 0 (by decide)) u86 86),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.1.2.2.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(zp false [33,39,53] [] 0 0 (by decide)),(R u16 Z784 16)⟩,⟨Z1576,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),Z1576,Z1576⟩,⟨bk109.2.1.2.2.1,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3258,(zp false [20,33] [40] 1 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 3 (by decide)),(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk1.1.2.1.1.2.1⟩,⟨Z1036,(R (zp true [28,47] [16] 0 0 (by decide)) u93 93),Z1036,Z1036⟩,⟨Z1875,(zp true [11,35,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2626,(zp true [22,38,41] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z270 u8 8),(zb 42 2 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),(R Z270 u8 8)⟩,⟨Z1187,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨(R u56 Z2061 56),(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2841 56),(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u86 86),(zp false [23,27,54] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1383,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z1383,Z1383⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3074,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z3074,Z3074⟩⟩,⟨⟨(R Z905 u26 26),(zp true [14,59] [16] 1 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1592,(zp true [11,19,26] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R Z2483 u80 80),(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u86 86) u93 93) u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u56 Z3275 56),(zp false [51,54] [40] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 5 (by decide)),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk65.2.1.1.2.1.2⟩,⟨(R Z1091 u86 86),(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨bk109.1.1.2.2.1,(zp true [11,47,59] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2677 u120 120),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z340,(zb 48 2 (by decide)),(zp false [17,30,63] [] 0 0 (by decide)),Z340⟩,⟨Z1203,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z1203,Z1203⟩,⟨(R Z2101 u120 120),(zp true [14,35,38] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u56 Z2864 56),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u93 93) u126 126),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z584 16),(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),(zp false [23,51,63] [] 0 0 (by decide)),(R u16 Z584 16)⟩,⟨Z1418,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u96 96),Z1418,Z1418⟩,⟨bk107.2.2.1.1.1,(zp true [19,35,38] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3102,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z3102,Z3102⟩⟩,⟨⟨Z968,(zp true [19,59] [32] 0 1 (by decide)),Z968,Z968⟩,⟨(R Z1647 u30 30),(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(zp false [3,18,39] [] 0 0 (by decide)),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z175,(zb 31 3 (by decide)),(zp false [6,23,54] [] 0 0 (by decide)),Z175⟩,⟨Z1149,(zp true [35,47] [32] 0 1 (by decide)),Z1149,Z1149⟩,⟨Z1969,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1969,Z1969⟩,⟨bk113.2.1.2.2.2.1,(zp true [26,35,62] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z402 u70 70),(zb 57 3 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),(R Z402 u70 70)⟩,⟨Z1254,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u96 96),Z1254,Z1254⟩,⟨Z2202,(zp true [14,38,62] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2963,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,37] [16] 0 0 (by decide)),(zp false [27,51,57] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1448,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u126 126),Z1448,Z1448⟩,⟨bk109.1.2.2.1.1,(zp true [19,47,62] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3182 u30 30),(zp false [20] [40,46] 1 0 (by decide)),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z994,(R (R (zp true [21,61] [16] 1 0 (by decide)) u86 86) u126 126),Z994,Z994⟩,⟨Z1770,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1770,Z1770⟩,⟨bk49.1.2.1.2.1,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u86 86) u126 126),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3372,(zp false [3,27,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 3 (by decide)),(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),bk65.1.1.2.2.1.2⟩,⟨Z1019,(zp true [26,38] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨Z1837,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.2,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 38 0 (by decide)),(zp false [9,39,53] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1175,(zp true [41,47] [32] 0 1 (by decide)),Z1175,Z1175⟩,⟨Z2044,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨Z2807,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z2807,Z2807⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(m.conC 6 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u93 93),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(zp false [39,51,54] [] 0 0 (by decide)),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1580,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3263,(zp false [20,53] [40] 1 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 22 0 (by decide)),(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk65.1.2.2.2.1.1⟩,⟨Z1040,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z1040,Z1040⟩,⟨Z1882,(zp true [11,37,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2646 56),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z318,(zb 44 1 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),Z318⟩,⟨Z1191,(R (zp true [7,11,22] [] 0 0 (by decide)) u8 8),Z1191,Z1191⟩,⟨Z2077,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z2077,Z2077⟩,⟨(R u56 Z2846 56),(R (zp true [28,37,38] [] 0 0 (by decide)) u93 93),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u93 93),(zp false [23,30,53] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1393,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1393,Z1393⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3083,(zp true [37,38,41] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R u90 Z923 90),(zp true [14,62] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1617,(zp true [11,19,37] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u56 Z3279 56),(zp false [3,6,23] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z139,(zb 27 2 (by decide)),(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z139⟩,⟨Z1098,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z1098,Z1098⟩,⟨bk109.1.2.1.1.1,(zp true [11,59,62] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2681,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z2681,Z2681⟩⟩,⟨⟨Z344,(zb 51 1 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),Z344⟩,⟨(R u56 Z1210 56),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u93 93),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk49.2.2.2.1.1,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(zp false [23,54,63] [] 0 0 (by decide)),(R Z612 u80 80)⟩,⟨Z1422,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u96 96),Z1422,Z1422⟩,⟨bk45.2.1.1.1.1,(zp true [19,37,41] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z980,(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),Z980,Z980⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3320,(zp false [3,20,27] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z180,(zb 33 0 (by decide)),(zp false [6,39,51] [] 0 0 (by decide)),Z180⟩,⟨Z1153,(zp true [37,41] [16] 1 0 (by decide)),Z1153,Z1153⟩,⟨(R Z1992 u70 70),(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2749 56),(zp true [26,37,59] [] 0 0 (by decide)),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 59 1 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),bk1.2.2.2.1.2.1⟩,⟨(R Z1276 u26 26),(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2206,(zp true [14,41,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u90 Z2976 90),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(zp true [11,41] [32] 0 1 (by decide)),(zp false [27,53,63] [] 0 0 (by decide)),(R u94 (R u78 Z716 78) 94)⟩,⟨(R u90 Z1455 90),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.1.2.1.1,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3220,(zp false [3,53] [40] 1 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z998,(zp true [22,26] [16] 1 0 (by decide)),Z998,Z998⟩,⟨Z1778,(zp true [11,26,41] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u86 86) u126 126),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3412,(zp false [3,30,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
