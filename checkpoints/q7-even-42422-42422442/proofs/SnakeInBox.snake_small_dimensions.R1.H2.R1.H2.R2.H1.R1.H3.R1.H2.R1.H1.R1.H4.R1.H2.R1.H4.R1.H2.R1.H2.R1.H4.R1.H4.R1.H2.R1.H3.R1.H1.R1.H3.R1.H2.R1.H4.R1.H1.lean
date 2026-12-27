import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s39256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 1044938477575929876) (lf 57349)) (node (lf 1368227) (lf 79168327057424) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 1144026463994478620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 9298167929425630068808) (lf 16846282987) (lf 16846282987))) (node (node (lf 40133852274697) (lf 3416479) (lf 134151156957264) (lf 40133852274697)) (node (lf 103915460059301) (lf 131951059533840) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 9371864810638310735902) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419314353) (lf 122608164306980) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 9731956875) (lf 109955994902556) (lf 1044938479454978096) (lf 9731956875)) (node (lf 11289920812058490978322) (lf 1144008871808172056) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827037) (lf 1144008871808237612) (lf 1827037) (lf 1827037)) (node (lf 141304224653533) (lf 8560027915313891016712) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 116558232961156) (lf 10939269172) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325179) (lf 1134993975837704220) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 1135030259721961524) (lf 1925351) (lf 1925351)) (node (lf 3326223) (lf 1153019370537369612) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3359055) (lf 103365100175396) (lf 1335431)) (node (lf 1026915284114751620) (lf 927820693310242832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710733) (lf 774706000279437342) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 1144046260572897358) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033271307) (lf 711647910458277904) (lf 8707628904894762926116) (lf 5033271307)) (node (lf 6936768500368374268044) (lf 9371900831738748370960) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 900814488306286632) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329300533) (lf 116009885892650) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361898505) (lf 123151745310748) (lf 1153051258925187122) (lf 44531361898505)) (node (lf 1466535) (lf 1008908577555300376) (lf 1466535) (lf 1466535)) (node (lf 6510321741) (lf 1144008871808335916) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 882808890184990728) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261056275853246472) (lf 1008913531397734458) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1663171) (lf 94562295316508) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 9371864826031473524794) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 765699907113009166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 882798996190953514) (lf 2483200005)) (node (lf 57727649128485) (lf 9371657637358869921808) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629901) (lf 837756396002246686) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 950352989259120652) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 24740957921293) (lf 107212987154456) (lf 1153029267752779812) (lf 24740957921293)) (node (lf 12819194023) (lf 116553869918232) (lf 12819194023) (lf 12819194023)) (node (lf 974919) (lf 131953878057000) (lf 974919) (lf 974919)) (node (lf 2105577) (lf 17181409375) (lf 2105577) (lf 2105577))) (node (node (lf 97317584773263) (lf 107212987432990) (lf 140753059151976) (lf 97317584773263)) (node (lf 103916399648923) (lf 1135017065582231576) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 1135039059036438572) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 720654015100207116) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164980977407000588) (lf 138551552344128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 16106553372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 131954817695808) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 140747018469390) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 140749435043890) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 79169132593168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 900806791725056030) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114734831) (lf 116010289201200) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552835717) (lf 16106676248) (lf 846773498377797674) (lf 112711552835717)) (node (lf 26941055115281) (lf 1134993975837704216) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510288969) (lf 1135019264605519912) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 1153002877594271752) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013723795) (lf 107213926793256) (lf 140753863868496) (lf 12013723795)) (node (lf 12685099180) (lf 1135030259721961496) (lf 12685099180) (lf 12685099180)) (node (lf 1013431976714764448) (lf 139646432968756) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 1071944681640542220) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 1144027568137027662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 123151745286172) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 131956428505152) (lf 16175145191) (lf 16175145191)) (node (lf 3277107) (lf 738671708118220820) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 1153025968144105492) (lf 90119)) (node (lf 29140078370853) (lf 1008885487810838544) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 1135020364117164060) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 7822347340931912024140) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 1071986464424575084) (lf 79791760605864921497911300)) (node (lf 130304812884139) (lf 7822320286348798918672) (lf 130304812884139) (lf 130304812884139)) (node (lf 696403) (lf 1080980469405351966) (lf 696403) (lf 696403)) (node (lf 1153054011731837104) (lf 1044957720103157796) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671497359) (lf 112155286593564) (lf 140750106263600) (lf 10671497359)) (node (lf 16308986035) (lf 112155286732824) (lf 16308986035) (lf 16308986035)) (node (lf 1810587) (lf 7822257251347178405932) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 747672310303211528) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 2080579607) (lf 116561319460916) (lf 2080579607) (lf 2080579607)) (node (lf 17114325151) (lf 102258474024988) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1144052852273938484) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 1062952875548573708) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3539279) (lf 1062939682751217700) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1134986279256293392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162573) (lf 954849988058611742) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1144046260975550548) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 878304191582781456) (lf 8560081973902582349860) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1135039057157390352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117540287063797563540) (lf 131952938418216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 1098994318964588586) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398541) (lf 16106676252) (lf 140750240579646) (lf 44533509398541)) (node (lf 1368215) (lf 109955995140120) (lf 1368215) (lf 1368215)) (node (lf 8389369941) (lf 9371846803936382615596) (lf 8389369941) (lf 8389369941)) (node (lf 141304358985919) (lf 1098981672299167752) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1946378251) (lf 1144021520219095098) (lf 1946378251) (lf 1946378251)) (node (lf 55531042054213) (lf 954857684640038940) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 1080980471284400186) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 87970460336142) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 1071950180540858410) (lf 10000343173)) (node (lf 10994520700901422022666) (lf 954842291477217296) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062970472097464460) (lf 954849988058710046) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438324303) (lf 116009215361044) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 80999653353768227677749252) (lf 102265520603160) (lf 1153051257985663012) (lf 80999653353768227677749252)) (node (lf 16040419471) (lf 139646432673816) (lf 16040419471) (lf 16040419471)) (node (lf 1827033) (lf 113254932676648) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 140753864646772) (lf 2056315) (lf 2056315))) (node (node (lf 97317584773257) (lf 954849988058570782) (lf 140753461805166) (lf 97317584773257)) (node (lf 105015911276715) (lf 131955086163992) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843423) (lf 954865381221548084) (lf 1843423) (lf 1843423)) (node (lf 1157564759124345056) (lf 846758103201513484) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1279072873654419468) (lf 954873085252239432) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630279) (lf 900822184887795740) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1008918473160097856) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 765699907515662356) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 127555966599272) (lf 11208302727)) (node (lf 59926672416811) (lf 1143993478645448720) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071978770998018190) (lf 131951999057950) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718439) (lf 14161510560) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401546) (lf 139651063988248) (lf 882808892466692138) (lf 918828891648401546)) (node (lf 1369129474381414416) (lf 4295295000) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14564368585) (lf 1008922871206674472) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 801728703729385480) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46731190509587) (lf 109964249595944) (lf 46731190509587) (lf 46731190509587)) (node (lf 138551150198956) (lf 1144052852273938456) (lf 138551150198956) (lf 138551150198956)) (node (lf 843877) (lf 1135017065582231604) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 6493992581253686394892) (lf 3227913) (lf 3227913))) (node (node (lf 123705863954577) (lf 1144030866671910996) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877768) (lf 918844280247222300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 139654083887168) (lf 15638241481) (lf 15638241481)) (node (lf 3506485) (lf 1153012774004375572) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 140747421122580) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 711647907975233552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1135023662652096540) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 9298113888429124780108) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900799099506311300) (lf 3473791) (lf 140753864228980) (lf 900799099506311300)) (node (lf 130304007577765) (lf 8265060158517142978576) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 9298167906335885885470) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 1004399485067329574) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671480967) (lf 113260637044764) (lf 140749300170800) (lf 10671480967)) (node (lf 29140480991253) (lf 16106553368) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056403) (lf 9371783753541599313964) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 765686708812726280) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237139) (lf 102265520652346) (lf 1237139) (lf 1237139)) (node (lf 175926223028272) (lf 113254932480028) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 131953878106170) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 140746884251660) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3391829) (lf 765703206855852070) (lf 1089541)) (node (lf 15503515783) (lf 711647909451644944) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947084) (lf 1144001175226744862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 9372081019704308629600) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 918841536031588368) (lf 801730898994544676) (lf 11476787339)) (node (lf 11879669903) (lf 2684583960) (lf 11879669903) (lf 11879669903)) (node (lf 729171) (lf 112155286732840) (lf 729171) (lf 729171)) (node (lf 139104664461525) (lf 1044957720908464176) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035389090457605750796) (lf 139648916504604) (lf 140750643232836) (lf 10035389090457605750796)) (node (lf 11585104751532957909018) (lf 123151745286168) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369885) (lf 9298077842039919706156) (lf 8389369885) (lf 8389369885)) (node (lf 1153061708313116862) (lf 882780299124572168) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3959676955) (lf 112163272884288) (lf 3959676955) (lf 3959676955)) (node (lf 117111747322053) (lf 1144008871808172060) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 9298167921729048674362) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 1153011674090078222) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 96767761317936) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 6862963493724590800912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028331806735) (lf 1144001175226843166) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648386740300070990) (lf 1062965520469164052) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 81000834017453136196747268) (lf 109964249595928) (lf 8560081975002093977638) (lf 81000834017453136196747268)) (node (lf 16040583311) (lf 837756396002066456) (lf 16040583311) (lf 16040583311)) (node (lf 1728663) (lf 138546787123240) (lf 1728663) (lf 1728663)) (node (lf 8523833403) (lf 630578719991365640) (lf 8523833403) (lf 8523833403))) (node (node (lf 792721505079378060) (lf 1008895937332641822) (lf 1153051259730493502) (lf 792721505079378060)) (node (lf 138001260109995) (lf 131955220398104) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 1144016568389681204) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 747685508469276684) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 954875276826345507) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 1008908577555300380) (lf 13490512007) (lf 13490512007)) (node (lf 1071984270166769830) (lf 954876376337989696) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3326251) (lf 855771900063236116) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 17181409440) (lf 13356032135)) (node (lf 26941055082509) (lf 1080966174814453776) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523155985) (lf 8265042151815214858270) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363565) (lf 14966587472) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 43432789811215) (lf 94568939094044) (lf 1153029268155433002) (lf 43432789811215)) (node (lf 16174686381) (lf 138546786926616) (lf 16174686381) (lf 16174686381)) (node (lf 1777865) (lf 1144037459110920232) (lf 1777865) (lf 1777865)) (node (lf 1711436586065690716) (lf 1044923083607834632) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 46732801155093) (lf 139651063988264) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956091) (lf 837756396002066460) (lf 69823350956091) (lf 69823350956091)) (node (lf 876647) (lf 1144026463994478644) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 1153012773467504652) (lf 3195149) (lf 3195149))) (node (node (lf 123156108132496) (lf 138554572824700) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147913) (lf 131954817695772) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1080976074177347656) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 8560081965106489327636) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 747687708834709540) (lf 1335429)) (node (lf 94569074278532) (lf 837748699420655632) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1144037459110920220) (lf 1679437) (lf 1679437)) (node (lf 13429788191944442740780) (lf 1144046260438679628) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 109960827576452) (lf 107212047581200) (lf 8560036937906308562980) (lf 109960827576452)) (node (lf 103915460010125) (lf 1080977169930895376) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 9372080983420424912926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 950357389318963242) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 116553870237724) (lf 1098981675117740082) (lf 9346855575561)) (node (lf 1387137825643986964) (lf 900822184887795736) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2056347) (lf 954857684640202796) (lf 2056347) (lf 2056347)) (node (lf 9445872510601273245884) (lf 1153018270757289992) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1261021641035644936) (lf 927848738104918074) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 565315) (lf 138546786926620) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 9371846811632964010042) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 720657313769357326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 140748629737510) (lf 4630585349)) (node (lf 26940786663433) (lf 7822131135164449013776) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 7822194193255813709854) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 122604673957896) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 1044938478649671716) (lf 7453250302387237781643)) (node (lf 16040468647) (lf 4295196696) (lf 16040468647) (lf 16040468647)) (node (lf 680007) (lf 139646432870440) (lf 680007) (lf 680007)) (node (lf 17248985321) (lf 129756533588076) (lf 17248985321) (lf 17248985321))) (node (node (lf 88520417992845) (lf 89620801290270) (lf 134153036005456) (lf 88520417992845)) (node (lf 105016045559979) (lf 918844280247222296) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 9371900847131911159852) (lf 14832804045) (lf 14832804045)) (node (lf 141304359002337) (lf 1071931485487497224) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12550627475) (lf 123158389325888) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853765) (lf 112155286732828) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 9372080998813587701818) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 103363623125006) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 103366039699506) (lf 13221798021)) (node (lf 102815948431499) (lf 7822194185559232315408) (lf 102815948431499) (lf 102815948431499)) (node (lf 100948774286038799349235726) (lf 8264979101420431556638) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 122606553661476) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835723) (lf 116561319460888) (lf 1062952877293404198) (lf 112711552835723)) (node (lf 1071961176731369614) (lf 927828389891653656) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777753) (lf 1144024264971190312) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 639585919246123016) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 1134996726899245086) (lf 140753058463824) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 131955623100440) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348688) (lf 116553870213172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3285391) (lf 882793497290637324) (lf 3285391) (lf 3285391))) (node (node (lf 105014166282383) (lf 1144026468625399884) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 109955995140124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 1008922871206674496) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309873) (lf 1071944682177413140) (lf 3309873) (lf 3309873)))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 1062957274937262148) (lf 22541666164743)) (node (lf 97318390292645) (lf 918813493921579024) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 7822338308443889827870) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363505) (lf 1004393987374891044) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961593089371192508422) (lf 102265520603164) (lf 1153055656434892842) (lf 9961593089371192508422)) (node (lf 1466419) (lf 94562295316504) (lf 1466419) (lf 1466419)) (node (lf 1007691) (lf 918828887084269612) (lf 1007691) (lf 1007691)) (node (lf 139105067245805) (lf 6125057697579801018376) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10000416900) (lf 107213926957100) (lf 10000416900) (lf 10000416900)) (node (lf 1564859) (lf 927828389891653660) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 131955623100468) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 1153014972490792972) (lf 3162383) (lf 3162383))) (node (node (lf 319523) (lf 139654084452478) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 954875276826345500) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 1080977173688991816) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 801722102901522452) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1062952876085444628) (lf 90117)) (node (lf 1400995) (lf 79169132363792) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258696) (lf 954876376337989660) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 9371954905720602493000) (lf 16040943819) (lf 16040943819))) (node (node (lf 40134926016521) (lf 3441021) (lf 17181179984) (lf 40134926016521)) (node (lf 95119232770189) (lf 1134986279256588304) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 8265069173412979130398) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153054011731837160) (lf 116009483239460) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 113809185431691) (lf 109962102112284) (lf 1062952877964492848) (lf 113809185431691)) (node (lf 92487031319405306755432466) (lf 102258474123288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810643) (lf 837764092986343468) (lf 1810643) (lf 1810643)) (node (lf 141304224653501) (lf 1153011673687425032) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14228299908) (lf 13086752820) (lf 14228299908) (lf 14228299908)) (node (lf 140200551866527) (lf 1144001175226662940) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 1144037459110920244) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 882808890453426188) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3408207) (lf 882795697656070180) (lf 1597575)) (node (lf 1324080283297005574) (lf 954842291477118992) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 59928820162629) (lf 86864908582942) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1080987070099095636) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 878288798419763216) (lf 1153014974101405732) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 1080987065535692816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134705007206549) (lf 918828887084204072) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 1044951123436044330) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398543) (lf 123158389325852) (lf 1153055656971763762) (lf 44533509398543)) (node (lf 1466519) (lf 131953878056984) (lf 1466519) (lf 1466519)) (node (lf 8389402717) (lf 7527172396562072010796) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 103363220471816) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 131954483085370) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 900814488306286620) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 7822347331036307374138) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 792721504877281294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 93469226434602) (lf 4630683653)) (node (lf 57727112224777) (lf 774698303698042896) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 86865713987614) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 116011094343692) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143965709) (lf 13086556184) (lf 1044925280483409956) (lf 42333143965709)) (node (lf 11476983951) (lf 123151744991256) (lf 11476983951) (lf 11476983951)) (node (lf 581655) (lf 1144016568389681192) (lf 581655) (lf 581655)) (node (lf 2105561) (lf 17181696188) (lf 2105561) (lf 2105561))) (node (node (lf 88520417976457) (lf 900827138461597726) (lf 1071986466303623276) (lf 88520417976457)) (node (lf 138001394393267) (lf 1144024264971190296) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 1144046258291195948) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 8707502790911056789516) (lf 17249050849) (lf 17249050849))) (node (node (lf 1279072873654468628) (lf 139651063988288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412634141899923931268) (lf 138546787024924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1135017065582231616) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 1153051256509267982) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 104466222415934) (lf 2617368583)) (node (lf 1417261) (lf 954842291477315600) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 918821190502973470) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 116010423418930) (lf 16175194319) (lf 16175194319))) (node (node (lf 774698310208405636) (lf 16107724824) (lf 8707655929791062081578) (lf 774698310208405636)) (node (lf 35737416605713) (lf 1144001175226662936) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288921) (lf 1144026463994478632) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 738678308946083848) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 107214866432040) (lf 1153051262549065832) (lf 12013756563)) (node (lf 138551150198956) (lf 1144037459110920216) (lf 138551150198956) (lf 138551150198956)) (node (lf 9445746397716005191840) (lf 918844280247222324) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3547567) (lf 1098966279404814348) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 16106651676) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1135030259721961536) (lf 15638257865) (lf 15638257865)) (node (lf 3309875) (lf 8707601874500905631764) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 1153029266679037972) (lf 155655)) (node (lf 55528357437477) (lf 131951059206160) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 1144027563506122780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 1080977173957427276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499207) (lf 3359103) (lf 1099008062188847212) (lf 110510650499207)) (node (lf 130303739125901) (lf 1080973871395962896) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 9298113863140357341214) (lf 1745107) (lf 1745107)) (node (lf 1153054011731804336) (lf 140751649669156) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 113810124972175) (lf 112161125400604) (lf 1153025970023153712) (lf 113810124972175)) (node (lf 16308920467) (lf 113254932578328) (lf 16308920467) (lf 16308920467)) (node (lf 2056415) (lf 8264979109117012951084) (lf 2056415) (lf 2056415)) (node (lf 139104664395965) (lf 8560036922513145774088) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1677910023) (lf 123158389325876) (lf 1677910023) (lf 1677910023)) (node (lf 17114325151) (lf 4295295004) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 927843783054721082) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 140750105968652) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1071946882005975076) (lf 1335443)) (node (lf 1324114368157466630) (lf 1143993478645252112) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551661581) (lf 1008893184392364062) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 9372081013107238862932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403029131) (lf 79169334018064) (lf 8707655926492527198244) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 1144046256412147728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 1135001672419213352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549861) (lf 140751649718314) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398537) (lf 16107724828) (lf 107764756643908) (lf 44533509398537)) (node (lf 104465551376534) (lf 112155286831128) (lf 104465551376534) (lf 104465551376534)) (node (lf 6241820701) (lf 7822338316140471222316) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118554334) (lf 140750105935880) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3959660571) (lf 109964249595968) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 1008900880973791260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 9298113878533520130106) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 1062937482520002574) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 1098971778305130538) (lf 11074084997)) (node (lf 10994736881380184383522) (lf 131951059337232) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8707854107422429315212) (lf 1008893184392462366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 122606285127700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000833945388945089052676) (lf 107214866432024) (lf 1153055656032239652) (lf 81000833945388945089052676)) (node (lf 12819161231) (lf 86864103194648) (lf 12819161231) (lf 12819161231)) (node (lf 1777863) (lf 116553870213160) (lf 1777863) (lf 1777863)) (node (lf 8523849851) (lf 140753864745076) (lf 8523849851) (lf 8523849851))) (node (node (lf 6493974569610265067656) (lf 954852741804097566) (lf 140753864458356) (lf 6493974569610265067656)) (node (lf 105015911211163) (lf 1135019264605519896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 1008908577555300404) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8707529812508821061644) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1135017070347386952) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 918836583665713180) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 131955086164032) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 792721505279934484) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 129754989854828) (lf 13355786375)) (node (lf 24741897609229) (lf 837748699823554576) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1134993975837982750) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 12617777247) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891447050372) (lf 89620801110044) (lf 103365502173226) (lf 918828891447050372)) (node (lf 1369129474381381648) (lf 116553870016536) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777877) (lf 131955623100456) (lf 1777877) (lf 1777877)) (node (lf 14020088513050675347548) (lf 103364831543304) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46732801122323) (lf 112163272884264) (lf 46732801122323) (lf 46732801122323)) (node (lf 16912982188) (lf 86864103194652) (lf 16912982188) (lf 16912982188)) (node (lf 876645) (lf 1144024264971190324) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 846766899294666764) (lf 3293449) (lf 3293449))) (node (node (lf 10805821584) (lf 131956429316192) (lf 10805821584) (lf 10805821584)) (node (lf 99135754527527676485861384) (lf 927851479636181020) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145161) (lf 1144052852273938496) (lf 16175145161) (lf 16175145161)) (node (lf 3522869) (lf 846770198366470164) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1153049057888632852) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 79167521783824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772278987) (lf 1144030862041055260) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590604) (lf 9371900864724097204300) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 900799099506311300) (lf 3506559) (lf 6494001601647080685604) (lf 900799099506311300)) (node (lf 103915728511117) (lf 1080976070419251216) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 9371954882630858309662) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 122608164323366) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892837519) (lf 113262784528412) (lf 1153051258790969392) (lf 13892837519)) (node (lf 64324987412517) (lf 138546787024920) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 900814488306450476) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 846773496096096264) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546503) (lf 107214866481210) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 116553870016540) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1135009369000771642) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 1153049057351761932) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3424597) (lf 801732003874881574) (lf 872488965)) (node (lf 26940786663461) (lf 6862900443329807499280) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 774706000816341022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 1144052859924365436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 954870333050617872) (lf 1153019372147982372) (lf 13624270987)) (node (lf 16040468651) (lf 94560953008152) (lf 16040468651) (lf 16040468651)) (node (lf 729159) (lf 116553870114856) (lf 729159) (lf 729159)) (node (lf 1135041812513980628) (lf 116010422763570) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10035389090457605750792) (lf 139651063988252) (lf 127555966140496) (lf 10035389090457605750792)) (node (lf 11585104751532957843482) (lf 16106651672) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305045) (lf 9298086849239174463532) (lf 15101305045) (lf 15101305045)) (node (lf 1148555359906676926) (lf 1153029265873731592) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10671579283) (lf 113262784528448) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 102258474123292) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 9371954898024021098554) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 1153014972625010702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 1044931881311469616) (lf 13221601413)) (node (lf 12550774955) (lf 774698305040252944) (lf 12550774955) (lf 12550774955)) (node (lf 61028197556239) (lf 837756396404949022) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735787) (lf 140751649538068) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017453136398098436) (lf 112163272884248) (lf 1153018272770555942) (lf 81000834017453136398098436)) (node (lf 855780697633505422) (lf 86865713807384) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1827015) (lf 139646432968744) (lf 1827015) (lf 1827015)) (node (lf 17114833147) (lf 1152998479547695112) (lf 17114833147) (lf 17114833147))) (node (node (lf 792721505079378056) (lf 1008913529518686238) (lf 1062957271447371844) (lf 792721505079378056)) (node (lf 7010609527555859234970) (lf 1135020364117164056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600517712) (lf 109955995140148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 765699906978791436) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399822) (lf 954875276826345539) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 131953878056988) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1008919572671742016) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 87970862989332) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 1062953976402378814) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 9297996761853464100880) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412361) (lf 1080973872335487006) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 129756533358700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 43432789794827) (lf 107213926793244) (lf 140748897517610) (lf 43432789794827)) (node (lf 16174686353) (lf 139646432772120) (lf 16174686353) (lf 16174686353)) (node (lf 761931) (lf 138554572242984) (lf 761931) (lf 761931)) (node (lf 14020088513050675347548) (lf 1062937482117349384) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46731190509573) (lf 837764099630121004) (lf 46731190509573) (lf 46731190509573)) (node (lf 69823350956063) (lf 86865713807388) (lf 69823350956063) (lf 69823350956063)) (node (lf 942187) (lf 954876376337989684) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 6494019602851450667020) (lf 3244301) (lf 3244301))) (node (node (lf 123156108132496) (lf 139654083887139) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107668906181) (lf 1135017065582231580) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 9298077857433082495048) (lf 7315742795) (lf 7315742795)) (node (lf 3162431) (lf 8707655917696434176020) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 765702107344224292) (lf 1597573)) (node (lf 125355869642914) (lf 79169132396560) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921925) (lf 138554572242972) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091627) (lf 9372081008709192351820) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 79169333723152) (lf 1153012775078117412) (lf 1138699)) (node (lf 130304812884133) (lf 8265096187314162008080) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 94561490010152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 116011094589482) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 26939175854093) (lf 116561319460892) (lf 140750106279986) (lf 26939175854093)) (node (lf 1387172460461703188) (lf 918836583665713176) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956932425629850) (lf 1008900880973955116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 846774595607740424) (lf 2089087) (lf 2089087))) (node (node (lf 10330573011789929414664) (lf 954865381221548067) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 614467) (lf 139646432772124) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 7822338323837052616762) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 846758103335731214) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 792727003643379754) (lf 1409392645)) (node (lf 57727649128487) (lf 8264852992934283558928) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306960629957) (lf 8264916051025648255006) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 140751649439752) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 1144021517400522768) (lf 1062952877159186468) (lf 1155085)) (node (lf 12819243151) (lf 109955994845208) (lf 12819243151) (lf 12819243151)) (node (lf 974931) (lf 102258876825640) (lf 974931) (lf 974931)) (node (lf 2105589) (lf 129757338894444) (lf 2105589) (lf 2105589))) (node (node (lf 97316511015053) (lf 107212987334686) (lf 17181409360) (lf 97316511015053)) (node (lf 105016045559963) (lf 954873077803057176) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980353237) (lf 1080987067414741036) (lf 16980353237) (lf 16980353237)) (node (lf 17249067249) (lf 1098953083654373384) (lf 17249067249) (lf 17249067249))) (node (node (lf 12550627467) (lf 16107462720) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 113254932578332) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 918844280247222336) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1062952875682791438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 97867272945714) (lf 7231862348606289805445)) (node (lf 129205167038635) (lf 8264916043329066860560) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465358) (lf 1080966175753977886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 116009618112550) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95117487743109) (lf 123158389325848) (lf 140750106181670) (lf 95117487743109)) (node (lf 1071961176731336846) (lf 954849988058529816) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510288981) (lf 954875276826345512) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 720657313366704136) (lf 17114816755) (lf 17114816755))) (node (node (lf 10134659219) (lf 1135014319085289502) (lf 1099008059235991632) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1135023662652096536) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315920) (lf 123151745286196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 87970326118412) (lf 3293443) (lf 3293443))) (node (node (lf 87421577519247) (lf 954876383787122766) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 112155286831132) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 131955623100480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162419) (lf 1098966279941685268) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 140750643003460) (lf 13745036271621)) (node (lf 103915728511147) (lf 927820693310537744) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388905489) (lf 8265060166213724373022) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419347177) (lf 950352990869733412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9961593097067841052682) (lf 107214866432028) (lf 855787295105073200) (lf 9961593097067841052682)) (node (lf 32439150206995) (lf 1008900880973791256) (lf 32439150206995) (lf 32439150206995)) (node (lf 614427) (lf 1008900880973856812) (lf 614427) (lf 614427)) (node (lf 139105067180221) (lf 6493992579054663139336) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 116558232961156) (lf 900827139401121836) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325087) (lf 954849988058529820) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 1135023662652096564) (lf 1990885) (lf 1990885)) (node (lf 3211535) (lf 846773496364531724) (lf 3211535) (lf 3211535))) (node (node (lf 352291) (lf 1144052856904466556) (lf 352291) (lf 352291)) (node (lf 1044953874296258756) (lf 1008918473160097820) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846266603) (lf 8265096218100487585864) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 1153019371074240532) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1098981673104474132) (lf 155653)) (node (lf 1466531) (lf 900799095143333904) (lf 1466531) (lf 1466531)) (node (lf 1044953874296242312) (lf 1008919572671741980) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943787) (lf 1144046260170244168) (lf 16040943787) (lf 16040943787))) (node (node (lf 40134926082057) (lf 3473789) (lf 1062977066146562152) (lf 40134926082057)) (node (lf 130303739125925) (lf 1143993478645547024) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502259728) (lf 1080977170870419486) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9445818464107210014896) (lf 122606553006116) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 87420906365063) (lf 109955995164700) (lf 1071960077219250224) (lf 87420906365063)) (node (lf 11289920815357025861650) (lf 4295393304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810635) (lf 7379535393577343860780) (lf 1810635) (lf 1810635)) (node (lf 141304224522429) (lf 6494001586253917896712) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237015) (lf 113262784528436) (lf 1237015) (lf 1237015)) (node (lf 1564831) (lf 94560953106460) (lf 1564831) (lf 1564831)) (node (lf 1892547) (lf 138554572242996) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 103363488907276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3440975) (lf 90170691551268) (lf 1204363)) (node (lf 1324114368224616482) (lf 1008885487810871312) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 44535388872717) (lf 837756396002148382) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 9298167936022699835476) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885902347) (lf 878296495001272336) (lf 846773497975144484) (lf 2885902347)) (node (lf 8707655931444491223180) (lf 9298167898639304491024) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704470204565) (lf 954857684640038952) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 1062965521945559082) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175837705) (lf 16106414108) (lf 104466221760574) (lf 26939175837705)) (node (lf 1564839) (lf 1135009369000722456) (lf 1564839) (lf 1564839)) (node (lf 6510321693) (lf 8265042159511796252716) (lf 6510321693) (lf 6510321693)) (node (lf 14093884494345342271550) (lf 1044938476770623496) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080612379) (lf 1144016568389681187) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 918828887084204060) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 9371873833230728282170) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 801728704132038670) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 1044928582776586282) (lf 4630814725)) (node (lf 57727649128457) (lf 79169132494864) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 900806791724957726) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 122608164110348) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42334217707533) (lf 107213926793240) (lf 1098968476817162276) (lf 42334217707533)) (node (lf 16040419495) (lf 16106356760) (lf 16040419495) (lf 16040419495)) (node (lf 974871) (lf 109955995140136) (lf 974871) (lf 974871)) (node (lf 1908953) (lf 134154579509328) (lf 1908953) (lf 1908953))) (node (node (lf 97316510998665) (lf 918841536971112478) (lf 1099008064067895404) (lf 97316510998665)) (node (lf 103916399583387) (lf 954875276826345496) (lf 103916399583387) (lf 103916399583387)) (node (lf 1040479) (lf 9372080991117006307372) (lf 1040479) (lf 1040479)) (node (lf 141304224686305) (lf 1152999579327774732) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1279072873654468620) (lf 918844288233209928) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670170696942895236) (lf 139646432870428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 927853678659469376) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 738678309751390228) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 107764757299268) (lf 9597689991)) (node (lf 26941055131685) (lf 131951059435536) (lf 26941055131685) (lf 26941055131685)) (node (lf 999912930287337614) (lf 954849988058808350) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114718443) (lf 122607493185586) (lf 17114718443) (lf 17114718443))) (node (node (lf 918813498284261508) (lf 138551552344088) (lf 1153018273038991402) (lf 918813498284261508)) (node (lf 35737416572945) (lf 94560953106456) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973286937) (lf 1008919572671741992) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134010) (lf 765699906710355976) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7748434236364146507923) (lf 10939269160) (lf 1153055660864077932) (lf 7748434236364146507923)) (node (lf 16912982202) (lf 138554572242968) (lf 16912982202) (lf 16912982202)) (node (lf 1153045214564941984) (lf 954873077803057204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 140748226920460) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843072142) (lf 131955624009812) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 138546787123228) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145189) (lf 1144037459110920256) (lf 16175145189) (lf 16175145189)) (node (lf 3391797) (lf 1153011674492731412) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 1062930883168305172) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1134986279256260624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 1008922871206674460) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 8265096220299510841420) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499205) (lf 3383707) (lf 140753327358060) (lf 110510650499205)) (node (lf 103915728511141) (lf 9298059812248247402512) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 9371900839435329765406) (lf 1728707) (lf 1728707)) (node (lf 1153054011597586608) (lf 140752454975524) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13892722831) (lf 112155286855708) (lf 1153029268558086192) (lf 13892722831)) (node (lf 133603213598867) (lf 116553870114840) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826971) (lf 1080966176693501996) (lf 1826971) (lf 1826971)) (node (lf 139104127525053) (lf 1153012773199069192) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2080563207) (lf 16107462708) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028272) (lf 109955994943516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 954865381221597242) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 882782498147827724) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1098968479770247204) (lf 1597587)) (node (lf 1368199) (lf 711647908646338576) (lf 1368199) (lf 1368199)) (node (lf 100344827939109294114947140) (lf 131951998861342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 1135039062526099552) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 107212047908880) (lf 1153018272636338212) (lf 11476770955)) (node (lf 11879669927) (lf 9372080975723843518480) (lf 11879669927) (lf 11879669927)) (node (lf 9002984002601856041108) (lf 1144008871808172072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549845) (lf 116011094638640) (lf 16980549845) (lf 16980549845))) (node (node (lf 10035244958226898321416) (lf 138549404860444) (lf 1044942878306795588) (lf 10035244958226898321416)) (node (lf 1531963) (lf 113254932676632) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 8265060173910305767468) (lf 8389369933) (lf 8389369933)) (node (lf 1153061709118423230) (lf 855758701360300040) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 2080595987) (lf 112155286831139) (lf 2080595987) (lf 2080595987)) (node (lf 97926681115941660810297348) (lf 131952938418204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 9371900854828492554298) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 140748226936846) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 140748898172970) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 1134986279256391696) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097415308) (lf 131951998959646) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1648378493627318350) (lf 950352989795991572) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 81000834017446539126980612) (lf 10939269144) (lf 846773498109362214) (lf 81000834017446539126980612)) (node (lf 16040583335) (lf 774706000279355416) (lf 16040583335) (lf 16040583335)) (node (lf 1777815) (lf 123151745286184) (lf 1777815) (lf 1777815)) (node (lf 8389615723) (lf 720652915320127496) (lf 8389615723) (lf 8389615723))) (node (node (lf 720655664502898824) (lf 954849988058832926) (lf 1153029269497610302) (lf 720655664502898824)) (node (lf 138001528610987) (lf 1144026463994478616) (lf 138001528610987) (lf 138001528610987)) (node (lf 2089183) (lf 131953878057012) (lf 2089183) (lf 2089183)) (node (lf 3187075) (lf 1153002877862707212) (lf 3187075) (lf 3187075))) (node (node (lf 34636696870927) (lf 1144024269602144328) (lf 34636696870927) (lf 34636696870927)) (node (lf 13893181639) (lf 927843783054671900) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1135019264605519936) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 801728704534691860) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355835527) (lf 3162479) (lf 130854501482606) (lf 13355835527)) (node (lf 59926403964965) (lf 7527109330774125920272) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 1144001175226941470) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 14966816928) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 918828891648401540) (lf 107212987154460) (lf 1062952877561839658) (lf 918828891648401540)) (node (lf 11215908654132547092496) (lf 123151745089560) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101272265) (lf 1135023662652096552) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756268) (lf 882793497022201864) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 29139004497941) (lf 16107724840) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 774706000279355420) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 954875276826345524) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 8707601870102859120652) (lf 3326217) (lf 3326217))) (node (node (lf 123156108132496) (lf 1135030264486920288) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147973) (lf 954873077803057180) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 7822338331533634011208) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359035) (lf 1153014973027663892) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1153051256911921172) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 774698303697944592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893197963) (lf 131956428505116) (lf 13893197963) (lf 13893197963)) (node (lf 13429720636300764741676) (lf 1080987069562224716) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 109960357789828) (lf 13086515224) (lf 846768000416923684) (lf 109960357789828)) (node (lf 130304812916909) (lf 9298077826646756917264) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327135043605) (lf 1135039058096914462) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1044957720237375526) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600770206283894702214) (lf 116553869975580) (lf 1153055656837546032) (lf 7600770206283894702214)) (node (lf 64324987412501) (lf 139646432870424) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056395) (lf 918828887084367916) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 792708306576998408) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302679) (lf 900827140340645946) (lf 1302679) (lf 1302679)) (node (lf 21475369008) (lf 123151745089564) (lf 21475369008) (lf 21475369008)) (node (lf 7315726437) (lf 1144016568389730362) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1153051256375050252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 103365234393126) (lf 1409359877)) (node (lf 22542605918217) (lf 711647910256951312) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 6862963501421172195358) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 950352988990685192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 882808892064038948) (lf 11476885643)) (node (lf 12819243175) (lf 3489890328) (lf 12819243175) (lf 12819243175)) (node (lf 974937) (lf 16106553384) (lf 974937) (lf 974937)) (node (lf 8523800691) (lf 140752455090226) (lf 8523800691) (lf 8523800691))) (node (node (lf 10035389090457605734408) (lf 107212987236382) (lf 129754989428816) (lf 10035389090457605734408)) (node (lf 11585104749883086422042) (lf 138546787123224) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305037) (lf 8265096202707324796972) (lf 15101305037) (lf 15101305037)) (node (lf 17249067261) (lf 1044909887320621064) (lf 17249067261) (lf 17249067261))) (node (node (lf 10671579275) (lf 116561319460928) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 4295393308) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 1135039059975962682) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 846773496498749454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 1062946279820984368) (lf 11074183301)) (node (lf 11611234443) (lf 7527046280379342618640) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 7600896314765679738910) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090831) (lf 140752454844436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95117487743115) (lf 113262784528408) (lf 103365233737766) (lf 95117487743115)) (node (lf 1071961176731369638) (lf 900806791724777496) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1630359) (lf 954873077803057192) (lf 1630359) (lf 1630359)) (node (lf 16980599027) (lf 720654014831771656) (lf 16980599027) (lf 16980599027))) (node (node (lf 792721505079361672) (lf 131952335372318) (lf 140750642348100) (lf 792721505079361672)) (node (lf 9224227824150620029098) (lf 1144027563506122776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517712) (lf 112155286831156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 792721504743063564) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777367054) (lf 131955087138892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 1135009369000722460) (lf 13893165191) (lf 13893165191)) (node (lf 1621353597059760200) (lf 131955220398144) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3211569) (lf 1044923084413141012) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3252619) (lf 140750240350270) (lf 1122313)) (node (lf 59926672416781) (lf 9371783738148436525072) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523123217) (lf 9298059819944828796958) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363561) (lf 134155385176180) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43432789794823) (lf 10939170844) (lf 1153049059365027882) (lf 43432789794823)) (node (lf 132503030833297) (lf 94561490010136) (lf 132503030833297) (lf 132503030833297)) (node (lf 1007709) (lf 139654083887144) (lf 1007709) (lf 1007709)) (node (lf 1711436585663037532) (lf 1098966279136378888) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 46732801187861) (lf 878304193461829676) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705567) (lf 900806791724777500) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 131955220398132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 846770197829599244) (lf 3293453) (lf 3293453))) (node (node (lf 15033704592) (lf 139654084190334) (lf 15033704592) (lf 15033704592)) (node (lf 119310502109321) (lf 1144024264971190300) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 9371864833728054919240) (lf 7315742763) (lf 7315742763)) (node (lf 3244351) (lf 1153018271562596372) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 792723705108496420) (lf 1138823)) (node (lf 1026915284114751620) (lf 900799095143366672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 139654083887132) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 8265096221399022469198) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739467) (lf 107212047613968) (lf 6494019616045590200356) (lf 1006739467)) (node (lf 130303739076749) (lf 1080980468465827856) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 837764092583575592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329415221) (lf 122608164356138) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898509) (lf 123151745048604) (lf 1098976173398556722) (lf 44531361898509)) (node (lf 1387172460461588500) (lf 927843783054671896) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810525) (lf 131952938582060) (lf 1810525) (lf 1810525)) (node (lf 69827243663423) (lf 801715505831755784) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1261056275853262868) (lf 954865381221621818) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1614019) (lf 94561490010140) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 8265060181606887161914) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 1153002877996924942) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 801734202898137130) (lf 2483134469)) (node (lf 57727112241161) (lf 1080950781651435536) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 1080958479172468766) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 950340894631034892) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143932939) (lf 13086457880) (lf 1098981674178215972) (lf 42333143932939)) (node (lf 16040583345) (lf 112155286536216) (lf 16040583345) (lf 16040583345)) (node (lf 679959) (lf 954865381221548072) (lf 679959) (lf 679959)) (node (lf 2007273) (lf 17181409363) (lf 2007273) (lf 2007273))) (node (node (lf 88520417992841) (lf 878304192522305566) (lf 1062977068025610344) (lf 88520417992841)) (node (lf 138001528627387) (lf 1008916274136809496) (lf 138001528627387) (lf 138001528627387)) (node (lf 16980353229) (lf 9298167914032467279916) (lf 16980353229) (lf 16980353229)) (node (lf 17249067233) (lf 140746615816200) (lf 17249067233) (lf 17249067233))) (node (node (lf 837756402512576650) (lf 16107724864) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289221) (lf 116553870114844) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 927851479636181056) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 1098981672701820942) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3228009) (lf 1071954578587369522) (lf 1105927)) (node (lf 12550758539) (lf 1080958478232944656) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929432590) (lf 9297996769550045495326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 116009886548010) (lf 16175194343) (lf 16175194343))) (node (node (lf 112709673787525) (lf 16106414104) (lf 1044926379995037734) (lf 112709673787525)) (node (lf 1450033) (lf 1008893184392282136) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 1008918473160097832) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 846758102933078024) (lf 17114816747) (lf 17114816747))) (node (node (lf 10403094675) (lf 1144021518340046878) (lf 140753326932048) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1144030862041055256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474209) (lf 16106651700) (lf 141302345474209) (lf 141302345474209)) (node (lf 3318163) (lf 1044923083876270092) (lf 3318163) (lf 3318163))) (node (node (lf 105014032031887) (lf 1008919579315667022) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874309) (lf 113254932676636) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059530792) (lf 1135023662652096576) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3195187) (lf 140748226986004) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852209157) (lf 3375485) (lf 127554087092304) (lf 40133852209157)) (node (lf 97318390292621) (lf 954842291477413904) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 1080976071358775326) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856689) (lf 1004399484933111844) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961593097067841052678) (lf 10939269148) (lf 882808892869345328) (lf 9961593097067841052678)) (node (lf 11289668610479358230546) (lf 131952938418200) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1007643) (lf 131952938483756) (lf 1007643) (lf 1007643)) (node (lf 141304224719085) (lf 846766899026231304) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14228299922) (lf 131954482970668) (lf 14228299922) (lf 14228299922)) (node (lf 17114325179) (lf 1008893184392282140) (lf 17114325179) (lf 17114325179)) (node (lf 1876163) (lf 1144030862041055284) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 8707655913298387664908) (lf 3244303) (lf 3244303))) (node (node (lf 417827) (lf 79166716444688) (lf 417827) (lf 417827)) (node (lf 972888033719779464) (lf 131955086163996) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 9371900862525073948744) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 855787293226024980) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 140750106034196) (lf 548869)) (node (lf 1351717) (lf 954842291477086224) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 131955220398108) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 9372081006510169096264) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 140753058922600) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 7527172381168909221904) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632368042000) (lf 8265096195010743402526) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1085498367919587504) (lf 1044951123033391140) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9731956871) (lf 109964249595932) (lf 1098981674983522352) (lf 9731956871)) (node (lf 12550824083) (lf 109955995041816) (lf 12550824083) (lf 12550824083)) (node (lf 2056413) (lf 7527109346167288709164) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 846767998537875464) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1677910035) (lf 116559171977268) (lf 1677910035) (lf 1677910035)) (node (lf 2089151) (lf 3489988636) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 139654083887156) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 1044938477039058956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1044925284241702948) (lf 1335435)) (node (lf 10847144904496058220550) (lf 131951059238928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 86865713889310) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091621) (lf 9371954912317672259668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033517067) (lf 107212047810576) (lf 792723699739787300) (lf 5033517067)) (node (lf 8707709976289488486540) (lf 9371954874934276915216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406084) (lf 1008900880973791272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662549) (lf 1071972721200316458) (lf 16443662549) (lf 16443662549))) (node (node (lf 44531361882121) (lf 16107462684) (lf 1062953978281427006) (lf 44531361882121)) (node (lf 1564823) (lf 1144016568389681176) (lf 1564823) (lf 1564823)) (node (lf 6241820749) (lf 1080973873275011116) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 1062952875280138248) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1946378259) (lf 1144016568389754938) (lf 1946378259) (lf 1946378259)) (node (lf 55530505183301) (lf 927836086473162780) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 8265096210403906191418) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 103364831592462) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 1062942981286101034) (lf 9463472261)) (node (lf 1400875) (lf 927820693310341136) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 918821190502875166) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 950352989393338382) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 13086654488) (lf 140748494864420) (lf 42334217805837)) (node (lf 16040583339) (lf 138546786828312) (lf 16040583339) (lf 16040583339)) (node (lf 1777875) (lf 112155286831144) (lf 1777875) (lf 1777875)) (node (lf 140753864818904) (lf 17181696080) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 97317584773261) (lf 927848736225869854) (lf 140753327587436) (lf 97317584773261)) (node (lf 138001394393259) (lf 1008918473160097816) (lf 138001394393259) (lf 138001394393259)) (node (lf 778271) (lf 102258876825652) (lf 778271) (lf 778271)) (node (lf 17248952545) (lf 720657313635139596) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164980977407000588) (lf 927851487487967304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 102258876825628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 954875276826345536) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 747685509006147604) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 12617777232) (lf 10134560903)) (node (lf 26941055131661) (lf 1134986279256490000) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998050958) (lf 1008893184392560670) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 12617777235) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046280383705464964) (lf 139648916504600) (lf 1153019372550635562) (lf 7527046280383705464964)) (node (lf 1369121227708629008) (lf 3489988632) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101272277) (lf 131955220398120) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 792721504474628104) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 13086752808) (lf 1220629) (lf 1220629)) (node (lf 138551150198956) (lf 139654083887128) (lf 138551150198956) (lf 138551150198956)) (node (lf 1153045214564909216) (lf 131954817695796) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 6272631652368769122316) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140077751713934) (lf 1135023667417153620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 139646432968732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 138554572243008) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 8560036929110215540756) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 1098959680724140052) (lf 548883)) (node (lf 88255274414894044227608610) (lf 1143993478645219344) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15772262603) (lf 131955623100444) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1080980472492359756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79174032212100) (lf 3408255) (lf 140753461575790) (lf 79174032212100)) (node (lf 97318390243469) (lf 9371846788543219826704) (lf 97318390243469) (lf 97318390243469)) (node (lf 1990867) (lf 1080987066475216926) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 950352991003951142) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671480971) (lf 112163272884252) (lf 1044931877553176624) (lf 10671480971)) (node (lf 1089973376418857106) (lf 123151745187864) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728715) (lf 9297996777246626889772) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 846770197561163784) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671546515) (lf 16107724852) (lf 10671546515) (lf 10671546515)) (node (lf 21475369022) (lf 112155286634524) (lf 21475369022) (lf 21475369022)) (node (lf 1597603) (lf 1008908577555349562) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 1153029266142167052) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 140748495519780) (lf 7158066364012550996100)) (node (lf 1892519) (lf 6346391609265000529936) (lf 1892519) (lf 1892519)) (node (lf 100344237589254090412032012) (lf 1134993975837786142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 1144046261780856928) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 900827137522073616) (lf 846774597486788644) (lf 13624254603)) (node (lf 12819243179) (lf 86863432089624) (lf 12819243179) (lf 12819243179)) (node (lf 9003002017000365523092) (lf 4295393320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 122608164405296) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035389073414974177288) (lf 138551552344092) (lf 1062957276816310340) (lf 10035389073414974177288)) (node (lf 34638576115755) (lf 116553870213144) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 1080976072298299436) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099197104318) (lf 1153025967338799112) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2080595979) (lf 112155286855744) (lf 2080595979) (lf 2080595979)) (node (lf 97926681115943859833552900) (lf 1135001672419213340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1080987068354265146) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 846766899428884494) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 103365905481776) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 1143993478645350416) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1134993975837884446) (lf 1695823) (lf 1695823)) (node (lf 1648386740300103758) (lf 116008409497620) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 81000834017453136398098442) (lf 13086752792) (lf 792724799251415078) (lf 81000834017453136398098442)) (node (lf 16040386703) (lf 86864908501016) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 16106651688) (lf 1728711) (lf 1728711)) (node (lf 8389615675) (lf 846753704886501384) (lf 8389615675) (lf 8389615675))) (node (node (lf 792713258540826760) (lf 954870333990141982) (lf 140750239694910) (lf 792713258540826760)) (node (lf 102816351084699) (lf 954876376337989656) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826975) (lf 1135009369000722484) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 738678309214519308) (lf 3195139) (lf 3195139))) (node (node (lf 10551960965571011592206) (lf 927853686511222860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 954865381221548060) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 1144026463994478656) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 103364831641620) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 134153036365940) (lf 11208417415)) (node (lf 59926403964941) (lf 7822257235954015617040) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412365) (lf 7822320294045380313118) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107241) (lf 10738098256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 10939072540) (lf 140750106214442) (lf 1171471)) (node (lf 11879686289) (lf 16106455064) (lf 11879686289) (lf 11879686289)) (node (lf 1843417) (lf 1144030862041055272) (lf 1843417) (lf 1843417)) (node (lf 1711436586065756252) (lf 87970057682952) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 46731190542357) (lf 138551552344104) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244511) (lf 86864908501020) (lf 35738356244511) (lf 35738356244511)) (node (lf 827459) (lf 131955086164020) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 1153011673955860492) (lf 3178765) (lf 3178765))) (node (node (lf 15033704606) (lf 1144037463741677664) (lf 15033704606) (lf 15033704606)) (node (lf 110514274869385) (lf 1008916274136809500) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 8265060189303468556360) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 846773496901402644) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1153055654958497812) (lf 1204357)) (node (lf 125905692565637) (lf 79168327090192) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 1135030259721961500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824868412175078228012) (lf 9298167931624653324364) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 109960827576454) (lf 13086556195) (lf 747687703466000420) (lf 109960827576454)) (node (lf 130304007577741) (lf 9371864802941729341456) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 1144046257351671838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1126034063570387122) (lf 950356289807319082) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1187857) (lf 116559171977244) (lf 1062952878098710578) (lf 1187857)) (node (lf 64324987297813) (lf 102258876825624) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663131) (lf 927836086473326636) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 8560081958509419560968) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237127) (lf 918841538850160698) (lf 1237127) (lf 1237127)) (node (lf 1597507) (lf 16106455068) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 8265042167208377647162) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 1153055654421626892) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 91270203179046) (lf 2483101701)) (node (lf 57727112241189) (lf 7526983229984559317008) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 774706001621647390) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 116007604191240) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 131954482741264) (lf 103365099520036) (lf 13624500363)) (node (lf 11879637135) (lf 102258473926680) (lf 11879637135) (lf 11879637135)) (node (lf 729111) (lf 138546787024936) (lf 729111) (lf 729111)) (node (lf 8523800679) (lf 104466221785150) (lf 8523800679) (lf 8523800679))) (node (node (lf 79724190736521) (lf 878296495940796446) (lf 130854501072976) (lf 79724190736521)) (node (lf 105016045559987) (lf 139646432968728) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980386013) (lf 1080980470344876076) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002353) (lf 1062924286098538504) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12550660251) (lf 123156241842240) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 109955995041820) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1144046259230720058) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1153018271159943182) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 140749300826160) (lf 13221666949)) (node (lf 15772000427) (lf 7600833256674315042832) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 7822257243650597011486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 116009483894820) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787531) (lf 116559171977240) (lf 1044938478783889446) (lf 112709673787531)) (node (lf 1071953479747289230) (lf 918821190502694936) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 999917878626533526) (lf 131954817695784) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16980599019) (lf 846754804398145544) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 131954482855966) (lf 1153051260133146692) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1008922871206674456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457348696) (lf 113254932676660) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 103364831576076) (lf 3260675) (lf 3260675))) (node (node (lf 88521357615247) (lf 1135019269370642508) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503777927) (lf 1144016568389681180) (lf 15503777927) (lf 15503777927)) (node (lf 1621353597059760168) (lf 1135020364117164096) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3244337) (lf 1062937482922655764) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 107762877595716) (lf 13745036271623)) (node (lf 59926403915789) (lf 900799095143661584) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 9371846796239801221150) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074417) (lf 17181696160) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961376916589078724614) (lf 13086654492) (lf 1153051258388316202) (lf 9961376916589078724614)) (node (lf 131953275011216) (lf 837764092583575576) (lf 131953275011216) (lf 131953275011216)) (node (lf 761883) (lf 94562295382060) (lf 761883) (lf 761883)) (node (lf 141304224768237) (lf 140748226887688) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 83418980840614172431630340) (lf 94568939257900) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1432213954964701214) (lf 918821190502694940) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1892581) (lf 1008922871206674484) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 8707628891700623392780) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 139654083887171) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 927853678659469340) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 7822347338732888768584) (lf 7449960491) (lf 7449960491)) (node (lf 3350935) (lf 846774596413046804) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 801730904363253796) (lf 1204359)) (node (lf 125355399856260) (lf 918813493921284112) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1144052852273938460) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 1080987069696442446) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885787659) (lf 711647908310794256) (lf 846770199440212004) (lf 2885787659)) (node (lf 130304812884109) (lf 9298113855443775946768) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307415701) (lf 94562295316520) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329300565) (lf 950367284923760682) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 26939175854089) (lf 123156241842204) (lf 140749434388530) (lf 26939175854089)) (node (lf 1564851) (lf 954865381221548056) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1135001672419377196) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 855787292420718600) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261056275853262856) (lf 954870335869190202) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1630403) (lf 837764092583575580) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1080976073237823546) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 738678309348737038) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 103365502828586) (lf 4630618117)) (node (lf 26940786647049) (lf 9297870661063897497616) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 9297933719155262193694) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 87970326142988) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944059559941) (lf 89620801110040) (lf 140750106165284) (lf 15944059559941)) (node (lf 16040468623) (lf 113254932381720) (lf 16040468623) (lf 16040468623)) (node (lf 778263) (lf 1008908577555300392) (lf 778263) (lf 778263)) (node (lf 2007257) (lf 17181597884) (lf 2007257) (lf 2007257))) (node (node (lf 97316511015049) (lf 89620801388574) (lf 1099005865044639848) (lf 97316511015049)) (node (lf 103916399648939) (lf 131954817695768) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232471756) (lf 9371954890327439704108) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304358904033) (lf 1153055654153191432) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1279038238836817932) (lf 138549404860480) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167502018) (lf 123151745187868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1008916274136809536) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 140750105985038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1098976176351641650) (lf 1006706695)) (node (lf 15772115115) (lf 9297933711458680799248) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717199) (lf 9371783745845017919518) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 122606956314666) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552868493) (lf 16107462680) (lf 140748629082150) (lf 112711552868493)) (node (lf 35737416605737) (lf 131951998779416) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385241) (lf 131955086164008) (lf 5973385241) (lf 5973385241)) (node (lf 17114816699) (lf 666607517010395144) (lf 17114816699) (lf 17114816699))) (node (node (lf 12013707411) (lf 94568939094056) (lf 140753461166160) (lf 12013707411)) (node (lf 139100906021037) (lf 131956428505112) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942040) (lf 138546787123252) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326211) (lf 1062937482385784844) (lf 3326211) (lf 3326211))) (node (node (lf 8191075032088930599054) (lf 1135020368882270286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 116553870213148) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353596925313064) (lf 1144030862041055296) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3227955) (lf 846766899831537684) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 129753110380624) (lf 22541666230281)) (node (lf 130304007577771) (lf 1008885487811166224) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 9298077834343338311710) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347121) (lf 116011094540324) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87420906365067) (lf 13086752796) (lf 103365904826416) (lf 87420906365067)) (node (lf 11289920815357093109794) (lf 1135001672419213336) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 104576584825608356753915930) (lf 1135001672419278892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719037) (lf 738665111048454152) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 116558232961156) (lf 1144021519279570988) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325087) (lf 131951998779420) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 131956428505140) (lf 1876131) (lf 1876131)) (node (lf 3293455) (lf 1153018271025725452) (lf 3293455) (lf 3293455))) (node (node (lf 1351843) (lf 711647907975200784) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 1135019264605519900) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 1080987069293789256) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 103364025778196) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p39256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9223aac3691dfe07dc1908f09046608922b6c09f06d23bfc01e8f2d03ee1ec42b6824d049215ac2fa832f22d23cdc7918f1d052a3c543a8c23306423c222b6c7cb0eaa1f7c2b68f090f921d443de87b106d23bfc01e923d1e6e16848b4823724933cd4923c6c11e79491678483691dfe1ec401e85a122d2490e11b91fca47b0da477f81f7247a45a42b48224a47b0da491e8efea48313a426b523d9e4608cc14a8f148adb3cb42b6923ca47f19bc2f6456d8f620da477f803d03ee0cbc91f82150ada0bfa91fd23f1e6a0da477f83130d7a3cea91fc8630f620da477f803d03ee166c8b4821504823c547918295247e3cda91dd23b1e6148fe2fa861514aa1064798923b247b0c8478e523b86d23bfc18883131dbe3cec91cc0570c0548de3eb885d90ea217291ac5f90c7948ce0dd81b9005d48c60fd87bb0f8e089c004824c8ee321ec3b846678cce1642917c7cb242646ea916c5f71e711d2e3a58010a4571d3c00852298b6a18f2913c5bf0bad489643a8866a4471c3437d916aa4434824175521f873a0f1e21f83c6a43b0e642d18495075d08860ff8055044110ee21d84350a350da60ff836904c6487410d436986d23c8a90cc8790fb51e5e0cf87638ec61e5a38cc51508911c4638885070e3133e61ce83c68ebb470c43243698eba3cec1b48d2f1e62168c90c85b51e6e08647688447085633e41408a551e2108660ff80510532086252ac5f503f6295290cc75d1e7634bc79885a3073207fc10d821f05020a6414d803100aa3c447688f371dbe07ec04f85f50856125412683af240b1f1c43c88068ebb07fc2dc875d1e460a0410d51ff8ee2470e43d87d48ebb16e40ff821b1e463c448ff8f370bea07ec14c8d2f1da23cc404f842b0b3e488a1b4c36904c6470c79d91ff0eb9470e0ff921d043e015476f80511da200c41b482631a5e3cc41cc92050b463c8c140829b1e223cdc90c809f085609348f591c2a43b0da490e836904c616d49108f111e6e48642c98d2f1e62481452ac09f0856488a1b4c3691e2a07fc10d82190b6a014479b921f14a947160ff91c4a4471854431874d8e9a1f1c12647618ec221aa903c8790f7548160fd8f11240e07f478e81fb240a3c42910d20714a9487e13a8ed0a43b3b4414c8f22a437027c21591c1049d34be0ff80590b76087a651c59d073200fc21583af0d46185a52acf3706d23c540ff91d10436086479885af00a23cd47688447085634bc52a8ca3059e1a1a90ccf3706d23c540ff85f10bea3ce4788920723a2086479880511da2111c164842b14a91d7679b81ff0b72086c10f803100a2016402a8ed11e623b7c3ae85f524311d7679b859f08560e6430a886710d21d543ae880b0eea0ebc0ba80d1013e48669038f10a3fb47f479a521790c6185290ac7bb0e9a21642eb52138eaa1efa230c39f00da11842e583d8a38f471c78852118bea092a907c63b241b17ec905c5fd0a3548263dd88790fa5481e1408f22a40b07fc90285790af63c8c19f830f004a0982902c1ff0442005400b91c7061e161c1305203867e47ba900c7d305cd47fe14d8f22a3fb1ae479e51e5813e099c1244369a3ca0da28fdc7bd23f321ec3e451f782b20bf23acc7590fc147d68f5876ea3e70e7402c85bb078547c61ce80590b760f128f7c5ff04c147b627584ac8f1b07e4112417782ee1d743c651eb90f21f1a8f4c5ff0c7d479e3de887b0fb911360a38eee888f11342828446a3cb0a3479151e3882211228f0c0d123bf21a48eec83f0ee9476e3b991d990ea202a8ebc693061d0da60ff91d11e62474c10d80551dbe014476880310732164c2d785b50b723cd479b8f3b085612541d7880710161d343aa87bb0f8e219c8eb8f1103f617d404f826f049e185c19686e706d23c8a8ebc2b305620ab479c8ed91e1216fc03191d583f208aa8e9c1ff043147460ff80590b7608728e7c8750f6947362d080410429472e30480b704c147260af8693067e0c3a8e3c33f1e4547162dc8693061e005c1104ca39e1208ec65151c38ede201c0688175075d214e3aa88530ae9470630a87c710f2218a52aced105ba3b640a7811b14a946fe29984e70ac1190632085790c8946f637d82950c7946ee0fd8063044d46e644687a4a36f16cc38751b3a36642e28dac3171db946ce18b9000880b018420251b18a9213b42b051af8a92122c27384d69e0308ec1198f00a35b152427787470ac546ae2a5918ea35302b413e80e2a34f0fcc1f684d6a34b180433651a38dc61b842c851a1a2ea079c0da802e880b170411443ff880a132c1ff4603873a12942db83c68c03180c300851aa33f210c2efc881106117762ef85690bb9467641988770f39466e29281c10aaa46663cd91979102210a8cac409085d12fe26284bf0e41464e2a583cd081a11928c8c6d904a60d7c1ac518f879a11a28c6c3cd0a9211928c5c6df0e5d46262a485350abd461e36c8716a30b103422151838a9a1b7c39982c906b1460636f8695061d45fe3d2888d0f1d45f639087ad1096224a198c1ab066145ee304851aa2f30d1405a826086ab202443d882a86a70d5428c8352a2ef16fc2fb864ca2eb063c0d981e68c4318843198590a2e7188c31a8590a2e306dc0f0516f8a82136c28f8556a2db148423e842e8aa7138c2a9516b815602bc28d516983ee08428b3c04f01c9) (ReplayFast.packedGroup 6 0x1c7968f23065e3c4419681f701de018c16d82230c0a1eec3de887910f61ec43a780ed041e0bec1158ed1007a0274108856f002108ae10180ad050e0982076c20306d23bfc138924b015a3b42002c0071e5a0d0c78e83691dfe07dc19d8f3b0626169434780ed065a0cbc78882b1055a0acc76c8f091e72018c2e1822b0f761ef443c887b0f621f74180800524ae0852076c3431e3a0cec79d868f06d23bfc18981f70c063c440768f09056e0f1c76c80a304a21f2c43a87df05fd03b63018f1106863c7419d8f3b0d1e0da477f831303ee0bfc3f0886f0f821f342b68ed9057e3ce42fb85c301d915b605180630ada0942301c3431e3a0cec79d868f06d23bfc18981f705620ab41598ed91e123ce403185c305fe479c11543c7855a0ae49168f1086771aec79e420b8276038a076c22b00120942003c3691dfe07dc1e38f1101da099478a82b505760af47848ed91e72018c05185f70b86001c12887cb10ea1efc115400786d23bfc1e38f1101da09b479b82651e2a001c15a8f09046e3cd433e82bd1e72170c2fb82bb1db2018c1358ed11e46082c13183431e3a07dc196833b1e761a3c301857510ae1fdc3e2822a8c0716a471b8e3907323cc421f80530c8a488c07543c7800e0da477f82af05823c541198f0881db001c1b48eff03ee0f1c43a87cb01da3c541198f09059a0b2c65143c786d23bfc0fb87bf078e0ad415d82bd1e123b6479c80630b8608aa1e3c00706d23bfc78a8233064a3c2219ec29f24e10cee384829506c5001e1a18f1d06d23bfc0fb80071e120ad416082cd05963c547888f391db209942fb87c90f961f4443a87f70f6a21ac10783131e764944168c3431e3a0da477f820f06263cec1888edf03ee08440188045078e3cc479b860308321852003c3691dfe07dc91d8f11000e3cdc2d085f504da0b4443a87cb049a000c004821124ce088a168c1f70f6a1efc10880010445001e791923b1e220da477f81f7000e0cb416882651e2a0aec15e8ed91e72028c2fb85c3245e0942168cf23000e0cf419d832d24763c441a18f1d06d23bfc0fb82d1249a0c4418988791dbe3cec3d8920b078e0842003c3431e3a0da477f800705a20c4c79d870906c90b4691d8f1106d23bfc10782270f623b6443c82d12461001e91d8f1106863c741b48eff03ee098c1328f1505760af476c8f390bee170c8dd87bb0f7a21e443d87b110a2498492c8f3b0b4a1a3c10980070ae949861a18f1d06d23bfc18983630e123cea91dc3691dfe080c15782c71e2a3ce42e1878d0f7621e443187b1247609c41398ed11e463cdc19c9244a4773ce41a18f1d06d23bfc0fb820f06263cec791833924c23cdc2d085f10c2a084420c80452475498614492598e120d8a107c3691dfe07dc106820f00620114020803d0b4216947988edf1da23cdc79d843f0c0549162ff80ad051609828e1d1c30f65490e38485b10c85482e1b48eff1c6e38e490551c7816a146a076c2bd245a0da477f81f70576471a074c0e9002a03b2905c5a70b423cc479b80570876180a8e3c74d1db11d46102875099473ce476c87c98bee1d32113c06303ee1f2411385690ae2083c935874c8f9307dc3dd87bd10f221ec3d887c9041e15ac3a6475182be475a3a6c0a30499185e29984aa86870d0c791456d8ae208aa226c39908560eba1a1c3211e120c7c3a6830706460cb43a883691dfe07dc71b8e3924a60cfc1a183411e2211348e38f370bea48443e587d110ea1fdc3da886b0ada3b4414986171946013c1b580eb030214ec8b54ca386d23bfc0fb8edf0082473418b821124863cea30bc2930832185c3bac6e706d515b61b48eff03ee3c2490887d10fee21ac3e7883f0eea1f2c43a880b0f6a1f1c43c85f51c6e38e401e809f0ada49841089245046e3cec79a83171946496476f8f3105ee0e7402b91a70b5a045c1e184190199471e1b48eff03ee38dc71c8295238e49bc768803d24d209243e587cf10ea20fc3da8775042208dc79a867d0b520bdc08b80cd08320dac31f870d241549be9329270a38f0da477f8edf24c6010479d831724c111363a6833f1e221d441a0834306d23bfc71b8e3904c6471c1368ed11e6e4994937844d01d149c602780eb24df488c1b5526d8a3645ac21b80eaa4d747ac3d8480d907e20328e3c3691dfe09ac8e35269813e027478882b11db1499e90387b0a4cb10e4220851aa4c70a54384836aa4c30da477f81f7042a1ec443c87c7049609242fb80a31e720afc76c474da4ae1d441b48eff03ee0c7c7918361052609ec14a8ed11e223cdc2fa809f0e9a15b292fc15f24bb013c0bc525b886e146a92cc6811e79495e13183611e4549562fa86168eab027c068475186d23bfc78a87510ea9480e1cc849507591d561908f1506d23bfc0fb875510f21ec4791920324a6084401880411dbe057c0bc525386d23bfc2d292531e75480e10283691dfe098c138826504e63b447888f37015a480a929c3691dfe49462cd91fc878f16c41b48eff00620114020803d1e623b7c768839d094a0f1a3aacf090eaa3c52918cf390b8617dc918524f813a046c06447558f8e1eec1b48eff03ee1d5411185710b8600240318f391db24944126924ea4a30da477f8265249f0b24788524d8f8e1eec12582490ae20024113524b86d23bfc131826504c23c4291ec1f704ca)) (q (ReplayFast.packedGroup 6 0x153424484df0a5605bc93f879d10ee20cc24d83890e5a326c36986a3195549fe295927ea51b06ac0e1528389d613bc5728ca52506329a945c19d2513070c943c6030f214a160d28189078e07428bfd17f03394a0e28f916f108622043cd927f17094a060c48f36a4ff15340b781c3034a06ac6108c9d0dbe0e0c396527d9092212c4008394a4f715341c586610e6102660c983d109ad025e04b8013013149e62a6838b0e591eee2f287baa4ef1e9444687f9072148fe2e285a9247d49d61c39128a49712dc2ab47e18fc22b92334c6a70d5e199633286690b21328e1c3872c8fc31f84656924b194e328c65286af12c2257c3538ca90e7a153492b83870e6149be04083e69947137c93a8cab0a52122434c926f1946126a937d275195620d4425888724dd49d63f08cad2496329c39e84ef0a9a49ce29b855ea49749cc28f8523249549ce27185410d32155c4218881106221fc9378cab0d5a329464d848902e2126a937c6990fc232b4937854d24c232741c086bb0e5949c6330872aa4df1b2437752598e76153435286ab0da64962934c16f0fb712243ed52618d9e1bba92cc72b24af194c32c8590a49b15149265253911a2102435c54510d549460ca81e0a49b155c420888d10d71e94445886a8fc32e1492687e1193d49362958531249732943568caa8fc32e1457287e1193a06ac34c924b19561ab46528c9b091205d426f87daa4971f8464e83710d3215b443f888124931fec1c7486f8a6221ba71cc84b0f42070a651c16f1709215e26f84891c711f863f08c21193e215c6528ca31709491e8b79243871e48f6424884b100148ee24484df031205c40ce878f0f22223444087a51062074427b849aa45b147c9165231911a222a784c53d0c5a1c523f0c54f10ae329424486990fc2329c5728b8509be14ac0b7849b106a212c443856d195614dc3a18f088fc3215c3f08ca4a45b05c476f51fd86f6153c8fe520b908245ba42bc6ad19561a6442b81a3036e30845c2853110de327a8fbc25f0b21215e3568cab19361abc42b8699170a47dc64f51fd832a45c28fbc5310ada220c43b87e7110e212c3d0887f11021fec8fb8ae490df0dcc43751f792be25840b681c306360e3c0d282f906da30841ab81952346479e117832aa37f13dc377519f8bd61a2a42bc857194a1ab41b5519789c6155a8bcc721111622343fc838e9e7b15242f74f3b879a100a79cc88110fd3cde2a3836f0362074279ac8831e22126a796c8351096221c3774f1d9102204a78ac6ef0f7e45ba788c8771065215e42b8cad170a327c6518c210a9e0dac5c286990dfe1c2c784cf091935328e1b98ca29e1305d42958edf194e3bfe277855e9dbf122426d849b233e45ba76cc5450d9615b4390887f1102223a71cc49b033a38de41888810f21328e2a2852b09121a640d28c9b02ea070c3cd879d110221dc3d3883303a212dc24d486f8a8a1b2c2b6887f11021e9c447886b83a2131439048578a9a0d8436f87e1194e1cf41be872c8fc32e1426d852b09121a648b78843110220c424d87dd82de2b922f7c4ef0bdd1f6e24d87c7906621dc3ce81c28f831bbc2ab87bfa32e21fa3ddc54d0bc2164436e86530e551ed624586af0c0216423d6c6990ddd1e5635286ab0b211d3e42587ac8c8b46640e1460391021e6a2f7c5370e86158a2e7c38f0ae71e942b7c88d0ff115b636586ee878f070c17dc7a5049722343cc42258a9246fa108c0450421083e29c83b1095103b604487bb10f21d92005c5cf09ad001e36f872c800b0d0c78e83691dfe07dc71b8e39000a3c54003800b04c6099413982711e223cdc7688f23040617fc92280ad22f20d1c932800d1dbe0104188815901da494c10987b110f21f6c181868f24863cea006c04f01d5002e00380051e2a0d0c78e83691dfe07dc112811705f6002c78492471e6a09042cd820f0f6221e43e387db109e092c181800f001a056491e8edf1e220b141618f391db216fc08d85751da217c4056804f1e6e3c8c14480e284970bec0028f1506d23bfc9238f350482083c3da887510ce1ec443c87db0f8e001c1a18f1d03ee15cc8fb8edf05f6002c7848225022e001c0028f1506d23bfc0fb824b1e220b0c76c811b1da2013c05680e301ca0a2c20c8f370b42185219dc84b0f290bfe05680e285f70da477f83431e3a0c4c19d8f3a85a3094c1b5400b800a3c541b48eff04660d0c78e800703ee083c3d888790f761f6c111800b05f9089679e83431e3a0da477f86bb1e760c4c168887504490b4607680051e2a1f5c17340ed800a3c5479e836901da3bfa112c0051e2a0da477f87b5041e03b612086c11e69001e1b48eff000a3c5400382412491001e0028f15000e3cb41a18f1d065e3c4407682c31db20894768811b06d23bfc01e8271029e3c8c0fb82d10422168479b828914850b460028f15000e3cb41a18f1d065e3c4407682c31db20894768811b06d23bfc13887b310f61f5417342878b5218fa112c0071e5a0d0c78e832f1e220cb4791828706c103b60038f2d06863c741978f1104063c8c19680051e2a0da477f81f71e1208cc0768ed905923ce42e182250f7621e443187b105f63b44922822b1e6e17bc2d0827305a10bee1b48eff04660d0c78e81f704e200f410782110626166c8fe8f3a81db001478a83691dfe3c2411983431e3a) (q (ReplayFast.packedGroup 6 0x1e4e3a08d03095617bc694931b0f264cf469f47939a061d042f7933d06e2349457d8085268a34d4654816703321e4c43b87fd071d4c6e68187410bde12ac694933d1a1534a698d8525269e34a45808d39010a32a40b39342a69f0dc49a7531b8a822bdc6828085194e211443b87930332059c0b78ca91a11340698d8d00a69f1b4493f934d896a45e29a5ca2f07194d26426928d0f4720143d14d39960234a469c9347810a4d16295816f26870664943928ca5fb14dc97e5341870a06542a7810903ce142428c933f86c21c4a99ec53725fd4cee331918ea66f04240a9488b911a151444587208e5f1534330872ea4ff14942a0837124fd1f7e43a87de9a07340c0d08d1a9a0712ac99b8d02a6731b4c1c392dea66f2be42a08ca70a4a210c440879b258633da99ac74126671b4c2a69270a663149436881ab06ea4936926932f896e45f625a917ca60f4c1c529532d8da61cdc93c51ef8a9e0bcc08481e705b21a1c0da91eea657153432383870e65328e2a68ca2a653153432f872aa523153c1e69290a5bb153c96e53278da649e2992c0bb08611cbe1c5872ea5bb0e2c0f04811904220428c7c54f231d4b0606e802ea31f044c8c752b589121262945c4e525154a9e04181349a5b135c2e385ec95eb151c95a4a2f8c061fea255c1a109551e9629792c0895728bc0d292dd15ea2bec0c493250f4a22343c78799254e136427284df1a4a34d424586ad0a76129c696852f09554c960d2854703a20dcc9708d3ea54f4a9c0ce8d352647059c990c4eb19512bd651792dd26424b84680932106e64c4457a5321a6324c8427192e116014c8698c8525034a4b84580818925954c7e34c86ad1a6a1f6e29587daa63b171c26b531b8d321ab498a8d38a63314940d2854706e6327c1c752dd945e151c68d852515f206242719197108a21dc3c992dca62f05d40e1531582ea1f6a989c7e30eb7004441f875aa5db1b6497653118a4a0694610c54718414c3e0c4819ca61b0dcc1c7530b85e6054a976c38125d94c2603f819e895714ec0e181670955001e2a68006a60f345407480c308fa3d6a982c84311021e6c0e24a2f834228ba3c2c6030f094bae29792ea906b212c41a478b900a1e2a981c4ef25fd4c063c388730ffe0e5297fc5490abd2086446882094bb0b9452e4eff808e038a0d0c5490e8614dc77f4199834212dc0cc52fd8e8a4aba517c5ef25aa30dc61d8c330a82149456681ef09c605b48cb884310922114440884b10ee1e6c400879303920e540d080bb05ba0b9403a8155145d4bb62a692eca5f713f427a81c2a5f3059c0ba8ca91a69467e323919ea5ef0c540e152f5833a4bce3f087fc9953122c65444a78916129a978c0c308e204c2107c48b041d4bbe1d98446a5db1cdc330872ea5d7030c0e452e98a7a18b438752e78bc21b1a972c4d70d8e17ac1ec52e38a7a1c3a970c6d906fa4b7e2a687350e594b760ce92db82da33da96cc1a3038532a63568ca8a5af137c95352d586fe4b1465091fca5a71d0478452d182de070a2e7c5470b9d15ce1b78189071e15cc79b52cf9e721fea966c531259705b492592c9a50e0672963c37d036e460c962517d8a8a45f28bcc54522f14b162a78195036e079a961c1ab24954b0606181c0a57f103428d52bd8d52164295dc7a11096221a95cc52b02de062442b517da2fa074295bc5070a120d5a003c37d000d4ad693b81d08adf15bc1c852b38cc215343698732a563059c0e152518a12140492847ef91021fba24bc489074a125a957c54909da157a401c8051005209e4398826a55b18b422452aba2da13ec0e252a98102067a953c16f03394a8e8d1837906ae0d6418491f6a54317242f6528388fe020400252738bca186c2c8524b82da070a30dc61b0dae1c3a435c5af0435092e0d286cb06ea070c125886a995b138423f8554995314ec2554ca78a4a465a650c10903e9327e3fc8801111a212c3d288492496074264ec4ef0c2f122c30b4c21a32e062442681d10f5f20143d74b858a6a1582572c52509c6465c0ce8a43908a1f8643b87928fbb223443545ef993e1f746568545170a17bc6108373254117be2f7854f193a329c0f492a315ca290c27787e10d8e32a42f58ca1012e0204795927306d532762a78b850bde327c3ee8cad0aa2065457281f5251e0db41b88c9d036e4a0a952c7f91002223442587a51092074427b85568bdf327c3ee8cad0bde30841b98545170a4a860d28ae50312173e2e781d08bdf4a8465385ef25471d1c654456f8ade222a950cc9f170a1f746568ae5032a4a7464e929f86e24a3a94ec54f253917be2a791fd0bdd4a761bf91708bdf2e1464f87dd195a32741b88ae5251e329c2f7836720e14a3e2a28525251d494e92987a4a5371b7436d8590a533013c0bc9297804a03aa94ac48f0db61a5a3eec7dd0e7632a28f6c48b23d94a4e2a686df07061cca948c10b08c932962458ca4a50704240f34ca58a7212aa64dc48b0955129e1d884a692c316a431e495f8916129a419c84b10911f764b0895f0fc24a0c3638b85106630843ee8ca5070e326a655c5f90cde0a1a3eec7dd0a5606940e1879b11022b943c8818909be0672419cae5170a20cc6558ca4a51f138c93fd2430aad32ae4b0895f0fc24a0c363838b1937122c2a6872d0e62141c36e86db0b8a129c2d685909067) (ReplayFast.packedGroup 6 0x47961128d1b0bde0ffc79d83b11a2e34542378eef268a41f267bc4eb1a0a083a4bcc167095925de5d0849909d6340c57c897712f2479490881ef0a9e34742f58cf702921a2c34685f92436190c1d884a707f61a9c915c3cf0b21486e2d886c699ef17ac27592111a36122c4bc840307fe3cec26a83cf07a20ec468b92e51a2a11bc91c8cf706d605b47ff52118a664bfa8f2cba11a06347c298849909d62be468e87470e7617ac68d81ef1a42329c36588411086208491888171e72479409e8149011602348de86470d0e183437851bd92ee25e4391836d2379479620183ff1e760f241d183b11a2e3454204846f085a115c306864705e61a1a8e6c191005d46f60ca888ca34310b422b88211031466e2f092728f6b1a9c3da51838a864c7a78ac59f24353c0629593149dbf148c78a424b8a62092a572c54115c932b62a092a4993f151c9424a5d8a5649a252ac541193d22362a791a0910315048cd47bb8e761eea43dc51f1dbd21e62a3923a90ef14c4925487584de2952439c379230521c616f8a5c90db150465642118b4e084204cc54f01311d360fc874c889b167c22648658bf646f2430c2391e01101611e840490ab07ec8f2484b83f64842402c1f72399074e2a381d2844707e4111455b8a82156a182c1fd06090c060fe8300860707f418142fd83fa0bf2126c1fb049909260fd8248849f07ec127425183f609421d5c39907550eb61cc83ac875f0e641d7421583ee085222cc54308b1126e244849a893b122424e45598a821562390c5450e41073e2a381ce83ab151c0ea47238a8a1c8a38fc5450e3d1c9e2a2872688bb150c22e44578a86115a22dc54308b5084e0fb8212841b07dc10647eb900a1faa3c4c84b0f111e8642587a08ea721d43a9476990ea1da241cc87b1071214643d922a901321ec40447b390f61eca40ec87b10c9206e439881c8f0f21cc3c347e790ee1f9a3afc8810ebd205e440881a8fcb22043f247f7911a205a3f6c88d0fd9102e3fb840a909f1fdc438483f8fee2182417c7f7105d203e3fb880e8eff20fc3bf476b907e1daa2bac8790ae91d2e43c874a907b21e443647f390f21fca3bcc8790ef115d64278574907721542ba483990a215d227fc83d09fd205e41c84fe8ebf20ec27f440b902e102a008c75f00211d5e3ab80108ea71d4c00853578b8208a60fc822883a3151c0e8535589c615562a08554894f13a429c84a68e4b1514392521d808648723e4c1fb0f91475e10291d6a31715348c55181840a460210fc1ff043d0efe1ce83be878b0e741e24697891e1a5a0b2c49102c9086e0ff821a843b07fc10e45658a9215922b1c5490ac515862a48560895f122c25744a9891612a2256c48b0959105e1d0841687830e741e043c3873a0f0a232c54b08c9159e2a4856687b30e7c1ec426184060982233c54b08cd118e2a5846288d3152c234446b8a9611aa399c54d0e651cae2a6872a861f081418741e58a9e07920efc54f03bd45c62a7917083c3153c0f041e38a9e078a396c54d0e591cc62a68730a6a713b45c252c586f64b1296fc6d325bd49161019244a397080c8e5535189da46228bac54f22e94d162e9824307fe47448125341832a0e140f3c54f03cd4cce1e784d6a63f073c27d8458a637007c0bf455389c615040cf8a430aa54be620684488f2f1e5c426527189e21d04912c5eb0d8d47be023808ea32f0e249284d198d621aa492b4c378a960f3426b483187e2135a24cc4ab093220c461b8d1c9a131a8c6844c3789e234643a385eb23124abc78e850315f234542a484f11a3e14c48cb8185031230dc0f48a5301d2135c1b580c3079a345c2388f84a32f05bc27888570d321b1a5c2c54917093cd62a484f10acd3c762a484f10e8e159a418cd190956347c68d8af902de136c2a084890a62465c42188811062126c3518cf69017489440544999a3212ac68f85310bde344c24c84ef15f2346c0b780851a5315046944d358a624a3224ccd191a2612ac68f85310bde34d457c816f1a3a1d1c8c48499074a345224cc08509ba122424c8d439062220469fc79103312bde3518af6903f221c425881e9a1312242988d089a7720d44434d39879646541f38f1d103534d66898d1b15f217bc042816f0a8212ac68f85311a5325d48cb4d25834a070a688c5af0bd9343639d80069a171b2c29886ee8f8315043e04d098dde05d479a4ca78a82329a67dc73f000d2bde29893148aaf15042ab487fa51206623cdc8810f360722435c88110fe1bba424c547031207423c9c52b02de4a322afc1ff10d512ae99c8d03095617bc2af84eb09de13c44248af68abf340c255879319f6157c69d4d0582ce0662680c7e1033d157e2a485370e86157a67dcd0d269e350a654c16719351b5e36b86d50b2130d628485190e2d1e4e68184ab0bde1d043c984c909d613bc2788af710921b4c938481590ee205257dc48902de4a348ce849895ef34946858d35268e2bea424c54110922bdc6828d09010a05bc653897594860662424d34f1a711e4e3a093330e82340c25585ef0f2617ac97e884915f6342c0d586c719f61ab497c8d3509be4c7a4b9c7950d8d21263a085eb0a4a21240d5934f1602138c68086c6909315043a085eb12e6344457b8975194e21244258801251e0e541b6837305ca30d4528819523de4d0432b865d0f29)))) (q (q (ReplayFast.packedGroup 6 0x51be852946f213d51ce132827321d951c61369102a8df099c7b5531b80264c6aa36c05528d716e410e54698c5e0a8a8bfc18922fe2122a33c4f50aad5196293849aa8c7136c26f84dd167951860fd82650421517e8a5911b062642faa2ad45520dd50fea1f8554a8bb16d414e821ca8b70e9495a54599a7615b2a2bc0a30491515682c83132041514e1298358a8a3096c2c851f9a3f21f52a27c1ab0a620712a26cf411daa04947d14d258a4a3492a25ccad071d51260b68ae4a88f1d8430a5445835607128c2c62d2309510e3238684a8831f8496b543f911621023f8c7a10fe150f603f8198830714f4316844282fb060c00b817ca877126c41b87eb0635220623e80c3110150e60b78ae4a86f01fc43f543589e217ac1fd541d8a5650748b75433910e1e8443b543186121acaa17c015012150b63fb8798a85701440715429822611aaa13c6cb1a1148a62ff9228a84b05bc295941aa84734d4a10d199194d507e0b7852b194e507642186031a49506e3228ca6a833198c34554178a0a4bfaa0ac06923dd504e1d0851aa8231984398540f8cc2462aa06c0830265502e28f8554a813197c23154078d464982a02c3a52255500e2e2929aa80308b401753ff83620dd4368924ca7fb014410e53fb8b6217e42c853f9a3b60eaa9dac0f1276a116a9fbc25f06b14fd607881cea7e74a6c39653af83624eba9f8c80f0f714fbe88684951fe94fb62d983c2a7d706940e853e987b2135a9f3c175200d4f96351817520094f8e3cc91b910424ee69dc81cea7c316dc1df53df9a4a46642ab53dd9066155a9edc0f11f514f66316862707854f5e05480e2a7ab1b7c39953d3879a118a9e8c843268b180c79c9344a79f10243fb53cd8c5a1a329e5c05307814f2628b8448a78f0f2c689535f8a3e136c23c83a526bd4f160f38111821e044401753c381de10349b352178aea485a435c6cb10d54f062f987f6a77f198c23453bd8e6a345a7c6c3090d2d102e0618f8c8023102c00853bb8b7633e2423c827108d4ee62618458a76f11bc68953b589f6073a9d9c5f90c7d46b629991aca763180c0e053af86ea21229d6c05307854df63f0937ca75306549d453ab902a0f9a9d4c38503c14e9e29481710d46126a9d2c6ad12bd4e8e1d1816709514e86261819ea73f1454225539d89d21abc1db895ea7370e24399539990361e7a9cbc06501214e560489393803e05e29c8c38b271f1b7c396538d904e1eaa9c5c04f01c54e262078590a70f13e438f538589fa1c829c1c25d06b148462739210a70306dc0f3537f804a05e29bec7a9104a460a300c6991951117e300845f082d4dee1e68464a6f34b9c36b8712a6ef0f2c22c48398bae20e442d5375809a0f029b9c40f0a354dc627787470acd47360cb91cca6df13bc5c2536d89de1d1c97f536b821a119a9b4c189034a073a9b3c66308cd4d9637d851aa6c714942ab81a526c321048dc81cea6bf4ad42ef935d908615529adc18f005d4d663658720a68b4bec377531f87164b7a98ac4e30ab54c1e05c802ea5b7220c37752a58b6e0f0a942c40d08c549ce07783cb08b9470e8b491c305d946f620484589ce313ec22c4e378b3645a2690c36d03cd347e3ad883a8e731ce40034d1d8a62498268dc0ad01d53466369872c9a2f1b4c3954d159a321caa689c40908ad341630188769a0714949aa4cf780ae0f0a21ac43501992e8608492c495f338dc95a4a538e7a001a4bbc5ad077d12661b692de886b1d4c3b943eb8f6e477406943e99742126427583e914a60fac21a82251a3611fc98384771a260ec468e8d170f3717ac1e683fa886b0fac2f78af907d2294c03f8ba11a06347c2988499044a3bbc68d809726aa4c1c5218cf687d70fa40fa8ba1093213ac90887471a390fa61f485ef15f225dc68980851742340c68f8531093213ac1128d1b07d611cc23c8d171a2a14e42068435088a4a1425480bb0f22059c3cd443587d22e8424c82251a3625dc68983eb08e6345c23c8d15081a17bc57c8085077a341477b84351486329a682c09500ca01ac232443589d6066435d816719490fae1f48ba1093217bc57c89771a26021424584eb1ce23bbc8f2809500924b6c7e943e98bde2be44bb8d13010a2e8424c84eb1a06347c68e83e907d6484468d81ef08e611e468b8d15021614e4206846708ca191c32f83d51a421b2c6538841108a48c43f091bd077a4a121f5c3e91a3a17bc57c89771a2602145d08d031a3e126439d87471a42346c0f786cb194e11cc23c8841108a345c68a92310fc2042c29c840d250a119c23283bd0c8e0f548de43e99a3a2be44bb8d1309ca17bc0428ba11a06347c298849909d649a409e814924e6484468d9355108a20543f084350ba60fa41f583c907960e8c68b92850a0a119221acd1309ca0214275868d0d1617e421a92850a72190c2d88d0509594a162758d05095110d668983a3009a16cc1f383c307920f2c21a84651a2d49ce57c85ef010a2e846818d1f0a621d1c68d9355108a1f8496d8198a4d30214002524b812a012402684aca477012402684a8a3cb065c03584d692f30eec4af497792ee2e8457c849909d634742f591e500ea089468d84e30916329c42287e119ee34544bc846f1a2e067c0c28c3692f3479404680750bde41f44bc82f320a125e61209025033208748e885b912f1) (q (ReplayFast.packedGroup 6 0x54c2528ca6d14a1215e35188569dbf1a8c76f55a38bfe568aa84c2672a5151c6132947090df069443754bd815a5422a0ec04b23a54b760ca92dca74f137c9d3421183ee0842226c03f0899472610291c894bb139c52e524d82ea5072920c6cb06e649321eac46908ce0f54a5e445f89164902059c51b0166117a8d0c409234156de57b84fd1a1156d60db854f0db214f428d55b38812549aad8c4e309be278a796c6a31e594266273853312bd3c5e1d0839f021a1192785c6e50a353be603a814a90c33be478b8861213208fc78555af86ea56b639095ab898a07421a5c34b0a35273ea1a8183138f273c2378479138d273e4e784731389060e1ce83a1030550161ce83a10a7a18b422550d188da5012854c3a1073e502278bcef91e2e42a411a90d0a86b0e741cf9434ab5313ac25455a79a06466496155a582e205b448d55a384fe18fa7e6cfcd06263f12ad0c9b1074a26d220ac9d9139a0e944f4410382061054232472b8e761caaacfd5230c7617ec3954a5d8a6612a237ac4df14b91bb637684f50de9494e2ac925303a53a7627a84fd18413a067578e811d39487e02985b3243d567623d8dbeab37197432b8590aa5f0814101835a880b018ca9741f983f21012a0ac14528295666034808eab2f52b42eb4e8184ca3a02acac01901d5564e75d8eaf04e63a02ac8c5af27f9563e3c687ca86071a3c1814e459c8a3a041388eaeaaef00f42559576ab1b1da43e5558b83622122ac4c5af2b0f012c10e55858112560e3b587b6ab0317b4abfc5810c7d55f62158d22aaf719f417b55798a1a142ca2945cd85a617343365577a8ee0852a00c25528012906520836f14e93ac690991d490eb167c43a4e958d1e05641804e938bea0932748c5f10c293a2622891769cfb3a0475782331d2539e673e8e891cf2090474a4e89847608cc7444e7d9cfa3ac411b8e90aaeb499caaf5477a8ee0322ab9d1dd019155c6365924caadf0dd4669478da4261e32ab6c0612aa955ae051824caad30184114556787c61762ab2c7b1240e1e32ab1c5f7049955862df85d8aabf018caaa555d8ebe210a612ccbb184a556e1b98cc2aab3018c11455578f62481c11155558b8608a2aa9c0a32a6955463128590a6af018c9ab554f834a14940e0540b89b6502aaa6cccd199211bc663554b811255263b487d6aa8f08a4aa2c5d92a8720fc3e2420d807a0832aa0d26b049954fe2788094aa7b00fc1d591db019554ee01b9168aa7316fc2cd94af2a6f00f48b455358bee0b9c8fc824caa63018ca98553385ce47fc06655318b8254be1739209045154b62b485710c2954ae044880f0ed954a604f824caa4f0f2c2398458aa4b044c96254d1808e04dca684df99bf237c42398e0a9bf311bc23c8df8aa4717e431d53a589d614ec9d255218cb60f4c231551f8a72103431483bb088554761fb85ad009a0f1290dc5a92435546e27084730aa9546627094c4aa2f13842ad551585ea1a1aa89c4b30986155492981d088af224444988271066115c2598554aa23490c2ab550f9ef6429413b9102aa1b01342d683f70785542e2ff85b5050a18faa84c28300a203aaa83c28529bd3c1629d853d19f13bee2d985b70e213be677d82410476091477c4efb9df6090c11b8f04a127541c8844efba1263beaa83d0bf04e23e2aa82d0b91f0e09c4880550380920252a7cd4f9217d53cea8194f31eea09b47b554f384de53caa81cf89217609ac87654e5802a5392683c23704764292528ca51173e030c68355018b6a0872a7fc32f21dd53f63c5884ca9f7030c09a54f99f1609ac87754f78b72086a536d4f7018e030453654f7943203145e554f5a16e3e1413890fea9e709dc84f51b780a2474a115c60504551ac629d86b1236e257aa78c7910c0606faa77c1ab1e014c169828554a6bb180c9ae54ed906e1fac18e50178626405aa75d0ad1ede09d486454e9865e4132a73c26d1fad424e11e90929c73508496147e9863638e43f454e5804a0602a71c52502da21faa70d16b296a038aa6fc5b5043553760278180a9b714bc06381c6839314cc2738562837f06fc27b81c8a9b3282c23e8b488c4f14ec31386b10e1d535e22d94d589e61552a69c5210aa9534605480e4a557210c40b86030a4a4aaaa67c055095d533602a80590951532e32f868a9a2b345438954c986da4c42a63c65d0d1553162918554a7634ec43d354c192be530464d54c39936257c0af94c180ae05e2a5fc5070a120d62a5ec415005d52ee234846709aa52e628b81e6841f13a410745fd8bfa105aa5bc4e9080552d60278053095134563698d14a9670404083802ea8bb0144a2e54b189c6155aa57c5d9295b20fc3dc54ab8a2a110aa54c1b703c5529e2849190a94b133426a8400a947494c9aa54a18366063c0f0549f8d4621eaa4ed3f107554b2e0d292caa9370624a2454998a7a18e438a54978bb20224a4ac76b10bd524e4218ca6a5934b249615491808e0392a47c40908b53d260638f48a91b05d47ee548b836e464242bc17110ad52261298352a90f05b47e7535b83264d6aa42c5350ac9520e0b68fdca90305bc7ee547f834a2122a3ec0c30a5e0712a3dc4170a35215e29488569e5b3cb424d54798dba1cca88fd161223e0c4c8635477a39e1dcaa3ac6110de151bea37947728ea4382a3bc26504e23dd2a3ac26b1ef5) (ReplayFast.packedGroup 6 0x5cee2f583feabbf138caef483ba966053a34fc69b0d3e20ea738c821237203c40ea81d3098639c2b9cc18903a95cde2719680ae6b0e1cb6a9398ae670de4b8c92a2ac070144b015731882202e2a09c48d28255cbe13a8394ae575cac6e0572da14643241378f6eae5711fc54057298a4615b2b93d1e501255c96086840cae4718e438b47bf8f7e1bc2b90c2e305ca17baa8fc22f05a910362068466a773122c2a5840d2a42547a95fc54b257d13e623b80f1104246e427e84f927715c7e1de84a8ab831034ae0466785a60b641178666ae3308bc16d53b5ae324ed2b8ec80910b54ed623b93b4ae3703c49da971989861172b2dc40d27a553563d591b9104e2104a6a8458aa3f547cb2d571789ee1552a6bc7ab2372209c42094d6a8131034a0443d387a611a2b5cc3cd2d7105961838164a55b14f495653ab88e64eaca8d571587a6135a9efc52527bd5c4e782870ea70748cc9c1802eae230de48f3570f8da61cdc784570d82de126ab85c0bb037d5c260b78d24ae0f02ec0aa5705803200ac0bc5703a9864a52b80d16b01d55bfe64d84af09d247cab7ec7e1261d5bee2398dd4adf316cc67c53298e6e1b4c99456f784da40fab7acae904122c12b79d1792da75b4c1c756f186be5222b77c8011066545ab76ca55072157768bf930f09ee5772904c2e72412088ab75c84f0f89556e1b7955aa54b12a49528c9aadd30f2ca8b884110424edab73c6472bf30de4afc56e5a7ba2002b71c36f06e62f5ab19c05523a52c6eb198b1aadc311cc60356df8ff60e52b6ecef7205e08d481c56db81de4c2ab6cc2ef04a60b4ab6bd23d22dd4ac69588c9aadab0814100832aa4b714ec24586d90dfe0d0492d895eada71fec30192faa6574cac9db56d194aa0e3ab67d2430ab55b361b996c4ad9706942e756c98d323272b63c1a502da45fab62c37920c5588611c956c832f065cb1056c3a3723cda083c08b032e041ab60cbc502e2304ab5fc20504060d4ab5ec171176d5aee39b86d325d15ae608693bead6f141c39656b58c620bd415556b38d325aac65256b186fa4f5419582c506b95abe1e5846d07cd462e1c0918aad5b16cc2d8895ead57059c692482985de0fa23d7c8290f5e073ab54c2dd02a95a9e29886112bb64aec37856a58d3212b2b51c5810c795a8617c831a9e5b14a47964c218a463082b4fc67f0c81577e29195dead3b01940174a2f872228bc0e2569b98222fcc1d28bfead332a7c54683a515295a5e517838eabb714bcaed56958a0a4632aedc0c7038921c68ef861482ef05640bb46ed8dda210a3f1c8712bb6292a0bbc1770fc55a4e06081c4ad230b741c8568f97da11b460143b9877248eca5a94cd00b55a3623693c6a7331994b26442f88124e64217568ba4265552b44c3b107fd5a1e06f8154ad0b0d948315683a4865a021ddc3bb21314eae9d588448c17164430e840f04be182ab40c5230aad59fe330964cacfb2cfc5a88475141559ee335964cacf30d948385677a5760712b3ad0571dee08fc81753e381e210249f181c4ace7094c152567186de0e1c831566f86e60de483a566d86de3532b0cc37d2c3159662049658acd719843358e1eac070a0cb01566986fa4f52b33c5b3077d59962969474a64b0a8c150860d2649598e1c3964aacc30d64b2fc609082d59762389194acb7468c28d4433903e10cab2cc47108b1595e19184d6a81f0e04a0746ed9e721bb2b2ac4e7296a185ab29c5b30b520feab28d1cd186d593e3b88766ac9b0e1c3995411870e5042b25c73f282159263af87a69da3020423d8ed09e5b05c47965647870e1cc2b22c265217d590e20495c4ac8307e403080ecac7f0b7c1ca44b9881220843fb84b91a2558f6b1e8d8f06e636cab1ec36f06ea3792b1dc0512bf558e617a81549e17162c2c483a11e1558de141946cac6b2bac0418a06a77701649dd5633874a2c7ab18c0831e6558be0408ef6ac5b015410f562b80aa5402b14c15f061d185e2738617254a2972b13c3d108bd58962ff8260ac4707fc10182a0ac4308b4195561f82be0d5ab0ec32105a5586e2da821eac3319ac9ea561781e21162b0ac065011d584e2dc828f27f9584620e87f6ac1f09f4b01560d83124fd2b05c6cf0d9636da264c4c90a3558262d885b3095d581e2bd85870c75581623794d2ac0702b407356018fce0c72affc60d054d57f669783feabf716e410f55f984a60b629b5c66326d557de2a583cd08bd57d612982d4abe71efc93055f1841242fa30fc61f0b21500616d940105b110c630880c5086157be2378dd4abdb073c077846a82070f3408155eb86a657a619082d4a8f3548ca3c863aabcf11f4a6955e588f22a2aaf1c22d00e5578674e8720abbf4c3caeeca432961576e43882e30bdd456e9678394a2a70b8c1ca500da2b6403424a9152abb3449c876832f222d575e1308579043957561cf848d09ad2faeae9846f17d5035606a80db005d574e23684791809573615c82b50e65041e083822d2b9953b67cb83131f015196a769464aba3537c10d85b90e1d573e1798150ab9b0f4403955cb86e60dc462055c988060ff42d68cf8ab8f01940238092ab8b1224293875eab87245c48d802eab83198c9e955bf92b2256c01755bd86fe52a2addc663235556e60ca838503c954c62b084cb099a119428b81dea8b7149ca2d4a6d8476))) (q (ReplayFast.packedGroup 6 0x5f665118a0714c605f40b69008afab53a454e574fae9e068454f575786e24922ba7ca632d9e2a841b8838f140e1fec3018a230a624b0ab67c4ef0e7a49e4b1ac50725fd1eee39d96468e571eec36d872aac133ce4b9453858ff25d5c52a9231096a4e12ad7d147217e09b4877532fa65e56bc420557789c65b3aab5c6d906be1c52964c16d259153a629b936c8c5318a42c853ab89c20f2c9d546178a6648ec30b40d981b2038401754d3832a48ba989c46f29a65d94420522f83c232840f35223a45e1d32844d609095e326c21f84e927592a26844974f010a01fc5445089ac6a2cea839c5f52ad5201621183df07550bf617e88052fc93eae131863e900b1b04bec42fdafc65f54bed82fd2fc91886228848085fb188435e86c1056a0ab43e6815905f22014a7482fc900b48643d888048f9b0c4418a902c8c431f3431086c120e12196831832f207d1f3615b81590b5616a484590291f560c5c3e6462182b218848148311056e3eac35e908b0f9b0c9418090730eb20ab415c87cd208e42242fb80a3065e0942310c2b70b920be433e88652b3a0a5435e86c10d8a17b408b8697055a18843209223205e5ec48488fad209a3d942d2809d04d655da911c2950c824c84156815903fa0be40a2921f07fa133c269922301d60d84018832d205e5ec477b907b1f5a413417e805f0732028c98946218b9219f42f686c504025f9c3868621073e0e841ce83fd282a1112bf3c29506d55f963609038afc71b047ee57e1851a086abefc09f2fbb17d412757db8d8216bc10d828d20e15f661909060afaf18c422357d58d82415aabad57504252016826902f04da2012be9c5c304661012acec2952af550beace8a7ea2330074a1750bd850a5622857d021209e08cc81a5005a00a3f7c85e8315215d401688c8ff70626401288cc31706224462be8c11d1ea95f3e00e8015011d5f367f482331fe95f2e0a2804723511a3e1fc809686031a3c18057c98b4a0c5c0208212ab0700e4ac18088af8f028c3e497c581f21dfc3e757c38f8a1f44be0c22900120932bdfc1950e6614640f357bd871619ac08994baaf770dcc64f52a989ca4aa2bdcc6630d115ede0d981deaf6b044c0fa95b89a87350ca2d57b382e2350c9d3442f8a5e327484c8167074610bc0df54e9a0ea53a4830525584da4952869c235047e434abd8cfdd06224182bd7d0bf200e0c4488d57ad9e560f8489840e78052006c0734a8b87c62a2abd5c51f0a4214945fc5361834a4d842ac54ef8d4653baac1d5830421385e29785311c2d553e292954f2f53180c4218558a9fb34bc10f85af0801494e0d29252a36307a48d84131a9fa04c23d6c7ad1939563eac78248af4f586c15391d2af4b466469a57a3910e20cca0557a180965e7e2d7821ea6cb12442458180a6bb1c349b252bd8a5a030c9ae944e8c4f14ec31392bd0e1d5e7602f803302320222bcdc5950b82559abccc59903f25e5e1d5979590121ef2bbec5a70f662024bbe8212af2711dcbb557538f4606faa87d50f2ea50ee627483b895eb181c130488b8d960dcc0d28af507221314445445b904248c422d57918a525d82b64c5310c063ce469a96c924c15e3e3cc887d1a6a3474b64c1672d915e362ff85fb06b11acead486b2abaf0a0419f977b061e0094aeb578b8d864792bc4c2412a6d5e1e0348094aa1f5e1ca8782711f115e1e13b82731ef55d4e85d97532a1d4fa600593e8af0b5c8416f8a48af070bc4acd8684af0305b464f577f8a4211f42ac57658a8614849e757638a761b4c387538782ba05e222ec48b091e1aca22dc45d08b613049c35531821654c40f485050a12119426a81dea9af198cb9244f388ee5034420976509e51eae23b97630f562104a6b577d82e20eb2bbdc017002a0cfc14082612ef3161c187577780661654215977587c20eaabb9c2852a015dc6b958de08ac713bc39e8562aedf13746844ed9896a3b62bb6c5250aad5d860b78c9ead770dccb8d55ed830a1354af6529ba4b25aea2f1c5e90bc64a6a997c1b10da24cbc2ad571ba46246e4bb057178bd618b434154d783aa074c25b9716a81b20848dc971a8f5f0b94a0647ab8f56535c41384b308b913ce2ac855b09e61ebabb5c5230ab15da61b9938d88ee39c67388841271925e635784eb12f154c60f49530aecf13c490d545b89ba516aae3c1372b8d4b9697392e4a9c3122ca70519b8e82466a920c523248134e62368d389e2b07ec78a575d8c8e1c9aaf9c5232be65a02b0bc6ad094d1a4e34986b28f7f148c3df55af836248c48dc86d12b5d4e3607884772eba156c27b84f30966074c9c696168f5f12dc3d7576589ee15623d7c0f10f5e116a9dac0f108ee5d742ac836d10821ccc8dc88210c8e4ed23eec3730fb95d8e23b8e70aec3074c0ea84fd097d5d7e23f9516aebb11dc2ac8e7110815d6e2f194d5879e0fea8c1c47701e2138443683cb108253544109182aeb3191cb34488b91161fe2392d1b924621c8c39284fd2b555d5e1b987f9100232b4918883328cf519c25f5755854e586c150575384ea3daaba8c11d0ab15d3e524808119a95d362d886b2ae971b2c37857498cd65c92ba3d2df16b55d162d792a08173097405c573f8f1e1f848dc88452e7d20ee179883aae87464c15f965aadf75bec6e0574190661d3cb9fd4b109ee2122b9ec4eb1949) (q (ReplayFast.packedGroup 6 0x3e848218235100a108c81891d9057220b43109048893f1a0482643038c1a081c0c09079006e09b413b8f5304e640ec2d0908504860f8417e830308323bca181c3e1048600dc2d0984307550bf608b813b1f42410c02f952b10090606131860d20aa09cc13682771ea60bf40c094e7093e0c0c84547059d2a40f2181d7c90f62486418b826d04ee3d4c0298e5f0c1a39cc82a826306d60d8419686d9060640f41a0904d0e0a49b2181c1590605127ec22836a8303098c306905504e609b413b8f5305fa014c01b85a10302084c3d8849f30aa412a24fd21902f2055c0af830120790bf6029839d048608d417e9045206216b410085c906d60d84c2a91a31e0a1b043874181a0aa014c72f8e7304c661548458313207a057c1b58361030214ec36c849f0e1e45ac92d80eab0ab12940be42fd848608d417e9044841702a410558458dfe413283cd07920455bdec228f56a117412c136908a9ce739741368e72a0f341e41369040a9cf539c7e4569f892a41ea842d04504da421282ad6f720d50a1e33e82869de7088482a82631de609b4131969f01d23d5ab4fc0e91ebe5a7c7b24ef381d23d4a110d05504c60884c24985b04d66152110c22104c66174a0e8ef304de3b92c2ec22120aa098c2da95871dd65a7c77b585ba0aa612480d826304de616ac2cc04d27d9088682a826304426124c2c826f04d6616e814969f205d6166110984920aa098c80d985584ee411cb4f904cb09340fc135902084430884c22983f84c6537a110d85504424154c289849307d5a7e381969eb07f60fcc2bc5b92fc160fe1378fd7277641e4c1f908ab0ab40fc11093bb208200cc82a97e10b5e16d42dc9851208a411c8258fc907c210ac24a8d6d2f320c5481883212079614e215849516896146131963284430884c27c5b9309b098c10d422184c60884c2284eb2c564744256584b84c60daac24c5b52fc10886131836b0a765bfc11085bb27496116835826f207d4156c1e98453092098ca6f9054b09361247a982651e9d612613882672035611e7ab8267207d6116c1e905520763d54131826b29be4072c21d71d0bb961062c38642b07f125445980c1018a2fe2c1ec26301d14156131905501d260f282ad05504ea09bc81d5055a08e099c82a583d9eaa3d7c1348f52a7d308b49f4583b83d260b2c1cc111111960de0f491fc8e4b0dcc392583589da505c9e95833911e1e9c36884bf1e6d4fc69f88210b0630dc41c29074a99f0164a67582fa5ba14649cd582d821256e2c15c52b02de0dbc64f4431881210c2c14d23d2efd5bbeb778392a8eb14c4a3a41318a4a03041718130aad714f431c956ab04f05bc95a582586e64c42c11c73d271d6086aed84fd2cc95c36295970ca5b73c4427e92dab03f05b4c0f81bf0f3a180c3f087fb033204ac1ca581f8252049c979c39525e60662c0ec1bf30060662a78d4f10331606e0d2947cb03302440025817808e024400e80e4838314ac0b781c0b02b0b9409953918e7a4e42a16c5450a5612240d587930da250b2c09c16f0a4a138c9a48554b02306aca3e580f8a76146ac06c1a524814aee95d8d0ab01712dc2ab5809a3724faac03c7990c0648c44218721096a155ac02c1a506e607143cc91b924624fac2629358acef59dc2b652a785c24a9a098c1310ab14f8e0d280c308e24f8ac01c12507295b5eb6b97e4b0030424ade57ff8a4649f4a5857fd86de30823c4c78910015fee0d88c20aff316b436357f789e230dabfad7f3270e083abf9c5170a120ed406e8444afe316e4b1656b7ad6e158abbac5992ee95fbe0db86df07060d62be0c5c30bee5f02bf6d20723d646ec2b8874cafd7134c26584d5099e4c741f885eca42b485411457e98c5e1d04ab557e78b5218eabedc5390762110a2b3c4ef0acd5e160b780851a8525d64ba8556a38f472c2ff91c704c15b969218ca6ad8704640cd55418bea29bc04f9540ad4700f4b04c5f5013e0344b00d1f5049957f6247830e8fc71f8c1f48ccf05c22a02a45cf5502323b9aa39d1db01a14276137909ca8e315dcb5154238402080c16b541b86e606943659179262f13142e75291a63a469c27583c4a13f427ca39947121c1427e85290bb04d2427a32ac65527a5344e2f595fd10c12a860d28af7153e12dcb618798953f14ac98b4a9da522143c61b45dbae3a176a54dc28d283929f6024813f2c2929be2d082772a6d130641092311a26130438f4a59ad0258244214a4982da508a459c8b314f928e62989780944705b4a0d43318d9e0cc2503c1b7149122ce54f8a9d11664cd455048b3916621344018a9f140e0e3c1b6837106e629bca458a38940f2964bc283949167288c4598a9b0aae138c5034a2391662a6c2928a22a7bb5b941c85373896a4f7254fc8b32fb62a8454f8a9b26e628e4b009240a6e74dcc51157e586e20e3a9b9d7db154222cc54d8a07032a4a7c0fa9372afc71a6468557dbae9e2a72becc36f24855f5696e85192cfd5d3e33087ba91675d3c4598a390ae6281aba7ca6f2e9e2a844598a3906e60de454e87472fb15d3e5298a6eac0306945115373a53a29ba531d3730b2129261bf919091672a74ba78a6f1446281c0ca8a6302da05f4bea8a9f0a624b14b678aa109de152445987471ca6401c26b836b00da0bc4a928a491fea4b9434c86bd0ada404c44182412c01) (ReplayFast.packedGroup 6 0x2354271952b128e55144ef96811086180ca0184eb13b61e4c4895545aa564c7c4a3552b91aa26cc1b793111225539e9d289daa8cf152427795d4a0ab41548105407928e500e2a781952ba94fee301981a8feb144428584d68ca31d4c3fa464f8c9e15c432853d1810a21fa9dcc5252b4d4e561b78db68c3f18ac30f4f478be23d1a9bec4ef0e7a1b1a9bccca702da4f42963c5b90d254aa613c9586a4b717d4a84521582363efa7aec5232f46501a766c11b1d992046afd86c688b30f2c1d284092d5e204422c4d439a860e749d24f379086180ca274d45ad0212d49ac4d4389d63d7269ec4e3071e1fe43fe880124621f844199467033934ce2e0958e9a631ab43894d0f82da4bca67fc1a114bd30fe8f2923b011d2ebe0408d4295ff0dac9634a5f94be34c469e4a5f975e2bfc67f8c3f26220624653884123720fa4c128f372552351468786470cd634cc92d84f314bd33fe67f8d0f15fe0fa41b592c7242933fe57f8baf194e210c3018525258633fa954c36f06e6343cb348d44a2ef45dcbbf529781865dfc8cc81bea4db0b941ca520b8e4a482a933c557096e3cda90acd451a6234f42718baf304a49fc61f92d51a1d350690a956c9a632ebc1f48aff1a8234c461f85730312343c93396ca9a630dac838926d09de4a5c0f4879114be180c0df80c3231234c294bd26d03324a5c0f48a5f00fe17ba94bd26d03322bf404285eea4db05b467f5267a4ce35063a38d40a4cf499c1b698231a8a49b452f83e9175e2bfcb9092c519fe0dac2f7816d00fe44248038a7d1e55499e1b698231a8a499cc00926d987e0dcc1f4526783d230fc1f4837314a6351292dcba1187e062467f9449175d48663a392ae9a4f5c841c94afd95fa4dc4693456f8ade1c8a90ad2672a7534de027929702f52bf657e8f1d175933f61b98f5095fb3c7457e8f3d1a82089469b84df2b6e33f2901c17d1fb947de0f49370a30b05c4987517b81e211d41e5818926fa4aa217dc1a51a4a0bec0e85177a33251f288cd17b06b9434629e9184a1171a349fd868aa10b47dc16c507980924e52825c79320934a1c96b504580725dd281ec73128061cb269cc3a51a7140ee024817e9a8705c46a1501b80fe53c27b1c5eb27993d8629c93b89ebb4e94356853b1df64de27acc029005a06f4a094f55a9be53dc3884f5386524fa27a8c52b2ec13c160d28189259934560d2917e9963180c3c948538a761b4c68a47df87b6599c86842518b5219bc31e41fb8b320f7465883aa801f07ec12887cb0fbe214c00783049dcb17e4339863e8e0b014c93645d58b5a4eb224fc0a308a25f141284181893e1c1413782690302098c2ea902123a241922eac5d5043247447ac45d58baa40747a790251ea23b947718f05282a4062782cfc91f3e0bdc03185c123aa1f144278e891ea640aa772c59507c63b947cf8f55056e406478282bf20553c162df8f049eab08f480d4ee580ea03bc051805f02423b927a8c595022e051409d8ee31f3e4094051805f1dcb3d44815845122ee3b9407c4f519dc63e7c1f18f51057240627a9c679205d3d462e0823d0bb2550c8dd45d59ea23d3c81385d520453d1e2e1845101f21934772c84f0f01175630685ad00a61af4360836106d61b64b89449f8e0a09bc134818104c63b9424f85d51e8e3d462af82191eb93d1e01c859f0bea40747a79027204a201440391eb1e8e0bdc09d8f9f0146094419683608e9707ec051805f0e95175624f8ee50e0a09bc134818104c617527a3c681205d1a3e41e864c8bab3d1c72b8e59203a3d3c7719027008e051434782f70bd65c9a24fcee50e0a09bc134818104c617541ed83e107ba127c7a3c21923a6012c766449fa03a3d3c7718f47008e127a7a3c1451ddd1756772870504de09a40c085d5203a08647aa45d59dca3d4c10c87051dca3d4c2cf826f04c6613c8e98a9b1ec601547668f471f42201c406920710be07e47a882b91ec216fc2ea4f538e0a09bc0c082631e9e3d4c80c903d208a0ae4815903b0846409281dc59f20760eaa822c0391dc641060a280e8a07b0604382826f1e9e3d4c80c859f08320ae4815903b075600e4a0a8ee2a07716fc658c80d19613d4e0c0903b1dc608f47a9503ba07617040c0870504de3d3c2cf8263028a3f247cf80e90832018c1d58807240e475281dc1810e0a09bc7a78263006200e47719031828a5f3c071501b856e40627e4c047028a4f5a7a9c5c107c2167c782d54503f13bce41f85d89dcb18340c090212dee358e0288cb384c6474a658c85f0ba91c1681f8f052082358c0c0901b04c6613c825859f07b6474c10c821b00aa012c7a985af1f923b942159045092a3e84403920724323bcc8258cb1047a40c41908704996332c42538cb29f43010c9014f058302406c74ac26323a1358e0c0901b04c6358c2af90449ac7060480d82632c663a5477281812036098c8e8904107c23f248db8f5308565ddc403920723a653dc82584951ac63bce18a903d064207e48184d639aca358c29c94ce9d2b060480d8e7384c6507224fd11901c50606139826d04ee3d4c0c08ee5008e40ec0a28263093e038a72fc067011d127e81d81452f9d0c0e11b85c100c6551a17ec5c100c648520c0c27304da40ec3068207030241e413b8f5304c60c0c24f82fd07be410a17ec0370b420bdc08b813b05fa))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c0c493f5230606944834367928623b44a7808106cd21ae0a68613875223544548613132a232c271886b127a03c40c4936311f521ae27894028c270ea446a88cb07b622a423b801b00460204c0c436782de3b6a0a6c14d0752232c46a801b005a23ecbd1817b133e50e447d816f073a062449e940309e2265423989a32b1e060c1b38ffe829b15445d081ef11ee5e8c2a8891b0aea2354435892b0c26210c42286030fc2238c0a689e490d7006c01697a302f615442ba839d0052008c0c18989139224ccae1892f0ab23f4c83b8843092a21aa4c4c1a50c26210c42286030fc246640a6898913cd466647488e5301a233a0a6c4db034a06240e0816f26c6066c05d80ef00ea053248dcba111aa006c01688ed12362304bd1894f02f605bc4ab9435128611cc7e9491b974215440f748f79742001c39a88f712b623b446097a309c6253cadb893a91ef001c39a85510aea2354bd1971311ee246c30991992ee923debd1971322de210c301977511ed5c4e2a88575125e23944f381a52e26184abd1c39d003600b40bc9760aeeb06941ce8d2502ce5d844c484db2b6e05bc463498991b221dc4c448f78aa215d41ce801b005a24bc4e488bd0ab2210c2ef88f702f24e9c48d97618a7256a2309cca70c255d5e6828842ae4f01fcc0a57139086180c968c52525a15bde0b386992c955abe23893daad2f50843c9564b8a6234d43d1888924c157561b88d3cab8b43247ca826b21ed56fe0408f2aab630e749089155074a246aad3c2671ec95696877910904d2451aac7c0df2fad551631897daa64f07a41124f5994ba51b484c49cf87125efa4e4c4731307241ca1a892a912b2794a1a89c88753273c1d489c30752233c44a89b9065a235447f8575130626ac2788ca71086180c79c932713824b7c1b6931107163d62993c39d1a6a34740b3816f0d3212b44da498388e6569c4c149cf912a0ea446a88cf139e25042a789b9032a500ca6484f1135611cc99388feaa572104b025327b02626d24e7c3a9119e22544dc83750362138c6108849237221048b7855b139e4c9a4efc39d003600b40148023129e4e94adf45758aea248c298852b13bd50fe1ce89c9274a272a2bac5230ae94ebe28c870e912b0ea444a84ef28062502469c1e9170922561d488d5112a06844694f0b874a05bc80548d39382150c0d88409119e234c3d393af1092270c1b6964b1379234e36795c5122626d244ac3a9034226c40e584ef0a920cb4246802d005214d446943a987523c2ca1f889491a706f446992fea87f0dbc0d89467030a173aa03c6cf0a62513c69a86f10076027c8a8c0cd1ebb47d474949998e7a1d1c4fc43a98752266446d4f0b875226647854e3f822e150c20c84090a5e51f406180e50f3238fc3fb4f0baa8e236a469c73d1e1522564cc88c087530ea44cc88d51182225429197d90c27546c309489593320ea4460836f11ca501c997933911d10ea64cc88d50752225498f88e4912b153c0ca9403299213c446c88d108e63d74463461391a250d447144d988de5d94420976a875326641d488e906e2500c26c9682875326641d488e48aeb149428f89dc8753266446a839d072e4e9444a88e911b21b441b884db0a3e501ca05943f10821adc35a923128061c8c27888e30c9223443a08385229a0e941d488d30aea18b4431861322a1501e47189cf91aa11cc4e7943513954c9e1ce89e5274a27c24edc537260526664cc89daa09701fc79549e989de1d1c8c449db8ae6276c82589e9125e24cc1b8801b005a0e749d2817b12560e143a090092b4a23da4f4d04b13b64c9c4f49547253e277a4f4c39d13d24e944fd49df873a277a993c7930c06210c65392892a8e27ba944c7930c065d5a825c9db073a006c0168029004623b44ae95bf06e24e944a796970f25276e825928911da276c4a788431226329c4a952898a9e551c0ca9403299213644f189e92d0249ce1b89242a097412c47689332a8e0dc49238922a0971b3ca7387930c061fec4218ca71276551cbf289ee93330cb44cc857311da3d644ad89db1086329c4a9946712260614825894e93b70e743018f390f2634d468e89db129d3d66476854d073a006c01686d3274a1cd47ac894f02f614dc0b789e183de3f724efc9ed274a278a4eec39d003600b401480232b864e9449749db82ce1a648f6499991aa2664aa389db13ba1e4c3018843071245bc96f89ec93bb4c7c49749dbaa8e23544cc86cf29ce137c47b87930c06210cb40898a93671cec93d4999aa8e2664a9589b3264e279a4d9c9e32b625a044208195280649e41c4882109e2146439889c903ce191c239927293331b0ca014913873a006c016817914b923564ee84ef280e244c4f089dd0e7a001c4cc88d50ae626ca4c2c1a5128f4a249874913ab1e251caa289df11aa26cc1ce93a513b6244c4c281750a565eeaac7c9dd2a8f13bca01554593ba26cc27789132836501aa73c4df1e5927764ee8984a99313acaea49dda9922784a7389df136623544ee84e32d02213440188430bbe4e9c98689db128e54ae2759402a9cf53244f088d5136627744898ca7304a210c4a3860329ce4b544cc54e791aa0e743c994e6a993277446a952b128e55144ef92df2992244aaa2c9471226235427196811086180c0d28877130954ae4ee952b133206dc1c194d2aa57) (ReplayFast.packedGroup 6 0x10a408e80cc8af30d040b191d68aeb0c4418a90ca8aa714e4b8f44ffa7de4452260c4c109fe429c11d90c289ff08dc119910e898343748678241212d115680b8fe4886311bc54c442da9b22d7a10dc21b23a615e400a8260881741fc215907687cb1684a9d43a988e210c21d3d1690ad255621cbc10905b50e4e292925281eb027407a8434839b136c684414d81023b4a03ec179095d00a603e814d0052255c1ce801b005a1d1c4f49435128a250c47692111182253c0bd8f0a829b05340e683970726270a1cbc14d00520e5c29989b50912147447f81a511aa150c29b89c10d9614d44d8840909fe3c444de94351356568426e9827119d0e5e0a68029072e1d1c4de4397a60600a20e6c1cd029b00a41d4814d072e26a439e88cb28ce0614277891311f6267c1d393eb06da58d439643a7a8821ea21cbc14d005223541ce801b0046266400388e913f227a4a1a89d9139a25c404a846d010a484420a8f30829b00a41cb814d034227c20a6c747286a05340d09211125e23944e5896f2f0a279a1cbc0290752235400d8023072e232c4d189e9286a265c4ca8963012a11b4934439780520dcc1bc839d003600b401183970e8e50d48a680952422453c797817b07be4024483889502de23421cbc8e3122624acbc889e48727294c014414d93d21d1c277933d13ad00a601483a9134205344f7838100520ea44d0814d13de01f44a9839d003600b496f938f13da262c46d81790312215c4f1836789d61aec256414d805205344dc41ed8c062a7a0a6c02900fa254c491814d0aea0dcc1d489a1073a0de446d907513d61d044f6886f2f221a6464f89e302ce47b20a6c1ef00fb00a403e9547075223dc4d041158e7a0e2cb5b40f189de234a03ec02907522e844d091f7134500a60a6802900fa03c41d48115134650d44ca88cb11f6500c4b184eb2f0a267a0e6c3a9132504560148ba100f903c61d48ba1132d01f60a6807d13aa01f407888d512ae0ea44d192e113e211bc29085591086180c4208821237259a4323948f276e130c4718115039a24ac43b898e822b4fac49540f191aa255c1d485890b0a19b44d189f9137a11bc29083730ab24e1442096bb01de25b41c982dd05be57e44be407d805205341d488d5286a271c08a80f100fa251449e8943114a13844ae82f32c0a210442188211e7256cc07783792bf224d449b894105be07b43a0895b0d9659920f6c39d2216443438e83a52cca277a03ec8d5075205340149435138e0454078807d03d903ce03a93aa80fb2294a1a840b0982062403e89d9139a25c4290842c80fb062427183970c9619241b98e9d0ab632b4ba0973f1082210c42288932d761f7440b88152bc203bc07a80f308aa114c27b81ad0d6a154c4b58969112e0d9c0cf807d1a3e0e9c1f24553833e0e4c04282dd05be57e44bd44c1831226ac4d8852112ce10b604285528817233c452943511a223a4a8b837310825c6c17980ef2bf2230c46282df2ddd07b6a1a8997132a1384b0288450fc2232c2708189033e02144b140f1a86a03c4452842d081627144e689ab0a4207b42ac440badd2102a216d43508590456a1a89c711aa191c08a842d928a5ba44a14115a86a04544e28647138e0ea4205c8991362545c0f6c72510810456a1a89c711aa191cb749435022a124c0f6943f1356603433089cc83db5ba448341158c8e50d408a81ed10422104b02940b09c222520f6c647286a5a3444a86612416273208ac9ab136a5a34423940a81e3265c4ca80e789c25a34410952a805305341d488d50052008c0f6842d022a20e420580f101ce191c26084f31279130632388d508ee130439d938f06da1eac4a2895b291e211cbc944c18c8e235423b84f3128a256c4ae86cb08ad039e073895b13ae14849f1892e81cf039c26048a58e76462a260c8990a4611dcbb58843102e130244cc9971a1a2762260c43109825d3c4d444c19a1a13044bf40e78a4603c423b80e71ce25dac1b683731086205c44c88a505e20b641298992914b10c41f4489988ee39c41b989b081cf16242be8945127a130407389370c8618440628f4281e311dc0788945127a256c686852112ba1b2c22b8647098224dc218888590362214b3244c185e257e222bc5210812115c260871f108212d42aa486b8ce23e4408d9110881720e40118029022a07b446a8477286a102c0788fa90aa207c2205c6e7073a006c014894513be250c1d280e5081623b241cc0230052045446a81ed0aa2255c4ea81f12d5d184e0fa95bc885b246c3094367907216642ca842c83db22c445b88d5075222a445681ed11460d9c45c889d301a343445d436788de0e749d288b32816210c301889d034a576c4528379294e5fa20f6c3a9123622a20a6c14d10d607b41b388b9116e14f400d8029280a5fa40714367829a0d9c4518523113252c442186032eea22721b3c86b029a0e8424695b51172226427196811086177c45393a72f4622ca0f6c86b074212341b397a3117a236426d81ed2b6a2394adb88c683db2354bd188d9003600b40bd88bd029a15440148023022a23040f680f11f3205d44634367829a21ac1b3891b8aa223de0fa91fc86cf05342a888d50aea5e8c1b3943512ae138c23b85510aea155442091b903124fd40d2892a86cf138c23b8555108246e400d802d02f615440f680230122)) (q (ReplayFast.packedGroup 6 0x123474b82450916125466a460f842639ec10c8e9a899304f4b0a448d842639ec24682131cf653dc75484c9042658cc73d44c9842639ec2648ea30b5e5f8474d44c99c9a084c73d91d11d3e125426784c70992174c2008e351d3e0f84287848b0a062a2472e81471c823a8422284251bd913261098e7b283a084c73d848d851a3a6a109c2130e8a3932109cf0b0c1e1324109813d1cb90f1602696f884271324109826300822a2c751859b062e08543db880d0d3e0f1474f896307ba3a821e2c60f0426144c287848d092201341e28e8f040201a406a93068d3f1a7c264c21304c601045458ea30b360c5c10a87b1240e1bfc74f897113e23a3a1e2ca8b1d46170411b860f009a1ee441f87b1240e084c103848b2ab2391c26483c507b61dd2264c57f0b66132415249f195163a8c2e0823713e2556472349f18c1e0134b0a49718c1e0134acc47758b3608dc2e085d88dff084c131804115163a8c2cd8317042a1edc406860f0dfe258a3a2c9f90c1d1bfe1ed80968c1f2a2c71a8ea31be23a8c71a803704861d143dc883f0b36183cab08ea68c1f3a8c4b881170eea3a5c307851309a21bfc72e81f3057a079a37fc7751d2e3a8c71a803704861d143d892070dfd25c671a803704861d143db876b0eea3a5c75083e30112017c0308e47056e3a3a3bace35006e084c131823f0e8a1ecc3ea8ea102560b9a307c60f1c6a3a5c01b823f0e8a1ee441f8503098e3a8497f89f1047e0f8c2ee460f9c6a183c01b8f311d4a16843ba8ea304861d143dc883f1d5619e47538ea10b7e559a3bac503098e1a0497f460f8d3e183c75547458426098c3ba460f9c6a00dc10982630c1e1d143bad1690b4a166c75486bd1d451d1675087b1240e1bfc723812114951bfe15f82b71d4e55b4747469f85de084a307ce35048627c2109c21306d63a6a109c2131d561dd4373874519fe348c72082f70a06131c0a3856084273aac30789710bde348c720869f1c6a00dc37f85a50eea342410987b9107e1b047518f671c2d27c63608ea28d3f25c43078eab0dfe16943ba85ef1a4639040a2804705ee3f2433c8e471d4e1a7c68489f12aea3a3a691c2771d4a1c0c74d4971951625c474d4a8b8d823aaa4b8c60f1d561c0c75286ff0a1e122c2818ea3046e090c7478e3513f2393434f8047009a390474f844b04ee12542158d2a8d3f01a44b887748c1f3aac37f87750d823a8c7b38a8b1d4a183c34f823704863a3c71a8069009a25c64b88e5c8d3f169434f460f95161dd475586c11d463d9c37f85a503ee3a7c022860e8d3f565c7a3460f9d3e0e647528ea30a1e122c2678503098e3a841fd844307ba108c6f98d23075637b4307880d0d3d2a2e3ba8eab0d823a8c7b386ff0b4a39c433f87490c823d0c20c8a8b1d3e3a841ee85db07552a2e75587750cfe3d0c7388f670dfe169428885b30c7a17e439985d710b61ecc10983131d362a2c74c4f678b8216fc74782b91d4d3d1ebe48a6f1c9a2fac7204f438eea144411b95cd1d1d26661f089989e63140c263867f25fd1bfe7548e9b0dfe0daa797c37f06b91dd63ba8f0b9d521aec75547759d2e3c2c13882731c821dd47524f17864a0b623bac7751a130c5c5f58e4c8eeb3a6c3ba848b243e3a7c5f58e4d092a34246bd4f0b9e163a5a78ac06104453c2e75586c11d4609042f74e718916011401e8e9f243e390270bc5d91be30f8c7504d4380be047c04446ff8dfe3aaa684c7031d552fae027936493b31c244ec4a8b891e124419b830e93f3122c248903a93e301049b28e4c8993011c246849101525a72240c4c709910d561d58355090118860908620905b04744164621884618824f7c5c32abe27b6b75864c93d7018c228955f0f861dfc07c49e7a2063dec13790e093cb2794138827504ce42824f2c9e51eda09947bb49e584d209cc7b349e3a3e65fc44af49df8b7e00dc12183e3295e45a24ecc5b108b9275e23f8df0892f137424b49d593aa3e3c8aa842922ad27564ea915d084a3e524eac42308563e424e4c47b1e61271e6e0847b15010d362fb956d23f609321a5c34d069527160198127011120b603189c48c4320141ef91d9105a18824e2c09d1e8d05ee0af817a93870f743ee47bf8f7e156a1dfc3bf27c25fe24d4c0811e650eb61f083ac93470dcc9c249a18a565e024cfc12b1515266601c9798932f0104bbe49958a4a4d824c5c47d257926261b7932e8fbb01143ee43a98a5a0ea24bfc5312e9525f63a08d4292f7137cc13461789ce185a4bcc183253520162cf880492e30524047496f8b4249524b6c2712f1125ae3a09716918709bc46143af8b4e0eba4b4c26920e5259e142922884a317e4128465589be5c32209c4130ca9258e2d18fa0928b012cbc3493d8a4a385a0cbc387032d24de78b8028926b012cafd48fb851e564205bc0b72cbd23b629c897891cb42a401448db80524b9246cd4232e652356a11940091a71b7cb5844b98a8612e2468c3792bd5231e27195dc918b15445f548c38bea3c5245bc0df2d6922a6271930e914b14ccb2a43af808a0eba3d6c0c30a5a180c79c947d037e13f40b387ac91330694b4948978362148cb76489585a608b406a4847808e4f5a41ccb1502de2f12370c6e11f191f762d3949d04211eae00480032aae45a238ec053243e10fca5b93ec8b1316848b44585807a) (q (ReplayFast.packedGroup 6 0x3a5c46581ab10ee1e648dc86db0dba16440b685310dbe146428a86c91cce39ac7e792dd0fee58a46338a390312073c1b68665045e41b419584532bda374a74bc8c90ac629243944e8f93723a642718af713690cbe10282032e0a3fac7e78ff7065e07bc1c48ffc9cf713ac30094929ce305d40b68b2e9cbb00549bf4e4780160caa6f9c08129e1264e2758ca88e5300b436f8d47005a23242b187290dbe2c5c0d286df147221dc1b6879d0c063c4442193a71b1a264c39e8ca71b1d264e27586df1326264436d85070e6232a433247298e5200b436f8e411b1d32a62d586af0d8d1ca601686df1ce2314a2b1c02d1572158c28387292606232e28c81ef0712534a394c5631be6232401686c90a0e1ca435d86c30e7a2f840f784e311963cb4a618bde8ac737cc464802d0a32141c2b18be125ba2dcc0c4885717be13ac72386bb1952577a723c6df0da659e271cd2910bd9385e0b8949e9be700b45da4d0782e22f7a464c6d3119200b45f245ab8b5a16ac4af48c9919200b436986df1be6341c2928e391b25341e683802d0da6378c39e96469be700b43698b349be306ac29784b91a571e649614d07805a341a684c5251c71341e33086d31bcd232601686d31abd178e00b8092860314944364177856643ba0b0c159007605dc180402d8dbe1b4c1b2802d02c2178c3f8c1ef20e1178e0168507260505860b0802d0a32141c981836d29a500b639d873d0dbe00b40b0836d0a32534cb368c4c82c31b7c369836524ea1b4c36f83650e52418c39e87290a32178a016c51902c200b4394873d0bc7534c0f7402d805a05841c388cb1cf500b636986df06ca00b418f91288a5334d43f8833086c734ac86b4161805a1b4c36f83651be2418a016cd090da61b7c1b286db0a32141c01692dd06c614a40b396292e0a158c74c81610bc62324683974f15bd341e524974f191d232629884eb18b22b449bc86991d3e51522f1c36d0dbe0dbc2f1974f1645178e2988167034a070c3ce87e10a0e158c36f8f05115213946cb85e3273a1fd6b16945482c305843fa836f2bbe2f423fad74f16fd14a601683630da61b7c1b285288bc719a435d87308a53141c2758c9b0d7641c21b1c519005a4b7468486d30dbe0d94364850702fa0d8c2b18fcf1dbe05d40b88ac286c7385ca438adb06de2c7a0b0cab706de2aba016c36d0a0e00b44658160805b141c01681619c6a07ba016cd09119214a435182f91a0e46040b0802d002e009410286df0da6124c1b683650a3245d4a698d2309de1cf43fa8731057e0b2423085e326a24df407292c72eaa51bc1b14d0782e2137ca1d48c986da1b7c36d85191192391c10291812c5200b40b08e5d29a6391c8c0801706da232410286df0db658a401681611cba45d426481e906da460401686df0db658a410286d306ca1cf439882cf0cca0afc6f988b317260b946834e5d86da1b6c36e86df03de385c64e8a5d235e16dc2c8873d0b961cc2723c8c906da1b4c36f8365119607bc74b8e1714ba34bc39e97ae9c2f2f3c1b78b7a9be71abc64e48cb8a3206540f38e1729a5232636986df06ca391c0e5836f03de3a5c1b686df1d1e05b446488cb1be62c7a723ce471cba3a8474bc1ef06da141c0be970509ce1cf474b89130cd21cc2750c1ef0da61b7c1b28e8e9cbb0db436986df06ca1b6c28c819503ce397470b96291d1d39761b68e5c9c8f0db428c816702da391c1b688bf03de2b6c4608df3993a19a46f94e9f9a5e257a74dc1ab2866347274cc02d00360e740bc95a89d2f1cf464d895f26fa0e742d6970520793a3e39e90069c9b0b3c86d46018a621b2428386031e72070c30086ee9a1339346848e7b9c8207ba684cd090dbe1b4c1b285070ac60e1c73d906306de2c94a4d8db08d6734bc2dc86b29d0f0154bcf4e7b8da63934ba78c949ce315441c48e5d8a32534a70bc389032a385a726c5190712391e0ca8e41245d341e8c080170dbe1b6cb148fef1e26433411e8d072f3e4402720c5071c6b13bc39e92fe9c2f0cac1678df38e7a1cc26f8c72920e137b611e91009a0f4294683831722021af48834d2b84864252691c1950212079a684c6d32e9e306a66ac4912bf92a2e1b98a4bab564d624f8c6d106e227661c7917926e620021b1ccff0dce124c9c8873d06c62acc0be93e692e321c40694745a3fe0b9a200c23308011a7e11d93568c1f122c26784c72df2599c0268402891b15c4126440184763a1a109d25b23ea0332018c2131cf600c4bd082131cf600c4025848d1d2e143c24585031d461a7c74f860f1c8224d475489f91c9a586c24a8ea5089610ac66d8d6d0476100237fc04b011d1a7e1098e7b1d3616ec34f829927f91a7e24582131cf64eec74d850f0a06112414d91d088030c5474783211d3100c61098e7b1d3638d42468e970a1e122c28184010b5e1af4bcf8ea90432157c697962d00623904131829b1d3e112c72681251d4a10ac24a9853243a35b4407816d0eee034a200c2131cf63a6c71a848d1d2e3a8c122860f1c821004131829b1d4a165434f8e9f07c25ddc215880d10d2217ca9685d88d3f084c73d850f0916140c22493ba88033a8c30782131cf63a6c71a84cf098e474474f840107c21bfc4ec962b1d521a7c72646ff9d3e39042468e970a1e140c752844b04ea55f234fce35042639ec8e88e9f07c2) (ReplayFast.packedGroup 6 0x4b842718525093232346be81892595126624c8d1f304a322268fcd592936319224cc6d90a4a1d0497486bd19b622cc68f982509323f7268fcd5918ca332c0d286b299b70bcc9e64c798aa22c7c63c8b5b25aa2cbc56d980d16ba001c39d8b5898f3154496a86e7165e2b6c1bc93192e8e2d725fcc9a326192d16084814f13a7035c96049d1834648ba24cc16d18910cc606081be8263371c24c8d9b0662384c0988e0d2f5627c224ccdc713a212648fe8c7893a32fe46e383311c2604c47068b4503ea4fc4b72433193a231e41988dc693a30e24707864b8e7642aa098c13118f2371c9f18b448b9f198cc1a41318262371a24ccbf9026238341988e13304a2d1222dc49926210cc67078b4502623834271833123722104b4093351c210cc6940845a826304c41988e12826306840988e1086632fe41988b4488b734346cd433186620db41b798231b350cc60d281af8312173a0b0c1ab066214c468e8d35289e4bdc0b04131835e04c470641af968a4f8c63c941b17f106b60c483730d964c3434e86a10ff21fec3fe91790b9e46e43928f390fc212d435b81ad035e5ce4ba5819f261e17c402f80351a3d04c60988c79301a2fe2098c523070a065466d8d9b174254949c088b31c1203bc23b97931082210c22d8f390c92192cb94974b13a204c45fc49d193a2274c545869d1ad9336e1b88b4527e622cc9e08cdaa7e74fbc706983b0ae631e29f8c37106e6366c5d08c7899b7336c5fc53e3a7c62fe29f7c4e32d054f8e9f193ebb07622ca9f3c2e500fe0e448bc87fd098a12d468053e3a782336e66d8d6d27c301fc68753c185ca336a442c8332e6d0ea644283a8a77308b44304faf816e146a4f1d4cd13c657ecb7f4f9ba7e20eba32dcfaf062e3e6a1e9c65b07a539c6028979e9a0f39c46838ab8a74311e4a8b5181927a4604864817502da27c45ab53939e5642fc1219140a71f3e2c8a3826f21dd4e163ca8710a6ff5eac2ab537386fe4d829b2c10b070a4d8633194ba9e5f1b6479753578052152ca09529b8a120d6a6d1d29b216d2d3e0738479169e368c9dc8c02a693424418b8fdca68b18b49d2805724e24fb2461d08d1eca4134461907aa65f1c741ff53078026007407552f980c21704a4b52e5a4424d5a929c35b0a2e494c91952c78742494a95ed10923f347e487752a7a42e0b52326c77f0fb115a62b4856b0c994a6e875826521fd4a46810903f04ca413a93ad0ef2c8a4422231c39f0742118c0145269815a491457a87149ed302b47b45259815a098292ac6a90b2133a66748c2b172a3d4457644978a4e125a58dd2170d092c6658d8b188d5314ec36a86a90e25127e2fb849ea4a70e7c2328028a453397401280150a76530425784e927d9485e33180292b3547fe0139594a3f7150cb2151f984ce3e2a7bac5152a421b5a4f3c9e71eea47e41338f88a3f343b47bac27504d23dd28cec025002e03aa313c17d2e0a189a2c6c48b301d0c2e2c6802f06161a5a8ccd0e504e643da8c5d0a3213a42b2313c6d70c4d460e2538ad4a30305d40b68b1ea29f481cab64f69808e03aa4f2c9e51ed1446e0be9480895f14ec25750c982ea05b45ae416382c606f284ec26504d243227bec26504e23de27b9d11b21593da67be8f6904ee42727b4cf6904da3dca8a6c025002e038a88dd0e504d63dfa887cf6f215a099c851510d809205e2885c5e10f29441e2dc93fca1c70b74a75827304e23e52870ce5d270e51ea699c69925c51b6e36d87328f571eac69950dd8db214f4b9150cf910e1e840df50c380aa58a42bd821ea15700b439650a98a7213ac4af50a78c72111a545c59d242d1ad61b993590d6a1adc25d86cb0a8a14c40d2886f11162a2cc0287a71e721d7c4bf85f30b3a09d421092169517069454550a18842501a7a1c5090a0e0c947a143c3878612b284bc0c1254d42560f48f3ca0ef49647d046cd8d9a4f043784d2181de348282cc47d281605d4421860325d5411e421977ea02f1b7c1ae4f7d93ca42ac871826b1ef910d6a6691d280f306fc0e18199006606a40d3807f00f210d2804c3910ff220047fbd231106635127f5c525269245ba7e4c1b106de5b427d0c4f10e7648927c6c195070a4f127bbc531268933de84c8cf719393db60ba8a9f102b4674a2d43e789ca20543f093a107cd3d9e2cf803f07553b567b3812302563b527b3cee702423e8a7a3c7330cf21cb27a1c32106b939462cd824322d1393e72884291c9d3cc6030823501113c2e2bb957e9d57027c11a826b06993aa601996409d4f06047af904704d640a2752c4eb09ad3a8e29c92f88817102c7ad4ea180524fcc3364e9980c207e41f1803501d93a5e134811f12d247e41734e8f8a4a5ea40df4e7ba9a23caa735d4c102f9390636d86650e6138d627394c09953219482c4a49a25253fc88d48cba8c62bda464c799096e6022394c01327251ace0b694368ac71a6427095f286c75fc4359432f86c63c1a016c5071c6a00b41978b050da61b7c1b285630e5205f46ac816f11963f3a394c32f005a356c582856311921ca40d58e7a865f1b4c36f8365005a390419786dd119641c236ec73b1665114e26d8af6865f39042b188c90e5206ac0168877065e1e7478893a71492141c6ec84eb19521cec6f0432f805a158c39488c90da61b7c1b28e4102da0cbc28381ab1d1e)))) (q (q (ReplayFast.packedGroup 6 0x6342f9cdb91c625a5c5b444219b6e38bcb4b8b6683a736649af8da0831b016c0088749031a07460f79678831b1d242498195070a348cb6a81a3031a13c4a01810702fa0d9480391811071063629588cb02e645bc42186031072070a0b9cdb316c6380c9a38cf082d314ac3518ed9284d00460089075306e016c0b4817306e63d445b24173a0ea60dc0088c9482d32da464c8d8901eb069426f8c5481431f1ca2d4011a0ea045c295848921421514365895b034a0dcc44598052f22238446e86b5111e224c3018f390ebe1d3c0e1897f014217cc0e981d102e605a413a842101ea0634008495bb06e2b7c26f895aa1bb516424d50a180b62d9c26f95b71b0d41d602d874920ea05d42498ba113c305f44f05075a1422e843a4849306f207bc0be90751fba0dcc41c50a197421d240f7849322362b3a81ec1b706fe48ba7bac3cb08da20848de4e4f8a7a38f6059933e9c271a8c7bb4d9f8c6e554262ad185250e2a7a5a9c5b307fd2d1e1518e71054d2cf6151963b054d016eba7805a83f716fc0fd4b1d961e2c8459e8b4703563db2585c17d06ca401a57fd247161d23260d28a9f11923c02529c66b005219924a3c2e519e656dc65a47f38d46592a307c1750d460c6a261c26721410f1e6158c2f184603fe0ba949e80b7321402d40cd81062d0202dc05b070e4b7c07f8b5f00b7016c62a80cd078e130c653941f108632c462d44c3991e60ac6d743c7819a1cd40b784df0a5659a433583c7283e256a1e3cc8f1c3e2a8c0d28189078e4fd2066c0cd042f0e2c85540cd83ea1cd40b7849323fa05f41b28fce80b7033402d811583d20452082c4f10d8d02ce31c92e280b703341c492df00b602cc07fc4db163a2d92059cb5f00b70e2496f805b174203fc0598ca7020a210c6588db48167137c05941058a56329c42185df12f60e8c79c860302de4bec0df86f10176183422340ff9c2a5a5c6cf405b82de137c1c492df0a56124c20c853f00b603fc65388430c06177c3c9897b1b6a2c2c21281be81ff137c96f80b39c5a56dc6bf405b88320e2496f81952daa15340db86df270245c49498aff02fa4d5c09c8105027a03fc05984911c7a393c01794790bf25f9c307821700b5033699c80cc86ef493458840cd990a130c066837715c22b7426d95b7159d0dde0d28b6516be114c58840cd990a07bc4a3816f09be045c38d852b092605f44ac8ca71086180c2ef879312f63f3c06683650ede0df43f983771fa1256e7ba8c94819b3f3c0e181bf06d606a401f82630199256664895b7189517a682481c289874ce42f484c312b22d4c4ad8a5315b92d4e5298c9092b7137cadb8a53189525662f484c3128e294c5af45e989862d4c56f84df02de384c3ce8f110caa516c34c8f75192231d44ac895b0e7a4df41c385e920793dd6adb8c4c9c27137c3c98c5d2b6e31025a9c94716a62d84642c73d18ab0e1c8554b5396462a845884947834a14ac26f816f128d1b26b7e879c8987130c3644b0ba5f606fc21587be8987124c20c84db26fe21143f0884110422c2c5a98adf2eb24edc26192d696a7124c20c84db26fe210c30181a52e122d4c54f8b1296a7124c20c84db26fe210c3019709163b56dc5884b0bacd219ac64284930832136c9bf88430c065c245a995b716151b26249841909b64dfc4218603108220842958b1d08de31543c981ab15be47ec1b786c92a264caa62acc5b0926106426d937f1086180c0d292d116452c76249841909b64dfc42186030a562c743c98fc915bd2c76249841909b64dfc42186031c262c74b848c549c2719ac016964c8f13042c962412d80fe0e543c4812c9a6718b46994d01822652e48c64107832a348c08481072fe622323f7c7fd098a34020b0c7ef02c13846bbf93fb108537de238847b1bed383e7bf8f4502463e42706c62b0bce1a32704d7670c85371e23d80049b57486cacf4d9b834a06ac62b4d6d82da4a5a68fc5150a2e0d5a656cf390c06608263cd0d11df63dd23c2c0971e5504d60df87850269295612395fe93a30dc49f74393835614941b78a55072227440e2812902360e4a4e8c7990c0646e44219266933b1d049e6419d833a26746848d792e9e06744ce8d0909c6040493f8d58933b2d640ce974f165e14944f88b5c933706acb4946299082210c3f6860302c33ce40b041bbab1e037c17a93cd2a3a0552080cd7d1a122d7205cc0d7082206ec08080b88c3b1874314494d84da444a4a4c35f21b91946ac78d2f116d12660f8907088d711ac014419d833a2f3c2a892d515822f3c5ef849918222dec5e7865118263434607465186e64fba24cc55125c24b546098ac117be138c5bd818906e632b41c78bde833b31e4271819d1b1a12646d59681109a200c42287e110863ce4301899d133614946a4816d25f606fc1ca86f104ea01e465e44998932315c0ca8d49194e210c3018d8d0a4a15440b696e506da27440e144999b1a609422d8dac833b154496a855103de31e424c84e302fa347c6b6837d1a1a35e465388450fc2210c30184e30a4a05b47e881bf033a25d498781c306ee00cc0c3818b129a25240d486509adb32346be8f051c55347e2718525194e210c422884d0c063ce43f088031a3e6094645894d129231244bf816d10ee0e540df8975035200cc13a812500f254ca24cc55102624b542a881ef02fa) (q (ReplayFast.packedGroup 6 0x1a6432a88370ec61d3a393c49302fa05bc8fb89e90e4e1a6432a88371e221d8c3d188831a161fac44587db037e030c546488b996e5e146b447eb99c250f454a47dbaf0a2ebc526472782de1d1c27792c5032a153c72984d700da549446d4619832a0decb6a946702de06dc3a391f713d2124c39386990caa20dc3b187a30c324abc2f585070e9f066403a83ff0b6e50c41ab82d185a20d7230cc16f0c324bac5479785149d1c9e26f816f0e8e27a427786e125ce17cc36385e50b22468c30c86cd0e4e2ab45d78e068e4f14ac35193e528760dac17c825b06b91b366b597851971186670d8ce31bea2a5c6b880832f6517ce3a384ef24490386008805b0be64b54070874f0e4e45bc30c869910f605d43664619a2de210c2ef92710c3249cc26d852b09262c6495a817516051c9e3a780e10fb61fac34c8b0f02ea124c0be8b2106e21b440d587410a562c74780928d0bd612d43cc8aed246210743c987270c5e0b74a2147eba4e22c723edc74f01c22c841b88b0f0c321a640ba86d1035614ac780928d096a518c3cc896b24625d723c9d34b25191d3e0708b2716c606ac26d85550e9e1d6e93889468e9f06ac5b184db0aaa18663a092e90b47146435a45558d3206343ed441b8c5a14f447488e70e824ba428a86d52336106c16e93cc883714ac51780bb089103863ad80e083a7137c0b7849302fa106c34c86550dea20dc2ef81ab0ec6210c6d081d32c0a17ac2788da5033201d479d441b89be05bc3a0852b24e2074c0d5879315f6106c301935f1102210c6b58cd9151e1554a7184250846107431782f50e223d2c7f98299047e3f8a20ec36109563d541048fde8837338c9a38df483bf05bc29584190fd60d8413181df0d32195437a883703561d8c3d189a7134a01e466141df8c5a14f426f87410a564ba4938851503be2bec1d1844283bf05bc2958cc31b3202140cc87910c06177c0df897b01760e8c22340e182e603840ef849302fa168c31784df0a5649c43a78619285a2bec20e841b0746403230ccd972f0a32fa2d1c16f0e820d8480340e1892605f43f5836101c2077e34c88cb0de9038613187eb0c5a14f420c819502de1d04373852b25d249c428a851911161e74788865512f60e8c2d1958f089607d414c829301c23f5c0ef8fc51f964e5c30c8edb10ce08fc8e7953a91171d049748515037e02ec95647eb8c5a05bc3a092d30e22145434c8655255a20dc05d97528e9f36746f7934719b905ce6d981ab0dea1a6493881728937136c36c87410a564ba4ab586991602126c41b87eb063a082457945f380b64b542f9888b11ba1d3c26d968101fe1b32445c49302fa05bc470875b06ca222c6d848e1892605f41b2816f0d96539c3ad8d4b11170dc41c28ffc8be717cc210c42116d117ce44585f309b65a0407f884319623542445cb631c62360c6d984df29dd1d6e8b788430c06222a210cb1501fe2d8a0c2c2e515dd004600881a103090dde6a68cc106670b949f041ed8d6633d20c2c75b022e004402d852b03ea0614199837703da2a2c1c986d106e2601c4704185892605f40c292d5070a1ad40d189f706e249cc7e8916f02de2d7a0c2ce2f08422d9c81e8185287123862958c5b11c231320f6cc8f1b5e58f46bf81a503da60ca3adc05b002227cc1bb875b0a561ad40d189f706e249cc8b78b5f1afe05bc26f92c9098a5bca1bbc49302fa4b540f78b1116be0ddc56f4b118a5605bcbdd8fdd1f9e323c1af870322de30f47eb8843109a180c401972f037d1d6e545875b253e4cc456f475b8eb62d7a545cdaf1646507c62d49f79b5e509459149f3955638bc2108b67283e2e8464b495b83561e4ca3e8b4c8de71bcc5b14947962a2d347b68b4291c305d4946483998be03d46a8475b82de016c29586f32f764a2462c46f3992660ac6d946cda4e62c0a35bc2e5017d1a6e6cf844708920ecc9c4407bad2a4aba03bc2e519690046008805b00ee2d946c284df155233cc4a393e080ef01dc03d8a0b162215143fd926d15dd01ee36594e714ca137c0b78947017e32d203bc52b16ce2aac4fb89f302de137c6c386a3274e2bdc41b8f112f6613f43f587a300ee220c03f807b063a06fc3db86f3018216220d3c52b0dea4b6c32a40bf80fe4bca03bc7630f46070c0df81a9034e02fc3ad818b00ee066a2a2c1751c2514a60db837f28a5130e15890ee873707d48384333992e2d9ca0f8e2e831b05d441c401189860634008833316ca130c944816f0022063426183330a5660ecbdd8c5c86670ccc591837102d2506cc1d8ace86671b2c2a2852b091205bc26f90dd0d3623840d5879306e250b457d87990c061e8c294839b0fda48c43fd888903fa0ccc9ac839112fe1b3413486b7083a2a2a470d83b0a5605bcbdd86cb29ce3102261c18d0022016c2618db916d260acc1d8c9889870634277801100b614ac2448db716ce582c0d5982b0f26137c64b87990f462beca9881e9111238845c286f10a86584470c418d8022063426188dd1b6a4a7c71648dd96c25b5c592488b91964b42261c545022e14ac24486cb1116136c8b7980d1082210c3f686031e7225fc46e8b2303560dc4a2283330fee130c9ee48dda2de210c301929f25a2316c465c1a30d69222e3658b5f09be3cb46bf47c78b5a17b23a7cb2106e205a458746b5870a534a0c6c05b0022) (ReplayFast.packedGroup 6 0x1a640b68d0b1a9d256635a89478a12068c95848e19072205441c88e11b62360436883710c1d23861b284eb0e3604241c286b50fd645d428481a30e925304894869906e2342ca198d4a91bb5b4c26248d7818e433cb324839974220e45ab934f163d20e65d088390a4a329c464c84d1006210c301838f06e23524445c6b502da4b6241ccba11b4e1b441b88d770c1f05b4262d179071e131425a92f482d3122cb56920e820360ec008860f02d220545d08100902b4c849d28057084105a6307801102d22e843f58100878f329c4218f39078d1fae0ca854f299213ac08482f3070a1ad48ba96d50a12530435386af2b361aec35e868a83a706546c18db316c64b0c0e986030d321fec1c7836d245e14240d994c08203389c0808dac83bf08e486d416982d224f430780111c5213ac7178ba116ce329c42186031e7204241c286b522ea14240d194c103861a640ef47939ae236846848b4c8ec74ca49de8647169e235c83b8b3a8eb74ca49de8647130e35cc83b80e71ac9183e4d9860f071200b439981952daa153ca6484eb02121ad433491750a125302379c2df195a5b7a366c3b70959183e0088ba11c462d646bc8d091b5105a607881688aab4c8435684eb09165304b82815b0dae4c743634169802205a420c89b30aaa05ca2b1c20f2dee129a2aac5550212535c963853909d6122c2a786b5070a06540d996d5020e4fa419591d72985155627581928a871aeca6144ab8bd65a2224dc0852755064e29c810901720dfc17992c7270245d40c983bd005e48ec5a243bd8402080c169416980220ef40b444598d5a14f439a86d31c790ef620c931f02e64c849d283bd08434e1c35a441d8a4a329c2ab84e116850f1e1e3816d1aa249846c443c78c064a347bb8db882d32e8420c801102d205cc27597a30a720f1c5b18b2716d2239c35a8385020e06cc5a1841b8ac653021e3c01108322e840b481730a7213ac35a81a30366530434c81d30a4a329c42186031e72070c0efc16d1aa234746c441d39b6638c474d8d8283771aeca60416982120e2c8ba9749005205a420c8011033a388a0b4c4eb0a7206544e796d502d219a40bc8c9a831b483431e4173833a389a0b4c3bd0cd242a2050c52b014104d626e846d08b103d636594e681c300a4a59405b8a864f3a008c0e10022016c07a816902e604d42108373248e124c0be94e903de1d042958b21161e33a40ba841d0f2623241728699141249c40dd8b1c826b14ac09a81a506e6506c59293ff16c213bc4f487470c1d05ce02d801101c203d40b4849302de33f41e3874129d227820b4c169164e2b8c0d5836f02e653a437984db0aaa106c3ad417395c62da45508b1482d305a4a74817303be074a0b4c4df0d9a326462f81ab15ee314207ac01101c2016c0b4874129d207bc07a818d2cde1086a7481ef0e82124c0be948d159d06360b7801101c205a4a7481ef0e82124c90140f5a9d203d45718b63034a136c0c68b15093615543ad40f58db21d0421092b90d3249c407a442182de53a40f786d90e82124c0be8c5118623f3c1af84ab04123f14ae894f70a7a49c43f541698022038402d8763084204d40d2837302d213bc4f487472836183e5a58b1311923db434c9225168105a600880e1026a0dcc57f8169248e2d8209acae10d962b3c07f9427026a151456e84b509ba0b74447874715aa467c38f44218a562b8c5b481a5084213bc4f4874725fe141c284818d162a251c57981c30d463c742f5879d119207ac3f3836d0c1e0c7417982f904121a341ae835705122c023b1c0e10022016c40a8cfd078f137c0b7801101c2124c1e389e902fa20e46278c7f185e5e1463a8f1d0bd617cc0f586990caa519441b82090ec633fc0cc82f5048608fc7f8483993d2137ca1381a7188e308c34c97850be631121e3c4df02de0044070852b092607bc0be83c71f9e0dac4ac89751fba1b041788fd5048a3f2a40ac4df02de14ac4c284df02de124c64c881509de27a43a392ff190205f46288c310fd65ecc35194650bd608d4121823f1fce3fc41568f42902b324c07f8c508d9b60ac41c40f581ea1b346b88d3325711fae5718c3119025e1463b472781861c9a3cdd217074250a4014461984ee3d5a1c6c51303cd04d62a296de81c303840d0801101c21d1c8fb89e909de016c29586190fd60e3409a85eb0d8e0d9434c8815141a2d2c5788b2501861e6a40ac49302fa342c803888702ea1e845818b093022280209ad1f70e8e27a427781348f3706ac1b882e5145d0e363a391f713d213bc5938b4d141e256c3cf86030f0e1fec0ca8af305ca20545a192af0a120e34690879a902b11ec04194fa8fd700443a3816f09262c2a30cc01101c21d1c8fb89e909de153c02d84930c3206541bd9467258a03bc3cd8135255e17ac28186c726661f6c15b832b286216c415f86828fb75b54345908b059e0c24195413589260efc40a8135012e1fac061888b02ea1a8c3ed488b960e2b9c1d296308fd728043f58a04902b2d2c5848b390fd71b2cbb7479b8a562da45a68a0f031a2c5457980c3037e1a8c172879d0f3e3c443c3945b093a4bc45a183a30f362d5209aca0d16822bc458980c308f60b94041817502691f6e95d81be8e9f05d4393c815037d18660db801101c21d1c02d849302de0dec0be86190e4e4abc2f585f30a0e))) (q (ReplayFast.packedGroup 6 0x6fc0c283948a872d7c2b98dae877338b42988c8f034a07bc5af8d7f02da21dc43f87990c0601d48dc87fb26d20e5407782dd02a50dde01688ed2e7a5c149cc431b8d4e1abc0b9418581765aa20b9ca532cd1040603b8011020205cc18d8377030a0d9429281ef02fa2c7c58696791f9e4ffc39d90c886ef315c6248d0915b50c6e0b981d183de34340dd81d1301a60945ad41d196ba526c6be41bb82fa14946248adb09c6329c0b6884d1fba25d440186c1072a30a41228fd482e73894643941b1c4e343439d81d08203004403b8173020106160c4931128920dbc6a44173991204466bc949b16b104060088e2280ef05cc0d08076816f1ab4476855480ef00440808173016e044403b8533091613bc2a7831b2d9e06141c28e3316ca0d946da8371037507b62458c3e83774494c0f8d84830b5b3c5568a73141a1b441b8860f14cd01de0b981110a66122c0088101016e13bc2a781bb06365b3c05b836500ee2d9c59183712d921fec0c2839080ef0e140f6837706e25b243fd91250722607c03b41ed8a6236dc0d581ed1b0d06ee0b98533091613bc2a781bb063727a43a392af025e06541c2899327d233dc19586a70ea20c3c00b92a4837705ccb678101155629c41b896c924910446008810102e6044445989e90262030c3a380b713660e141b288b31f1644a407482f122120b946778371197904be089941726cd044600881010c0102de09780b70a664db45b28aa91b0a0ccc67940b7825e14cc9b681bb025e02dc962819501de0decb6a831b122614cc24581b709de153ca92810f02224e741e3933302d21e0a088d67d167e2bbc17280bfa6021eba05bc1bb025e06541bd96d5258a0c6c4898533091606dc277854f2a4a043c2a981690a864e7499991a32546146c1b580b7082e172c1ae85870d320d8c1838d0b0222221ca5a83b90f420a940b381bf05ba030c05f8cde8aa754949628195235e01b41bd96d5122614cc0db84ef0a9e0f1c1ec9711060e530c08886990aa6342c0b3888711121e8419d880330390c6e0ca837b2daa4b144898533091606dc277854f2a4a043c18d81690a864e749998783a3464a8c28d836b016e105c2e5835d0b0e1a6418383631a163e3444494b510060a9416e83948a8714cc24584ef27d20cac2a192fe863754940ca837b2daa244c299848b036e13bc2a783c727d20cac17c830729863e3434c85531a16059c44187e706362992097c8b3037618044f48131018604bc5ad8d7b19da05b480d412f916627a409880c30e8e153c097819506f64b143c18aeb012e2a241728ed31e563c6414980e8825f27a4098874709de153c0ca837b258a03bc3c19525025d1e0ea33874709de4abc2f585030d8e4ccc34c87db1a160b748ad412f82fa22cc0618df7012e2a2471d8ee1025e135c0b68783079220e46b9460191662d646bc816d0d6e33aa0ddc1bb0a664e44300936d16cd18060dd86010f261fd6299936c8f274e4471993910a9e1e4c6c3816d0fea38640618195258a06fc22f95f701de1e641e48e2110732084b2c47f59c3238140618df28f27153c9c881b70a66244c27787f50f26122c4768531036e153c4fa8e051b0e06549628081303e1fac077819910fe38843c784fb10424dda3fac20f2e0a0f1a3c9c16d1b0d1806299936d27222aaa2e5c533273a0dfc489848b036e4e44277854f193a38d4a61815b06ba34042e591a3263a0f3c00585d0878f13bc9a883b1094e1a9c35c94d5102d06ee9c88d7d02fa43245ae88b3303e38a43a3901082e704040088173107206ec40a83c70a4a22cc0ce80c32efe210c301944511922c7a1e3c1f5078e13ac29d86ad29820e14a5043c79b4e35dc5ab817d06e205b41c28fd0837720e40b9810100220f1c27581f52cf20e14a50925103750f1e45983c7033a232c8bb43c783ea369c1b883852d09074ebbf83c7252e210c1d181671e725f8c25641738202004441c81d3102a05ca2aac5551c9d05ce459931f02e6389c6d681ab22ed101ebbf929722ee0f1c421816709fa0e8c79c96a50ddd0f1e06192ab2efd074e080883911c2256c0e9896b03ea26941e38b691a1236221e3c9a5035618043c9853911da0d94733967909d6153c36783c7162a1aec65294c30fe90f1e2928541194e0f1c42088430d321fdc3018947080d26962928b271aa2261e2718ca7303e05b44268e8f12ea200cc01496b94ea283c6848a6883a720e4470895b1c6214c427581d292b704042a7819507125324b6a84eb071207d4c179197294219a4a6048e19072040400888b311c205cc7138e2b1b5a030c23e8f372ed523860088101116623844d9819d01861494bbf88430c0651146d448e1802226cc7114839820223da40bc48b11da14e48d18a628c03030c29784eb2efe4a5c42181670c06205c79c947d09f613f48b683a3095a1a643778d8902da2da2203c48b09f6101c300851a8b9746942e584d68fd74afcb8a91a2820360ec08080111072238440a87ea911f0dc429286d1300e4a323f5c83917421c6c3f5888f16491fae41c895b174218a43f58b2292b72e8438d8b21111f0dc41b283850fd61d2489446298d9614941b881618c52601c6a28161111d23860088101174220e427588e10a4a329c421860312b61ab44ac495b91c2329c292883909d6210c79c86030d6a49cc0d189470386) (q (ReplayFast.packedGroup 6 0xcac15682c3017604940a58a3c8353044464781a5030a2d7c7178373035d0616990970526424e9402b839d0d5a14ec275848b0a9a4b849de86d30e6a5d8c22c86b12766188c9f692292ca24382088cc89022206120c5c1ef0375061e93b8848830b321c0d293391c4e0dcc0d78b568203069498b96f2801f01dc008800f06ee115c08081d1030a061c0c585250e662da41b989a307220b94578418b83a206948bb980d09d6062c1828b4d15e6102c1728b55072a198c94283cd100220cc20e418b9972062c58a4187802201dc0078377030a115c0808187189e2b8429284e302da25d494b8075010231fc2558c74830f01dc008800f06ee061422b810103a213ac292818703a606a41828ad715960b941ca87fb10023ce44198d0b10da1a648c143058a4a261a0d4cc23159e062e172927d194d061e6288ae3066630c20c2c45703a2061c0c28393301a10ca0c3c457146227fc450889f147e14942718ca71a124de4a24816d1086213434e818b030e25d430187e5100621dc0df8395145a06a4019823f0eae0c643ac830483a307c426c410188ae04040e88d9a89b31cec686967888af115cba784d909f236047188b6106e65e040b684f5098913e629881a52836360c5b186b319e11366553941b1549115e51d8add189605b435b8c2a87272ab4c128a0c86ef01dc007801108ae0ddc1c986650e662d92219d49b141d0e4e51e8525189a261c56f437783e20ddc0d28101072615542c38b64872710cc26c83930c022c8a26cd6690a4a00b49da85870cd62d42219c4d9034a10ca26cc58714150dde6448c95147a14946268adf26f235b434c837718f9115e03b800f03e2172c7168077191e115c0d285432cd2191c5af8d7f2cd6607c43b940d0f31115e0078aa28867282cbfe8a7082030404459440b8a4a5e4c420884309f2180c79c96b30ddd0616534980d14cd04068bb819c801f01dc0088101001e06121dcc4eb0d5e179436340bda42e4212007d74f03de003c05e852517f202f429281a52da203542928fc9164e23a44738b6906da0bcc1dc86a70d5e485c35d907106d61af4afa87832f050ee657981a509d60ee417985eb2d72129c5aa8b4d08de1bcc8339051210239bc83e8b0109b209043749025053641fa1dcc52515e6069420e8843109a180c4018d25038a0e540b380bb05be326c5808501086658e206ac18909c614940d2976d26c6210c42280ef0c061f8417981c5033e02ec77c40bd817a0354a0d8b6081ab0dcca3f87a90fc2506c6c0816d2f025b1c0cc893d09ca01d42558e00817b06946c18b631c6205b4298887710fe1e6403a91b92db64da2007d74f03de102c2928553001e2b8462784e3194e05b44ba884300ea180c0df82f32e0d003e29284eb0d961d4445f8acb0c522b4446089d906da0bcc00786990d4e1abc6859217110e222441988030aae0e5427082df15aa2b342f595f50f061a1a007c4eb0ea21b2c2928acb13b20bcc1b688c115a222fc567800f02ce326c2568ca50a02141c28483a31a5e2b5c1dc8acd04a60d7418380bd0dc20edc7a192a6817b0bcc21996390baa4ee406a400f9596003c27d8ad4801f1b2c29282f315a217ac25396b915ae2b64379846f159a156482890811d1e41f422b825310861a7435080bd048216fc32490430fca003c18c44fb8a4a1384b4088411086208430181c3037e13ec05d95cf01de0434a938ad88ea3329c4268803072a0b7465388431e7225fc30686cb0a4a1bbc34c884d1006180c27183950f1e05b43a8478fa51e0db42928ca71086180c4a3893b1272308cae582df1866094c3c78167193612b42838d2f06ba0a9418380db296622523c7cca71086180c27185250ea325d40df80752e0d154e2928ae318a23264271816d0aa65a02205c1ef2e9e312c56e89511922324c615895302da23741b6837118b20bcc20590711fba0dac12987510d4e1abc35e9783254e1e0e117861e8ea339dc27586c70bca17acb1684332ce9102e35d8add189605b446e82f306e231644a98c2b12a207bc37086c10ea231c42538c7b0de630ec129878300ea06643c886031e7206fc4bf80bb085218341528d2f08151e0e1798d13261608bc167861f0d0d1d46625816d11ba0bcc1b88c590a6230ac0428d0f10fe066416f84fb0f1e1e4461d88210c063ce412981bf12fe02ec30682a52b9e34bc077810d2152320c63d860f88da4dda219c48b23ca492a1dcc611018e5a9ca3a84fb0865061603b81ef07721d24b3c860f030a1994399966f16d11ccec12818928923622332d80d16ce60340c494491b0d061656f852509c6329c421884d0c06200c626816d12ea06fc1ca80750309183e0f785cb991e172c0c4860f1c620dccb65460fa83638ba2e5c7492cf259bc5b1455586ca1554b388b248aab0624988944906de353a1dcc07702020ee42aa85cb0a4a18047e48b228c03062498894492cd9172e2c388e311be59a433485872cd21b8432388df11c6149427583770cd619945a48b5108de039c2ac8b3f10860edc30196ab0959161e01684eb0312329c98894491082210c1b6898f131a208430187331a4a191c33483770cd6059c3708d6f1aea12b4332968d076e359a2aac55507710dde016964d0cd600a427585392e060dda2aac52503de313456f816d09c6329c2a9c9751086213403a86031006) (ReplayFast.packedGroup 6 0x1d1c0a68d5902de069c39386990be6354a0a6c00f1aaa030c08b8533255e354c30d860f0299195600789e91ab901e600780790e6e1d6403c800f0e6e37740b687511b9a030c39381bf1b861e7478886550d3217cc6f3475180f21d4439bc7370d96539c9f587370d96539c0b6800f0eae04c406181bf0f3a332c3f0943c8eaf1d5c39b475b801e376a3abc6cb29ce003c4f48dda80f3003c03c87570eb360ec54147578a66003c3a887572432379a3abc00f1b9a030c08b8dc30c36183c7684751801e27a46f345459dd641e47e740798e6e01e41e48533001e15148d8921915011516007854530762a022a2c53302da003c3a391f7132629dc5228cf7010a15121e4c00f264e27a45404079832a46bc365816d00f21adc08b83c90a62003c6e587ad0186204c0df879f0f46206c44486ef0d3242641d1965d1baa0f346e089c709ca49ba35bc1951226122c2778549001e26ec35b85632666129c6c886a7036e205a35bc00f137614c4489816d1b82020435b93431b2101e6298853302da003c4f48747255e264c67b86991eee1bbc3c888870f4206fc06189ad135e01e46634737801e37ac379c6f31bbe1cce26f95b68de7003c3fa8de88d6f0dec0dc85458d323ddc69f4305860a068418e4305860a0c760078b30860b0c740078ad306ca003c58b8b35160a0c145978d070fe50c161c285310d9e06ac007978f096627a43a3830516563af402d8b2c8967003c599431d801e2b4c277800f306e4b14a92819528062cd45828b37140603bc596831d165e509c2a284b310461ada18ec00f165a280c46691af07921bcc43e8d0b0d32074c18e8b2a8de7003c5968a0310421adeb2c8b2b0d6327a459946a18d46342a34ed7a11e55199e17991088ccb08cc85f4659831e06cc917465386f20d7c12996f123220c248b98b3d18691926074853929c118a69f682aa8c4f0bd4b434621a2aa4f2c7c840a182de028230dd0790c2d183e2738533296a039472e88a48c170dbc44b43d588c60f52300c0d723c5172e08993728b0f1654748458581be429a2acc26d2a81155601c8620875b16641d643c384ee0f0a2a9c23d2f35061e1cf81868a8700dc728450188563d9a27dc137108d13e61c28d2289b30a44a6f44ab8a5625ea235c039100911662cd896c88af1964329865f00521642219c3bd0ccd10be20c87de883b5afc9c1440b8ce621aa19ecbeb06790f0e04e85848607166c18143bb86ea60ca1d0c53111310e4ea26948b023e3b321c5c47500090c76061831c817b485cb8c80bc86ef468cacd860a837314cc27385490916530c71a86e1077606e40c8818a867711444f7418b9c8e062a0e9c5331c6a06e40c881d2866747447ac43278716044218ec471085d074e29984e7091615241dd94c303a50c663708172860b044c9b042f9870a44a2168d4b5299a0a920d4c4090c1d061e2be858b0f35061639b885282d30e7c1d0846a8223390439641018d5a4c8429d87410db24d1438740778e760ee435392570f750046b9e83c2801f004403b800f020213bc3a39211022227a409892ff29d205a40c28373283635ecbc08b5a830b14242838adb191630a43798c3905e2061434c8d0b110622243f38803071e0db41b88c5704a631241ae816d2d41061656d8c2919161b2c4a5894f25ce1b1c2f285eb02fa3124637816d010a3f7426290071dc207ac1b68365027a1b8405e416989de1d1c97f85072cfe1424908811129d232347158b5d034a05a434c8d7d147243241b6836f0fd236b417c82d1256d05a636385eb030d040603b800f030a05a408086990d5a06a40d2837310de06bc5b241a9990a0404356869902d206945b38e331b0e14c443b816d0f3a180c43f87e70ff60c7467a823f072904060b481a924221d0c64e81670202327484c805702ce244c0d28533091613bc2a48b671c6627d429881c3193e1e741b787e11b6e38d4a61938702b6074c98783b709ca381217dc6bb255d04061b9810083a71b841bc97110315074635d918882d305a40d08c94835314cc24584ef0a921cf49be92af132642ac1938d2c82d314c456f8c85192e05a434c856d189a221c441888902da0cec3f3880303320c741ca823f185905a66428c970dce2b7c4ab89550a6613bc2a48c9d2132059c02b8c4d1c6a530c9c3815b11ba30b4697836d06e20cac62d822f0dc2205c63e81690de630f4129835d23460edc63980851a1e066416e87912ce6180cb85418ba34644642c84185801e06840c24187834a2d746be8dfd031205b49454185802201dc0078c89034a32140c28187035e2d6a0c3c1a5035e506c5ae418586e638a2088c51d25fd003e00781110e820614275853b0d5a4c849d2861b25ce0e7402b83b924e24f643134185801e044403b8011030e0614292818b03522fe45ae90c903a106a658698251af9062e0ce852525c24b7c994836d00521d6cbc08762830f062c0c2cd77190e4cd4713837316ae06943a0816d2f0245fc0c3852f09ca0b740988f631bf504460078077002204440c281a88377469c71c41858a4a0614990816703de06ec692879d0c061f8442188a916ce0dccc0582fa83a3062457241bba6425c149d2839d00ae39748e693870d5a14ec27594c30a4a06140b38c9715be223c2718ca718b625d4421884d11ba1b6403a860310060db41ae81bf072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c0078de31bca1b2ca738dd909d6098c29c819318ce07bc0d281d10d32530c21a9454832701e402d80b7033605b40078de30e92379436594e71bb2092c0dc84eb0326003c6f180791bca1b2ca738dd90a72016c05b816d037213aca60815d09f1064e00786992c96064c6c7424b85f6092c7ef42fb89d6098c00791d12ec212b46e491071e91092e0078209199906e6131800f14fe07d40608fcf05f63d5a0cdc19b001e1d1c6ae419b801e06e43a3819b1bcd06e6131833302da003c3a381b9044a190412592991f1242ec0638209198d06e63a383c90372103c35d97051cba139c5c288ed1226098c19985330916152484c8e35298605740c6841f028e1c1484f81d315e9107e131950f29e611248e582af1a3d06e60dc81eb26a605b400784bd0a890f26c1d8747001e06e46f386b70791103e35d8c9c8497098c112824a8337003c3998dda816f01e402d8263001e02dc2078d5b06c214dc3a1921102fa356426f852b02de107c62192af034a06246a981c30f3a1f84788819b09560f7c808441f84c6003c96298370822298497e80c11aa63d3404084fb1dc110460078d5c881f612c02d431d8472426a17dce5d2715074695d8876816f01e40b6805b04c6003c1b080b725aa319c0d281d11bb2137c3648a9e83a3016c05b826306c20dac00781011bc102de13181a106d502662bd984080f30c7404c805b016e06840d28263001e0dac0e880790c82089417d800f160a05f4683900285f7098c0d2836b00f21904007822506665bd485d4079801e1fd45828b3500f22cba0dcc263001e06e417d430b82be537205bc099016e016a17dc0e9037e19047c482259bce18446e541b984c627a43a380e9037e3e2a05bc263001e2b4c5828225165e05f468381b91e7a0dac05b90068497190480141b9801e2c140dc87a311121a840d08b34844b068411281e9001e280c060826306d6074407480b71f15074600786b0838f35541d28d52837f003c06080c714f106e600781e9037e0304501405b80b6062e00783e880b7016c0e381cb001e0c2c0c581ef1ab605b40dc8de3049637640be89a103a23f3a125c05b038e0c2c0c5800f1ab606e46f1816d039607bc29d84eb274a1ab4a618d2f28aa10440e8c35f2c7906e60c481a5001e14c43658a3910ee58f43cc91b924624da40778ccd0d664b3453f84b505de5b9c38f418b801e062c0dc81a11abd06e6007818b0312069429881b91ab205bc2f441b9801e062c3fa8d5c8317062c0dc81a1031206940078ddd20922a7a0dcc16d0312069400785310d961ccc43b824b0f3236348dc923126d203bc0dc88b305de57e4323871f096a4b320dcc00f0d66332a0c5c16d034a003c307840f0316364c1ba84108317183c00789bf122614cc245816d09de15241bc81d1193638d4a6181b90dc206440ae8dcd031614bc668939d10fe02146e141d18c1e003c29984ef19a20bec29781d11b990bee0b6800f10fe021417d8dc2882306240d28c9f1a2a13d48be440f8fea244c299816d09de15240c481a5001e14c43658a3910ee092c1b687990f4646e4918888926d2342c0778699193638d4a61970503220574966887f096a1c7c3238d9109161b840c595f9273a0bbc25e43b585de0de4b6c822f0ca50c2e0e3800f1bca0c2c0d08dea8617003c3798d60860b4c846ac41c7863a068402d800f160a02640d28547001e2cd429886cb060a48445978d070912509c35184dd1a162ca443e888726a21fdc3d088351656071c20f849c860b003c05bc747166502660078b3680f31a8c95d8a9e80b701e4007805b0342356a02dc00f07d201e4182816d0342319c6f280b7032a20546ec80991b92281c6c7805b1ba60c2c6df84f115390c2e295816d28b620dc3d192c280b71b440d5852b0912016c6954099801e33340ca854f137226dc31c853d01be1c9c6c781ab0e6e36fc27884490b0a4bbc2878515081e10441da933301321e5418585908e6f003c6ec852b27a11c9eab586bb129102de007830500f206840b683e914fe07d405b817d1bb23f3c295835f1b1e06ac3598ccc816f0c1403c81a103ea003c53f8de518ce06548fe8d8f03561b4405b8dbf26424e94b0b95f71cba015c6e48e3f1ba502de00781f523fa363c0d5853b14fe153c4dc816d010221fc2978dc9016e19563a08de08c1f1d0c90845f38e86401a25ec4bd148a021453b44bd810201fc66244b18d5a05f20d3c0bb14a9053630d860f1da501e6182800f07d201e4633814d001e069c6e48d5b1bc6379436594e71bb205b429881952bee374c2f98a7f1742363c0d58d350f32016c25e84b1259917ce0078de30a62045c06181f5037e47f43cc8d8f06ca06ac733805a829b003c0d38dc91ab6053453f800f1b7e378c6f286cb29ce3764275848b0caa363c8fe92c5021605042f94655801e378c0b6853103564f4466645f3832a153c0078dbf1ba64fa42368ba11b1e37c43238385072d069e0078de5034e003c6f041a7801e356c6f186cb29ce376447684eb137226dc0d384a7076217acaa286a707f6103c91541a7801e356c6f186cb29ce37640a68a7f0a7218c406f84490a2e1ad20a6c00f1b7e356c0b68117010207d42a291fd06c901e60078079188631ac63686cb29ce31943fa8c6880f3003c03c814d14c247dc6ae414d801e357c32a8d551aba) (ReplayFast.packedGroup 6 0xd6ca2b849f02f61f2c8a490070ed20b3401a81df1a85096e89d8f2b00f6045c1dd8f8b00661a848a3863b0956096c150463b8c765f9c5a946a188522ff21e0cf2b07823e2c908913b279644c41ef8bf0878309641dd80bb05761adc37385370db21c4c38a8cff0b6247a495e42bb9e5600cc03d8249822e09241dd425980f609640a4856684b301ec12c92af0a6e0bbc35b425980f60eec12c86b70dce14dc36c871319fe1c542d895a321de136485f826b1f16051c2b242599e5601ec1dd832d04c609647c581470276036c13e8297039244ec7df83c121de451c89880a308d64814bee42599e5607ee3f28be9157a02145c7407b83f6442403d87a1144901ee0fd9109057601ec0748f8b0d92285495e909304ea012cbb9914680f70aec0fd910907760cb413186c9143e1a8435892af0a6644ec70683c51f16534402382591f7e01ec67c90ef144244c4a2b8451084647ac8a491470fa619bc14e875705cd0f1640d8425228e0f1489846b185761ac436487e5143d1a863648a26857707ec8848f2b057603a47c58125143e285495e909304ea451c2da950b0bfe190c97e87e4857707ec88483bb05763e2c35092af227617a450f880504b3096414580e5228e014c3d447a39a865634a2b46c983f61e8a350c1fb2212484489d93cb0bd244c450f8a1d074a22ca15dcf2b03f644241dd8125056b00cc124c263065a094c877809f049247d406441fb856a208436480e91f160aec35092af0a6644ec3d691470ce619f41e29149228244c4212803f03f51eb60748f8b1036287c5d2811d04de130e2618fbe8d43025c15dc82101d23e2c36482b507763cac35092fd255e142489d87df024e451c339867d229260d41ff8a210b6611443218fbf05765e32350cf2b104203a47c586c9242244ec35087ac90430bc415a481b885244ea15ac2b5182920567df87e9856e436a15ac3bb056a1adc07486e70a6e1b643898f8b19fe1c542d895a321de09ac26c90be856b0eec15a827f0fd220161bc94be8fd34abc15a8291012e2e5c79590bf272608d42d492a121b51e4e5098ab101022e3215ac26307760cb48a387e721de1e4c1ed87e91e56201414790bf102a52fc15e82b51096452486d87cb00c208d4b454815a55e1e4a409c32909ad2016877914704c60cb47c582a9013e5f743e591d90a021fd669791308fd30f6c1dd832d0fd21fce02397cf01c91fa6877914704c63e2c154809f2fba1f2c8ec8501226248449dd47938fce43bc8a3826307760cb442587cb0f9e473c8ee87928fcf094c1dd47e5a4221a8489d47df88521eb23edc2c91f7d1eee5138bf101022b123d7c09d023203223d6c127143d1ea621191308f27098c04b8f2b0f2642fc2d083e5006e4e4c11a82150f37436c35e832128bd1e4e131828f23e63e2c898809f006610ac068475989be4612397d1eb10a91ace0d6856d259e4c32350c429084a1aca2b7c2b11f7d0eee1dd87930d421e6c838856f22121cbc3ac81d9225250443d48a2b14320dc450d47a98ade1e8e88487a18bd244ea3accfbf0eb2286450d927b0cce28aa397c56f22124abc283913b0e5e17a45158a190cce286a3acc11f02361d622b7d07105ba0bc40748f8b14a215bc7df81d9057e0ac415b8a49229243bc86d87a1012e3cac75590bf23a2471486191311eb2452c803849515111e860ec912901d23e2c957850722761cbc3d08f2b024e286c1b88a2a8f431324025804d217e44c41358425174915be2b780971e5604643d0456fa55e4cec283913b0e5e047450d8a2b14420dc436884510add1e864fe8a1d010a284a350cbd10f260eec5f0927b0d411e7e90392008f3b011cb0a479387761e4c60a479b83d241c23c9c385225232145e98be306e230723c8c12122751d7e13182f68eb33cac358d8171f151a8660c866786e20be21ddcebd1d821ac433387f10d424db40d0851d2cc61bcc3c782f3225244243ac8b8b171e2e245c88b99173606c420486cb0ebe0eea3c7d36b021a198c23487838a0a132c97f46678d622dcc5be8b712cc62e0c1b8912916d641c40f587590ccd1d8e5018b2901062ba23acc3250e6e436a2f4c129024604ac2f44757a282090485f4751a8ba4e4a39bc23b046608e48a0869d217d1c9e5bb8b75074a2dea38fc2b921b51bceb718bc706ea2f9a364cbab17f6289407480c51f151ade3208545228d1ace8a3966722611ac65bf8be317a615cc56246a183d641c232ac3711465194e296974a8c33194c30c93951bd1194e6348c9706e2316a30cc37306ea3642303c37506e6364a2f4cfbf1cf63e2a2a2cbad17fa184460d453183625922255c64104c6542c2da90ef2a46027c8a480c9093b47d4ab1441f8c0e1b9217dc00f0a5e14c46e640798a6259da02dc00f05f6016c03c817d2422356a03cc05b05f6064c05b8079200e05bc990800f1ab106e60a3907080b7016c05b82fb037201e2207c263230e1c5c57a909e879305e49c3961e8667060483542fb83261d0c00786548497413c7ab82712041074683586192041064e0e88193016e01e40078d5b001e066c803816f242235620e8c05b00f202dc0c981b982da401c0cd800f02da401c1318ccd041258cc85f419ba42205f20c9c0b700f2016c007819b1ab6003c02d8079016e066c6f28de30d9605b40c988d71b91064e02d8079016e)) (q (ReplayFast.packedGroup 6 0x2fa2261cf2b217e130c131826d21de02b415980eb2292014c2aa9130857703948a380350fe603a41478263098644ea072c2bb04b2039241cc59d0c29039615d94d1008e442401a80e5015e44ec2f48a1f144e11bc9b38a20857744248a38f2b107252f402890ef111222548a082451d2e0aea44ace711071222601a855101ca026c0548fbf023e017c4b487cf0efe03dc0e5849890733cac8849147217e00dc11f827307ca1edc406876b1112442441c83db111f350c15d48899e56451c88490bf04e608fc1f287b7101a03a415180ad01ca014c898846b2275220e14590ef04c6011c75f8ec32a1a44c444191490cde22242434883808e3afc761888311130fc41fc8e5f09ad220e023887f0466024c03490da90ff51843d891eb0f92571c7df486f87b608fc01b866f229217bc14590ef2a6a0b9c004954a90d701a437f4487890e214e23e89d6886310c454948498586436a423c11f05cd20e6884914722760f042358d4322623efc2ea907122821a3409c899e902b08d415690da898742fc7958ec3108e44c402984c3272608d42ea83f307da436cae4832908bd130e02985a11e5600dc1f287b70f721dac3b0883f098620542d6914107c6154c2ec90db0b7e20e240acf2b275a0f6c044805f00c22052261c11708fa583c2618614908f42fc2d08f2b07be108c23587dd101a08d443490db1d2220e615c9148906f032423e80d08acb00cc8ee876b0aca03223d7c0330f5e593c6a1482b9f163cac2d983db050e20ac093913a850f42fc795826304d63b9487791490bfe0ac41438fbf22824e4c2cd85bf2f3a52542ec482b9f1601ec85f803301921dcc3b791cf0ed247ac2a1914110563efc15b8f3121b520ae33e95a321de42fc7c5979d0f9208d4415403b813e17d4803861500764782415c71f2291208e89d90bf04ee168479580331d7e3b0c093842901a61dcc8e79169272608d486d8329234d20862da82912b0d201604e87e48fcf00fc094842527f2034a3f2c11d04911eb601f947307551ea615891088f4701843d0ce4d1f7d1e6e1ed8f2b024a1d9c8a3803f2276109406987730ede47648f583ab0ad654a4a8390ee8ecf00fc13a842b0a02476c06947579f164424092803f217e424c11f82112b061edc00495728ea30a441d1855f07fd1cbe09384252a791b2685f8f2b007e10ac28082770fba203c11a877721b61ebc35bc2b71f7d1ac61ee83aa8c2343bc04f95628bcf42fc2d3803f0422116410a82330f3645022b2c0091389130e2fa90ee89570dcc8944487abca2a4a124c3dd04910eee15f8fbe84bf034c8ef8e90849310942cc953c82f7049c214817b05e62a1a0bdc429024e00cc1f183df228244c433b91f3229242fc2f882770b4225c203dc09f013a130a01ac3bb00f600d44918bfb123e092412f910902f6121c255808b011a04dc5ca92330aca517485f82412282179c33788d88acb44ec8a3868d0846543489844ab84be442412480351e5612ac5ca945d047e42fa255cf2b02f6121c89d825f2212092401a8bfb228e1a342118b95226208fc02983f307da53f485f448782f6097c1248035123e2fec491807b07762fbc2438137008e44ecae983d306b64fb489883dd228216a433791a308d20f54035919d0516187c186925286b744ec8a3868d08460d6a24fc5b32759121e7958249006a2fbc89d83c187c60f7c8a0835b8baa44c215dcfbf056b04e4838425f849200d403d814502f62e5412f867d0ea1097e01a807b02f60bd45d5824922762fec1dd91470c22108c60b91310db21c540298efb0a7633e2124c03517f63e2c1248b9504be442489d8425226254348a082411a5e42fa12fc24900f6096e0a4907084933e2c01a8bfb00f6045c1dd824922761094898825b17564744849425b856a3caa124cf8b006a2fec03d913b085210948a3913102f60bd433e8b9523a24e4a0fdc429084a451cc2c913083bf19f48a0417b982a00d603d811707760cb40bd9211227607ec9578f3503be051c0a1813922123cac7df805f049234dc803803521de52fc24f9149059a436c11c8e991d2e45043379146806b01ec0fd8f3503be050c7959211049234dc803803502723efc0a3910907b602b4a5e80eb217e014c11f91311a862ac44cb8766849307ec03d8f3503be05ec0a18f2b028e44241dd92111c1a036c67c913107fe1f9c12d8b4683bf01ec0fd8f3507b644ec90881171f16077c0a4813d078a44247df848717b62e3c04e882b05be1dc406741df9f1601ec0fd817b25fa045c1dd832d1e5600cc12481df2212053c12f90ef23f2027c064872f0edd097e16486890d16097c2d4864284930aec7c541fb80f607ec7958259242207ec79593752262077c89d8f8b0fca2fa41ee914104922e94ac49092849301ec90881fb1e564dd48988f8b007e09220fdc1df221201ec89d9211077607ec7c593cb22620f7c5f48abb17da108c8a3825b1a6e5af4803425ba2760f7c01c8117065a098c145829d21de42fc11f87a32b063efc0048061027254d486d856522920b34a5f41df80f60bcc0bdc07b02f6077c9578f350a66050c89d8f8b078a2ff20efc17b00f6077c7c58259828641c20efc7e517f905ee12c910900f6045c1dd832d1e560f041ed84ed255e3cd499e85070a1214cc89d86b704c6096c09c80db1f7e017c12990ef297e) (q (ReplayFast.packedGroup 6 0x5ee01a80c901ca4424795945d1f1600cc20c913b0256034c3b992130ede47ac09f817b21de54a42b881fb21b6018411c822883f719bc2e285f90b6a07fc0efc2cf247e464c1668ea082f7039401a80c922123caca2e8f8b0066106489d812b01a61dcc909876f23d604fc3378779050a0b244b38fbf029e0b14373805f013a436c67f823914b61ebc23980f8827f3e2c79591092292588486d861122924424795913b02560a141618fbf029e10342288a5681cb03247959109228e03947c58275006600d420c812501a61ddc3b0876f0ee6484c8f5925b21de106413a813f22920b247df805f058a436c11c8222827f3a442cf859d2262452c02c95fa81cb451c0648f2b2212039413195a5227604fc16290db2b2245040fc95430aa504fe8a491d12262167c7958035083256448a082452f5a4114081d71d2ac103960728bad0d1a564406440e5a2123cac89d812b228e032401a80df0506289c877868901ca3efc02f896901463a5c3e791eb04721dfc3e9866121b603dc1748a2b059a12aa072cf2b22120b3c86d8239142503267959109006a106485f8037047e03240728f8b2126049406991dd0fb2049417340e5a21242fc11f8037083210fc89d91310256169c1ef87dd075649d4407876d1a8602247df80611091032601a84192212451c85f85a104e63cac01b823f0b121ee43b08e9122921ec48f5920701ca3efc02f8969019243ba072d0bf221209cc795823f006e16243d89207059e3c5486d40c9858a088c86d403581ca0324081882102060394064817b1f1601ec85f913b03be0a1c15d9141006a09ac87782b11f7e04743f291310b663b948a491ab08a2096c5104035850e44ec0ef83db217e040c07280c902f63e2c03d8035041a2e940fd83cd08fa0f148988a15076e04fc7728468857744ec0ef83db217e040c07280c902f63e2c03d867d0b525434ad1913121de09ac0fd4287a276077c1ed90bf01ca0324081817b1f1600f403d803504c609fc41b90ef0ee61dbc8e7883d03f644c4a8691410b3654dc11b90db0572452412cce890d6d07ee2d384250f59077e07280c9020605ec7c5985903f644c45f483dd03be2ff20bdc2972081040e06480e5020616d4025821d020605ec06480e500960a14baa417b87e6040e88480c901ca42fc89d81031f16424c01e817b22625434c2c914107b6116412095390f6e1ee48a491dd107e493c3ba87a082f742fc01e85e9084a034c3b991cf0bcd040e884913b0bd242fc06480e5006a53440238fbf02f645042cd824104b20f6c14380e901d6040c364428784c60a2c87780a305ce1f5c3e9885d23d612342ec4259a276450406480e5006a616489883dd17d22fc4a0c88c482f7032489d90bf2212039401a8259110603a2064c0e51e5603240bd829128ba3e2c89d856f0ea218fa0bdc0c91e56039485f913b05763e2c03d817b2282100c1ed882b2262169c397417b9e5644ec15d8f8b024e0324072807b217e0f8c124817b226216cc14344038cfa16a495095a321b643bc7558564857744ec79590bf006e0324072829701d2045c09d8fbf00be0aec1ed840322824e4c1ff808900a616cc3b280eb1dca20f405691491d1243ba201cfbf2276039433e8cab229246ac1e0c451180d0aee07280c922763cac1e08bf10cfa4e4c5c6417b806e51dc2a140c99e56039401a910902f6108c7c5913b0ade03248a083ff048a0e749dd84e91e76100c1e784c9057608342ff91f8899315bc1ed812504c61322064c17b01ca0324a6f463fa3a244c2064cf2b02f6108c7c5913b0ade4424092803301ca16d40ff8263050a03243cd90ef0ede44c404f91eb073a4eecab191490cde1714a9186a922e515be8f99131084a0f7c5f440c984c60a14064809f21dd159691f9148884705ec1f9d45d01c90aee2da81ff24aa190a106cba508de2e9a0bdd1091e563afc76190bf047e05ec08b82bb07b644ec2118f8b21261d5c2b291310f6e1164a9b820d228216941f983ed229648e4b2b97ae88473cac0bd82bb07b642fc884856f22820ffc029842304c6346c93a4423847e00dc21185428adf44ec88490bf047e039401a85a90ade098c93a85ff0c7e5ae4364cb8f08de2e422b7c3db217e08fc01b84232a76169435e914a88471edc3b5888e857705ec795913b0576424c7c58117221242fc11f8423099315943ec82e6884708fc01a8479171d0aee89d8f2b0782442485f823f171905ee7959109217e08fc0bd8f8b024a284a0bdd0bf22123cac072803501d2098c0bd913b0bd2287c2378a21144e0f34437932e82f74424795913b0bd20f0450e40e5857605ec12d914701ca3e2c89d842902f6108c0258a1f023a3efc2649070884705ec15d825b01ca451c7c5913b085242fc13b8ba505520aec50f811d0add05ee795817b08460f6c89d80e51f16451c3ef82bb0fea167c397809d1f7e1a860a0907082f7451c0728f8b227610a415d817b17f9130e131821c88470aec0728f8b228e0f6c41186c922610aee0728f8b228e00d48848275227610a435086890d1a0aeca8691310b3e1f9c239866317ed0aee0728f8b228e442489d84290d421a2415d8f2b029e0b3c86d8239171d0aee88480e51f16451c89d85e90852287a072d147006a039415d813b028a44ec7df8f2b09860a3c47d914107c6474489883ff0846) (ReplayFast.packedGroup 6 0x1edc8ee880d03f64114898843f1f1505ae85f821d01ca45240008035083219f406890ef0bee17bc0b590db046a3cac0fb813f9f1601ec09f41f7828a0bda0b5c0e50b52000433e9149006a106415b92a11f7e0f6c3e487cb0f9e47648ee81fb1f1610fc89880450b4e0eaa068c001217e452401a841905623efc13f82ad21b6018cbe58f8b00f600f4068876f0ef244ec228811d01f1055e8ec91cf03ee0e642d383af0ea60854249815702d640ec803427fa17e08740008f2b102a17ba10ec0e52292000401a841904c60a5c13f8f8b21de01ec2fb813fac0207ea072c001228e0394131813f043a43bc136941d217d0876131941d228e42fc13b97cb1f1504fe07282632292451c09f821d21de097e13791b71f15087679591470be2000415690db0abe450411e825e827f3cac85f813f043a436a12fc2b104bd08768a48235228e039413690ef0be2087412fcfbf067644ea10ec2b1000104fe8a380e5217e09b406490ee81cb45248a38001006a106407291410b0e218c43391eb23b204fc10e8f2b04be43bc3e495631f7e027c7c5828f09f5097e95482790b7216ec8a59131243a58cc803421d827e452401a84190b0e21a48ee886723b2218c9039045226208740fc90da843b000401a8419055a4744877828f1f16027c01980d0827f452401a84190b0e218c8f59207000242fc09f90ef0f923efc15b90db046e5f020fdc03d0ea904fe01a84190b0e219c8e790bf0a863cac43192070002032486d823714de557c7c58fbf04fa13ea072d14701ca1a7400088fb1f1600d420c803303f6040e13c855e81cb451c8a48001006a106485f80e51e56040c7c5803d027e07eeb0490ee83bf3d74068413f806a00048a4914701ca3cac0818f8b055a436c1588fbf105a44ea081d0bf0b42106408190ef027e1684ae383db07ee44c4748804510160eaa081d0bf0b4217c420c82b1055a3efc86d85c322763a44228868f10c5039685f85a12292000401a810321de03942d08419056e04fe7df87c90fa21d8474841038b420324072d0db046a3502064c2ad000303240008103009616d42619109227604fc8a0810301ca00040648035083251747c5812903f643bc04f80cf0ede47748f587d910aa0b9c11d90db059a0c84524413f8576040e072913b000200d485f8103228204fc8499275058a0b2421f90db1f7e44c41ee8302827f42fc88481032282090489d8001006a106412f4103a17e000407285f9006a3afc76185a90b8a19bc0818263212649d412882c908721104922820306961b64750871308ca0e7c3ca4103a21200d400080e5027e436c119913b0832040c87781df1f1600f409480d30ee61dbc8e791eb22d215aca8441dfa21204fc86d8233083210fc89887dd07b648fa09fc66f0b8a16a42fc820103bd040e072913b0002442401a841902063e2c01e812901a61dcc8e7921305923efc16290db04660e9a081c2030cde17142d485f91d7e3b0c21c8441248a0d2c1648ea1232648fa072d13b0002032401a846301ca098c081804b2a01040e13191492212106475f8ec3217e424c93a843f226201142d3813f228209041ee8103075504fe2208439248a0d2c09f84fb05b504fe2d4820300d20b0c10e40e5a27644248a48001006a106409f828721de51740724287a29204fc143868b00020a145d64287a27600040649109006a106485e958921de0a74072c5f71f1654a4094809f01ca1f3a09fd13b0002442401a8419217e04fc8a0824104bf0a1c7c5843f138644c209fd0bf227644248a4813f1f7e048c12f97d321b5097e85f813f000216a478b80c900d208048a491091f7e44ec228812308c6000401a8419058244a410e8f8b013a033c3b791dd0ef220f43ec80fb0c9e0dcc174421d808e491491988d8827f44ec88491490002032401a8419027e436c119825f1f1610fc10e913121de1f741ed887e84bf00f4094874501a5087614585ee827f118c8a480c9006a106475f8ec3058643bc10e8f8b007a04fa10ec201008e02a4ae391cd07e20fe426b41fb8b6a012c142821c827f027c24e80d08003442401a8419228e0edc8a08595227600047c582750252097c8a481fb21b608ec2e08a6d027d097e2ca858704be21a400180e5a3ba033a000d13b228e0edc8a085952212000401a841901ca07ec86d823b0b820fac13195a505923efc34f87c5107e17641ee863e87d708a409f41fba28e44241678fbf058a43bcad281fa81cb0edc34680c90002039409b83c5809658521e0c5b9242d0ede00082bbaf420322143c129007a0fac22c413f9f7e0b2487785f5288e5f0a000d147221244ec01a90bf04e6168420c813f21b608cc000914904523efc16490ef0bea1854431886723d6473c74980030b1108a6091840505ce1d74a964001846609cc2d08e9110c6219c90391cf2aaa00042c4413fa28e442485f82730b4200d420c813f059e0b147df90ef03f717d48e08968827f451c88490bf04e61a2407282c305462eb2072d149227600d47df840d07810326884803508323cac06480e5027e44ec095945d1f1647e40fd9141048a0f8c1118fbf05863aa486d422380660274bce964f019507ee064813f02f7098c2af413f81ca03247959109006a106489d812b28ba3e2c01980d30ee61dbc909876923d604fc0bd9141048a0f8c4e287af0f45)))) (q (q (ReplayFast.packedGroup 6 0x3c8779147217e09b41f482a3228e09b4000800f07d20bbc1cd40c9819242947898243220100ee01d83ab1e2516e650f800f14f116860f7906a8b3f54fc40840e380260074071459d828652422c4d2212c4115c6056828328550eae1d590fe8ad71b4ca4c43e5828241aa1adc14720d508a6513800f1501055e0ab90db04524424000873705db003c66742298d1a44248a38001001e17ac2b587370bde0bb4795868922760d6c7c582a7085208a43ed435ba27644248a395c71f7e08a420c835a85db17ac39b856b227604ac17687d70faa473c90991d9103a0f9423590bf226247cc20c952d2ad115be8f280948ad7098c13a82731f16564485f4565828641aa2afc6c51cbe20c404b425b84c6038a0abd14721b6055c7c5825b006641c41cd8117028244ec7df8429013a20b48a482b321de09bc8a8425b9e56096c1cd45538e52023a264c5070e3112ae283939e893b341c582448d801e2b12211c00f1b9507de28493c882af055c0fb827d037306e417b41f782ae0e6c8778001001e451c21190bf051e584c0fb83e90e220892211c26d1051100e667800f172d0fce6f0800f182907de20c90db11f647448a09131133207da15ed3bd057a4b7a0f1c1f503c5055e0ab90db05e60acc8a480ad04fa03a4a1580e3083242fc029804722623cac10a913a82af0fcc47d9141228e055c34143f385e200048a390ef217e003c13683e887d713c404b43c1828e4152066d69900fe03321ddc3bb225a0f8c79043bb87ba0f7c79243b78b82166c2eb94ad2a6d0cbe19783b7046e08f477e43b7a1723c9411a90d6875f122c75243ab82423ed21d3c01d002a02520fdd1f31d4647c20ecc1fb03b10aee0ff83c0853b07cc199427f8312215a12cd35b03cd08768ec896283f704ac0928f84807700ec79181231dad034e94284cb2311033e067800301a507e698d808e83b33b3c094836882ef17c419d416b84763c1a07cc1d903e503468f597c0819709cc89e40c981923bf412290b88193090411f8f24808b0f6c1ef85d5225d00ee095811f1f7100d610191a315e9000600080c90076011441082911e56157c8a08035047a1c7a01ac001019200ec02282910abe45044108f2b006a1064a2e8f8b00f600cc15c90db00c244ec09383e30196593c04440458192000401d8673006a106475f8ec3217e03440728f2b0572436c11b91410b525fac91f83db07f20fdc89884d702ee01142d383ab21de203c3bb80f91f1609ac0fd40f9808e051472f40e5a17e08d438f40d1a17e00ec0648001006a10640688f2b02ee43bc0728f8b007a09ac0fd8773239e45a4108859b226245041fb923e81cb0ae486d90bf052e051415f8fbf2af645042e0816b2f2a46ea068d0bf0192000401d80350832034486d913b02ee43bc0728f8b04d607ec3b992131e2903960308037083210fc89885a707be0eac407876d011204841dd403b8192000401a8419228e03948a0859502ae3e2c07c81f91e56111c2dd91d1255258b4131803b21dd07e6072914101a2436c01a80010192451c0ab8f8b0066106410e8fbf013a04640658773242607e210ec001057e032207cc0e52282032400090bf01f208dc38f40f9806a0004064914701ca45040ab80f91f15055e0ab90bf00a20a3c8e941df933244c20abc2b921b608dc15c90db0b820acc877826d0bea488c1dd40e5a28e032400080350cee171406890db01ca3e2c10e8d1102ae000406482b321de09bc04f8035083200cc0ef421d806a000406480d121b603947c59147083242fc13b81772d4643ba0bbc001056603220abcf2b07ee111a07cc41904ee29bc3db91dd03f605da072c5c50cee451c20c88fb217e0acc87785f504da03e411a8f2b057e3efc03180a30e9a1f2c072804502ad03e647d90bf056643bc13685c50cee0afc7df97ed0f620f941088f2b01cb44c41fb87c681a3032415c80008193000401a84192292039406488211e5603448a080f921b608f410e8f8b00f600ccab687bd0ee244ec09380ca843b16fc7958419087e44c4bd685990bb6411207cc0d12282000407280c910423cac1488035083251748e88f8b22625eb403d85992a7a046435b40d18002039406482910abd03260728001006a42fc06880f92282032486d821d1f7e0ac4877826b1f1610fc0b5913b226220341ee885f0ee9087685f80f92282032486d823701ca452400080350832557c3de8771101205ac7c5807b007a09fc065416b8b36106421f913b2262011435840c9a29203e48a090bf0b3603440728001006a106406490ef04d63e2c21f913b226201141ee83ab100e20f412c40f981a242fc10e80e52292000401a84190cfa05ac86d80f921de09ac7c5843f227644c410a81f783ee3caa10ac5a7008a08d403083df2f2e555207cc0350002039485f821d01a205ac86d867d229210642ff82b112c23efc03182151f1601ec01e827f01961dbc3bc80f9050f114489d427f823a44ea10ac0350a7a000407282b11f7e452475f8ec30872491489d840d2b6a001c1a584512252302c5bc837317b905ae2d4867d2292106415b92a11f7e0f6c15690ef04d6028c7c5843f227644c422880450b4e0eac4038779027e5054795413f80be048407c40d1a17e05ac8a080d121de039410a8f2b229217dc10e8001006a106409f80472061085601a84190a86) (q (ReplayFast.packedGroup 6 0xdec28180970aee484471d837b258a06542778549025e01b22bbc07f0f2501b626b93e900da0cac46d83d90aee50c2281d6d509de055c2a492af0bd6140c28385330d8e4ccc129835d061250c4ba6908b0b6e0a4c4ea47378d961b445ea472f8342055c2e3872f242204c2397c72f0b8e2af2397c5c717fe300407a8bb8893b124c007816f09391c7e4bb96670d050f2e1e591a08e33149c0b883a515f24612389cfdd2d3e424237ad2b90dea06ac62946e99812003c6eb46b79bce003c60d46b198d6003c5c046a9870e04422e3c157075f14d498140b391da1ab41d780b30dae171c36346178aa202da035c4e7247601ac04845cd8b9a0b62035c06700d646ba0abc74702ad021e35180870ad90a469a686b682af0a4400781570e7a307430b86b1306e003c3a18c1b09de2b142a491fd1782157407a81ed181d185e148800f0e7a30743a182ed85da306a148c6a90521083e10786168d6f0e3c3f791788d631d0c1b246a98aa21cf402d46178a92297430b83ef08bd1a86632800f16f51a760078b708d1f29ac0078a188cab28d40078a108c0f31840078b748a8729dc0078a1c844308847af449793a6111a1f0c7cd20be0c5c80f43c79dce414c121901c8717027c7ae4375984e55bc65d41df83be37aa1a6ca8501cb039451a41df8c0e31aa0abc1df02ae0a463a38be283bf154439e80b683a70b24a54415783be1b9c00787470e7a0a440ab893701e20d345648b8303120d945e288571826003c39e89310d76074a1a6c0f105db003c494892505da2f021a1c21516fd055e0ab8747001e1cf460e415783be1b9c1b28291001e1d1c49489251782055c176cb7f042a2b120abc6cb036e003c49589270a6a13bc2a48195158a539c607848b11da0f1c3f5815685231cf40ef86e70e8e0a44176836485ef0bdc55e42ed801e24a44928c1d17822ff4296983705da2dfa17bc00f180224344848b77042a2ee2148c00f0e8e2b140ef86e706ca003c3a38bc117fa08a417b8b7f036e1cf460e86cb1256249c277854929ce303c2458533032a0dec1a69333186e4e748d18c0705220d742388b9700fe0d0a1a6d52502ad0bde296873d001e3074492892905db1acc562429786e61952148c3471f5d08561b986b309ee06ba105c381202d077e3a1800f0e8e306a0abc00f04522fc43dd838b180d03a62938d3881cb0dd453540879a76125a03dc3e32b0a150a000cf2b03be000415890ef01d245040729149010e0bdc15b813b21b601ec7c5408781ca45240ef808700020ac48778f2b052e0a447c590bf1d561fa2074c1df010e000415890ef1e560adc86d80e5229244ec0748f8b1d5642fc14886a12af503960ef82bf0003077c7958001001e3efc89d80e522820f8c0ab914908a208520abc79105720acc86d90ef047a082a072d13b1e563efc3c88001001e03948a4845102ae29fc53d91ab2e55055e89d8fbf01ca4524228808703be000400782ef02ae3752072cf2b03be3efc3c88001001e021c176829105de039452242ed8b8a48fc2fc825119565d0c15e866c842b37048d58dd484170f8c2e0805f010e46ec75487c31f1651743b590bf006e02220efcf2b2212077c095913a83bf082c0ef90db059e000400782c305960c844688a491b21077e000800f1e56077c884420ba2123cac000800f041645041228cce8417082c8848f2b0002003c7618ebf010e16a42e485ed09e2085411f90bf28ba58b419486bd029e401c8d384ad1a0e298210ac2ed0001082e79591090002003c86d81df8472333a063c18909c64d8a03dc23d000201ec755834d217e098c06391d103bd03a6043813b28ba0a5c10580e9217e014c20c821522610eee1dd83e08c7f003c5f845818aee160230cc431154516062c0864284bf097c23c846f1b790eb601c83ac8c2b11c423e8dd28b3f167c48f4611801e29122f4cdf91bfe38542368e1e837b45340de43e1a2663c8c1f0912a8bcf1b5c34b91728bb7012c10f45d789d61a9c363459f801e26da2c3c18f2f6d0eae73f8ead04e2390a143c04b0b3d07660ec8f131ef6049c87f425f9b7e11b46e941f9b0923d5a0dcc04903f1055e2d4972523565602043c157010e06e4162828705063e2c1318001001e451c15691092292097c16182c104a63efc08d82e90fae1f548ec881d0756450440d8586875744a47618ebf0b9216bc2f6873107b618642808195234e44c2143c001001e451c15691092292097c16183e90fc63efc13a8f8b297a5c941438dd484bf0ab434441b98372021c0ab90bf228e442413982c50002003c1f482ab0002003c12f8689199d097e8a391090002003c13983e9040208fc79582c100d20b0c02391290e6257e419481690d12223430c41b9810e0ab40ab40a784ee3e2a052d2050a01021e8778001001e451c0ab81b92212569404382cf1f7e25a48f587d305d2048c89d4087875606e4000800f2b4a0fa41538051221243bc8a38ebd1d824524afd87112296097c6f08de70a4a1ba41cd811701be0ba46e587d70fa61da48f5956312d2000c00480a7014a3efc3fb8137108244ec7958ca708f2021a12fcb470d0906e61d5914721de17d4000800f02ae0adc7df825f03723e2c137887507d241cc89882ef0fa2016454087612bf6030c41c914a83730a3c0dc425fa1de0004007914705e2097c1f443ab8002) (ReplayFast.packedGroup 6 0x1f7e0fb8f608a07037c29c85028fbb06949d8947e8fb71a9c370479187621e423e1cac9274e2f12070c10d01c1121e3e1848715451f565e280b31b051f1e50f80b315211f0e4298dff08f638522a3c081139114c62a385312b15178e2f18c148f8305c469447bd88fa31f23ddc16d00fe1e823d7c0b300b51e8e2a8805a8d9b437c11e9158878f0f1c3668ee3048a409a3d0c5251a510cd602b8334863b1e8c3d090d306391eb679f8f33092a3b823d1c7a11e0608cc78647a19e32434c856479780920f22366c3c7048208fc778469bad0e17a22f1cc0716fe13cc51345778a4601fc0e7c4e303121e5ca584079834a1494365972900f2171c43e8887096e46e44199751039d158e13a90fe8a070ec425387910d4e1a6a259c6cb09c6171a20dd757194d104600f85e2838321143f088430c0621048dc81a502de06249b496c3038105d60ba8330880f1494203430588f254620e6c2f506c506ae23b8dd4834f1b044304161856e5b72059c0b3034e15440e6800f03ea085c8fe92dd263e1cec0d184b3194e34244218d051b2502ce2a881cd03ea47f40d3800f016605b418240b38aa207340fa91fd032a10440d3800f0a9e23344678a03166e2c5c0d5857722ee2cbc59584eb02c22cd43a080b312f9058600781a70aa207342bb8b2f140606ac8bb8b2b0a7207d40b0856306da2ca4a50841a882315440e681f523fa069c259816d001e0c166538d09108a29ac3f0943d197502ce0598360834f0c14016800f160a329c4218f390c0621043f681cd14c215440fa8525032a0e249cd91fd03ca0b246a3899b07d210449968f471abe0d9443281a6860b003c6b0800f039a29842a881f523fa003c6a381ab160a329c42186030a4a0c140078d47194e210c79c860309c614946af856d0d9a262c3d085028dbb45d4187424f8bea4704127457782ea3faa0e6cba1039a1e8c2a8800f263e1b746538d091086364c30185768dbb0734007802d0dba49e225cc46f09711e8e0e6802d08221cec93c47a18d32059cb9e8d548e3304241bf82d886c717ac34641cd832a154481e81cd194e210c30185250aa2222c1b181cd194e210c301800f1a8e06ac2928305860a070a1b1c1cd194e210c3018551001e0d8c6848d930aef232c43b4363839a1e8465388430c06138c2928551001e357c6a386cb0b8e1c6434c85771ab107360ca8551207a003c58287a30aa22c5c0e686b50a2e4dac596800f0a4a0efc94686031086546c8b78b29165e1ab493841cd801e2cdc58b86d1160a154459a8365039a2cbc275816106da1ad432c850929821a648eb86a72c960d8c0b386bb2f5d0586368852502c10c16007816702de0c123d1c4b3001e2e846ae8d091b211e860078d611a123652314c2f50bd6175c30f868c866b47cc31441bb8b5a06ea14bc2c50586273a0d3c1ab289e1b3c37881a70669074e94981d32fdd039614b80e4876f08dc1db41bd815606f2111c11904451dd63ba8f088f3b01b489a42ed88da0bb23cdc5952ac11e5600796e28f2313c4bad449f826e1e721dec43f093d061e2c78186817b0ef405e4787830e2d123bbc16911a91dd60c18c78820f0e140834773847a4be2217c493085d1dc611e8e9885fb08ec17e46e38dc64fda3b7d46f2c4a543a1c8c37307211d8623c8a7689eb0dcc27a475d98124c4c5ff41f78c62037c0fb47579246003c4dc47559706003c6364753801e2f5a3a8cf731efa443a30ec6890d16178430e474d90fa3fdc44342779ef209dc851471989b61c623a2cc67001e2df21c8c39109eb1fe44d191b9246213dc27a95ac8e7b37ac0078c1e8e5f003c5bf448d891a2cca38cc16f0d9b5e94b4046a98d323e8230bc2df172d171e29187c08aef13ac4ac452789d61b1a281c50303390a4635482910051140e0d592d089cb11fc23e8dba89bb32b482344278302423217bc0bb05ed0f2e27486cc85ef50840e242ed874a149c1e5406d990a01b2148c66b2c8d055e7ba8818819b15dc3c98083157501b630b806c810f25dcb33868c80db06840ab806d010e307cc1d921115922e0c609818910ae2f12043c157010e2f943658ab9176a539c066408786ca109c17684ef02ae01b41b585c7084e0bdc97f92110a0e142428e84e505222aec5638ac1010e2ad2148c4dd0d961cf414880f5122a24643598b7a85232dbc5db83730521139617a84ef02ae17ac706868d0d8e50c4144837906b913766088b8117860dcc43c80bf0d3248945f942f785ee2ffa213d83b00d903a626e80e8877f059c9908d0686f70dc4368817109890a46042829080db06840364133818a3b4a036c13300da2b12099c06d13fa01b455c813326e207ac0ab81c989de04ba099c06d02662b22043c52d010d04ce397806d0266055c3658abf08e20ea455982f122220b94558413380da2b1a05fc4e50e3101b60368c1d017e04b60f59370817f01b45f3836b06ca1cbc0db893314560654962837b01de140c5cd8bf505ca11ec05f406d82ae01b45f28bb501ea03369088bde80db171c0ab806d03d607242778f35012e0efc39e8ef720f60334544807f01ea285a036c72f00da0d9496280ef04522e5c172807f025a0e543fd87ff1e721e1c099842708525d2c60d473d970e2e6407a8b9280db055c0368a17145203d490888b280db0dac1b2872f036e13bc0ab9403032a))) (q (ReplayFast.packedGroup 6 0x94c03b446398c6003c5bb445787b617b222ad6fb1bc110c62d8869288573e5c7c784951e9910563f2905688270a3c8e843d38a96009c763439fa46e1772177ce831d0a146a013c0270c3211c423b8e14804f387c218847d1c1500661778019119a138c01389bf130223f40598f05127d09ae3178076804f00644c082ef119a138c47e83bf016614944c2893e8033009c00c82ef04d6003c2a8836525aa23aa1bec4e32a2109ae007826b06da0dcc498864b0ffd09ae177837d04d60e7a1bec4f5071d09aeba787fe80574134817826b1ec9009e00c800f125a0df400782ef040607fc47c860b11d6009c1e9802b12610df600c82ef2d7e003c496841306fa24c2209d6bf06da080c0ff802a87eb003c47c43e9a2de290c3ac4205a8d201da015c74d0a465d2c804860d05ba0a8a013c00f06e20f4c4984021a05e418418990908033006499c800f05de24c40c588ea8033003c1018205003223e40db8f2e80334ce41cf800f05de00ac00c8027004205e499096d72b850f4e10082050712065419542ef8b3e1fdc03681ff00560064102817905dd0e7e0078930873b15d422a42efaf5e1aec80242a9840607fcb11946f00ed0a8e151909f00ed061e2789652830735740078bc082d3141ca5540f9a9be474c02882a68123356c0078bbe80530bbc03b4023885604c200dc93700521d5c1f4801b00460f4ca1a809107ea0e744f48747242203e44d589b12b42151a07cc00f120e243c23d95b080530f4c1fa802901f222b42098187114503e61e9818707a650d407c89ab08fe0fd404085510036008c04881f31ddd03e61fa802908260f4ca1a81870036008c0489283128500a601480f90a460f4ca1a83f5139a22ec0408187039e257207cc8e507a500a61e98029030603e445d9329117103e60c1855107a60aa400d8023286a02441fa8029073a03e49d293290e8210544d489cc81f3006c01183d3286a02441fa858b0b1e15f44fd89cb0e76115cb17816901f21cc2154c029073a0e7c868940913f5060e1e98029073a118c007818321a224ba0c1c463001e060c24989dc830715441e9943507ea060c45982a902e2229a0c1c463001e243c0c183d30a8a061c4a7454587ea154400d802307a650d4048839d0a8a02041d28eed030e07ca2a2c463001e260a231c18307a6061c4a0418387ea138c1e9839d082622b44e093a5030626d44d895e7038223fa209c3732e823a7444987230c8e118a1fac8cf001e22f21f4c89d001e22b21e9c92b001e26f21b5c2c9054f279c1538076855322c445988b526be22ba107c28b1a35083615494f300ed069e36987351a61062e27a930c82175ec481740d3834e0c7203bc18b00ee0fa40698b6d06e62ec41b78b9f1a1a2eb2069c0d31742034c1f48077173e0dc45d881091022273a03bc0771756042c4f48bac821701dc5d5810b041a01b43a3913a841b01dc5d5810b19fe1b9c32085450f39042e03b8bab01a6042c5d38bad0e8e1e3a085c07717562eb467f86e701a61d1c4f48ba508da2e8c2f582f30d160d8c32b8e0880ef0fa41b5807706c22eb45cf810b16da0834107860b14bd083e5cf88f10cce1d044be8bb10eea5eac9ff410b841a034c47988f102162eb41e9820f14be1d043ba8ba508f22e8c27885eb082625ca107c20f2d0508365cf8ba7041a083c2398ba3175a17ac559857316da0fd438f95f30d522ec21fac0d314be4b4c316899d305a051c264407786d60fa41fa8a5f00ee2ec42f78ba7041a083c38fc47317461b2c06988f311e25a0442092310e46114408396bb16d917be03b8bb107d20dac06985ef0f122db22f7c3f514be083cb40884d10064c3203bc3e906d601dcb0c8ba680ef23cc478847317462eb47d080770bdd0fd64788bad07ea4ca44bc820c87eb2eb408083f50e8245bc42688030e3e2e9c10684730c5a2e8cb4883628e3f45bc4208bb10e3e172c5b6471fa4165aec32380ef235610345d184791749199e994970f0419182e2918fc88bdf491c1fa436b87d255dc559420f89c62aca069c3e90cce0dac3058b9f0bde034c0f8820f17625b345b646678bde034c5d58b6d0cce0fd48b788450fc22acc3ac8b9c8ccf182c5cf81011759182e1078bb10bde2db40698bab142a06c49ff89892482148428f847f1031083e2f78b6d01a62eac1078a150cd658641f493bd173e297cb90860a8bdf034cbda820e81a717bc50a820f175a198c069983524222e945d183f508f60e9438f9154841f28541078b6d174e203c55981eb22f62bf2107c80f041e17be3a38bac841f203c0368cff07d22acc40a8bb10cce2e7c36592c5032a28542f79721173a01fc88494e71e560fd453e820f012d2056642880f87d228545d58ba708ee206c4268803102a2ec44078b9f06e2349a407cba7142a2eac40792d516d920763658ede9037502cbb5975f2efe20661fa8a5f1746585c5d24815974e28545d5880f16da20440fa982e902319845d6480f89e65da49c6864717620dbcb348b9e870707d40f241d38706074a1fac3e9001e2ea21f7c3ef07ea135a406cdc9001e2fea405c00f17ed20264dd87ff801e249a3fbc981001e23d23fac965001e23ba3f9c20328a11fbe17783608fdb309c3f5c00f16d51fa690b85d08fcb569c82647e384de439217fd50f05fe427a03ed4cf00f9029e8a380a7217d) (q (ReplayFast.packedGroup 6 0x22d405987f709d600a40d28525115a15040798d55060a354cb5c8d5708de1024bb58e6f2ab90c160d2852507b6138418284790b8e210c3df86990c06183469281c502ce02ec25691f3111d03ce00c872b10ba140c3138d57074603cc6a948b58faa2ed2456c7d5116a22b445c8d6126622ed22f7c65f0bde532a45cd33906c922d63fb87d5116922de3fb88b581662ed2456c7d51a8d200644288008fab1f5445a88a7914e0d923eac8b503961f54456853b26421ab445a81cb115a13ac0368e6b031e40f23eac00f116a072c03688b70faa22b4990816717660dc436884c5156922de98f88b5801e22c45e2818b0fed22c6ba78182915b1fdc45680b300da2ecc5de8365176a4c7cb6b87d4915f2e840fa48ad8fee229e0db883380da1ad23fbcc43001e2dba3f2c1ef20491dbe5d9800f1a8d195e30282608b0b363c0078bd084b309840db8258892f1b0c9f444439d2a60fc6b1844683ef0dc49628bd081e316d43b74017817203c40fb8059002e004c0ff8585307e125a0fbc0b903ee03c6078874883ef07dc29e8cb30c72037c225851709f107de2dd821e817302e40fb84f881730bcc05c87f702121ffc0ff82c50cae0b3412c85090a2e3a543f284428caf035c0da9730817307fc08487ff017200940da866881731fdc32b80b9021209841c282d2817304243ff81ff036e0dfc05c82588fef04243fb87ff80a2012c0a747f78fca130c2d786868fe7003c0598de28fcb16d426186308f533e047a683151f2d1bb6b5686428be745bc35186ec8a5314a45f185f30f52064a2f9c5f30f5314a46ae8be3166605b429280b309c62614634460f8a521ffa2f9c3f30c1e17ca294c7f70a5208a43d4800f06e20dcc5e98ba116fd1ea629480bf001e1ea460d93ef15891ea63fb8529017e003c9238c0f2642059c69e8ac48a5314a43fb8551022e003c3d4837106e62f4c47b8b7e8f530e3c00787f9100248c441987e51a8a306a294c5f307e6152403684e70a66003c0c18529158a045c35d8b9703da257ca61807f1e5234bc78d83131df914a65628117172e07b48254359836e14a41ac82e30f51098e13187f28fbf098c3ef48a584c64962255c26309551dbe13192348133098c04c40f984c603e203bc2630edd006e00d80768e571cac03b45038a0601da21ac26308690bfe13182fe866b0cd403b48a3a91201da06cc0d900ed07360e680768d371a6c03b458184c61602314c62900ed07de0fb80769143098ca38489f84c63bfa2f3c5e700ed22761318f6881c7098c071489984c6561a0dec263037915ae2b58076912f098c9c5403584c600d2324c2630c910ed61da80768c4f189c03b4895adb201da447d67300ed0b461688076831b098c0c645298a5201da446cb4700ed222e13197009113098c69b488384c6467243fc26323fd1946328807690f3098c983487584c649a2437c2631e1521a6131910690cb098ca1544fb84c613ea2c2c58500ed218e131914c90bf098c8e3421b84c6086a30fc61f00ed2176ac7807690af098c7aa485384c64eca128c26304a11c16131870490934c9403b483b84c62bd241cc8b700ed20de131946a906357e403b482b84c65402414c2632c551dde3bb80769047098cae8481b84c6562240cc2632b21205eabc8076902b545403b481184c64f5a407c26328d90036131800c8eb7098c8e546258c4a01da311c62300ed0a6e14d8076852b0a5403b428d851a01da14fc29f00ed0a6614c807686bf0d7c03b4283850601da147c28f00ed0a4e149807685170a2c03b4289851201da142c28500ed0a06140807684f309e403b427d84fa01da12bc25700ed09ee13d807684ab095403b42f585ea01da178c2f100ed18c631880768c83098c320464384c6190a075c26301d50986131826085570aac03b42a5854a01da31bc63700ed18d631a80768c5718ac03b42a1854201da31ec2630c790d86131836081b7036c03b46398c7201da2f9c3f30eb61adc246853100da060c0be81710be51d6e29887f70d96060ca73848c8a631d6c60743438da214c205fc3f3045212343ff800f124a24a460e80bf0d6e060cc1d8342817f003c277806d0a6e1d0c84a92af23122dfc5f88bfd0306003c2b980bf17a6303c36c8d3081bf037c03b47ff80b62f8a3fbcde9001e30723f9d38b17d6539429c916a8fcb003c8b7977f2ebe303c5fe961717e100c60188ead04ca39fa3efc1451dfd1ed676192648f133b4c7c78f7113323e4a255d1d129be46dc25540d1a40e03423bad135216e09cc87f4757a0d64084139904e8e9b181413b401b80361fca395c01b0fbd140e00d850281b3006c06c4629803618a230ec01b0c39179e00d85e6806b006c01a4259803609621dac01b07690c9e00d8326817b006c05e437780360dda38fc01b30711b5e00d8816820f006c08346a980364e12349c01b221519a600d8f8c8ccf006c9e241118036044230fc01b0c3d18be00d908a830b006c0c24619803619a2305c01b26b517be00d872a883b006c20e45ed803620ea2eec01b2e6910ce00d84328b3f006c8e64591803648ca2c7c01b0dad162e00d919a8afb006c3da457580364a8a2a5c01b2345151e00d888c84ef006c2c8402f803600ba136d5c52e5a09b413b4545834a4c12255c4ab2ba1032e85c80cb2201125e00d849689eb01b4381874884a7) (ReplayFast.packedGroup 6 0x9ac31a87030c460c9c0d58113021e105c07981dd0366076c177830f0b0619b4af442ef8c6a479c2f341ab914e18d400c8703064e09ac31186fb0e120a2414a83850b9a0b4c21983210d2d03ce38686fb0e1202449ae8cd501e5064e18983171ff103ce28d82ef1d660c4c76240e180da06ac070880d01c201b431883f281c306ac0c981af01e603841a382fb146e18c451e4347801e11dc1a38631180d0d1e23b880a85f706ac079806d0f8e03cc3188193001e289a070c0f301c20a2414a806d05f6463c08982d9081a0dfc243826b06c90bee0d58193035e03cc07082fb094e596c3de8a3685f706ac070826b05f506ae0c981af01e603840d5834708fa114c8c7865488a70d1c237847d0326003c0798a20868f064c00780f309ee06ac0c981af001e01b423883f3180a4cec5be41ab8326003c079806d03560d1c23d8bee868f03cc0c9806d0356003c51241ab88fa11e42a1419381e601b40d58193285e11f43b04193835601b407080f3020a09ac1a3806d03250d1e036810508fa11bc53d91ab267603bc51a8a1b018e280a0d5c06d01c203cc082863104d6372453c84e508ee371499d82fa820b06ac082977083570fcc23e8a80820b0fcc082965b1b9504160d58a8081e7038403680f3068e0414229819397c20d94b34819288a703cc1a3810501c20a2414a81af08a50d1e079806d07e60d1c0d780f301c20a2414a826b08a701b41b287190e890d1e079829500da114c12f83f304d600640368503068d114e079806d07e603cc070829500da09ac2f5868b0e760d1e0c98be081e703841a383650bd20a5414480e1068e0d9438c82fb08de0de41b2829505121c6404882d9021a1ba4229800f01fe03cc6e8445397ba06bc5bc42fb8c620d94b34809108c606bc5ed8dcd05f6069422981311b9e55c41b680f38fb603ca2f4d6690a510d1e07087031a2e0d1a253ca3d08fe31ca082c06d0c722032070c1050cc60384294410581c204141a386470c1a01b4294865d0ce2129c406819318322f8460b8c050ca61b2c0d7847110fa1d145129231021207dc39144a780320244253846f08e611dc2f48a7917b637346dd80ff0c5204c22f4c365001e06bc50f8ba116ed129e1b286e9094e15564058dc4894f11f4253800f035e28845d08b78894f11f400c809100da097c5ee8a7b01fe18a46e8434784d614a212dc1af17c1041607086310a5103862fc80190cd6198408280e104b6294a1a2c06d185606bc666433b8d4e129a12dc70306ca1aec37040e18e0601b431b825b0bd2009c0c3808d011613540708364852301b41f995ef1b95038614f8295003201b42c88ba103de234c0a8830701c10416330866b00da0a4431b85b10b5204142f4429180320a4212dc6370c6a18ec2f4417784320a4c0488181056605dc0a2813b06c2612c1a28347067e189c322825b1f8a407c2aa87cd0e161c1212dc29302ee0bcc0488209080505de1498181015a0acc10c809105620ab41b0825b0fbe0cfc029855504120cec1888fc71fb23e640bb8fd28aab40ac8118f9f1dc61554812433b8412060415682b11f4a417481985f10676416a322ce571c920c4473146279cb2392c1888e648c332dfc0d78be289fb01b40f741af835e15cc27e45dfac2e2e3227ec4fd0c4e4ce42ef45ef801e27f22efc1af065a0d92281c73b0bdd13f603681af001e15cc56144f780da28921e5c32505ad0e3e8b7923d2c7d0c163fc87fb237248c479c91bf149506be28181af071e003c048830506be0f2c8b783e9109a200cb1f8ab087970c14007838f03164b846094305871e003c1e58ac118220c14aef818b06da5b043258c0e87970e3c007809122de0fa44218ac70bbe207432287c2871f003c0368ac3071e30321cac35f182d0e3e048806d0eb21f843fe838f07e60dcc27b41af8a0606bc1b983cb072a13de007806d1a1a30620d7c50307960e540d7806d072a003c56141af801e01b40808d0d182e02441c787fb1e7206bc27e84f7001e01b4377891d124206b460c43cb80da0fcc1cac00f03160f2c60e83cb0e561e54b9b884d10060e5429181cf00ea062c0e5800f00da07bc5cd823f048a02145fa85eb2e7634bc81343cb9a1a1cac3ca9737109a200c1ca8523039e01d4aef830506da072c9ea87bf05ba1b9cc25806d03de13ac0b3809100320c64b0c861911da0f2c34d84ad23e6420418b87e48f7f1cac182836d27aa072c323800f00da58642f147958f2a1cac182836d0316003c60f86df03861ada3cac72b060a0db4396d2df020214a218cd6690c320c62395c6270c8b34342464627801e062c564450386ca140c1b692df0f29140e007806d17a22adc182c4e30312512a180c00f15910716976836083871cec39640f385e20064144951f0c3d0246079806d012103ce3ea88b70faa2ed43ea81c51abe148c0e18d6101e6298403c81a50d3245dc1828d551ab2129cb9e8d5302ce191418041c58faa03cc53088ad176a0d7c059852501821fdc0d2830522ee07146ac8d550c06585c42183011aa503ce03688b5016607bc07981c3915a34340c140f3916a02cc3fb81a50a4a1f5407985032642059c0e185418c06210c6538b048a071f546ac88b5060b02cc3fb81a50faa0c12079c7d5116a02cc3fb81a501e63564182d425160903ce3ea8d5f1ac21b2cc2581830faa))))) (q (q (q (ReplayFast.packedGroup 6 0x3c05f974f178902fe048800f017e2efc0d689e90e8e021c5db8117156a04cc30d95be817f003c0ca8551017e40f45d940bf801e07245dd841f142e006405f846f08e62ee40838bb6817f1b441b8800f03922eec20f8a17156a138c2a883850032156c420884524621f8439184bf0e42191c25d810905e613e432c82db034608b4bb280bf05f22ee220fc00f156a138c2a8811708ee07d42ad91fd108221143b792310fc20dc436884bf26122e1a0e4c00f085e2f140e4841f177d10be016865f2735107e9b285512f6906b63a39211035902fe03a819902ce1c6c0cf84b509be138c9ac841f085e025c08b8087017d10be21781ad0a6110be38d92110e8e183a20fc4e309be003c6069321182d01ae299806a807b09c401e401189d600421d4c23b25c90e96bd382a086c71a5420f4359840613020d3c53b034d0d5e4f282a4854351bc150434386f25afc2a583570dc60c2413b42f985e61e1a05ec3790179055eb3393bb27960aaa09ac471074a04d4092811f02ae4652099c1ad010e1d1c00789e900da07240998abd157e276c56386cb07520d0c1789108826706b4043874713d20be41ac8117019a025c78c82f1307a04ca1acc087035a072417c834385ca003c5c68b91019a04d45c942f9810e06b43a389e900da003c5f48081022e1e120e4c087022e1d1c9b881c903d506b60d682f906c61b2c0078c03157e539c5dd42f98e8e4abc79a8087022e27a403681eb05f2141c1b8836d001e0d0c5e5835925890d8e3a392fd010e003c4f4806d17fe06b4604834388e244ea0d6c7470b9d021e0078087034228a43658747242222cc4fe94e7142d021e277874713d201b48fb92ff2422068428385090a3a1e3c179834306c6021c2f094c6810f021c2bd857f0bca18bc363408788c60dcc365800f035a1a2432387231122209c21780872a5e1222217c13118062fb4b4793c6835b118c1b9800f085e12245608919122a06b45de44898aea021a231c00f08c62de2043c00f0912118c0438abd0ae62f2a244c00f157e2de42b98bcc810f021c007846308622aec2b98bc888630e94259442f801e242c48b8903085e24421b1c06d13d21d1c27791f725fe48440d0878f06860bcc28e85eb06c61a2c30686470d96003c36386990dd621f44438725106a2abc35093a716dd0d0e179851d001e2ffc56386b118123044204837309120d0c5ea86190bd60d8c34597670bf2190c3638253086217a230cc00f17fe021c2bc969b096504d609a811b01d10aaea8782aa8bd3141c94d40cd822e12f400780cc8b9b01442e645e7854e219415145cd809607622d3d46f0cfe08322bccbf3001e370a00bc017107112f625e8762883f0d4420f4503858e1a1a208ce7f1d7209cc756410f821e10447a081291f45104609197d087ab3b548288fa9023e3bba182d1ab08220f520d6c6cb035a0c14986410d8cc604343a385028107020c6e3412d9e4e3c4c1398efc821b044c086812c8a0711a43c1846689ef02cc5c540ed80c203b4b1044f59ef209a47ca44e5836e0d82260c5c50e990cee3c8833b2fea1b5a231c607001e118c3938087096711b48aa44a783e240b2229ca7f0166286a219c2c902a1105e03681f487c306942928a2301210f2e0a4814305490e760368ab917c22f9c2598be486bb01b400781af0e8a2abc3aa84b31701006e2a5801b06b90d56048848d02da1862168c0e1003205f472e87292392057c25182d1005d08461ed8094807f0f7401f8599084a0d5201ec129007a169c212821123861edc00791dd019d0d1e1ee85990fcd0c9e09888b308fa11c470e429f81221c2438181aa8537428c7f6831721f10a561918579063e0782144d0ad1fea0c5c88a41dd85de02420cec3e11f9a3f6a0c9cb6b035e2e2a0b9c00f033a3762088ceb51d1a0c4c76540f3800e0d92070c11101e618dc31c863101c20a2414d829f052a00641b2832d03260774003802d02e61aec34b4193822203cc31880e105361b0400386bd068d044607986370c7218c4070828905360a7c14a801906ca0cdc0c986c1022214a20c9c365065a064c0eec4f5218e3e44879911122b21164935885483270d9400c830902e503ce0c981dd0ce203cc07084fd210507760ee8289052a0b56190831f05a90bee085809083bb03cc070829503ba0bec0c9826b06ca0cb407980e105120a6c14f806d03de1f948218f5b10aa1f2c8e784590d7a41f217dc06d03de41420eec29b01c203cc03687e501c203cc03681ef03ba02420c9c0e10536024417d81930d821af488f4193864e0bec070829b053e0a540c984f5068e3e448889159218e16c412084590b36548c3dc915f107e489a0c9c29b01c20bec193839d07961b0c048829b01c20bec193839d0326581c144801906ca05f40b9820b0a125ab21e5d11f01210e7635d86bf1b550d1e04884f5223d0b661e582d883570e7485981ab22450c9e17d80e1053602443848703223d0bee19382fb01c20d943819082864f03cc27e42fb81e601b40f7835f066e0cb407980e105120a6c14a806d06420b542fc95232fce164c3f284c1206e410c3d5907c85df4d2481741938326431485883151fc1064e0c9911d0622403a0eed05b062642020edd0c722c20c5c80841ab862e3fea087d0511eb6046c7d440f38a9e0384144829b052a0064453870906be) (q (ReplayFast.packedGroup 6 0x13c00c837902fa397416893870d4e1abc2cf971100350cae2cf832a888733340078b9486eb02dc3af42f38bf61b92178cefd1e360c4c794429d83fe080c1514263acc2146a0dfc21b14fe298425a81bf1436526c51a41bf837e3214229421b8f46286a0dfca85037e286a05ec0b7017906fe38d87ae816f0bc4053983f00c7098c15882b305e2029c74a80b705e6018c4f49603043606fc340829c837f4b140f589e9037d086e13180a704360bc21a6c3752ab61fb214ec17b0d05074639d873080c7098c15682b1056602dc17981d103e641ac7d3903520da17c42e1806320ce475422889ec83a306540e84263853a05d413182f0865f033425e84b50a86003c042879282eb05d43a382f303e90a7605381ff016e0bcc1788051307a218c43289e9015619a414e4175816e0ccc17840e581ca29041a640e38db220ea053c0b7014e05d41798499014e05d405b82f3032a0e141c180e303ae41c2071c1750d69029e0ba80a7016e0bcc178867f0d02038c03a81f520aa0ab48d4805307fe12f4066800f065e284a071c175014e02dc17982f101c607d48f78eea82eb05d405343699f5a04747b240a7816e0bcc17880a70cfe05dc3a380a7814e19f405b82f305e253e415882ad06d10eb67c98f6f046e3dc21b4d1411f1642fc89d8fbf21b6047411b826f8c22284a131c0b7271d06fe8348f571f4e419483381bf1009088605b82f10b4e53e20bac9e902e9074615782b10705071624a8130830328a41d68a2a814f02dc05382f082ef07d40e8417585e660f417840b780da02dc17884e505e607d49d4410189ee3332062c51f0f8102de1798263038a02dc048806d05e20314323867305660ae415f86790cc619dc080820902ea05dc08e86150ad63a5473982190f1105de86386cd1ce60da20bacfc31f623ecc13782191e8904060368ccd184e13cc66440c585e202441798263038a06040808175041202dc2ad874104421a642a0836102ee1b647a792e9018a03045ed422185e202441798263038a06040808175041201b417982f103e2129c0bb87090b0d05d6048806d199a334c66584db02ea1d0466886a314b105d605b817500da333405b80910c1a0884316819320b2331a110cccd0be633420bac06d199a147c04886830bd6331443688430c0605d45c5410185e2612c0808360830312bc17882f30a820864c1f8443030208822a0c2f30a81133e3d4826f22ca0c568908315202913068738fed062a43e2257c2f1309a15ec13182f3055e0ab4aeb84ae816f02dc54244afb09e61447398e9502f60244036832b03e6529425e8ef51dd20c5476d41c585e207142ad426384c6133c257809109820bc4104806d05e615d42bf867903e2161e7538f4f205240ac81282b1055a3e7c41690188aff0bc417984c1095e133c04882090ad515d604882090cfe15ae817854180da07c2131c4cf095e0bc404884c104120bcc0bbc06d30960d840f8983d0db23964316826302ee40a2257c2f10ab6110c74a984f30a212bc2a084c105e60e3c4598131305249b22add84b05e1150603681af0e8a133e17884c789ca20ca260c00f00da2e5400782f314261304263811305e2454c91e800f099e156c2718ab0899f11dc5c844c7835e1faa260c00f05e60bc403683610c26064a25fc0b7150a003c51541bd80ee00c40de44bb8c0a17e415144b58bde280a1d6c5230aa202dc1d681f10caa0dcc9ff96c50d1d0eb648d8523001e27c450c40b7816e0eb403681f523fa19540d78a0307c2286a1d6c68f016e01b41d68a1b08a64cc451a43ad86ca1b440078371075a22cc9908167098a27f21d6d6d7016f01b438d80b714490e66455800f1135010e1cc8043075a1d2c40343fd9a5e12d426384cf07f912d626784c72f420fea259cb2f001e2b02231ce8b1d1a146a187c0c3061e40121d0d005018508c6362965683f308c42e841bd837a49920c6c1f9241a06347d586f724c907e638084410c81071e01391ab090d053641d851a80e7132c266807281d317fc2da864281b307e442f81d0817f02fc5da40d5815a227a061c0d50e82030a06ac0bf01d235544f48d5b176a02cc62180d51abe03642a083a081b3071c05f80e91aaa27a46b08d5b176a02cc621852508c605343b7809100320bc4318825311460a9c18380d9045a0b4c582848981de031a0e3c14d1a1a1dba0a6c0bf01d235544f48d5b176a02cc25a8c4281d302fc06180e91ab61cfc02d8bb481d302fc45b80bf176a384406a40c3817e2ed40618d5b0166035408b81f1012241c2061c0bf176a03544f48d55018603a43319211306a35646a981c708f61882074c0bf1aae03a405f89e91aaa03542388bb501224abc2998d5902fa12747ff40e9817e354c6ab8bb501aa27a46aa80c3022e2c1404080e9029a3562231c0bf27fe0de46a340d5817e2c1405f848908c612cc6ad8bb50166035462144b3a6e2122605f84b309122ed225ad3312e9e3582259c551017e2ed405981ee89135d3c02d4463817e2982217c2c50545107eb9d80751a510be60848586817f22c405f41c98e6a15aa05fc183001e2f1405f8b6f003202440e4876f03620be45df93ff2482147c5e1897d17790be6043800f035a2edc4f48bb908f61d1c048913a8393003c5e2800f017e2dbc1b98091039207bcb6241c98e8e484409940bf8306) (ReplayFast.packedGroup 6 0x2cd4569908d04a6008c8269057109647ac3e9830f0d3201e4174430f817a02441778d2f23d9081e2a88c8500b506ae5ef817d200e2ae40d58fe502f634bc73897a101c20a345c5900b0f5a3d3480a8ff5010a01fc3b341ab840e06ac5c5832100465f3203dc03700f509fe0d080b7013109ee007813318262b2413f8754813309ec3a389e9003201b419180990b020c3c2d982770bfe0a84908921e861f27a4191809904f61d1c036835505420c3c908974c861f0e044f49099111201b41d0830f063e52fc9b6438193d2220a1aac9e906461d1c27785ff2436190a191c27b00da0a8c1558355009e0c8a1aac0ad13d203aa191c27b0e8e0c8c35e868c864701b41d0806d055610443a389e909de1524bdc88790646236a13dc74709de05ecc2786c684bf16c4104c5ff0c79078612f800f1189064e1339108828312c41b240f1afee143c9bd4023817a03c40a081e1000e47f413d984b0db2612c05e80910326082481782191a5e6144c2b84d91eca1c4c83d93a525c6008c846427b85ea14a20f0c361005203c20a0c0f100da05040f041bb817a05f424584eb274a1ab43638057037507860f792c50fdd03c613d836101c20d9420b80bd06aa0654078831f052a0d140f040f184f602f420b836506c2038414682fb003202f4048817d1cba122c27593a50d5a14ec02b86c7298603c438785ab0b3e4c742c7435584f60d841468365082e02f4048835502fa13ac356853b07c109ee20b80bd01220cb41c091fd30960384149827b051a0f1c846904d1eca0d54bef817d0f96124c8ec844d20f6129425083e1a98600821aac417017a02441aa810b205e064c35e8321210e08dc81c43c7817a024427586bf02fa0bba1c0c37506bd0d9e05e82fa86ab02f4048806d03e20bba0eec0bd03b90d1628493ae862b0c5426b414d8696053207dc0fb001203f2189c313222d0cfec23904e85a741ac82782751ead0a46922835124c908ae28c850d0a2614241a7885e84171b7c41d41f3862e42ea0efc4330d0d0676025882a82f3094c1b240f189b6396205ec4a709ea1b0405e80f109fa13dc0ce8179078e064a0bcd85100aa05e20cec4f701e202f425384cf009206740ef985102f30a040bc938702be082a0efd84b04a6223c9c3925f04150676267984b01c103c62678365017a343405e8381033a133c9ea81df01e203820efc0bd07024f54335819d1a5e086427a844703be0a4400781af16fd077e27a806d03de0d547e9419d89ea064c27a81df09fa02f425386c101220f1c35d8387093e067419082d305b60cfc11541df8a82129c07084cf111e0d9205ec4cf309602f207fc2c3029d02f603684a709ea1b0405e81f301fe34bc0c983c7012e01340478e5f045a39e41f78e5b0802398207fc06d09ea02f40f984cf0e92064c25f86bb0d8603fc00781af24da096c3588801155d03fe03680ff03be2cd207fc0ff04b62ae42bb8b7281ff024402d80ff0f762cbc8548407165502f626784f5017a34bc1a2816706ce024468381af0ab20d7205ec4cf06ca094c27a819300da07bc0708749094e1b0404882a5078e036c35d81370dc20de444a80bd1e860c84bc3819d273a05f21a2c4cf06ca13d40c9806d03de1b043a480e109e6129c42e834505320f1c35d81370dc216f405e434580da133c3a484f5032607bc25386bb0d860544077834504b60f8455781af1571096e036825b0e890f861f0851d12be5eaa1f0cd29083e021427243458122016c292834529361e8420f80850c0d0d160078b2b15a62cb423793df096e26520c9c34503260f843f644a78a8200a425345598d421a8c35844a7816e01b4267874909ea0d9403696192cd2191c25341c7888e071a1f0c1af07c22ba22a0c4cf309513de267836489eb065403684cf207a0d92279c6631029130e683800f0985139630381af17b1136e73a83131cc90d061a08360899f1cd43a08528898706bc55781710d410ee611b855885a323e43a082d100da0d845e880e1098649c455b8b89179202140628bcf09d614ec1dc92e70b1e1c3a261cbc705a206bc5b8932d17ae1a6435684c285a32e243a084cf05a1130e5e78bc70266130c55b44cf90ae57c2168c74111f209ac38886ab0d4a1af416844c3a45a2f42260cab901662cc225ec147084d12d61609174895f125445944618b5e130a00ec01d003e5de4130418f831e39aa1c1c3832c5110c696286dc87070cfc92f8356862b11841c1417f80aa5e7c293817e8307030c0c14267a1c6099c27a8f8b309e10c2133c27504ce451c87b8091309e459465980552ef60c52218c09119666144bbd87a885cb021c5154135801e0b945c78b99171a2e4c5c8852d0269055e0079211026604340ab8c1317ea30042188c0a894f0fcc11485e3001e37542798c6883bf378c358818917ca069425380b703be12bc6818841109a46e43c593f526d21ba407795bb0cc6370c418909719a112be23e847f08ee37342bc95c10dd1129e5f2947f0f4e46e43018841094e329c6f144a797ca0694253936f1b99129e5f287a502da357a251c00f0c2d126628d8463062e394a229c4cf09810b4605b8b1a83db12c400dc6bd0d761afc03683653096038412997f1003600a4149817d03ea128c73b902f211a3d94843904d03da15641218ef680370d94c2597f101c2223c1b2984b0d7e))) (q (ReplayFast.packedGroup 6 0x1c240ee4067b09651743848179012202f414d801f21960994144814705dd00b605e809105a201e428d4021b0960d8436c80bd012214f4010802d28ba10e43848067053e0d04168926500f312647644067804200b4c25870928ba007c06e83610db202f40488beb24be4e1c0889264805b007c010984b06c21b640bc80bd25c621a4011c4bd00cd0086010802300f10086c25853d017a12aa00fc4170042007c0bc80bd1eca413477b802d065a041408c81251f5a415c067802b205e038484697df0f96473c0b08a6e819f02f40108f65003e3bdc0168105024a415c067828c820b02f400384be819f00840bc80bd06ea1052016c365004202f47b2801f1dee0d840678fad023212fc0168216819f1b9c05e80211eca033c00f80bd1dee0a3482b812501c242340198179209a04142149082820b027c10940cf817a0384846801f1dee05e482680211eca01e481780cf211e041420c896f10ce473c53782cf2db9041600f80bd1dee00847b29083024e10a42dc40cf9d560adc81c40a5803e02f40488f031dc20c5c79f402182f202f403681f50042029414c945d084d029605e8091061e042a010c06d03ea007c05e80911cba05f492f889722ce124c1498299083259d481780211f36129483d4097866e06aa033c179017a462c1749198803f02440338097003e02f410c80a50286042a052c067012e051409b8179063e587204bc30f00ce105c05e8219003e0bea047c14506e9019e00f8067017a02440478935061e1ea2047c067003e02f47a6817901223dbc18b8f9700f2023c931826c811f019c00f818f017a3d340488f6f062e3e5c02080bd1ede1af41908f931ee20eb42e095651c6d01e60bc80bd011d007e0f689f9009202f403c801f24ba1ca40be815b09d61b1c26b83f10129007e03381ed017a024404b94ed1ede5e84143801f02fd025e0af910c811f1d4419140798a9a01e2033c0bd0622023c20b8e7700cd023e0478179067203840678097062202f4048806d03e24134843908d205e042c19083b92071023e188808f0092154a047c08f00da0c440fa8295019e0d9a047c0970622023a04bc311019e02ec0bc80bd012e1d44ace826c812f0c4406780bb02f2006405e806d01c20a9408286770b8a025c15f83db07f20fdc1f8844707a6029401384650a0a145c09881b90afa257a052c0e102f202f40524131817a038405d89d5088e05e4048806d004e10b42328505095204c40b88fe51fda40547ce838b078504160bc80bb01c2033c15280b7038e05e405d80e1062202f404b83db07ee111c4ea8105014b0294879410580da041401381af022631f2052c09f22ba45540528e92838f05e405d80e1019e0a9418880bd00da088404b83db07ee071c8ae915f22aa14048ec90f30f961f247e043118672038405e8311019e05e41e5908c8673033c05d8179017a008c3a8432381c20a92188c0cf02f202ec3068357017a09b401440cf817602f454d804b2f420c44070821f1a5e164c1918339068a045c1a389d5019d0d1e08b809f22c6455c124915c868b012cafd97a1011f0fac04740cf8bea21c40674339817a02ec54d97a100960c440708d2f001e1a3422389d51b950c8e0258d2f01762a6c18897a1064602f40bc90e521ea038487880bb21e61a342238423068d0c8e0bc80bd01762a6c025831101c243dc21490f2862320ac13342e982f202f48c5909d1299099e0bc80bd04ce444c3f18f7e850313fc3d681250855085e05e8ca2839b0fcc0598be282f305e40ddc0bd042e01e20bcc1cd02f20d7c14080e1017a0ba40be853b03da1c3c36a962903750ba6174830f863e06aa174c1cd00da07bc1744179839a05e2174c28106cd0b4605e80911d96118c18b8e54839b0d8419c81aa837702f4048806d03de00820d5c0bd215601e20c7c0bd01223e047b783111e99023e05e86c680cf012404780970372019cb134079803202f400d854f00f213ac0d5836106ca038499086ad0a761c3c0c786d50a4e162c0dd41ab803601b40d58ca123fa006a0d5d2c5003501e60d5806d02fa01e405e8fdd03ea006c3d781cd0966304c60695d517422f3a0e6c0bd00463fd400d87af012201b40e68c1915862e541bd80f505be0e542c241cd817a008c7fa806d1fba07d400d87af0122527c28f887b0d320b441c781cd01c22b1c1a286b485a32e6c4f88ba11711073604880c5017a394c2a7838f0472091407085291fd2404c0e693650d8a3d4a0d5c07900361ebc0be80bd012201b42608bdf17c248b434c810100463fd406281ab048a404a03cc0911a0e006c3d780bd00da01e40fa82d102e25b046068195207a1ad41b08365179e142428c80e113e21c3cbd586bd19b6303a168c06d0122341c00d87af05a101e60488d0700361ebc036807905a32b0c5608ac9103a2b1c5588091071e5b5c1af82d10a5101e63d780bd012205c4b6091fd30622f3a00dc0bd012201b40f7801b02fa130c7ee401b80f201b40f780bd01220ba4c258365065a0c3c817801b1fba0c5c1ae839c861f02f40708d2f04320a04461407980f202f400d8e872fe2149a00dc06d03de0ba4c2580e106ca006c03681ef017a0244010830900460e0a174c4eb017a0244356853b274a530c697802080f301b40f780bd0122520c9908365065a612c070800f00da07bc05e8b31166e) (q (ReplayFast.packedGroup 6 0x450a037c01b07c900e60078dba8057006c015801b031e3c9c037912f226a0f7c01c8171022e0b740388fbb029e030405c91468183006c793805f05ba44bc89a83df007244f41ff8687048a350c16682c50cc21d9489390ed19b21de4051813b06e603da05cc01b00be19d48a184510372350c3b2876d0ed61de441e882f0fb203f4327848503160baa038c01b05ba063c0b880fb01fd01be05b801b037644f40d78053031e3c9c0b88201220609140378687059e0b34162866106520c84893854706a65764612406f831e06ec0b880b9022e01c4037801b1e4e3aec0e090bb01820a8a0e0d1f308be4eea0ddc5eb038106e600d823f2176206414197c721d906be00d818f02e206e489e81af01ff006c07f82a68373006c2e9817103723eec167868705ea3a54161820c8373006c0c78f27226a0f8c7c4803302e2045c077805f029e0bd474a90bb041a090c2cd82c50112450c3b685bf1de5063e05b801b031e1a1c0c297a10555063e00d8171058a15941534171803643640b88f270aca006c05c90d902e23c9c0dc912f2a1a02dc89e91030476170408b82ab1d2a10140c741b9803643640b88f27028205e400d913d02e23c9c88181b91f7604dc09e81df054d06e62cc82fc82831b040a041abaa660b9c004968b0fad05c600d8171047208f488181ab227905c600d8117037205c41ed81bb225e070489e83e32269070600d80b923e617540a08681055506ee00d83df226906e600d8061007200dc019912f21763e2474a84132412440a0b8c01b022e05c4b20913c82e305c40d7c01b03571a048a341718036045c88180ed02e1064e00d906a831f3eec09e906a830b006c2b2417f8aca3c9a0bec597228905c68a18675228d057e00d859d20d504ee17595491a8502e64f480b902bd03ee09c906a8173006c05c90bb02e23c9c01b913513d2451c20c811701f63e24155820d0d0244f41f182430b361dcc08090d9001e0b0c1118fba81f7006c0e580b9217605c47939135228e106408b813b22060a8c99b823f02723eec06086752286103422880fb0f0220bc0be84828183006c01b9135227a1a1c1f1859b0ee6030209dc01b02e23c9c05c90bb226a27a48a3867902761a048a1840d1f7644f4228824319ca05f60598b9082e3006c0b88179829241aa0b8c01b0172159415540b9817227a40af416fa1b21e7cb104161803608e4098415f803616820aec2c5054d050600d914682630b0c86c40c1858a4362003cc850036003c0fa80070262074c0608745028211f4634970f18c50506292800f15a64d5442186030281030600380c10262003c0ae8b3102c2553c098815d02be12742594161803611f4246970f1655057e00d800f119a0614246415d801e05740af816d1ab5057e0ae81a5000e003c36f815f0f3246e4b06967b1ba5057e198800682bb116c0984141801e310c0b683308263006c00781f503a604c4634873b20e104c600d81f5026241c439d848c8263001c0fa80c10dbe04c40a0852b09be05bc0e087dd06da070c65383f28283003c6ec8ddd09ba05ca098c01b01821b7c2a684eb0c923d5a003c0070e7608a2088c01b0735042e00d94f481e7006c0f7824a819f006c84940bd80360eea027c01b101e013c35d9092814f006c0f8824a809f006c40785b1009e033c05386f90e0e03cc4378fab017a17fc740888a820b006c05680ab1d0200c493240f3814e1be437e801b24ba12440ae87b481c3006c93a40a78036203c05380e0819f033c00d880f01c31aec93a40cf809e029c316820e817b006c2478031040617fc13b40a78b6217fc12f86430872110435d8203114a02b40538377006a123c00d8ec30036013c1a583c8814f080c2c1865d0c39029600d853b0b1a120421a8e808133006c75f4097803644ea048c1f100cd01e600d906880db006c199406780364a42031c01b2b4900ae05b9102803b006c8384011803602dc01582a300221a343a381f50039004605688970021007600d80b70ead00462f585e5003a1b142568053002100ae00d802a805b006c3ab401d80c6006c40c85eb054602b400e889f065e04b200ec01b103200b41d086c10e22026418f801b0d82206401683a10e221a2400d86c110320a8c05697b90bc2179401a84112b26195c1a78067003620641519593082200741a4827f0bca02b414e86c50d82037434484bb05920d6412c830d005e47940f7815280cf006c29f8262803b17ac2f0875b046200749b583d8805b006c40c82a30bc2179405680350d821a241ac830b0d2d00ae05382aa8047006c0bd820c8043006c000401f8326006e0dd80bd00360084007801e8043006c05e8021035e007e079801f00da07bc00d80e1017a02441af83bf1fba0504bb1817c8043007c12d81ab06da006c07080bd16e62abc1be92470a461a8435886ad2ec5007e010801f02f202f4011806d0042131c0f7801f02f202f4414802a80476144136402186c2025c00f984b06c21b640bc80bd004209b4133985702f202f42298090804302f43868823053d007e10c8021003e05e405e80228043008405e806d005a0cf42a781ef1ced00b6c2587090e1a517401083610db2007c0bc80bd01220a7c052829b21120d0490f802d015e17f4227806700f204e40a381db051209947d890c11fca028c09f83df043a1df203cd84b28ba) (ReplayFast.packedGroup 6 0x17cbe390ed04f2440c423864d027d01060ff804b0085002600d9135006600ac1478283220643b40048fbb0246554a004c01b001201047934009803600ac1479103050643b489a8033025654d4173800300121f5c3b4808907c6023a02ec033004609ba019c193006600e601181f48067006c01980611f7600ac01c80651f12017408e879c80bb006c0c98023006600e41ba80611f7600ac13c90ed0f921f3c3bf80651f12027402e97c701ee11440e580c080bb00ac011803900ba1bfa01cc01b006600ac022803904f243b201cc01b005600cc0308fbb012601147938f890232017c01180a30f9200e43e7409380460342019c02b0066008c2b880610c8e0b62019c01b005600cc79385db003600ac0308fbb22063e2408d80331e4e39cc01185af227a29b443590d88067006c0308fbb22063e2408d82a70056017c1228239006644f486c85af0b920b04b16984d0036400c0308fbb1f12027401581ff0c8e094c12b82770642006c89380230732445c0fe815910a21dec07b81cb0db60392030c01b00560104793809300c2440c0b082a680c3006c01580411e4e024c00d802306ea3c9c15b90d900c200dc7c482b121da17dc04f824d1d621f2a049c01b0046024c88180d186ea0a3a049c01b048a023e738913c80cb023c14740418056008c1e2403f8abe44f201bc01b0b8600fa015c01b005642ec0119135006e3c9c03280ed01f629f40688375200644f4020859b0b7e38dc3dc883f0bb20f6c1ee8093009a44ba07dc01b005600dc793849f055503b600d90bb01da440c1518233026103b600d90bb01a244f411b803e81a3006c0118eb91d760ac410680470abd00fe15b90d8806f006c85d80ed006e006c89a913d0b36277a01bc01b01da00dc881802b21760adc86c803f056243b201fc01b046a03443d8803f2a7503b600d8037220601160118374806f006c01582dd054604c400d804500560b7415590bb047e44d40958037004603b41ef912f00df014c408404580360b7415190bb047e44d4095802b058605ba015c01b21763eec0158045220601bc793823f226a114407d88470fae1f4c8e7883d0ad254ea07dc01b220644d47dd8451023e191c0118a47081a60f2037c01b0056011415191031f76191c01191350246114407d840d00dd03ee056815e81831e740f84045803644d400d802b008a09f48768fbb0f921f444278e8901f9011600d80451e4e023c0154045803600ac7dd802306ea0112037ca7b001e2882022c01b04fa43b405187c90f9e1dfc89a8451027d00fe2d286bd228900ae00d90bb055600ac10640398efe03dc0e581eb20d500ae00d82031f763e243239135023a11440158f27028244f401f8039225d010e1828a46807301340118305016e2a62015c01b1f7644d47c4811d013a006c89a8039046a00aa01cc01b1f7627ac015c2ad21b1008e00d802b0086006c01c8fbb008a008c106802b055a4364159914321763e2404e8117046a27ac89a4023803644d400d806f1e4e006c01180451f1200ac01c8fbb00523a548978447084a0f7c663800f044501be00d81790055008e00d802b0046010e0bc8f268047006c0158043227a008c08190ec8047006c021913d048e011401580230051010e00d80391f7600ac11e90d9055a43b4014801b1d2a613cc28912f228a400c24a804302b20c8488b404580360d6c015c01b01820aac85d806f2286440c01c8fbb0056011489e8241226a114467391ab08d2119c2068cd70996141466f83e308f23c9c1f981430ac1011600d80c1055601bc07d81851e4e006c8a180391f7600ac89a845119ce46ac206804519ad03ee00d80c1055642ec881823f02fd030600d91030182436407d823b01fb050489e40fb8036440c01c8fbb00de450caaf92070fa6045c17585c3080a00ac25140c181f6006c881802b01825d1489e8245128a3c9a060c06f007246ac00d806f228600e47dd802b226a114405ccdd5001e301a037c01b00de436405c80c1058a39c415340c1803644f4881806f21b2064c0608f27048a03ee01584028183006c0a1815c80f7017c03d40b9803601bc21790d8808b006c0224071803607cc92f900280df006c03786c1228d01be00d80391f76440c08b913d0d3e170411d87c5240e20fc3e9806f054e0a8c83581431e4e44d43b883e320061764173880f02f901be00d906b003644f40378f27220600e47dd869f240e1f4c11d8117028644d47c482ab0752003c1738805225e16ec44c406f8036440c01c8075029e006c01c8fbb0d3e1f1441f823b0b82045c89a877107c6400c18185d92176165cb1b91448073006c8a3801b032604f479381391f1200cc03782a7226a440c08b8039225e0f7c06040398036064c09e8f2702723e24019806f054e440c08b803907b601c48a180b9026101c600d806f032604e41b54039803600e4037819302720a9c038801b00de064c09c82a7055607ec7c4813d1e4e44d4881802b022e0fcc098803304721624076800f2dc100e600d806f032604e415380b1027a3c9c7c480330556440c01581170aba03ec01c91f308321124161860921b208e41649143035614a4b3482608073006c7c49135225e111c1ef842500722fa207dc01b032604f479381391f1200cc03782a72206045c1ed80c185860b2486c9143017308e407640718592)))) (q (q (ReplayFast.packedGroup 6 0x20fc162922700bd00ce07d81d90b3602dc04781c10d0a0b1416480f705fa0342009c0b700261a34019801305ba02dcbd08d2f1ce23a1c01f820103261af40e280e5054a12ba019c01305ba02dc00c84eb006617942f0827f1a5e3a1c12b84ad0d4e09da019c4eb002602dc34285d705761b1a009c2dd0c5658b416e826b031e0b94277827b0d8e5d342c1862b08ba02dca0c85db0c624eecb9d85492c36004c1ec84d7065202dc06185670d1604bc0f58033008509ee16e8019050a0b9405b85e10cde1af430f936d0a0e0b5434b418f85ca13bc16e86310a664abc4f14135810e09ec39e412f89de02dc8fb812f00720cbc0c78121026a341a172d61b016e044415f81090ffd0b76c1f80b71ac6007a16bc20101da0f7c04b42d38516571c16b42d197b602cc40642cf88aa003c5f88c0708e60fca04fc00d011e027c0ec41eda8ba01b204cc09903d907160728201032627540e2401b80360cfa160c01b05a50afe00d87f0853b006c14e42b980360bc215bc01b0821098e00d8262856b006c1d042b3803612ea0bbc01b02ed036600d80d88497006c12542ad80360d0a01dc01b007504b600d812c8557006c2f340178036005a018c01b00610aa600d8874854f006c3ba42a580361942151c01b1071081600d82048197006c06540f9803603e20d3c01b034d0a8600d82a880ef006c03b429f80360bfa14dc01b06690a6600d88a2852b006c3cb4293803642ba148c01b0dc50a3e00d83aa8193006c064428d8036103a144c01b18690a1e00d92bc84ff006c446427d8036196a13cc01b0d5109d600d83a484e7006c524426f80360a9a136c01b1b45099e00d8ca884bf006c424425b8036107212cc01b0555093600d96be848f006c468423f8036391211ec01b1d0108de00d9592846b006c40b4233803639f2118c01b2a0908ae00d94be844f006ca2f422380360a82110c01b28a9087600d91b28437006c8da4219803621ca10bc01b1f0d084e00d90b8841b006c89c420380363e0a100c01b226107fe00d90e883fb006c87e41fb80361c5a0f9c01b0e2907b600d913483c3006c89b41df803644120eec01b20d9076e00d8fde83b3006c85f41d380363daa0e4c01b2169071e00d90208387006c77e41c180360a8a0dec01b1f9d06ee00d8fee8373006c75641af80363aba0d5c01b21f5064e00d9006831f006c76e418b8036418a0c2c01b1ffd060600d8eb682ff006c736417d80363c7a0bcc01b220105d600d913e82e3006c794416f803641ba0b5c01b2199058e00d90a482c3006c87f415f803643520aec01b1f09056600d8ece82af006c7ab4141803642da09fc01b200104ee00d90348273006c827413180363baa091c01b1ef5048600d8f12823f006c7de411b80360d4a08cc01b21d5041600d903e8207006c78740ff80363e9a07ec01b1f1503ee00d914081ef006c86d40ed80363caa072c01b2295034600d8fbe818309d4004409f84e6002204cc01b0ac63e12049c01b221248547c5408f80364422044c01b2265013e6df80b317b1000600d8001011e022402785290c5a169c1e082a28003006c047804f2b5e53e493a862d028e5214000408f8132006c0478089012618b4294409d8036419a04cc375009d024e00d82a302ea0224294408fa4ea013a044d31f057a022400d82a1009e0a8c36981050a9a06f439c80908113006c00c82bd0542013c15186d3020a03742cf931f0c6600c42a6926525c2006c15186d302c649d437e92950bb9000600d8001028a53e2038c01b29f1019665d800f1711018600d912880bf006c8a4405d803643ba028c01b1cd1013e00d81c9003618e415180b70a51010e90881170cc201046658b8b15d2334439980c28083003c0438b9a801b006c021860d212649d40569245281e010402280eb001a2274029831d009e2974086868b07fe191c0ab8cc5198e332c1768cc8809f006c0209093008649d444e831d008a006c221909324ea02b40758053113a1a2c04b83ff0cc6013a022c01b008649d42ff85a90c8619bc0209093248a080c056983d001a1a4c022404faa9a07840078b8e808b006c1d08349056a0b6a020c01b212649d492285ff040601142d485c904ee0c240204045803649d4162868a8087006c318909324ea3b0c04c804104560a42020c01b018660fca2f804f2f5d00e66428038807f006c0ec40338066006c01f824502d500fe00d803f0472436c33a90d6807f006c79586751e4900ce00d9109219a3c4c33a8dec8047006c3329108801300cc0118009045100ce00d8033007e1cfc8a3403f8066002401180398436003c172403783022892015c01b00a200aa004c01b0012440c89a81291f12048c7dd812b093e3c9a019c01b007241aa015c2c90545002600d8009228600cc00d802b1f12047489a4033857e3eea015c01b00563c9c0049143057e3eec09091348057006c8a3801b00564364022801b051e42ec023800922860acc87680231d723aec15f8fbb0d7645140198227046e00fa019c01b217601c4189402b8036002415c91428013008c004805d06ea006c8818009226a00ac0118129024617347c488111f75002600d9135006600ac0048f8900820174094910304f200dc87685f7013e093415b87cb0f1a4362020c01b00123e2489a80330056191c0118fbb013a114408e80411e4e) (q (ReplayFast.packedGroup 6 0x1324019c67b0089002e74a8011054213240058015004a17b40198671001900ce74a822304ba1324345862d1d2a1cec179803d074e0ec4a72400b9d2a004411182a1099216cc28a850b0a22141c4f48077029a00d41a8865d007e00cc02180570d8600bc0ad800b072e03ca008c43d087e039400886011d2a032c05b81c1006a197407340cb9d2a10f421f86010b6e16b41d980b7009e142c28881c1054e0a34065868d04160d8c1f182b5025a1b0c8f2950280233a54072843f002216dc05b80110d220a740e080ad006a485c073c5e10d0d039621f80e501da0adc1ba80e501ce03b624583fd23e1039e21f82b7028e0142072c43f086e10f428d8e95016e08da066cbe70166379205fc0bd07fe013a035cbcd001e362a032cc851366017e0e689b32f7a01ac0328c8500be003c02782cf07e62f4c60384e10a4653143678843109a3ce440186f10c1a003c64283f30a46042424684f9139e142428b86470082039cb1f849b17fa0e8c06f844a80d72e84032c389032a32142a681f5022260bc02886c30629017e4d9931f0d6d013e032805f009e26cc303404f8c7e013a02fc04f001e2fc402780cd001e2f2402780bf00be003c1b7806b17e65fec55d406ba66a01960358065009d0336035804f001e2fc45fa8cfb01ed02fe027806b001e32145fa406b80d6039405f8f3d00bd02fe02780ed017e003c0668bc881db013c0078aba817f03940358f3d009e003c05f806b157603f4027805f01ca003c1b983e9118e4c8c5f640e5809e039403591fd0c0e0dcc1bc818a81cb013c0078bf317922aec0278371001e2404482806b03160e1405f82150c0d01ae027806b018e18fa035c04f001e01ac5e480e500be03445f840e5809e003c5f9855101ca0dcc07640e581ca013a035c06b009e003c55d805f019b013c1b886d1001e02fc1bd89d1098a2fb49918bf280d7013c0078abb06e202fc2b9837b0c0e2fb40f4806b070a150c066817c82034f9c020404f809e32142a8805b17b1013e594805f09c6013c3038bd90202354c1df93de8203370c5ec804f0c0e0694594805f0836354a07ed1fd0c0d03ee16f839081ef003c001873b17ea017c0638bf30a46240448280bf15761acc076d2d50c0d0396291800f06fa2aea063c741000501960078bf480bf36fc0078bee80830104221805f001e2ac427180c71736039403283712d062e6492180410886138c02f800f22de4c542ab8b930a422e3c2ef805f001e0104221975f08e6284c5cb94d71721039602f800f018e2e6c020837925aa1fb40f783730315031eba7840280bf2ba45c5804108860404613931106da0394663805f0fea031c33581d10805031e65388430c06309c06380ef262206941a68caf09c605b443b888129b633441da8a4481cb100c02f80410202309c5c584432786031a02fc041088633246678101184e2e2c29281a500be291405b8489008204040f78b8b184e0694221852505ee054202fc18908ee528c9fa404180be1c6c3d1804080bf01040078c8519a501062018b8b190a2e6c4f480410e8e06b45c7805f171903463a38002812b19ec16b408f82c204841ef81fc8107011c025825880f71fcc5f2405d8a1206dc42f40438d760ad201fc00d04b100f634a8691056900ce1eb81f88027000c011854f00661d1c05b80c3002607d4084803d04b219c40a786b5070a065428981b326ca0b6c3bb808d092d00f60fa80db0286108408481170d8200f406482130386058c0a083e3073e0b9a01ec6c10d76032401e821d062e09f410d807b030900f60ba820d02e201ec08f40138046000c05b80c3038e00f40098e5d22ce0be492e402380061d1c05b80c303de0064011803d838e04e412c81570cf619c403c81dd0b36090422c94ad244d00ce0018747016e030c31882a304b207d400c8023a4be1aec1104019838e004e0de86bb062e05ba001c0b70026000c4f4809f054a0442001c0030bca00642f080b7002600cc12c82230bfe09dc2f580c3011e008c07e8097019e076401e820112ee0a6c3538043032500ce0018013016e030c0198023001e17ac05d80c3198a331c01f92110e9e332a01fc52f001e110c080847909c215143f64033800617842f58013016e5d3c0618019007e01745c68b8f1736020c22185212742027c42180331e722e642b681d90d320c5c113925f0325020eba78b8f0bd62e34020805f88f6025a02ec013000602dc0618023804603dc35e8321044d00fe5ed80030bd62f645c585e10bca004c05b974f00322ae4042809f007e070412b8277091e03b402397870d8a025411991e4807f17ac5ec8b8b1572021405b866f007e020c00281bf08f211b45f0878f17b900fe16980472f0d00ce05b826b040a095c13c4003802602dc04f80330c62004c05b80d1011e03ec0ec8241088600fc02e800300be198c04b954d001e1b22068c0330c5609ac00980b72e9e030c27786c70d32039408b91f701a21a2c9b692110336076c0dd813f0cba142409a8241055a332c5c586f515d1039605b9419006618c4135860d00265d3c01c81d9011e03ec1038241171e2e6c5cc8b91007e11c4329852d0812207c12f4033802600ca068c4ef2e9e030c08b91f7267a484409a8d0680870c5c07240038b36489c42c885b23d61eccab180031c6d00fe2cd828b01fa11641db87b901ee) (ReplayFast.packedGroup 6 0x14f4284806f00c21c040408087028e003400c40878042033a040d83d03e201c406782b1055e078a030c5370a7a0184037802104b201ee0a1800480df01bc016806f0a7a1c0400680cf003260f2037c0530a7a01bc3808021006e60f403882b106d101be29b853d00420186c1e817680a7014c03080bb013200841ba4061812e14f40ae983d0e0200140a2809e80a71c0404b4017802e003c6af8017001e0184037805280c301ec3588de3001e0182037cc85002e003c6f18d5f00f61ac4030d49b1669014e3d18016807f11dc04e4017958e01045f2803f0d621adc0308d0d0e7a0dcc00b8053182e3a74ba088930e46191cb9f84e303124c2407d80370052094c1234061958e2f9401f86b10ae62f52029d1ad026500fe00b91fd17aa1adc5f297d50e7a0dc41c2818a802f005c030803f03d62f9408b80530d6d00fe030801703d24b140db803701de549410c86e90e7a1adc5638be513d206b40998bff009e139c2998471010206a401f882480c3005c45781ee802f2b1c5f28bd500de305c0f781f509c6021c39e873706e21ad41c281a30a2e022460b806103021d2400b936b0eb90226002814903560b7c020408780de07bc4d986b680df32145f28bd50e7a1cdc563806f0ae61ac2037c37103d2040401b4053810e33ec39e403f8fc20f9c9d18198807b0acc11181c1007a0b64a6884fb0c4900f601e82b305b20b5412382230382010406980ff059609cc113876e807b1af4064403b89aa133474a881b07f500d608b8374805702b40874021816e0062003c749004100160028375003202dc002c035000a001c029843f077a16cc90f84e9307a21fc075820f015602bc01d802b09a60f3c1f681030b1a190c2fc80a30d1500ee320886f0b1e0292015c035000a001c21f983d0e3a2064051800c800f001c01a802b022a00ac0038005006a00f405f85a90342190410484410076013c05192ae807b00d4a2e80048077023c01f826d01f20f7c13281c88057001404a973b009d001e0028035006e00ec05f80a910ca00cc01a8037007602a405f8865000a16a4072802100560b8c5f18529039a001c9228090805706bc0dc8139031a075c0f84005807a00dc0048035007602a4002886510220aac0968053005604ac0fe81df08d60b0c40380d3229e05aa002c06f07b600d401e8037007600240b08005054e0b84134811905920784161815f2c421f1441f879b10320222037c035007a00dc01d80a9009e01bc43282a680df00f40378037006a00ec054812b10ca04b2037c037007600d4037808e807b00f400c411d89822b4a04fc00902c20a9c13494bd023100f601a811d001600f404f8819017d047601a803d013e52f4031411581460082087c20b01c61d2207cc1ff07be046201ec0a3006b00f412c803502f602fa01ac035007b00f407c82228207141c2fd858f0dd900f6081810f017e053c1618e95007903260648040821f16a4081814f058661340874103820600da088c53d01c607ea087c0d30081041e0fa82c0820b08fc28d4103820604140b0812702450416095812502b9040e09080050252056207ec151021e00da07bc14b072600da033c1ed00cd028e07b80a302861b0469780be81ef028c07e8041028603da07fd45d01ef1b0406440a3808203f409c80a328ba1b0405e40a381fa04e40208117001203dc098813701fe027403286c10d0e01e411d859502760b341908663058a4dc4036810504ce046c051806b0b0a11bc12740f781fa04e4020824501ed03f608b8147028a04c402080fd00ca0bd4340806d017e02b4029800b01d503f6a2e81c7048603de3608078817b071c1208078812b025405e4039879a013a01bc03901ee00dc063806481ef019439d8110807300e403240f189da013a032c0190451011629480ed25bd006629480190e6a14a400c80ed1a310066294801901ce045400c80e70212006407381950a520e2424686b707e65cdc42080b300ca017c022852d258a03c40f389cf17a602e40d186470d9e12e2076c3870a510066246805f008a1adc29680ed001e14a464283f3296221048dc928117a621143f081cb03de20240c183e911520afc298816709d61aec00c84ad0b760c62076c6b70a522f8c0d28183190a106c1f940e78e5e31a2072cc850a51017e2948c8508320fcc0728be3039a31a40d2805f02e65094246405f81ce017c294854d10120cea073c0e51b2203945f183f3091a34240c140e5801e03945bf805f1012041a072c00f00be14a42a6880901ca2f4c073833b0a61039e07e83f281cb15cc246405f87e60394294805f001e2dfc02784e101da21040738bd301ee303c07ec48d07d2060a07bc8090a5223b418c40ed87e614a48b796810a62069c35b40e78a52017c072800f16fe46e4940848c81cb013c294805f18d214a41c38be307e61384bb688430c06069496f86b7030621dc24640cb845211ec022c42317f9010e7078043023a04a47db404388163f0201fc12103860994081403d90c2010201bc1bf001e00da008d6dd0081002e4f4800b0a26143428c80b7002210fc74a822300ba03ca008c0b7002200d674a8258802302dc00589e91d2a004434386c10d1100460e080ab0cae06dc0f7802c8017004474a800b016e08fc12c828f0875002e05b800b00223a544f485a3014d002e0088e950016))) (q (ReplayFast.packedGroup 6 0x1160218029003d010e020808f006e006a01fc0390e8a4c7c01c87af0e8900e60e5803183de00dc00f402d83de007a013c4cd09aa010a011c5c508ad007e020801b803604c400f813b047204e200dc01b003e0a4a00dd7a10035007e00f83210045007e16180fd0586009c1168047003608440168031003d009e1ea808c803704e405e8039004e00fca2e85b5008a006c161889901ed01161428022807f01140138039007e0a0c011403f804e00fc1374045804e006c01fc2c50049009e0138138807304e41908027827608ec03c4023864a008a012c6870029008e133811b0021007e0bf8051102500760788560802300940208011010a025c2c2876f018a0114275801d002e14ec99086ad274a1ca4a6180571a5e084415c401d813e025c2c2802527de0074bff4011802a025c2c28025002203bc0138023031200e40ea91b910825cdc00f4039813e003c04a4027812e16140408113011e00fc03540118072025c2c28011011e11dcadc93db0045004605b8097002201d40f78195070a00ac002800d00f6151c01395e2805700ec015854680eb02dc04b809f001e00942c284e32b72023401180750312073c0cf85232e7e005c1b692b30125027e04b80250b0a2f1c0598023031251243b7409d8e8e005204cc9e90029007600e8585012f034400a401d802a031c00b80c3003a009470b8044803b154404b852300820074443888500490076275974f05be00742b686b500261a642848e9e812f003c00a8095ae9e024e3798022812319ecbd0825880cb5d3c00a4045979e003c6c6403980d600e49df4037816e0052006c00d006e02040f7401581ca019400a808f01da06540f280ef0a52011424683f32f7a02e423b9315109a1e2cb938040808b005407281cc802b019400a80e701ca0fcc0228de70a4612342718189296221143f09309199d005607283f301ce003c02286b7002a2f4c0d8836f1842123200ac529008a03941f980e70d6e01942918014811f045c0fa403782aa00da046c153006d00ee01d8036805700ac01b408b81be00da014c029006d02260a48036810f051401b4081821200da03dc0db006d01be0a1803680cf04f401b401b80ce006a003c0b3000d01b60748284800300041044063800218f202fc001114101760008250809f000431c404387f6013a01dc08d009d00c61f8804e805b0fe4027402b8116013a013c3d1009d009658b800f156d008e34e8c5280430c0459b401d8ea63652008c3f5132100260fb8be0800f00842a88007000a0de40078e730012008c1bc824d09d6122c0f782bf02fe1d248f286df0b220a5412d819102c90026275923b009a0124284853923da0a4435786430012020c05b8224800f0de412680210aa2094c14c822b060e13aca60831b0022533491d8013000d0046275837904a608ac14c8307298207bc11a848b003a096c11691e50d7657ec008401d84a60de414c830709d608aca6086af049a0c6c0f78309046a122c2a5822f004a135400e86b90fd21d22012c379049a152c11793330082087c35d856f2db900861bc872c803f031c00b40158dbe4ed4b0c80b8801b053c01b400180760054000801f001a1d0c083400d800a00ec0008083002a0a7c00f87430e820034000802103f600ac00a81f500d90086002803b0002020c41b401f8076000400681f30db2007c1548062803f000401d801e8003005401b803b0002008401285ff04c202c40498025004217fc13080b50eb600ec0008005001a1bdc0ce828f02090096000803b307e088a010c005033a0684000803b021600c40168021004a08c4147823f0db2088c02e843b00320f74027801509e20fec26a81f52539008600a8487004e044c0104031807600040858223001a097411f828f0db200543168031005a01741bf85cb04c500c697e8043009d00b6000803b002a029a012c0010076001440d8015034207d41254001800a005406a8005004a06740004025b07a0056016807b0029006610181c904e207f200ac019004a005401d8223047e003414780cf0dee217c96a80f2804b00ec00c8743019d0066c1f8015807600c400a984f04b1005601d803104de096400681fb01c6005474a80890032013c0128461010d00961ee8098803300ec018826f001a07ec071801504b2118401d802d006209bc144800d03f6038c27882591d2a06841fd84d504de009400a829d003207bc34382c70ccd00c603d802d806201b4018806f00be00eca5e802c80bf01bc01d80dd0062035c040805f02210206018803b001a0704c278e9502d207ea02fc837005900c6018862d00bd00c60378005008e03ac107945d0076003411e803122d61bdc070406f80760b04c1f803b04950186410800480a713441c64043806e11d423d80cb021a155201dc0b7057a14a2010c3cd2356061c429400d80c20084021853b0a7a00349dd805300de020401d804f010e0f74044c203018207f2043c1790182085a01dc00d008601bc00280610a6e0204160813d04de142401d81ef03ce140c00c4081808614f4006800500c252f40a1806c80df05ec0064061808614f429b983d06ea041a021c53b0a7a003402985370a0a1c043838061006e60f4037804f06ea00dc9dd82872a16010c34593d3103620a4140832680870a1c164804280df11fc23d880c80c3031c00c400d8a6e) (q (ReplayFast.packedGroup 5 0x25c007800d03de005c69780810d9e00240058047006a03d40038049098a059c9a085092b51002e36785231dbe27c4010803f09c613acaf98699268214244af40098d9e0334260804509c603d42e3934100721a6428481b300f9000e04b81ef0102002a000c06f00ce00dc150800300220274000825904de020c0128e730bb60b1c16282550af60cac21881ee800300040378067006e000c008800f00120b640368013009a00ec029800c802700dc03380030012027400982db070a07ba009c06f006e019c001809d054201a419283290a8e00b2008c0370021000604c80370001004604880148007000c00a400d80260052005d2c50021002633880148003002401b800d000a008c00a801d001a002c22389e9000201040ce8231021600641ee8027207a006a011c00d002a002c00e844700020014011809b00820674118810b00320144091824103a5008e002819d00ed007602c800d806218c400a400180960104000808b005200cc1118255003a0a8402a86310b52003400d80810c16008c01e8069096a00ba011c081058e008c015403d800200a400e80410036020401e404b8082007402a80010c6200a404585a9001a006c01d808108ae008c2e4803d870a0b6a019c0010052022c00e803300960032019c00100aa00a4045828504e9007636083ae800301542d48033016e017c22b80010a6a007404480048003015402e85a9006602dc03185fb0002013c030803d2c9a1d2201ec05700e100ce02a817b0b5200cc03180010079015602a8031811600a4018405580aa015c02cc00500de007a02bc08700090156223800b0029014e085801907ba08c200dc1ef00350026020808f0035001e003800880a3001c1244049800e3032023c007158501160038be0807f001c6094039800e2f7a01ac007183100c62238d2f04b1003e0638014800f081c0038031001e2cc408e916f034a210c3018a9f1609001e018800f166204742608b2f000e00449988b37057e1cec00a4031806a02cc0184035808200d401c808f00fe04c201cc0390e8a003c35a8509007e0e1432c8041032a005c01a8005136e00a404080450e3e356c02d822d032e01cc39980d32bf6530c6ec4045801e00fc00b8035000a00a401c87450d6a142403d804500b201546ad95a90e663762022c0410446034c14b805a806b00e43a2854f008a0e1496a86b50cb214242898519036a0144023804b00ee036401a8088808b0124021804500de00e43a2800f010226dc1c281950d6a1964029802b0a12068c28b8051009a56a42228dd901420b42028c195001e0e142a789b70e3e016cbc590aa809300e43a280490841) (ReplayFast.packedGroup 0 0x12e010c01b801f00060004002818300ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39256 : (runProg 6 (evenMask 217) (s39256,get4 s39256 0) p39256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h64 h78 h87 h91 h92 h104 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1448 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R Z7260 u30 30),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4738 u76 76) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R Z5171 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z5809,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z159,Z3875,(R (R Z7386 u16 16) u104 104),Z159⟩,⟨Z1126,(R (R Z4864 u56 56) u96 96),Z1126,Z1126⟩,⟨(R Z2072 u56 56),Z5291,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2884,(R Z6316 u30 30),Z2884,Z2884⟩⟩,⟨⟨(R u87 Z329 87),(R Z4153 u78 78),(R Z7655 u30 30),(R u87 Z329 87)⟩,⟨(R Z1278 u27 27),(R Z4965 u76 76),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2313 109),(R Z5442 u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3198,Z6788,Z3198,Z3198⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4430 u90 90) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u87 Z1613 87),(R Z5071 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2511 113),(R Z5645 u90 90),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3390,(R Z6991 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3680,(R (R Z7298 u16 16) u30 30),(R u65 Z26 65)⟩,⟨(R Z934 u90 90),(R Z4761 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1953,(R Z5193 u84 84),Z1953,Z1953⟩,⟨Z2768,(R Z5849 u56 56),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3983,Z7419,(R u1 Z201 1)⟩,⟨Z1142,Z4893,Z1142,Z1142⟩,⟨Z2199,(R Z5318 u84 84),Z2199,Z2199⟩,⟨Z2964,(R Z6426 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z360,(R Z4171 u78 78),(R Z7729 u64 64),Z360⟩,⟨(R u92 (R u91 Z1388 91) 92),(R Z5007 u76 76),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨(R u45 Z2331 45),(R Z5472 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),(R Z6849 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4536,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5092 u78 78) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z5731,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,(R Z7055 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R Z7325 u16 16),(R u1 Z43 1)⟩,⟨Z1002,Z4783,Z1002,Z1002⟩,⟨Z1989,(R Z5236 u90 90),Z1989,Z1989⟩,⟨Z2784,Z6050,Z2784,Z2784⟩⟩,⟨⟨Z261,(R Z4056 u76 76),(R Z7473 u64 64),Z261⟩,⟨(R u87 Z1185 87),(R (R Z4915 u76 76) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2222 43),(R (R Z5369 u56 56) u84 84),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R Z6599 u30 30) u64 64),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z387,(R Z4216 u96 96),(R (R Z7790 u30 30) u64 64),Z387⟩,⟨Z1498,(R Z5027 u76 76),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5504 u56 56),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3301 124),(R Z6885 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4584 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1779,(R (R (R Z5123 u56 56) u78 78) u90 90),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R (R Z5757 u56 56) u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,(R (R Z7162 u64 64) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R (R Z7352 u16 16) u64 64),(R u1 Z91 1)⟩,⟨Z1093,(R (R Z4828 u90 90) u96 96),Z1093,Z1093⟩,⟨Z2041,(R Z5268 u96 96),Z2041,Z2041⟩,⟨(R u87 Z2822 87),(R Z6246 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z292,(R (R Z4107 u56 56) u76 76),(R Z7569 u30 30),Z292⟩,⟨Z1213,(R Z4935 u76 76),Z1213,Z1213⟩,⟨(R u43 Z2247 43),(R Z5395 u84 84),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),(R Z6763 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u84 84),(R (R Z7842 u64 64) u104 104),(R u65 Z446 65)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z5049 u76 76),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R Z2483 u104 104),(R (R Z5616 u90 90) u96 96),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3328,(R Z6929 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z773,Z4672,Z773,Z773⟩,⟨Z1853,(R (R Z5152 u78 78) u96 96),Z1853,Z1853⟩,⟨(R u124 Z2659 124),(R (R Z5779 u56 56) u96 96),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3559,(R Z7196 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7271 u64 64),(R u1 Z8 1)⟩,⟨Z894,(R Z4746 u76 76),Z894,Z894⟩,⟨(R u45 Z1892 45),(R Z5176 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z5817,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z164,Z3879,(R Z7392 u16 16),Z164⟩,⟨Z1130,Z4870,Z1130,Z1130⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5299 u56 56),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u104 104),Z6332,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4157 u78 78),(R (R Z7659 u30 30) u64 64),(R u87 Z334 87)⟩,⟨(R u91 Z1293 91),(R (R Z4983 u76 76) u90 90),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 Z2317 109),Z5458,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,(R Z6800 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u43 Z519 43),(R Z4448 u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1617 91),(R (R Z5077 u78 78) u84 84),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2516 113),(R Z5652 u90 90),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3397,(R Z7005 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7303 u16 16),(R u65 Z30 65)⟩,⟨(R Z960 u27 27),(R Z4766 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1959,(R Z5202 u84 84),Z1959,Z1959⟩,⟨Z2772,(R Z5859 u56 56),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z221 65),Z4008,Z7429,(R u65 Z221 65)⟩,⟨Z1146,(R Z4899 u56 56),Z1146,Z1146⟩,⟨Z2203,(R (R Z5323 u56 56) u84 84),Z2203,Z2203⟩,⟨Z2978,Z6442,Z2978,Z2978⟩⟩,⟨⟨Z369,(R (R Z4175 u56 56) u78 78),(R (R Z7775 u30 30) u64 64),Z369⟩,⟨(R u92 (R u91 Z1394 91) 92),(R (R Z5012 u76 76) u96 96),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨(R u45 Z2335 45),Z5480,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3241,(R Z6854 u30 30),Z3241,Z3241⟩⟩,⟨⟨(R u45 Z627 45),Z4552,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1745,(R Z5096 u78 78),Z1745,Z1745⟩,⟨(R u113 Z2549 113),(R Z5739 u56 56),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R (R Z7062 u16 16) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7329 u16 16),(R u65 Z63 65)⟩,⟨(R Z1063 u23 23),(R Z4793 u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1993 u104 104),(R Z5241 u90 90),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2801,(R Z6170 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z268,(R Z4078 u76 76),(R Z7485 u64 64),Z268⟩,⟨(R u87 Z1190 87),(R (R Z4920 u76 76) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2227 107),(R (R Z5375 u84 84) u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,(R Z6710 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z396,Z4229,(R (R Z7795 u30 30) u64 64),Z396⟩,⟨Z1503,(R (R Z5032 u56 56) u76 76),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5602 u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3314 u96 96),(R Z6908 u30 30),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4600,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1784,(R Z5139 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R Z5763 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3519,(R Z7175 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R (R Z7365 u16 16) u30 30),(R u65 Z117 65)⟩,⟨Z1099,(R Z4837 u90 90),Z1099,Z1099⟩,⟨(R Z2047 u104 104),(R (R Z5273 u56 56) u96 96),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u87 Z2831 87),(R (R Z6258 u16 16) u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4120 u76 76),(R Z7598 u30 30),(R Z297 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R (R Z4942 u76 76) u84 84) u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2270 107),(R Z5403 u84 84),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3163,(R Z6768 u16 16),Z3163,Z3163⟩⟩,⟨⟨Z466,(R Z4280 u84 84),Z466,Z466⟩,⟨(R (R Z1570 u78 78) u90 90),(R Z5056 u76 76),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u49 Z2490 49),(R Z5623 u90 90),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩,⟨⟨Z812,Z4692,Z812,Z812⟩,⟨Z1862,(R Z5157 u78 78),Z1862,Z1862⟩,⟨(R u124 Z2668 124),(R (R Z5785 u56 56) u96 96),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3569,(R Z7214 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R (R Z7282 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z906,(R Z4751 u78 78),Z906,Z906⟩,⟨(R u109 Z1925 109),(R Z5181 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2754,Z5826,Z2754,Z2754⟩⟩,⟨⟨(R Z189 u76 76),Z3884,(R (R Z7397 u16 16) u64 64),(R Z189 u76 76)⟩,⟨Z1134,Z4878,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5305,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),Z6356,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4162 u78 78),(R (R Z7677 u64 64) u104 104),(R u87 Z343 87)⟩,⟨Z1315,(R (R (R Z4987 u56 56) u76 76) u90 90),Z1315,Z1315⟩,⟨(R u109 Z2323 109),Z5463,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R Z6812 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4514 u96 96),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5081 u78 78) u84 84),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z5713 u56 56) u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,(R (R Z7026 u64 64) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7307 u16 16),Z35⟩,⟨(R u87 Z981 87),(R Z4771 u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1967,(R Z5207 u84 84),Z1967,Z1967⟩,⟨Z2776,Z5868,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),Z4020,(R Z7438 u104 104),(R u65 Z232 65)⟩,⟨(R u87 Z1177 87),(R (R (R Z4905 u76 76) u78 78) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2210 43),(R (R Z5344 u84 84) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2989,Z6476,Z2989,Z2989⟩⟩,⟨⟨(R Z377 u16 16),(R Z4186 u78 78),(R (R Z7781 u30 30) u64 64),(R Z377 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z5016 u76 76) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2339 45),Z5486,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3262 u123 123),(R Z6863 u104 104),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4560 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1768,(R Z5101 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2553 113),Z5745,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R Z7081 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R (R Z7337 u16 16) u104 104),(R u65 Z67 65)⟩,⟨(R Z1068 u23 23),Z4802,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2006,(R Z5246 u90 90),Z2006,Z2006⟩,⟨(R (R Z2812 u23 23) u56 56),Z6218,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z272,(R Z4088 u76 76),Z7507,Z272⟩,⟨(R u87 Z1194 87),(R Z4926 u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2234 107),(R (R Z5380 u84 84) u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3121 45),(R Z6725 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z403 u104 104),Z4234,(R Z7814 u64 64),(R Z403 u104 104)⟩,⟨Z1510,(R (R Z5038 u56 56) u76 76),Z1510,Z1510⟩,⟨Z2435,(R Z5607 u90 90),Z2435,Z2435⟩,⟨Z3320,(R Z6918 u16 16),Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),Z4625,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5143 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2626 u123 123),(R Z5768 u96 96),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3525,(R Z7180 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R (R (R Z7369 u16 16) u30 30) u64 64),(R u65 Z130 65)⟩,⟨Z1107,(R Z4855 u56 56),Z1107,Z1107⟩,⟨Z2053,Z5280,Z2053,Z2053⟩,⟨Z2868,(R (R Z6272 u16 16) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z309,(R Z4130 u78 78),(R Z7617 u64 64),Z309⟩,⟨(R u87 Z1231 87),(R (R Z4950 u76 76) u84 84),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5411 u84 84),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6774 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z475,(R Z4312 u84 84),Z475,Z475⟩,⟨Z1576,(R Z5062 u78 78),Z1576,Z1576⟩,⟨(R u49 Z2495 49),(R Z5631 u90 90),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,(R Z6958 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z4716 u56 56),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1873,(R (R Z5161 u56 56) u78 78),Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z5792 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3595,Z7233,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R Z7293 u16 16),(R u65 Z22 65)⟩,⟨(R (R Z930 u84 84) u90 90),(R Z4757 u78 78),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1943,(R Z5186 u78 78),Z1943,Z1943⟩,⟨(R Z2760 u56 56),(R Z5834 u56 56),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3976 u76 76),Z7406,(R (R Z193 u76 76) u84 84)⟩,⟨Z1138,(R Z4885 u56 56),Z1138,Z1138⟩,⟨Z2177,Z5312,Z2177,Z2177⟩,⟨Z2946,Z6406,Z2946,Z2946⟩⟩,⟨⟨Z354,(R Z4167 u78 78),(R Z7703 u30 30),Z354⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5003 u76 76),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u109 Z2327 109),(R Z5467 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3210,(R Z6828 u64 64),Z3210,Z3210⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4528,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5086 u78 78) u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z5724,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,(R Z7037 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z7319 u16 16) u64 64),(R u1 Z39 1)⟩,⟨Z995,Z4778,Z995,Z995⟩,⟨Z1979,Z5216,Z1979,Z1979⟩,⟨Z2780,(R Z6008 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z244,Z4044,(R Z7456 u30 30),Z244⟩,⟨(R u87 Z1181 87),(R (R (R Z4911 u76 76) u78 78) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2216 43),(R (R Z5351 u84 84) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3089 124),(R Z6586 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z381,(R Z4202 u90 90),(R (R Z7785 u30 30) u104 104),Z381⟩,⟨Z1494,(R Z5021 u76 76),Z1494,Z1494⟩,⟨(R u109 Z2360 109),Z5498,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3293,(R Z6871 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u109 Z663 109),(R Z4572 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1772,(R (R Z5119 u78 78) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z5752,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R (R Z7139 u30 30) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R (R Z7344 u16 16) u30 30),(R u65 Z71 65)⟩,⟨Z1076,Z4807,Z1076,Z1076⟩,⟨Z2018,Z5263,Z2018,Z2018⟩,⟨Z2818,(R Z6236 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z283,(R Z4100 u76 76),(R Z7535 u30 30),Z283⟩,⟨(R u87 Z1198 87),(R Z4930 u76 76),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2242,(R Z5389 u84 84),Z2242,Z2242⟩,⟨(R u109 Z3141 109),(R Z6742 u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4246,(R (R Z7836 u64 64) u104 104),(R u1 Z414 1)⟩,⟨Z1516,(R (R Z5043 u56 56) u76 76),Z1516,Z1516⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5611 u90 90) u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3324,(R Z6925 u16 16),Z3324,Z3324⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨Z1833,(R (R Z5148 u78 78) u96 96),Z1833,Z1833⟩,⟨(R Z2651 u56 56),(R Z5774 u96 96),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3550,(R Z7185 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z149,Z3866,(R Z7379 u16 16),Z149⟩,⟨Z1122,(R Z4860 u96 96),Z1122,Z1122⟩,⟨Z2060,Z5286,Z2060,Z2060⟩,⟨Z2875,Z6296,Z2875,Z2875⟩⟩,⟨⟨(R Z323 u23 23),(R Z4146 u78 78),(R Z7632 u64 64),(R Z323 u23 23)⟩,⟨Z1254,(R (R Z4956 u76 76) u96 96),Z1254,Z1254⟩,⟨(R u45 Z2309 45),(R Z5435 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3189,Z6779,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4332 u96 96),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5066 u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2507 113),(R (R Z5639 u56 56) u90 90),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,(R Z6970 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4720 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,(R Z5166 u78 78),Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z5798 u56 56),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3614,(R Z7242 u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7261 u30 30),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4741 u76 76) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1888 u104 104),(R Z5172 u78 78),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2719 113),Z5810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z160,Z3876,(R (R (R Z7387 u16 16) u64 64) u104 104),Z160⟩,⟨Z1127,(R Z4866 u96 96),Z1127,Z1127⟩,⟨(R Z2073 u56 56),Z5293,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R Z2887 u104 104),(R Z6326 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z330,(R Z4154 u78 78),(R Z7656 u30 30),Z330⟩,⟨Z1279,(R (R Z4980 u76 76) u90 90),Z1279,Z1279⟩,⟨(R u109 Z2314 109),(R Z5454 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3199,(R Z6792 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4432 u90 90) u96 96),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1614,(R Z5072 u78 78),Z1614,Z1614⟩,⟨(R u113 Z2512 113),(R Z5646 u90 90),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3392,(R Z7002 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3682,(R Z7300 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4762 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1955,(R (R Z5195 u84 84) u90 90),Z1955,Z1955⟩,⟨Z2769,(R Z5853 u56 56),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z3984,(R Z7422 u64 64),(R u1 Z206 1)⟩,⟨Z1143,(R Z4894 u56 56),Z1143,Z1143⟩,⟨Z2200,(R Z5319 u84 84),Z2200,Z2200⟩,⟨Z2965,Z6430,Z2965,Z2965⟩⟩,⟨⟨Z363,(R Z4172 u78 78),(R Z7732 u64 64),Z363⟩,⟨(R u92 (R u91 Z1389 91) 92),(R (R Z5008 u56 56) u76 76),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨(R u45 Z2332 45),Z5473,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),(R (R Z6850 u30 30) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z618,(R Z4540 u56 56),Z618,Z618⟩,⟨Z1731,(R Z5093 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z5732,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,(R Z7056 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R (R Z7326 u16 16) u104 104),(R u1 Z44 1)⟩,⟨Z1005,(R Z4784 u84 84),Z1005,Z1005⟩,⟨(R Z1990 u104 104),(R (R Z5237 u90 90) u96 96),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2785,(R Z6066 u30 30),Z2785,Z2785⟩⟩,⟨⟨Z262,(R (R Z4060 u76 76) u84 84),(R Z7474 u104 104),Z262⟩,⟨(R u87 Z1186 87),(R (R Z4916 u76 76) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2223 43),(R Z5372 u84 84),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R (R Z6600 u30 30) u64 64),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z390,Z4220,(R Z7791 u30 30),Z390⟩,⟨Z1499,(R Z5028 u76 76),Z1499,Z1499⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5505 u56 56),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3302 124),Z6897,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4588 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1780,(R (R Z5125 u78 78) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R Z5759 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,(R Z7169 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R (R Z7362 u16 16) u30 30),(R u1 Z100 1)⟩,⟨Z1095,(R Z4832 u90 90),Z1095,Z1095⟩,⟨(R Z2043 u104 104),(R Z5269 u96 96),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u87 Z2823 87),(R Z6250 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4108 u56 56) u76 76),Z7574,(R Z294 u78 78)⟩,⟨Z1215,(R Z4936 u76 76),Z1215,Z1215⟩,⟨(R u43 Z2249 43),(R Z5396 u84 84),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z6764 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4272 u84 84),(R Z7845 u64 64),(R u65 Z449 65)⟩,⟨(R (R Z1567 u90 90) u96 96),(R Z5050 u76 76),(R (R Z1567 u90 90) u96 96),(R (R Z1567 u90 90) u96 96)⟩,⟨Z2484,(R Z5617 u90 90),Z2484,Z2484⟩,⟨Z3339,(R Z6930 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨Z1856,(R (R (R Z5153 u56 56) u78 78) u96 96),Z1856,Z1856⟩,⟨(R u124 Z2662 124),(R Z5781 u96 96),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3560,Z7198,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7277 u64 64),(R u1 Z9 1)⟩,⟨Z896,(R (R Z4747 u56 56) u76 76),Z896,Z896⟩,⟨Z1913,(R Z5177 u78 78),Z1913,Z1913⟩,⟨Z2731,(R Z5819 u56 56),Z2731,Z2731⟩⟩,⟨⟨Z174,Z3880,(R Z7393 u16 16),Z174⟩,⟨Z1131,(R Z4872 u56 56),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5301,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2891 u104 104),(R Z6346 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z335,(R Z4158 u78 78),(R Z7666 u64 64),Z335⟩,⟨(R u91 Z1296 91),(R (R Z4984 u76 76) u90 90),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 Z2320 109),Z5459,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3203,Z6801,Z3203,Z3203⟩⟩,⟨⟨(R u43 Z521 43),(R Z4452 u90 90),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1618 87),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2518 113),(R Z5710 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,(R (R Z7008 u30 30) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7304 u16 16),(R u65 Z31 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4767 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1962,(R Z5203 u84 84),Z1962,Z1962⟩,⟨Z2773,Z5862,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z225 65),(R Z4011 u96 96),Z7430,(R u65 Z225 65)⟩,⟨Z1147,(R Z4900 u56 56),Z1147,Z1147⟩,⟨Z2204,(R Z5325 u84 84),Z2204,Z2204⟩,⟨(R u124 Z2983 124),(R Z6446 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z372,(R (R Z4176 u56 56) u78 78),(R (R Z7776 u30 30) u104 104),Z372⟩,⟨(R (R u91 Z1412 91) u123 123),(R (R Z5013 u76 76) u96 96),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u45 Z2336 45),Z5482,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3258 u123 123),(R (R Z6855 u30 30) u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4556 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1754,(R Z5097 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z5741,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R Z7064 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7330 u16 16),(R u65 Z64 65)⟩,⟨(R Z1064 u23 23),(R (R Z4795 u56 56) u84 84),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1994,(R Z5242 u90 90),Z1994,Z1994⟩,⟨Z2804,(R Z6172 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z269,(R Z4080 u76 76),(R Z7488 u64 64),Z269⟩,⟨(R u87 Z1191 87),(R (R Z4921 u76 76) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2228 107),(R (R Z5376 u84 84) u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3108 45),(R Z6712 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z400,Z4230,(R (R Z7796 u30 30) u64 64),Z400⟩,⟨Z1506,(R Z5034 u76 76),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5603 u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,Z6913,Z3317,Z3317⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨(R u43 Z1789 43),(R Z5140 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R (R Z5764 u56 56) u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3521,(R Z7176 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R (R Z7366 u16 16) u30 30),(R u65 Z118 65)⟩,⟨Z1101,(R Z4849 u96 96),Z1101,Z1101⟩,⟨Z2048,(R Z5275 u96 96),Z2048,Z2048⟩,⟨(R u87 Z2833 87),(R (R Z6259 u16 16) u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4122 u78 78),(R (R Z7599 u30 30) u104 104),(R Z298 u78 78)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z4946 u76 76) u84 84),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z5404 u56 56) u84 84),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3179 u64 64),(R (R Z6770 u16 16) u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z469,(R Z4284 u84 84),Z469,Z469⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R Z5057 u78 78) u84 84),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2491 49),(R Z5624 u90 90),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,(R Z6937 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R Z4696 u56 56),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1863,(R Z5158 u78 78),Z1863,Z1863⟩,⟨(R u124 Z2671 124),(R Z5788 u96 96),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3570,(R Z7218 u30 30),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z7286 u64 64),(R u65 Z19 65)⟩,⟨Z907,(R (R Z4752 u78 78) u84 84),Z907,Z907⟩,⟨(R u109 Z1930 109),(R Z5182 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2755 u56 56),Z5827,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),Z3885,Z7399,(R Z190 u84 84)⟩,⟨Z1135,(R Z4879 u56 56),Z1135,Z1135⟩,⟨Z2155,Z5306,Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R Z6368 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4164 u78 78),(R Z7684 u64 64),(R u87 Z346 87)⟩,⟨Z1316,(R (R Z4989 u76 76) u90 90),Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R Z5464 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,(R Z6820 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u107 Z556 107),(R Z4516 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5082 u78 78) u84 84),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R Z5715 u96 96),Z2522,Z2522⟩,⟨Z3434,(R Z7030 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7309 u16 16),(R u1 Z36 1)⟩,⟨Z990,Z4773,Z990,Z990⟩,⟨Z1968,(R Z5209 u90 90),Z1968,Z1968⟩,⟨Z2777,(R Z5871 u56 56),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R Z7443 u64 64),(R u65 Z233 65)⟩,⟨(R u87 Z1178 87),(R (R Z4906 u76 76) u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2212 43),(R (R Z5346 u84 84) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2997 u90 90),(R Z6510 u104 104),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4188 u78 78),(R (R Z7782 u30 30) u104 104),(R Z378 u16 16)⟩,⟨(R Z1490 u30 30),(R (R (R Z5017 u56 56) u76 76) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2356 109),Z5492,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3263 u123 123),(R Z6868 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4564 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,(R (R Z5116 u78 78) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2554 113),Z5746,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7106 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R Z7338 u16 16),(R u65 Z68 65)⟩,⟨(R u87 Z1070 87),(R Z4803 u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2012,(R Z5258 u96 96),Z2012,Z2012⟩,⟨Z2815,(R Z6230 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z273,(R Z4092 u76 76),(R Z7511 u64 64),Z273⟩,⟨(R u87 Z1195 87),(R (R Z4927 u76 76) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2235 107),(R (R Z5381 u84 84) u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3134 109),(R Z6730 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z404 u104 104),Z4236,(R Z7819 u104 104),(R Z404 u104 104)⟩,⟨Z1513,(R Z5040 u76 76),Z1513,Z1513⟩,⟨(R Z2456 u64 64),(R (R Z5608 u90 90) u96 96),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3321,(R Z6919 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R Z748 u16 16),Z4627,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5144 u56 56) u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R Z5769 u96 96),Z2628,Z2628⟩,⟨Z3545,(R (R Z7182 u16 16) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7373 u16 16),Z139⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨Z2054,(R Z5281 u56 56),Z2054,Z2054⟩,⟨Z2870,(R Z6278 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z315,(R Z4132 u78 78),(R (R Z7622 u64 64) u104 104),Z315⟩,⟨(R u87 Z1237 87),(R (R Z4951 u76 76) u84 84),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 Z2299 45),(R (R Z5413 u56 56) u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3183 u30 30),(R Z6775 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z477,Z4326,Z477,Z477⟩,⟨Z1582,(R (R Z5063 u78 78) u96 96),Z1582,Z1582⟩,⟨(R u49 Z2499 49),(R Z5632 u90 90),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3375,Z6959,Z3375,Z3375⟩⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R Z4717 u56 56),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1877,(R Z5163 u78 78),Z1877,Z1877⟩,⟨(R u49 Z2687 49),Z5794,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3606,Z7234,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7294 u16 16),(R u65 Z23 65)⟩,⟨(R (R Z931 u84 84) u90 90),(R (R Z4758 u78 78) u96 96),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1944,(R (R Z5188 u56 56) u78 78),Z1944,Z1944⟩,⟨Z2762,Z5837,Z2762,Z2762⟩⟩,⟨⟨Z194,(R Z3979 u78 78),(R Z7410 u64 64),Z194⟩,⟨Z1139,Z4889,Z1139,Z1139⟩,⟨Z2178,(R (R Z5314 u84 84) u90 90),Z2178,Z2178⟩,⟨Z2952,(R Z6414 u30 30),Z2952,Z2952⟩⟩,⟨⟨Z356,(R Z4168 u78 78),(R (R Z7704 u30 30) u64 64),Z356⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5004 u76 76),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 Z2328 109),(R Z5468 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R Z6830 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z587 u16 16),Z4529,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5087 u78 78) u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2526 49),Z5726,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,(R Z7044 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7320 u16 16),(R u1 Z40 1)⟩,⟨Z996,Z4779,Z996,Z996⟩,⟨Z1986,Z5217,Z1986,Z1986⟩,⟨Z2781,(R Z6026 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z247,Z4048,(R Z7457 u30 30),Z247⟩,⟨(R u87 Z1182 87),(R (R Z4912 u76 76) u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2217 43),(R (R Z5363 u84 84) u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z6588 u30 30),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z382,(R Z4204 u90 90),(R (R (R Z7786 u30 30) u64 64) u104 104),Z382⟩,⟨Z1495,(R Z5023 u76 76),Z1495,Z1495⟩,⟨(R u109 Z2361 109),(R Z5499 u56 56),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3295 124),(R Z6872 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4574 u56 56) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,(R (R Z5120 u78 78) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R Z5753 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7141 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R (R Z7347 u16 16) u104 104),Z87⟩,⟨Z1077,Z4808,Z1077,Z1077⟩,⟨Z2020,(R Z5264 u56 56),Z2020,Z2020⟩,⟨Z2819,(R Z6238 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z285,(R Z4104 u76 76),(R (R Z7538 u30 30) u64 64),Z285⟩,⟨(R u87 Z1199 87),(R Z4931 u76 76),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2243 43),(R Z5391 u84 84),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),(R Z6748 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4248,(R Z7838 u104 104),(R u65 Z434 65)⟩,⟨Z1517,(R Z5045 u76 76),Z1517,Z1517⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5612 u90 90) u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R (R Z6926 u16 16) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z761,Z4652,Z761,Z761⟩,⟨Z1837,(R (R Z5149 u78 78) u96 96),Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R (R Z5775 u56 56) u96 96),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3553,(R Z7186 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z152,Z3868,(R (R Z7382 u16 16) u64 64),Z152⟩,⟨Z1123,(R Z4861 u96 96),Z1123,Z1123⟩,⟨Z2062,Z5287,Z2062,Z2062⟩,⟨Z2877,Z6298,Z2877,Z2877⟩⟩,⟨⟨(R Z324 u23 23),(R Z4148 u78 78),(R Z7652 u30 30),(R Z324 u23 23)⟩,⟨Z1260,(R Z4961 u76 76),Z1260,Z1260⟩,⟨(R u45 Z2310 45),(R Z5438 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3193,Z6781,Z3193,Z3193⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4336,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u91 Z1610 91),(R Z5067 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2508 113),(R Z5641 u90 90),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3384,(R Z6973 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4732,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1884 u104 104),(R Z5167 u78 78),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2712 113),Z5802,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3615,(R Z7247 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7263 u30 30),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4742 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1889 u104 104),(R Z5173 u78 78),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2720 113),(R Z5813 u56 56),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z161,Z3877,(R Z7388 u16 16),Z161⟩,⟨Z1128,(R Z4867 u96 96),Z1128,Z1128⟩,⟨(R Z2074 u56 56),(R Z5294 u56 56),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2888,(R Z6328 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z331,(R Z4155 u78 78),(R Z7657 u30 30),Z331⟩,⟨(R Z1280 u27 27),(R (R (R Z4981 u76 76) u90 90) u96 96),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 Z2315 109),Z5455,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3200,Z6794,Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4444 u90 90),Z512,Z512⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z5073 u78 78) u84 84),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2513 113),(R (R Z5648 u56 56) u90 90),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3393,(R (R Z7003 u30 30) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R (R Z7301 u16 16) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4763 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1956,(R Z5197 u84 84),Z1956,Z1956⟩,⟨Z2770,Z5855,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z211 1),Z3992,(R Z7425 u30 30),(R u1 Z211 1)⟩,⟨Z1144,Z4896,Z1144,Z1144⟩,⟨Z2201,(R Z5321 u84 84),Z2201,Z2201⟩,⟨(R u124 Z2973 124),Z6434,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z365,(R (R Z4173 u56 56) u78 78),(R (R Z7770 u30 30) u104 104),Z365⟩,⟨(R u92 (R u91 Z1391 91) 92),(R Z5010 u76 76),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R u45 Z2333 45),Z5476,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3236 u64 64),(R Z6851 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4549,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R Z5094 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z5737,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R Z7057 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R Z7327 u16 16),(R u1 Z45 1)⟩,⟨Z1008,(R (R Z4789 u84 84) u96 96),Z1008,Z1008⟩,⟨(R Z1991 u104 104),(R Z5238 u90 90),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2786,(R Z6068 u30 30),Z2786,Z2786⟩⟩,⟨⟨Z263,(R Z4064 u76 76),(R Z7477 u104 104),Z263⟩,⟨(R u87 Z1187 87),(R (R (R Z4917 u56 56) u76 76) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2224 43),(R (R Z5373 u84 84) u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z6666 u104 104),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z391,Z4224,(R Z7792 u30 30),Z391⟩,⟨Z1500,(R Z5030 u76 76),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5508,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3304,(R Z6900 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4592,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1781,(R (R Z5126 u78 78) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z5761 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R Z7173 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R (R Z7363 u16 16) u30 30),(R u65 Z115 65)⟩,⟨Z1096,(R (R Z4834 u56 56) u90 90),Z1096,Z1096⟩,⟨(R Z2044 u104 104),(R Z5271 u96 96),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u87 Z2828 87),(R Z6252 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4116 u76 76),(R Z7577 u64 64),(R Z295 u78 78)⟩,⟨Z1218,(R (R Z4937 u76 76) u84 84),Z1218,Z1218⟩,⟨(R u43 Z2251 43),(R Z5398 u84 84),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3153,(R Z6766 u16 16),Z3153,Z3153⟩⟩,⟨⟨Z455,(R (R Z4274 u84 84) u96 96),(R Z7851 u64 64),Z455⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R Z5052 u56 56) u76 76),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R Z2485 u104 104),(R Z5619 u90 90),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3351,(R (R Z6931 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z775,(R Z4680 u56 56),Z775,Z775⟩,⟨Z1858,(R (R Z5155 u78 78) u96 96),Z1858,Z1858⟩,⟨(R u124 Z2665 124),(R Z5782 u96 96),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3564,(R Z7201 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7279 u104 104),(R u1 Z12 1)⟩,⟨Z904,(R Z4749 u76 76),Z904,Z904⟩,⟨(R u109 Z1918 109),(R Z5178 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z5823,Z2734,Z2734⟩⟩,⟨⟨Z180,Z3881,(R (R Z7394 u16 16) u64 64),Z180⟩,⟨Z1132,Z4874,Z1132,Z1132⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5302,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2892 u104 104),(R Z6348 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4159 u78 78),(R Z7672 u64 64),(R u87 Z336 87)⟩,⟨Z1299,(R (R Z4985 u76 76) u90 90),Z1299,Z1299⟩,⟨(R u109 Z2321 109),(R Z5460 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3204,(R Z6805 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4454 u56 56) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5079 u78 78) u84 84),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2519 113),(R Z5711 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3418,(R Z7016 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z7305 u16 16),(R u65 Z32 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4768 u84 84),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1964,(R (R Z5204 u56 56) u84 84),Z1964,Z1964⟩,⟨Z2774,(R Z5864 u56 56),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),(R Z4012 u96 96),(R Z7433 u64 64),(R u65 Z226 65)⟩,⟨(R u87 Z1175 87),Z4903,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2205,(R Z5326 u84 84),Z2205,Z2205⟩,⟨(R u124 Z2984 124),(R Z6458 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4182 u78 78),(R Z7777 u30 30),(R Z374 u16 16)⟩,⟨Z1466,(R (R Z5014 u76 76) u96 96),Z1466,Z1466⟩,⟨(R u45 Z2337 45),Z5483,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3260 u123 123),(R Z6857 u104 104),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4557 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1755,(R (R Z5098 u56 56) u78 78),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z5742,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R (R Z7067 u16 16) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R (R Z7331 u16 16) u64 64),(R u65 Z65 65)⟩,⟨(R Z1065 u23 23),(R Z4797 u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1995 u104 104),(R (R Z5243 u56 56) u90 90),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R (R Z2810 u23 23) u56 56),Z6182,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z270,(R (R Z4082 u76 76) u96 96),(R Z7503 u30 30),Z270⟩,⟨(R u87 Z1192 87),(R Z4922 u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2230 107),(R (R Z5377 u84 84) u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3113 45),(R Z6715 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z401 u104 104),Z4231,(R Z7802 u64 64),(R Z401 u104 104)⟩,⟨Z1507,(R Z5035 u76 76),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5604 u56 56) u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3318,(R Z6916 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z738,Z4620,Z738,Z738⟩,⟨(R u107 Z1815 107),(R Z5141 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z5766 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3522,(R Z7177 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3818,(R (R Z7367 u16 16) u30 30),(R u65 Z127 65)⟩,⟨Z1102,Z4851,Z1102,Z1102⟩,⟨Z2050,(R Z5276 u96 96),Z2050,Z2050⟩,⟨Z2834,(R (R Z6260 u16 16) u30 30),Z2834,Z2834⟩⟩,⟨⟨(R Z299 u78 78),(R Z4124 u78 78),(R Z7601 u30 30),(R Z299 u78 78)⟩,⟨(R Z1227 u56 56),(R (R Z4947 u76 76) u84 84),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2273 107),(R Z5406 u84 84),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6772 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z471,(R (R Z4300 u56 56) u84 84),Z471,Z471⟩,⟨Z1572,(R Z5058 u78 78),Z1572,Z1572⟩,⟨(R u49 Z2492 49),(R Z5626 u90 90),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z6942,Z3359,Z3359⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4704,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1866,(R Z5159 u78 78),Z1866,Z1866⟩,⟨(R Z2677 u84 84),Z5790,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3589,(R Z7226 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z7289 u64 64),(R u65 Z20 65)⟩,⟨Z908,(R Z4753 u78 78),Z908,Z908⟩,⟨(R u109 Z1931 109),(R (R Z5183 u56 56) u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2757 u56 56),(R Z5828 u56 56),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3898 u76 76),(R Z7402 u30 30),(R (R Z191 u76 76) u84 84)⟩,⟨Z1136,Z4881,Z1136,Z1136⟩,⟨Z2175,(R Z5308 u56 56),Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z6384,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z348,(R Z4165 u78 78),(R Z7687 u64 64),Z348⟩,⟨Z1317,(R (R Z4990 u76 76) u90 90),Z1317,Z1317⟩,⟨(R u109 Z2325 109),(R Z5465 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,(R Z6823 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4520,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5083 u78 78) u84 84),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5716 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3437,(R Z7033 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R (R Z7311 u16 16) u30 30),(R u1 Z37 1)⟩,⟨Z992,(R Z4774 u96 96),Z992,Z992⟩,⟨Z1975,Z5211,Z1975,Z1975⟩,⟨Z2778,Z5978,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),Z4032,(R Z7454 u30 30),(R u65 Z237 65)⟩,⟨(R u87 Z1179 87),(R (R (R Z4908 u76 76) u78 78) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2213 43),(R (R (R Z5348 u56 56) u84 84) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3011 43),(R Z6532 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4192 u84 84),(R (R Z7783 u30 30) u104 104),(R Z379 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z5019 u76 76) u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2357 109),Z5494,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3291 124),(R Z6869 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4568 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,(R (R (R Z5117 u78 78) u90 90) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R Z5748 u56 56),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R Z7109 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R Z7339 u16 16),(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),Z4805,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2015,Z5261,Z2015,Z2015⟩,⟨Z2816,(R Z6232 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z276,(R Z4096 u76 76),(R (R Z7533 u30 30) u104 104),Z276⟩,⟨(R u87 Z1196 87),(R Z4928 u76 76),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2239 107),(R Z5384 u84 84),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3137 109),(R Z6732 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4238 u56 56),(R (R Z7822 u64 64) u104 104),(R Z405 u104 104)⟩,⟨Z1514,(R Z5041 u76 76),Z1514,Z1514⟩,⟨(R Z2457 u16 16),(R (R Z5609 u90 90) u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3322,(R Z6920 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R Z749 u16 16),(R Z4636 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5146 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z5770 u56 56) u96 96),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3546,(R Z7183 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R Z7376 u16 16) u64 64),Z141⟩,⟨Z1111,Z4858,Z1111,Z1111⟩,⟨Z2056,Z5283,Z2056,Z2056⟩,⟨Z2871,(R Z6288 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z318,(R (R Z4138 u78 78) u90 90),(R Z7626 u64 64),Z318⟩,⟨Z1243,(R (R Z4953 u76 76) u90 90),Z1243,Z1243⟩,⟨(R u45 Z2300 45),(R (R Z5414 u56 56) u84 84),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6777 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z478,Z4328,Z478,Z478⟩,⟨Z1588,(R Z5064 u78 78),Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R (R Z5634 u56 56) u90 90),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,(R Z6962 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z4718 u56 56),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1878,(R Z5164 u78 78),Z1878,Z1878⟩,⟨(R u49 Z2688 49),Z5795,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3609,(R Z7237 u64 64),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7295 u16 16),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z4759 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1949,(R (R Z5189 u56 56) u78 78),Z1949,Z1949⟩,⟨Z2763,Z5838,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z195 1),(R Z3980 u78 78),Z7411,(R u1 Z195 1)⟩,⟨Z1140,(R Z4890 u56 56),Z1140,Z1140⟩,⟨Z2180,(R Z5316 u84 84),Z2180,Z2180⟩,⟨Z2953,(R Z6416 u30 30),Z2953,Z2953⟩⟩,⟨⟨Z357,(R Z4169 u78 78),(R Z7721 u104 104),Z357⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5005 u76 76),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2329,(R (R Z5469 u56 56) u96 96),Z2329,Z2329⟩,⟨Z3226,(R Z6833 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4531,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5089 u78 78) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),Z5727,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,(R Z7052 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7321 u16 16),(R u1 Z41 1)⟩,⟨Z999,(R Z4780 u56 56),Z999,Z999⟩,⟨Z1987,(R Z5218 u56 56),Z1987,Z1987⟩,⟨Z2782,Z6034,Z2782,Z2782⟩⟩,⟨⟨Z256,(R (R Z4052 u76 76) u78 78),(R Z7459 u30 30),Z256⟩,⟨(R u87 Z1183 87),(R (R Z4913 u76 76) u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2218 43),(R Z5367 u84 84),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z6597 u30 30) u64 64),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z384,Z4212,(R Z7787 u30 30),Z384⟩,⟨Z1496,(R Z5024 u76 76),Z1496,Z1496⟩,⟨(R u109 Z2363 109),Z5501,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3296 124),(R (R Z6873 u64 64) u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4576 u56 56) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1775,(R (R Z5121 u78 78) u90 90),Z1775,Z1775⟩,⟨Z2574,(R Z5754 u96 96),Z2574,Z2574⟩,⟨Z3500,(R Z7143 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3795,(R Z7350 u16 16),Z88⟩,⟨(R u87 Z1082 87),(R Z4809 u56 56),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2021,Z5266,Z2021,Z2021⟩,⟨(R u87 Z2820 87),(R Z6242 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z286,(R (R Z4105 u56 56) u76 76),(R Z7552 u104 104),Z286⟩,⟨Z1201,(R Z4932 u76 76),Z1201,Z1201⟩,⟨(R u43 Z2244 43),(R Z5392 u84 84),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),(R Z6755 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z437 65),Z4252,(R (R Z7839 u64 64) u104 104),(R u65 Z437 65)⟩,⟨Z1518,(R Z5046 u76 76),Z1518,Z1518⟩,⟨Z2477,(R (R (R Z5613 u56 56) u90 90) u96 96),Z2477,Z2477⟩,⟨Z3326,(R Z6927 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z764,Z4656,Z764,Z764⟩,⟨Z1849,(R (R Z5150 u78 78) u96 96),Z1849,Z1849⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5777 u96 96),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3555,(R (R Z7187 u16 16) u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z156,Z3873,(R (R Z7383 u16 16) u104 104),Z156⟩,⟨Z1124,(R Z4862 u96 96),Z1124,Z1124⟩,⟨Z2064,(R Z5288 u56 56),Z2064,Z2064⟩,⟨Z2879,Z6304,Z2879,Z2879⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4150 u78 78) u96 96),(R Z7653 u30 30),(R Z325 u23 23)⟩,⟨(R Z1275 u27 27),(R (R Z4962 u56 56) u76 76),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u45 Z2311 45),(R (R Z5439 u56 56) u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3195,(R Z6784 u30 30),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4356 u56 56),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1611 91),(R Z5068 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2509 113),(R Z5642 u90 90),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,Z6978,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4733 u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1885 u104 104),(R (R Z5168 u56 56) u78 78),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2713 113),Z5806,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3616,(R Z7257 u30 30),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R (R Z7264 u30 30) u64 64),(R u1 Z7 1)⟩,⟨Z883,(R Z4745 u76 76),Z883,Z883⟩,⟨Z1890,(R (R Z5174 u56 56) u78 78),Z1890,Z1890⟩,⟨(R u113 Z2725 113),Z5816,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z163,Z3878,(R (R Z7391 u16 16) u64 64),Z163⟩,⟨Z1129,Z4868,Z1129,Z1129⟩,⟨(R Z2075 u56 56),Z5298,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R Z2889 u104 104),Z6330,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4156 u78 78),(R Z7658 u30 30),(R u87 Z332 87)⟩,⟨(R u91 Z1292 91),(R (R Z4982 u76 76) u90 90),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 Z2316 109),Z5456,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,(R Z6797 u30 30),Z3201,Z3201⟩⟩,⟨⟨(R u43 Z516 43),(R Z4446 u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R (R Z5075 u78 78) u84 84) u90 90),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2515 113),(R (R Z5649 u56 56) u90 90),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,(R Z7004 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7302 u16 16),(R u65 Z29 65)⟩,⟨(R Z959 u23 23),(R (R Z4764 u56 56) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1958,(R (R Z5198 u84 84) u96 96),Z1958,Z1958⟩,⟨Z2771,Z5856,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z213 1),(R Z4000 u90 90),(R Z7428 u104 104),(R u1 Z213 1)⟩,⟨Z1145,Z4897,Z1145,Z1145⟩,⟨Z2202,(R Z5322 u84 84),Z2202,Z2202⟩,⟨(R u124 Z2975 124),Z6438,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z366,(R (R Z4174 u56 56) u78 78),(R Z7772 u30 30),Z366⟩,⟨(R u92 (R u91 Z1392 91) 92),(R Z5011 u76 76),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨(R u45 Z2334 45),(R Z5477 u56 56),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R Z6852 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u45 Z625 45),Z4551,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1743,(R Z5095 u78 78),Z1743,Z1743⟩,⟨(R u49 Z2532 49),Z5738,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R (R Z7059 u16 16) u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R Z7328 u16 16),(R u65 Z62 65)⟩,⟨Z1042,(R Z4792 u84 84),Z1042,Z1042⟩,⟨(R Z1992 u104 104),(R Z5239 u90 90),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2787,Z6118,Z2787,Z2787⟩⟩,⟨⟨Z267,(R (R Z4072 u76 76) u90 90),(R (R Z7478 u64 64) u104 104),Z267⟩,⟨(R u87 Z1189 87),(R (R Z4919 u76 76) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2226 107),(R (R Z5374 u84 84) u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z6672 u64 64) u104 104),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z393,Z4228,(R (R Z7793 u30 30) u64 64),Z393⟩,⟨Z1501,(R Z5031 u76 76),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5598 u90 90) u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3307 124),(R Z6901 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z696 u30 30),Z4596,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1782,(R (R Z5138 u78 78) u96 96),Z1782,Z1782⟩,⟨(R u113 Z2604 113),(R Z5762 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3517,(R Z7174 u16 16),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R (R (R Z7364 u16 16) u30 30) u104 104),(R u65 Z116 65)⟩,⟨Z1098,(R Z4836 u90 90),Z1098,Z1098⟩,⟨(R Z2046 u104 104),(R Z5272 u96 96),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u87 Z2829 87),(R (R Z6257 u16 16) u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z296,(R Z4118 u76 76),(R Z7587 u64 64),Z296⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (R Z4939 u76 76) u84 84) u90 90),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2269 107),(R (R Z5399 u56 56) u84 84),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3158,(R Z6767 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z459,(R (R Z4276 u84 84) u96 96),Z459,Z459⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5053 u56 56) u76 76),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R Z2486 u104 104),(R (R Z5621 u56 56) u90 90),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3352,Z6933,Z3352,Z3352⟩⟩,⟨⟨Z776,Z4688,Z776,Z776⟩,⟨Z1859,(R (R Z5156 u78 78) u96 96),Z1859,Z1859⟩,⟨Z2666,(R (R Z5784 u56 56) u96 96),Z2666,Z2666⟩,⟨Z3566,Z7210,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z7281 u104 104),(R u1 Z16 1)⟩,⟨Z905,(R Z4750 u76 76),Z905,Z905⟩,⟨(R u109 Z1924 109),(R (R Z5179 u56 56) u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2743,(R Z5824 u56 56),Z2743,Z2743⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3882,(R (R Z7396 u16 16) u64 64),(R (R Z188 u76 76) u84 84)⟩,⟨Z1133,Z4875,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5303 u56 56),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),Z6350,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4160 u78 78),(R Z7673 u104 104),(R u87 Z340 87)⟩,⟨(R Z1305 u90 90),(R (R Z4986 u76 76) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2322 109),Z5462,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R Z6809 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4456 u56 56) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5080 u78 78) u84 84),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2520 113),(R Z5712 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3432,(R Z7021 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R (R Z7306 u16 16) u64 64),(R u65 Z34 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4769,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1965,(R Z5206 u84 84),Z1965,Z1965⟩,⟨Z2775,(R Z5865 u56 56),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R Z7435 u30 30),(R u65 Z227 65)⟩,⟨(R u87 Z1176 87),(R (R Z4904 u76 76) u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2206,(R (R (R Z5342 u84 84) u90 90) u96 96),Z2206,Z2206⟩,⟨(R u124 Z2986 124),(R Z6460 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4184 u78 78),(R Z7778 u30 30),(R Z375 u16 16)⟩,⟨Z1477,(R (R Z5015 u76 76) u96 96),Z1477,Z1477⟩,⟨(R u45 Z2338 45),(R Z5484 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3261,(R Z6862 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u45 Z633 45),(R Z4559 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1756,(R Z5100 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z5743 u56 56),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z7073 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R (R Z7334 u16 16) u30 30),(R u65 Z66 65)⟩,⟨Z1067,(R Z4798 u84 84),Z1067,Z1067⟩,⟨Z1996,(R Z5245 u90 90),Z1996,Z1996⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6210 u104 104),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z271,(R (R Z4084 u76 76) u96 96),(R Z7506 u104 104),Z271⟩,⟨(R u87 Z1193 87),(R (R Z4924 u76 76) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),(R (R (R Z5378 u56 56) u84 84) u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3115 45),(R Z6722 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z402 u104 104),Z4232,(R (R Z7807 u64 64) u104 104),(R Z402 u104 104)⟩,⟨Z1509,(R Z5036 u76 76),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5606 u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3319,(R Z6917 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),Z4624,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5142 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z5767 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R (R Z7179 u16 16) u30 30),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R (R Z7368 u16 16) u30 30),(R u65 Z128 65)⟩,⟨Z1105,Z4853,Z1105,Z1105⟩,⟨Z2051,Z5279,Z2051,Z2051⟩,⟨Z2867,(R (R Z6269 u16 16) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z300,(R (R Z4126 u78 78) u84 84),(R (R Z7604 u30 30) u64 64),Z300⟩,⟨(R u87 Z1230 87),(R (R (R Z4948 u56 56) u76 76) u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5407 u84 84),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z6773 u16 16) u104 104),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z472,(R Z4308 u84 84),Z472,Z472⟩,⟨Z1575,(R (R Z5060 u78 78) u90 90),Z1575,Z1575⟩,⟨(R u49 Z2493 49),(R (R Z5628 u56 56) u90 90),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3372,(R Z6945 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z4708,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1867,(R Z5160 u78 78),Z1867,Z1867⟩,⟨Z2681,Z5791,Z2681,Z2681⟩,⟨Z3591,(R Z7229 u30 30),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7292 u64 64),(R u65 Z21 65)⟩,⟨Z928,(R (R Z4755 u78 78) u90 90),Z928,Z928⟩,⟨Z1939,(R Z5185 u78 78),Z1939,Z1939⟩,⟨Z2759,Z5830,Z2759,Z2759⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3910 u84 84),(R Z7405 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1137,Z4882,Z1137,Z1137⟩,⟨Z2176,(R Z5309 u56 56),Z2176,Z2176⟩,⟨(R Z2942 u123 123),Z6402,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z353,(R Z4166 u78 78),(R Z7701 u30 30),Z353⟩,⟨Z1327,(R (R Z5002 u76 76) u96 96),Z1327,Z1327⟩,⟨(R u109 Z2326 109),(R Z5466 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z6824,Z3209,Z3209⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4524,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1678,(R (R (R Z5084 u56 56) u78 78) u84 84),Z1678,Z1678⟩,⟨(R u49 Z2524 49),Z5720,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R Z7036 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R (R Z7314 u16 16) u104 104),(R u1 Z38 1)⟩,⟨Z993,Z4776,Z993,Z993⟩,⟨Z1976,(R Z5212 u96 96),Z1976,Z1976⟩,⟨Z2779,(R Z6006 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),(R Z4036 u56 56),(R (R Z7455 u30 30) u104 104),(R u65 Z239 65)⟩,⟨(R u87 Z1180 87),(R (R Z4910 u76 76) u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2214 43),(R (R Z5350 u84 84) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3016 43),(R Z6569 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z380,Z4196,(R (R Z7784 u30 30) u104 104),Z380⟩,⟨Z1493,(R (R Z5020 u76 76) u96 96),Z1493,Z1493⟩,⟨(R u109 Z2358 109),(R Z5495 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3292,(R Z6870 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u109 Z660 109),(R Z4570 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1771,(R (R Z5118 u78 78) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2556 113),(R Z5749 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7117 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R (R Z7342 u16 16) u64 64),(R u65 Z70 65)⟩,⟨(R u87 Z1072 87),Z4806,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,Z5262,Z2017,Z2017⟩,⟨(R u87 Z2817 87),(R Z6234 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z277,(R Z4098 u76 76),(R Z7534 u30 30),Z277⟩,⟨(R u87 Z1197 87),(R Z4929 u76 76),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z5386 u56 56) u84 84),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u109 Z3139 109),(R Z6739 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z406,(R Z4240 u56 56),(R Z7829 u64 64),Z406⟩,⟨Z1515,(R Z5042 u76 76),Z1515,Z1515⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5610 u90 90) u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3323,(R (R Z6923 u16 16) u30 30),Z3323,Z3323⟩⟩,⟨⟨Z752,Z4644,Z752,Z752⟩,⟨(R u107 Z1830 107),(R Z5147 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z5772 u96 96),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3547,(R Z7184 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z146,Z3861,(R (R Z7377 u16 16) u104 104),Z146⟩,⟨Z1114,(R Z4859 u96 96),Z1114,Z1114⟩,⟨Z2058,Z5284,Z2058,Z2058⟩,⟨Z2873,(R (R Z6292 u16 16) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4140 u78 78) u90 90),(R Z7629 u64 64),(R Z321 u23 23)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z4955 u76 76),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u45 Z2301 45),(R (R Z5433 u90 90) u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3186,(R (R Z6778 u16 16) u64 64),Z3186,Z3186⟩⟩,⟨⟨Z483,(R Z4330 u96 96),Z483,Z483⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5065 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2506 113),(R Z5638 u90 90),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3380,Z6967,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4719 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R Z5165 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z5796,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3613,(R Z7239 u30 30),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7296 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z933 u84 84) u90 90),(R Z4760 u78 78),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1950,(R Z5192 u78 78),Z1950,Z1950⟩,⟨Z2764,(R Z5843 u56 56),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z200 1),Z3981,(R Z7414 u30 30),(R u1 Z200 1)⟩,⟨Z1141,Z4892,Z1141,Z1141⟩,⟨Z2196,(R (R Z5317 u84 84) u96 96),Z2196,Z2196⟩,⟨Z2963,Z6422,Z2963,Z2963⟩⟩,⟨⟨Z359,(R Z4170 u78 78),(R (R Z7722 u64 64) u104 104),Z359⟩,⟨(R u92 (R u91 Z1387 91) 92),(R Z5006 u76 76),(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R u45 Z2330 45),(R Z5471 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3232 u64 64),(R Z6848 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4532,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5091 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R Z5728 u56 56),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,(R Z7053 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R (R Z7323 u16 16) u30 30),(R u1 Z42 1)⟩,⟨Z1001,Z4782,Z1001,Z1001⟩,⟨Z1988,Z5220,Z1988,Z1988⟩,⟨Z2783,(R Z6037 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z258,(R Z4054 u76 76),(R (R Z7460 u30 30) u64 64),Z258⟩,⟨(R u87 Z1184 87),(R (R Z4914 u76 76) u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2221 43),(R Z5368 u84 84),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R Z6598 u30 30) u64 64),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z385,(R Z4214 u96 96),(R Z7789 u30 30),Z385⟩,⟨Z1497,(R (R Z5025 u56 56) u76 76),Z1497,Z1497⟩,⟨(R Z2381 u78 78),Z5502,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3298,(R Z6883 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4582 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1778,(R (R Z5122 u78 78) u90 90),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z5756 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R (R Z7144 u30 30) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R Z7351 u16 16),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),Z4811,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2038,Z5267,Z2038,Z2038⟩,⟨Z2821,(R Z6244 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z289,(R (R Z4106 u56 56) u76 76),(R (R Z7556 u64 64) u104 104),Z289⟩,⟨Z1212,(R (R Z4933 u56 56) u76 76),Z1212,Z1212⟩,⟨(R u43 Z2246 43),(R (R Z5393 u56 56) u84 84),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3147 109),(R Z6758 u104 104),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u84 84),(R (R Z7841 u64 64) u104 104),(R u65 Z440 65)⟩,⟨Z1554,(R (R Z5047 u56 56) u76 76),Z1554,Z1554⟩,⟨(R Z2482 u104 104),(R (R Z5615 u90 90) u96 96),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3327,(R Z6928 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z772,Z4668,Z772,Z772⟩,⟨Z1850,(R (R Z5151 u78 78) u96 96),Z1850,Z1850⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z5778 u96 96),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3557,(R Z7193 u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z158,Z3874,(R (R Z7384 u16 16) u104 104),Z158⟩,⟨Z1125,(R Z4863 u96 96),Z1125,Z1125⟩,⟨Z2067,Z5290,Z2067,Z2067⟩,⟨Z2881,(R Z6314 u30 30),Z2881,Z2881⟩⟩,⟨⟨Z328,(R (R Z4152 u78 78) u96 96),(R (R Z7654 u30 30) u104 104),Z328⟩,⟨(R Z1276 u27 27),(R Z4964 u76 76),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u45 Z2312 45),(R Z5441 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3197,(R Z6787 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4368,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u87 Z1612 87),(R (R Z5069 u56 56) u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2510 113),(R (R Z5643 u56 56) u90 90),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3388,(R Z6981 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1886 u104 104),(R Z5170 u78 78),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2714 113),(R Z5807 u56 56),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3617,(R (R Z7259 u30 30) u104 104),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39256 ok39256)
