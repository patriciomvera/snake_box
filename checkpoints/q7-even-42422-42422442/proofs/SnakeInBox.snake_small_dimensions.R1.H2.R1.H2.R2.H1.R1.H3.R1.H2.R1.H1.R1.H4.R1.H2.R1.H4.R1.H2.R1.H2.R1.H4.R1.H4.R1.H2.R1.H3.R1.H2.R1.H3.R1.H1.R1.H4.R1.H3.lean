import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s35905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 6936714443421567451156) (lf 57349)) (node (lf 59926672416805) (lf 94560953106448) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 1144026463994478632) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1004399483054063624) (lf 16577781927) (lf 16577781927))) (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 7010609514903689986084) (lf 79790579942186610048679940)) (node (lf 62125695639569) (lf 116556554731536) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858300559) (lf 8855392013067104190508) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541540430) (lf 950367284923760682) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1220629) (lf 139648916504600) (lf 8707664940288851722288) (lf 1220629)) (node (lf 135801968418983) (lf 109957605818392) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 900819987475267638) (lf 974871) (lf 974871)) (node (lf 66528305913909) (lf 6936714436824497684488) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88255274378863047984037892) (lf 1116994973108994106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1432213954964701214) (lf 102262903357470) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 778319) (lf 9150512912042392404040) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 9002749775282748817420) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3424565) (lf 6936777493816350752788) (lf 1335431)) (node (lf 130304812884139) (lf 1080958476085461008) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443753096) (lf 1144050653250650152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 1004399483322499084) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403029131) (lf 3342701) (lf 6936768496512700645414) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 6442696728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192783) (lf 927841584031383604) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1062972119417978928) (lf 1974385) (lf 1974385))) (node (node (lf 10330428896601853558792) (lf 112163272884264) (lf 8707800048277673082928) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 116556554731544) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798002143725928598) (lf 1080963973644025910) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130803) (lf 7674638242969750470664) (lf 16712130803) (lf 16712130803))) (node (node (lf 15503646887) (lf 954876383787122766) (lf 15503646887) (lf 15503646887)) (node (lf 1564849) (lf 139646433230878) (lf 1564849) (lf 1564849)) (node (lf 1892581) (lf 954875277631717452) (lf 1892581) (lf 1892581)) (node (lf 8389599329) (lf 6936768482219049484300) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 6936723459416915230756) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 100062001020944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 819749696624312364) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 950352990869733412) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758734477) (lf 3219847) (lf 6567833617236861780010) (lf 13758734477)) (node (lf 29140480991253) (lf 819749693805658136) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595529) (lf 1144024264971190324) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 1044957721713770556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684845205) (lf 1116999921515298860) (lf 8707800049377184710706) (lf 12684845205)) (node (lf 103916399648923) (lf 131948911853598) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 918836585008037946) (lf 761883) (lf 761883)) (node (lf 8121032761) (lf 8707709954294892953608) (lf 8121032761) (lf 8121032761))) (node (node (lf 31338833158153) (lf 13087244384) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840344261) (lf 1116987273641295912) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9371900865823608832078) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 9002839847275296391180) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 7010555471708161441828) (lf 4765048839)) (node (lf 16040583339) (lf 109959484866576) (lf 16040583339) (lf 16040583339)) (node (lf 130306960629901) (lf 7822320301741961707564) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823917) (lf 1062972118612672548) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175837705) (lf 13087244304) (lf 9002839863767970807850) (lf 26939175837705)) (node (lf 31339772796967) (lf 8321925144) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 116556554731572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 8559919828922833928200) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777367054) (lf 927848737836482614) (lf 8707718990081450033212) (lf 10551960982613777367054)) (node (lf 68723570860085) (lf 109955995041822) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728667) (lf 102262903668794) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 6272559594774731063308) (lf 8523849851) (lf 8523849851))) (node (node (lf 15772115115) (lf 6442647568) (lf 15772115115) (lf 15772115115)) (node (lf 15503843527) (lf 102261024309288) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 1117009264142909524) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 6936768483318561112078) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3244331) (lf 6494019607249497178132) (lf 90119)) (node (lf 33538124849165) (lf 131948911853584) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 1144027563506122792) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820872) (lf 855758701561626632) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79791760605869320014209028) (lf 3162467) (lf 8707709969688055742500) (lf 79791760605869320014209028)) (node (lf 1369155862660481040) (lf 8322285584) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8191291231262545068174) (lf 1080958476085887020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 1071972721200316458) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645284720644) (lf 13087014942) (lf 9002839867066505691184) (lf 10182981059645284720644)) (node (lf 9076626847213796245654) (lf 1144024264971190296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 8855355989767643299894) (lf 1777863) (lf 1777863)) (node (lf 136905641320661) (lf 9002749773083725561864) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 94569074278532) (lf 1144021520219095098) (lf 94569074278532) (lf 94569074278532)) (node (lf 1564855) (lf 1080976068271767582) (lf 1564855) (lf 1564855)) (node (lf 2089183) (lf 954873080487510088) (lf 2089183) (lf 2089183)) (node (lf 1148555360443678942) (lf 8560036924712169029644) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597579) (lf 3506487) (lf 8707691946493453205524) (lf 1597579)) (node (lf 130304007577765) (lf 102258474123280) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 900814488306352172) (lf 13893214411) (lf 13893214411)) (node (lf 1117024664621465800) (lf 950352989393338382) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476885643) (lf 3260783) (lf 6936804525309719674918) (lf 11476885643)) (node (lf 837769598262853778) (lf 139646432690200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 1144014369366392884) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 950362887816708152) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560971784) (lf 136352529055784) (lf 9003074054247129382960) (lf 10330573028832560971784)) (node (lf 16711622839) (lf 8322285592) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 9150666024534118629430) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 7674647250169005228040) (lf 17114783987) (lf 17114783987))) (node (node (lf 31338833174565) (lf 1117005968225271886) (lf 31338833174565) (lf 31338833174565)) (node (lf 1515697) (lf 136347764326430) (lf 1515697) (lf 1515697)) (node (lf 1876131) (lf 1080976068271931468) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 8560081960708442816524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 6494019616045590200356) (lf 13221568645)) (node (lf 11879669903) (lf 954865381221548048) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323595) (lf 9371765739143089799212) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 950357388916310052) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 3359103) (lf 7231916403891613597738) (lf 17043571204103)) (node (lf 33538930286613) (lf 954857684640038936) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823360118984) (lf 1080976068271767604) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107185) (lf 1062972120223285308) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1810581) (lf 1144021519279570988) (lf 7231970454783723536440) (lf 1810581)) (node (lf 105015911276715) (lf 94561490010142) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 9371864826031473524794) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 8707718961494147710984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57728186064937) (lf 1144046259834699888) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377247941) (lf 109955995041832) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 9150666037728258162766) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 8560136003903971360780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 9002803831672416895012) (lf 13355786375)) (node (lf 16040386703) (lf 1080976068271767568) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132620) (lf 900814491796176940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218402152620) (lf 1004399485067329574) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10035389073414974177288) (lf 94568939094040) (lf 8560136020396645777450) (lf 10035389073414974177288)) (node (lf 65425170161703) (lf 1116992771199516696) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 139646433230900) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 7674485120582419595272) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 1080971125167358006) (lf 8707746011679214305340) (lf 352291)) (node (lf 11658900734477227950124) (lf 6442876958) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9224371956932425629850) (lf 9372026955618059157562) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 6936642381429482881036) (lf 17114816747) (lf 17114816747))) (node (node (lf 26941055131685) (lf 139646432641040) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1144016568389681192) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 131949717749856) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 8707691943194918322190) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 8707628896098669903892) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 94561490010128) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 131948912312360) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205353373736) (lf 1004417075240370184) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 109960357789828) (lf 3211625) (lf 8560226089090658467876) (lf 109960357789828)) (node (lf 16174686381) (lf 1144046255204073488) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 9150666019036560490540) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 846773492539424816) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 13087244318) (lf 8560136023695180660784) (lf 1237015)) (node (lf 31339772813337) (lf 112158508154904) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023635) (lf 927841585239539766) (lf 2023635) (lf 2023635)) (node (lf 136355885498580) (lf 8560036922513145774088) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1026915284114751620) (lf 1144024267454660680) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 140200551866551) (lf 1080977167783411742) (lf 140200551866551) (lf 140200551866551)) (node (lf 876645) (lf 9150666034429723279432) (lf 876645) (lf 876645)) (node (lf 9408965512754617893054) (lf 6936741460621285212172) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3391803) (lf 7674692292762348781588) (lf 872488965)) (node (lf 103915460010125) (lf 116553870114832) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 1080958476085526572) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 950349691261059092) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 7010609516003201613862) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 102258474024984) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418129) (lf 102261024309300) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210993) (lf 1044957721445335096) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269899) (lf 918828887084204067) (lf 9002839868166017318962) (lf 1269899)) (node (lf 34638710399019) (lf 1144046255204073496) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 9372062982216054931510) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968363702) (lf 7674674271766769500168) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 26940786663433) (lf 1144027568137027662) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 819749693805658152) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1080976069077368908) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 6936777489418304241676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 7010528450110397169700) (lf 11074183301)) (node (lf 16040468647) (lf 102262903357456) (lf 16040468647) (lf 16040468647)) (node (lf 130305886871693) (lf 7822257251347178405932) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 846766895469658148) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892706439) (lf 3539327) (lf 9002803834970951778346) (lf 13892706439)) (node (lf 64325255864341) (lf 94566321848344) (lf 64325255864341) (lf 64325255864341)) (node (lf 696403) (lf 113256140750900) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 1099005866588143720) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684796045) (lf 113260637044788) (lf 8781496956978144444472) (lf 12684796045)) (node (lf 138001260109995) (lf 927836086473162782) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 927843786141843514) (lf 1810635) (lf 1810635)) (node (lf 136904835801273) (lf 8781587002582412951560) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10994520700901422022666) (lf 1144050657881211000) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8412634141899923931268) (lf 131948911951912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 9372062995410194464846) (lf 7852564549) (lf 7852564549)) (node (lf 3227925) (lf 9003056020057410568204) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 9002812838871671652388) (lf 11208417415)) (node (lf 1071953479747289230) (lf 113256140750864) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523139655) (lf 918828890305691692) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080994217999302828) (lf 1044957720237375526) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1204243) (lf 109964249595928) (lf 8707718980185845383210) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 954865381221548056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 136347764326452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880243) (lf 7010429355525432049672) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 1144014371850010678) (lf 8707800054874742849596) (lf 1400995)) (node (lf 12685107373) (lf 139646432870430) (lf 12685107373) (lf 12685107373)) (node (lf 8389402717) (lf 7600977402648716738632) (lf 8389402717) (lf 8389402717)) (node (lf 1144052310303654074) (lf 6493992581253686394892) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 33538124898341) (lf 100059182252048) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 1117002666804314152) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 139646433460320) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 8707709957593427836942) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 6936768486617095995412) (lf 1335429)) (node (lf 103915460059301) (lf 918828887084204048) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 1117024657037197352) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 1004392886252634124) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3178861) (lf 9003074047650059616292) (lf 1006739467)) (node (lf 32439284441139) (lf 2684600344) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523155985) (lf 9372062976718496792620) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 1004407182319927344) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159251) (lf 107213926793256) (lf 8707718983484380266544) (lf 12282159251)) (node (lf 66524279136281) (lf 113258019799064) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 9371873831031705026614) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 7674611221371986198536) (lf 2023543) (lf 2023543))) (node (node (lf 10847144904496058220550) (lf 1117004868713644108) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819341489) (lf 1144030862041055262) (lf 12819341489) (lf 12819341489)) (node (lf 876647) (lf 9372062992111659581512) (lf 876647) (lf 876647)) (node (lf 8523817073) (lf 8707628891700623392780) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 2483134469) (lf 3162431) (lf 9003074038853966594068) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 8321925136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 6863008545114027376684) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 950362885400789012) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988683) (lf 3252619) (lf 8707709970787567370278) (lf 11610988683)) (node (lf 64325255864371) (lf 131948911853592) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192721) (lf 1144016568389681204) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 950367286131720252) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269909) (lf 107213927219244) (lf 9002857882564526833714) (lf 1269909)) (node (lf 94905178124558541550600218) (lf 94560953106462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 9150485882748046737466) (lf 16711885013) (lf 16711885013)) (node (lf 8121131113) (lf 7010609499510527197192) (lf 8121131113) (lf 8121131113))) (node (node (lf 57727112241161) (lf 131952334995552) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 927836086473162792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1144026463994871884) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7231952416195958210572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3539277) (lf 9002776810074652622884) (lf 1105927)) (node (lf 12819194023) (lf 954873077803057168) (lf 12819194023) (lf 12819194023)) (node (lf 121510062301325) (lf 837764097012875308) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016824868412175078228012) (lf 1004407181514620964) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44531361898509) (lf 13087014928) (lf 6936804527508742930474) (lf 44531361898509)) (node (lf 64324987297813) (lf 109955995041816) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 1144027563506122804) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 6493884492663606050824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 990895282450497676) (lf 136350381572148) (lf 8781713129760258621496) (lf 990895282450497676)) (node (lf 9224227824150619963546) (lf 1116987273641295902) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056415) (lf 954865383906115642) (lf 2056415) (lf 2056415)) (node (lf 9187586568371679461560) (lf 6936615359831718608908) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10994736881380117200906) (lf 109955994812432) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198343) (lf 100062001020968) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1144030862041153620) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 6936714440123032567822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 7674674287159932289060) (lf 22541666230281)) (node (lf 1450033) (lf 1144027563506122768) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 8855364991469339918380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361578709332567834702) (lf 950360687853895722) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013707411) (lf 131954482479128) (lf 9003074050948594499626) (lf 12013707411)) (node (lf 135802102669491) (lf 102262903357464) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 8855274924974350483510) (lf 729111) (lf 729111)) (node (lf 68727329415221) (lf 6272631650169745866760) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 55528894308389) (lf 102265520914490) (lf 8781695117560772362300) (lf 55528894308389)) (node (lf 69823216705591) (lf 1144014369366392862) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 9150503904843137646664) (lf 14832804045) (lf 14832804045)) (node (lf 8389500989) (lf 7010501415318493364236) (lf 8389500989) (lf 8389500989))) (node (node (lf 59927477723179) (lf 116553869934608) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 112156629106728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1144050653250683000) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 6272631656766815633428) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 8707601874500905631764) (lf 90117)) (node (lf 33538393350157) (lf 112155286634512) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455614601) (lf 1080977167783411752) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1004403881100640264) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 7231970443788607258660) (lf 79791760605864921497911300)) (node (lf 1369121227708629008) (lf 1144030862041055248) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 131405666967695) (lf 9150539918246993887276) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 950373881993625642) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 139651063988248) (lf 9002812845468741419056) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 1080973869248479256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 900819989354315830) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329169461) (lf 7674584199774221926408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414891845003001860) (lf 1116999922454822970) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 1144016568389681182) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 927851482723237960) (lf 1040479) (lf 1040479)) (node (lf 8523735103) (lf 6494001588452941152268) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1597575) (lf 3359031) (lf 8707664924895688933396) (lf 1597575)) (node (lf 130303739125901) (lf 1116987273641295888) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 139646433460264) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 1004403881369075724) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476770955) (lf 3162479) (lf 7010555472807673069606) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 131948911771672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412305) (lf 100062001020980) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 950360688390766642) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573011789929414664) (lf 113262784528424) (lf 8707908134668730171440) (lf 10330573011789929414664)) (node (lf 11511025036863824265240) (lf 1144030862041055256) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777753) (lf 1116992771199860790) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 8560081958509419560968) (lf 17114800375) (lf 17114800375))) (node (node (lf 15503515783) (lf 113262784675918) (lf 15503515783) (lf 15503515783)) (node (lf 12685090993) (lf 1117024657037197342) (lf 12685090993) (lf 12685090993)) (node (lf 1925349) (lf 9150539935839179931724) (lf 1925349) (lf 1925349)) (node (lf 8389533793) (lf 7010555458514021908492) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 7674593222366639472676) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 1080963973643681808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 8855256905078282829868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 1004396186398179364) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891447050372) (lf 3391869) (lf 6789194546121779052586) (lf 918828891447050372)) (node (lf 64324987412517) (lf 837764092583575576) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 927853678659469364) (lf 132505178579145) (lf 132505178579145)) (node (lf 7583965233) (lf 1062952873400885308) (lf 7583965233) (lf 7583965233))) (node (node (lf 12684845197) (lf 94568939749420) (lf 9003056040948131495986) (lf 12684845197)) (node (lf 138001394393267) (lf 136347495235614) (lf 138001394393267) (lf 138001394393267)) (node (lf 680011) (lf 8855355991966666555450) (lf 680011) (lf 680011)) (node (lf 113643491687329514818043960) (lf 8781496930589865377800) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57728185999397) (lf 139651063988320) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 94566321848360) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1080977167783559246) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 7010609501709550452748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 7674638258362913259556) (lf 9597689991)) (node (lf 16040419471) (lf 1144024264971190288) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132676) (lf 900814489917128748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 1098994318561935396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 139648916504592) (lf 7010609518202224869418) (lf 44531361882121)) (node (lf 34638441930791) (lf 139646432870424) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 131948912312372) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255348851) (lf 6493893499862860808200) (lf 8255348851) (lf 8255348851))) (node (node (lf 86441664369572064459407374) (lf 100066497658934) (lf 9002866895261339729980) (lf 86441664369572064459407374)) (node (lf 68723570860077) (lf 112155286732830) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056395) (lf 1144016568389992506) (lf 2056395) (lf 2056395)) (node (lf 8389615675) (lf 6493920523659648335884) (lf 8389615675) (lf 8389615675))) (node (node (lf 15771984011) (lf 131948911722512) (lf 15771984011) (lf 15771984011)) (node (lf 13893165191) (lf 1080966172666970152) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 9372062998708729348180) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 7674638246268285353998) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 6567806583544469602324) (lf 155655)) (node (lf 59927477723173) (lf 136347495235600) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 116554675683368) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820840) (lf 936823494854443016) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9195012228) (lf 3195235) (lf 8781496945983028166692) (lf 9195012228)) (node (lf 1369155862660448272) (lf 139646433230864) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8781650092566125297806) (lf 1116987273641721900) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 1098994318964588586) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408787) (lf 131954482479134) (lf 7010609521500759752752) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 954875276826345496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 9150503894947532996662) (lf 2023641) (lf 2023641)) (node (lf 136905641205973) (lf 6494001586253917896712) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125355869642914) (lf 109964249792584) (lf 125355869642914) (lf 125355869642914)) (node (lf 17114325175) (lf 112158508154910) (lf 17114325175) (lf 17114325175)) (node (lf 6510321745) (lf 9371900862525073948744) (lf 6510321745) (lf 6510321745)) (node (lf 1148555360443547838) (lf 6494019602851450667020) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597587) (lf 3522871) (lf 9002839851673342902292) (lf 1597587)) (node (lf 103915728511117) (lf 109955995041808) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 918828887084269612) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621449416) (lf 1004399483456716814) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624500363) (lf 3285391) (lf 8560118003799113007142) (lf 13624500363)) (node (lf 1089973376620322978) (lf 94560953106456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535388905489) (lf 900822184887795764) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211049) (lf 1004407182856798264) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269787) (lf 10939760680) (lf 6936804531906789441586) (lf 1269787)) (node (lf 16644513974) (lf 139646433230872) (lf 16644513974) (lf 16644513974)) (node (lf 6510288969) (lf 1080963974449463350) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 9002812823478508863496) (lf 16577880247) (lf 16577880247))) (node (node (lf 22542605918217) (lf 1117005970372755534) (lf 22542605918217) (lf 22542605918217)) (node (lf 104466222612656) (lf 1144050653250650142) (lf 104466222612656) (lf 104466222612656)) (node (lf 1925351) (lf 112158508318796) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8707655913298387664908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 6567806592340562624548) (lf 10000375941)) (node (lf 16040468651) (lf 102261024309264) (lf 16040468651) (lf 16040468651)) (node (lf 114912724082829) (lf 7379535393577343860780) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 1004400584444756004) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789811215) (lf 3383707) (lf 7674638261661448142890) (lf 43432789811215)) (node (lf 64325524332597) (lf 94564442800152) (lf 64325524332597) (lf 64325524332597)) (node (lf 131955422773452) (lf 1117004865827602484) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507192074449) (lf 1071979319478042684) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1548429) (lf 100066497314868) (lf 7674692312553558081592) (lf 1548429)) (node (lf 105015911211163) (lf 819749693805658142) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 927843784262795322) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238745) (lf 7674728314962298044424) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727649128457) (lf 136350381604984) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 112155286732840) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1080977168588996686) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 8707709956493916209164) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 6789203550022498926628) (lf 10134610055)) (node (lf 16040583311) (lf 1117004865827602448) (lf 16040583311) (lf 16040583311)) (node (lf 8707854107422429315212) (lf 9371846803936382615596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 1004403883113906214) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035389090457605750796) (lf 107213926793240) (lf 8707709972986590625834) (lf 10035389090457605750796)) (node (lf 93694038668630720082395158) (lf 100063880069144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 1117024657037197364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 6567707497755597504520) (lf 16846332147) (lf 16846332147))) (node (node (lf 417827) (lf 1116999922186387510) (lf 8781532987974186729532) (lf 417827)) (node (lf 1423205656064065580) (lf 131948911951902) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1810525) (lf 1116994970491748410) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 8707529812508821061644) (lf 17114816699) (lf 17114816699))) (node (node (lf 33538393350187) (lf 2684600336) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259987013) (lf 954873077803057192) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1144046255204073568) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 7231970431693979353102) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 9002776801278559600660) (lf 1106053)) (node (lf 103915728511147) (lf 819749693805658128) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035209) (lf 136347495694376) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 1044957718224109576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13422895238) (lf 3228009) (lf 8707800041680603316260) (lf 13422895238)) (node (lf 1974449) (lf 136347764326416) (lf 1974449) (lf 1974449)) (node (lf 44535523156041) (lf 1080958476891324460) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 950362887279837232) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080579607) (lf 139648916504606) (lf 8707709976285125509168) (lf 2080579607)) (node (lf 66524279136309) (lf 1144026463994478616) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728663) (lf 8855364996966898057270) (lf 1728663) (lf 1728663)) (node (lf 1117027414004498644) (lf 8707610875103090622472) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1368103) (lf 954875282128011340) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 116554675683358) (lf 17114325179) (lf 17114325179)) (node (lf 942181) (lf 1080973870054113352) (lf 942181) (lf 942181)) (node (lf 8523849849) (lf 7010528436916257636364) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1409359877) (lf 3178813) (lf 8560136008302017871892) (lf 1409359877)) (node (lf 130304812884133) (lf 6442876944) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634004080183119200394) (lf 1116987273641361452) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 1004392886789505044) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017446539126980612) (lf 3228021) (lf 7231970444888118886438) (lf 81000834017446539126980612)) (node (lf 33538930286643) (lf 112155286634520) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192777) (lf 1080966172666970164) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1062972119954849848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1532059) (lf 918828892922937388) (lf 7010609522600271380530) (lf 1532059)) (node (lf 33539064487979) (lf 136347764326424) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 1144014369366966326) (lf 5973286937) (lf 5973286937)) (node (lf 2039929) (lf 8560117987306438590472) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128487) (lf 116561319788628) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 837764092583575592) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 9372026965513663807564) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 8707664920497642422284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 7674611236765148987428) (lf 13221666949)) (node (lf 12819243151) (lf 1144016568389681168) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323589) (lf 837764095133827116) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630988) (lf 950362886474530852) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113259295359110) (lf 13086556176) (lf 6789203553321033809962) (lf 113259295359110)) (node (lf 33538661720085) (lf 1144008871808172056) (lf 33538661720085) (lf 33538661720085)) (node (lf 1745107) (lf 1080977167783411764) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 1099008066416705644) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832279693) (lf 113262784528436) (lf 9002857885863061717048) (lf 14832279693)) (node (lf 7010609527555859234970) (lf 954857684640038942) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056413) (lf 9371873833230728282170) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933528) (lf 9002947931467330224136) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10994736881380184383522) (lf 139648916504700) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412670170696942895236) (lf 136347495333928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1144027563506499662) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 9003074034455920082956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 6936804524210208047140) (lf 13356032135)) (node (lf 1071961176731369614) (lf 1080977167783411728) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 61028331806735) (lf 9371864818334892130348) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 950356289807319082) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 113262784528408) (lf 8707746001783609655338) (lf 1543675923)) (node (lf 105015777091763) (lf 102261024309272) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1144050653250650164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 7674512142180183867400) (lf 16846315699) (lf 16846315699))) (node (node (lf 1466531) (lf 1144021519950659638) (lf 8781587031169715273788) (lf 1466531)) (node (lf 1548461) (lf 100062001020958) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 7822338331533634011208) (lf 6241820749) (lf 6241820749)) (node (lf 8389615725) (lf 6567779557548658819084) (lf 8389615725) (lf 8389615725))) (node (node (lf 24741897609229) (lf 102258473943056) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 109959484866600) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 1117024657305698416) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 8781496933888400261134) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 8707655917696434176020) (lf 1597573)) (node (lf 95119232770189) (lf 927836086473162768) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 131949717749800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 950352989259120652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3195245) (lf 6789167522324991524902) (lf 2885787659)) (node (lf 32439150206995) (lf 94560953024536) (lf 32439150206995) (lf 32439150206995)) (node (lf 53331750412361) (lf 1144008871808827436) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1004417077924724784) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 13086654504) (lf 9002866888664269963312) (lf 12282159239)) (node (lf 31339638497305) (lf 1144027563506122776) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 954863183003811894) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 8707628889501600137224) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 1117004870861127756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564861) (lf 131948912312350) (lf 1564861) (lf 1564861)) (node (lf 942183) (lf 1144024264971616328) (lf 942183) (lf 942183)) (node (lf 8523817057) (lf 9002776796880513089548) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4630618117) (lf 3211583) (lf 6272640672762163413028) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 139646432870416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 7379517379178834346028) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1004406080929234964) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472331) (lf 3449251) (lf 8781496947082539794470) (lf 13758472331)) (node (lf 33538661834789) (lf 136347495235608) (lf 33538661834789) (lf 33538661834789)) (node (lf 101553901283135817486237712) (lf 918844280247222324) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194609) (lf 950373883201585212) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269901) (lf 1080958479508570156) (lf 7674701316454277955634) (lf 1269901)) (node (lf 105016045559987) (lf 3489988638) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885001) (lf 900822188377571386) (lf 16711885001) (lf 16711885001)) (node (lf 8121131065) (lf 7231970428395444469768) (lf 8121131065) (lf 8121131065))) (node (node (lf 31339370061861) (lf 131954482479200) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115941660810297348) (lf 954857684640038952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8855392031758801862734) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 8560117989505461846028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 6567833613938326896676) (lf 1006706695)) (node (lf 11476983951) (lf 109957605818384) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323533) (lf 9371783753541599313964) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 1004417077119418404) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175854089) (lf 131954482479120) (lf 7231952432688632627242) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 6442876952) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 116554675683380) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 6789032397843495747592) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10551960965571011592206) (lf 10939760692) (lf 9003074058645175894072) (lf 10551960965571011592206)) (node (lf 9224218816401005428890) (lf 94566321848350) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 9371900854828492554298) (lf 1826971) (lf 1826971)) (node (lf 1121531562716496056) (lf 7674485122781442850828) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12550774955) (lf 112155286503440) (lf 12550774955) (lf 12550774955)) (node (lf 13893181639) (lf 1080963973643681832) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 9150666041026793046100) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 6936723447322287325198) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 8560118002699601379364) (lf 40133852274697)) (node (lf 26941055115281) (lf 116554675683344) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644900102929465358) (lf 927836089560449068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573222) (lf 950362886877184042) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013723795) (lf 136352529055768) (lf 6789203556619568693296) (lf 12013723795)) (node (lf 101717107859607) (lf 1144016568389681176) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 9150422830154240180278) (lf 680007) (lf 680007)) (node (lf 64329148440629) (lf 6493992579054663139336) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 55528088969221) (lf 107214866743354) (lf 9003056046445689634876) (lf 55528088969221)) (node (lf 69823216705567) (lf 102261024309278) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 9371864833728054919240) (lf 1810645) (lf 1810645)) (node (lf 8389369917) (lf 7674584201973245181964) (lf 8389369917) (lf 8389369917))) (node (node (lf 59926403964941) (lf 6442696720) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 1080976068271767592) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1004392885984198664) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 6493992585651732906004) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 9002749779680795328532) (lf 155653)) (node (lf 59927477755949) (lf 116553870016528) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 1117005965339246632) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 950362884595482632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 7674692301558441803812) (lf 79791760605869319544422404)) (node (lf 1369155862660481064) (lf 131948912312336) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 131405532684431) (lf 954857687324721196) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 1044951123436044330) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 83418980840614172431630340) (lf 107214866432030) (lf 6936804530807277813808) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 1117002666804314136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 7822338321638029361206) (lf 1777875) (lf 1777875)) (node (lf 112434676543674628493180980) (lf 8560027915313891016712) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274414894044026257412) (lf 102265521143866) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564859) (lf 1144024264971190302) (lf 1564859) (lf 1564859)) (node (lf 778271) (lf 9371873840927309676616) (lf 778271) (lf 778271)) (node (lf 115457101795695841518534718) (lf 6789149493632830849036) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3408183) (lf 9002812830075578630164) (lf 1204363)) (node (lf 103915728511141) (lf 94566321848336) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 819749693805723692) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 950362884863918092) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3211631) (lf 7674638259462424887334) (lf 13624254603)) (node (lf 102816619585683) (lf 136347495153688) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 1080963973643681844) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211053) (lf 1062972119552196658) (lf 7584211053) (lf 7584211053))) (node (node (lf 10330573028832560988180) (lf 10939531304) (lf 8781695110963702595632) (lf 10330573028832560988180)) (node (lf 11511308765289750364200) (lf 131948912312344) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510288981) (lf 100063880413238) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 8707655911099364409352) (lf 16712130791) (lf 16712130791))) (node (node (lf 1035927981061849222) (lf 1080977171206242382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1548473) (lf 131949717749790) (lf 1548473) (lf 1548473)) (node (lf 1990885) (lf 954875279510765644) (lf 1990885) (lf 1990885)) (node (lf 8121098337) (lf 7231916387398939181068) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 11879669927) (lf 100063880069136) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114947084) (lf 9150404810258172526636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 950356289404665892) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3416479) (lf 6936768498711723900970) (lf 1171471)) (node (lf 64324987412501) (lf 900814488306286616) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080978823360118984) (lf 954875276826345524) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107241) (lf 1062965523153518652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220749) (lf 107213927448620) (lf 9003074055346641010738) (lf 1220749)) (node (lf 103916399583387) (lf 8321826846) (lf 103916399583387) (lf 103916399583387)) (node (lf 679963) (lf 9150503897146556252218) (lf 679963) (lf 679963)) (node (lf 136905775554793) (lf 9002857859474782650376) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112224777) (lf 1117024662070427760) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 1144008871808172072) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 113258019946574) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 7231970430594467725324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 8560081973902582349860) (lf 10134560903)) (node (lf 12819161231) (lf 927853678659469328) (lf 12819161231) (lf 12819161231)) (node (lf 8117504253868195217548) (lf 8855337969871575646252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 1099000915631702052) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398541) (lf 139651063988240) (lf 7231970447087142141994) (lf 44533509398541)) (node (lf 34638307680295) (lf 100062001020952) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 136347495694388) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 6936615357632695353352) (lf 7852679219) (lf 7852679219))) (node (node (lf 303139) (lf 107214598307894) (lf 7674728343549600366652) (lf 303139)) (node (lf 68723570810925) (lf 113254932578334) (lf 68723570810925) (lf 68723570810925)) (node (lf 1663131) (lf 9150666026733141884986) (lf 1663131) (lf 1663131)) (node (lf 8523833403) (lf 6567707499954620760076) (lf 8523833403) (lf 8523833403))) (node (node (lf 8633913990596238000266) (lf 136347495104528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 1116994970222805032) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1144030862041382996) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 6936777490517815869454) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 6789167512429386874900) (lf 155659)) (node (lf 59926403915789) (lf 8321826832) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 116556554731560) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 950373879711924232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 109960357789828) (lf 3228003) (lf 9002857874867945439268) (lf 109960357789828)) (node (lf 11216124826914660876304) (lf 1117024657037197328) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125265038) (lf 94566322274348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1004400585250062384) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 136352529055774) (lf 7231970450385677025328) (lf 14295408773)) (node (lf 1515577) (lf 112156629106712) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 918834387863830582) (lf 1777815) (lf 1777815)) (node (lf 1117027414004498644) (lf 6936723444023752441864) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1026915284114751620) (lf 109962102538312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 2089151) (lf 1144026463994478622) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 1080973869248675912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 6567806579146423091212) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7010609506107596963860) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 112155286732816) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 927836086473228332) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 950362884998135822) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3342703) (lf 8707691956389057855526) (lf 1155085)) (node (lf 1089971177395601554) (lf 3489988632) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 918836583665713204) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1004417078461595704) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959676955) (lf 13087244328) (lf 8560118010396182773810) (lf 3959676955)) (node (lf 1531963) (lf 1117024657037197336) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 9372026953419035902006) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 6936804508817045258248) (lf 17114783975) (lf 17114783975))) (node (node (lf 57727112241189) (lf 113260637421646) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 139646433460254) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1144026463994642508) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 9002803818478277361676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 6789167521225479897124) (lf 11074117765)) (node (lf 12819243175) (lf 1080966172666970128) (lf 12819243175) (lf 12819243175)) (node (lf 130305886871749) (lf 7527109346167288709164) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 950360687451242532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 8560081977201117233194) (lf 9961593089371192508422)) (node (lf 31339638464533) (lf 1080958476085461016) (lf 31339638464533) (lf 31339638464533)) (node (lf 131955422773448) (lf 112158508154932) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192074417) (lf 1098994320172548156) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1810573) (lf 102265520603188) (lf 8560136028093227171896) (lf 1810573)) (node (lf 138001528610987) (lf 837764092583575582) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827037) (lf 8855364999165921312826) (lf 1827037) (lf 1827037)) (node (lf 136905641238713) (lf 8560226073697495678984) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57728185999369) (lf 136352529088632) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172896167502018) (lf 116553870114856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 9372026966613175435342) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 8781496932788888633356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 6936777502612443775012) (lf 11208351879)) (node (lf 855780697633505422) (lf 112158508154896) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854109071898083468) (lf 918828888426643500) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218401956012) (lf 950362886608748582) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10035389090457605750792) (lf 102265520603160) (lf 8781496949281563050026) (lf 10035389090457605750792)) (node (lf 93696104730989123407855654) (lf 1144014369366392856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 131949717749812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 6789068426640514777096) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 100066497888310) (lf 9002893916859104002108) (lf 1351843)) (node (lf 12685107373) (lf 136347495333918) (lf 12685107373) (lf 12685107373)) (node (lf 6510321749) (lf 9372062984415078187066) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 9002677717688710758412) (lf 16846315707) (lf 16846315707))) (node (node (lf 26941055131661) (lf 94560953024528) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 109957605818408) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 136347764326496) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 7674692289463813898254) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 6567833605142233874452) (lf 1138821)) (node (lf 97318390292621) (lf 837764092583575568) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 8322285608) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 1004384090159480844) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13422895236) (lf 3309929) (lf 8707908128071660404772) (lf 13422895236)) (node (lf 16174686381) (lf 1144050653250650128) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 9372026947921477763116) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718443) (lf 846773493344731184) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691192343) (lf 139651063988254) (lf 8781496952580097933360) (lf 3691192343)) (node (lf 31339772715033) (lf 1080977167783411736) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 9150512902146787754038) (lf 1827015) (lf 1827015)) (node (lf 134706416615636) (lf 6789167505832317108232) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10846928731713944436742) (lf 954875284275494988) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114325175) (lf 1117009263874179102) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 9372026963314640552008) (lf 827459) (lf 827459)) (node (lf 8523849841) (lf 7231889365801174908940) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 2483101701) (lf 3244349) (lf 8707709960891962720276) (lf 2483101701)) (node (lf 130303739076749) (lf 131948911951888) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 94566321913900) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 950352989795991572) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 3277173) (lf 7674692302657953431590) (lf 9887797121270128132100)) (node (lf 31339638579237) (lf 116553870016536) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 1116994970222805044) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194665) (lf 1098994319904112696) (lf 7584194665) (lf 7584194665))) (node (node (lf 12550627475) (lf 927848737165393964) (lf 7674692309255023198258) (lf 12550627475)) (node (lf 34638576115755) (lf 1144050653250650136) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 900822186498523194) (lf 8120901657) (lf 8120901657)) (node (lf 8121147497) (lf 8707691939896383438856) (lf 8121147497) (lf 8121147497))) (node (node (lf 31338833174537) (lf 1144030864524427348) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 900814488306286632) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1117004866096398412) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 9002812825677532119052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 8560054952304818077732) (lf 13221798021)) (node (lf 16040583345) (lf 918844280247222288) (lf 16040583345) (lf 16040583345)) (node (lf 114912724033677) (lf 8855274919476792344620) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630956) (lf 846766896274964516) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9346855575561) (lf 10939170832) (lf 8707664936990316838954) (lf 9346855575561)) (node (lf 64325524299813) (lf 100059182432280) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728707) (lf 1117005965339246644) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 5239505895649074839560) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832607381) (lf 10939531316) (lf 8707746009480191049784) (lf 14832607381)) (node (lf 9224227824150620029098) (lf 94564442800158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810587) (lf 954865382027067450) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933496) (lf 6493893502061884063756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10994736873683535806474) (lf 139651063988348) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412670172895966150788) (lf 8321925160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1080980466318442580) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 6936642382528994508814) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3391835) (lf 7010591500505180471332) (lf 1122313)) (node (lf 1071961176731336846) (lf 1117005965339246608) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028197556295) (lf 7822347323339725979692) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 1004399485335765034) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 13087014936) (lf 8707800044979138199594) (lf 1812111379)) (node (lf 101717107957927) (lf 1080966172666970136) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 139646433460276) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 918841538850160698) (lf 9002947960054632546364) (lf 1351717)) (node (lf 1564735) (lf 1080963973643681822) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 918844281589432392) (lf 8389369941) (lf 8389369941)) (node (lf 8389566573) (lf 6789140486433576091660) (lf 8389566573) (lf 8389566573))) (node (node (lf 59926403964965) (lf 109955994861584) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 1144024264971190312) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 9372063014101892137072) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 9002857862773317533710) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 9002803822876323872788) (lf 1138823)) (node (lf 130303739125925) (lf 954857684640038928) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 1144046255204073512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1004396184787566604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885804043) (lf 3244397) (lf 6936741474914936373286) (lf 2885804043)) (node (lf 92484965266054652776169490) (lf 109955994861592) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843434569) (lf 900819985864507444) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718415) (lf 1044957720908464176) (lf 17114718415) (lf 17114718415))) (node (node (lf 100065692762246) (lf 102265520603176) (lf 8707746005082144538672) (lf 100065692762246)) (node (lf 66524279119913) (lf 116554675683352) (lf 66524279119913) (lf 66524279119913)) (node (lf 1630359) (lf 8855392018564662329398) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 6936768480020026228744) (lf 8121147447) (lf 8121147447))) (node (node (lf 10847144912192639614982) (lf 112163273277516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819308721) (lf 136347495694366) (lf 12819308721) (lf 12819308721)) (node (lf 942187) (lf 927853679867445324) (lf 942187) (lf 942187)) (node (lf 8523751521) (lf 6567833600744187363340) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 6494001601647080685604) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 837769590141796368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 7600878308063751618604) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 1004417076045676564) (lf 16846282987) (lf 16846282987))) (node (node (lf 11610988677) (lf 3506553) (lf 9002857875967457067046) (lf 11610988677)) (node (lf 33538661834773) (lf 8321826840) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858317001) (lf 109957605818420) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584161873) (lf 1004417078730031164) (lf 7584161873) (lf 7584161873))) (node (node (lf 1548443) (lf 1080971124496269356) (lf 8560145031993947045938) (lf 1548443)) (node (lf 105016045559979) (lf 109955994943518) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354006204616) (lf 9371846811632964010042) (lf 136354006204616) (lf 136354006204616)) (node (lf 66528306077753) (lf 7674692286165279014920) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786647049) (lf 136352529055840) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 94564442800168) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 9150539936938691559502) (lf 1597603) (lf 1597603)) (node (lf 3178765) (lf 8707691942095406694412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 6789194542823244169252) (lf 2617319431)) (node (lf 16040419495) (lf 1080973869248479248) (lf 16040419495) (lf 16040419495)) (node (lf 130306960629957) (lf 7527172396562072010796) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 1044957720103157796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361898505) (lf 136352529055760) (lf 8560118005998136262698) (lf 44531361898505)) (node (lf 1499191) (lf 131948911951896) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 1080980466318344244) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 6936606350433440595976) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10551960982613777399830) (lf 13087244340) (lf 7231979464182001549372) (lf 10551960982613777399830)) (node (lf 1548349) (lf 1144008871808172062) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1080966172667281466) (lf 1728715) (lf 1728715)) (node (lf 1121530463204868280) (lf 8707502790911056789516) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15772000427) (lf 113254932348944) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 100063880069160) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 1080980467123880020) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 6789167509130851991566) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 8707691955289546227748) (lf 40134926016521)) (node (lf 62125695672361) (lf 1080980466318344208) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364644900102929432590) (lf 9371873825534146887724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995278) (lf 1004406082405629994) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013756563) (lf 10939760664) (lf 6936777509209513541680) (lf 12013756563)) (node (lf 135802102669479) (lf 927851479636181016) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 837769594571014198) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 6567779555349635563528) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88253503491431971867082756) (lf 1080966176089964602) (lf 8781713131959281877052) (lf 88253503491431971867082756)) (node (lf 69823216672799) (lf 1080966172666970142) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810637) (lf 7822347338732888768584) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 8560027917512914272268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33538393350181) (lf 8321744912) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485861384) (lf 1117004865827602472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 950352988990685192) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 6567779561946705330196) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 6936723450620822208532) (lf 548869)) (node (lf 59926672416781) (lf 6442778640) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 113258019799080) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1004406080123928584) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869320014209030) (lf 3539297) (lf 8560136017098110894116) (lf 79791760605869320014209030)) (node (lf 11216124826914660876304) (lf 136347495694352) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125297862) (lf 9371900847131911159852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1062965521945559082) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981059645083369476) (lf 113262784528414) (lf 8707691961886615994416) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 109959484866584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827033) (lf 918834385984782390) (lf 1827033) (lf 1827033)) (node (lf 112434676557187076642734132) (lf 8707601867903835865096) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 125905692565637) (lf 107214866972730) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325179) (lf 954875276826345502) (lf 17114325179) (lf 17114325179)) (node (lf 1827023) (lf 8855392028460266979400) (lf 1827023) (lf 1827023)) (node (lf 140204578824383) (lf 6936723446222775697420) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335435) (lf 3424567) (lf 6936804515414115024916) (lf 1335435)) (node (lf 97318390243469) (lf 1144008871808172048) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181295691) (lf 837764092583641132) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425608) (lf 1004406080392364044) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476787339) (lf 3244399) (lf 8560081975002093977638) (lf 11476787339)) (node (lf 133603213631667) (lf 8321744920) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395977) (lf 1116992771199516724) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1098994319501459506) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988168) (lf 13087014952) (lf 8781713125362212110384) (lf 10330573028832560988168)) (node (lf 11511308765289750265880) (lf 136347495694360) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5973385289) (lf 1144014369366736950) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 6936777487219280986120) (lf 16712130743) (lf 16712130743))) (node (node (lf 26940786663461) (lf 1080977173353726030) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548465) (lf 1144046255204073502) (lf 1548465) (lf 1548465)) (node (lf 1876163) (lf 9371900864724097204300) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 7674638245168773726220) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 8707610890496253411364) (lf 11074084997)) (node (lf 12819243179) (lf 1144014369366392848) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939109294114897932) (lf 819749698503360556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1004399484933111844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43431850270731) (lf 3441021) (lf 7010555475006696325162) (lf 43431850270731)) (node (lf 33538930286629) (lf 927836086473162776) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912791199944) (lf 112156629106740) (lf 114912791199944) (lf 114912791199944)) (node (lf 132507192107217) (lf 1062952873400983612) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1548437) (lf 1144008874291871788) (lf 7010609525898806263864) (lf 1548437)) (node (lf 138001394393259) (lf 139646432772126) (lf 138001394393259) (lf 138001394393259)) (node (lf 614427) (lf 918836586887086138) (lf 614427) (lf 614427)) (node (lf 136905775554745) (lf 7674701293364533772296) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31339370061833) (lf 131954482577520) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 102258474123304) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1144027563506270286) (lf 7047258181) (lf 7047258181)) (node (lf 3293455) (lf 7674692288364302270476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 8707655926492527198244) (lf 11208302727)) (node (lf 16040583335) (lf 112156629106704) (lf 16040583335) (lf 16040583335)) (node (lf 8707800064226900869260) (lf 9150485875051465343020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218402152652) (lf 950352991003951142) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44533509398537) (lf 13086556184) (lf 7674692304856976687146) (lf 44533509398537)) (node (lf 34638307581975) (lf 1080963973643681816) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206549) (lf 8322285620) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395719213236274) (lf 7010402333927667777544) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 319523) (lf 1080963977066709046) (lf 8560172059089269456956) (lf 319523)) (node (lf 1423171021246464044) (lf 116553870114846) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 2056347) (lf 1080966173472718906) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 6789068428839538032652) (lf 17114816755) (lf 17114816755))) (node (node (lf 1417261) (lf 8321695760) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 102262903357480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1117024657037197408) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 6936804512115580141582) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548883) (lf 3326251) (lf 6936741465019331723284) (lf 548883)) (node (lf 59927477723149) (lf 139646432772112) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107668971721) (lf 1144030862041055272) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487591464) (lf 936823495659749384) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 109960357789828) (lf 3178857) (lf 8707718976887310499876) (lf 109960357789828)) (node (lf 1450157) (lf 131949717749776) (lf 1450157) (lf 1450157)) (node (lf 8781650092016033906830) (lf 1144008871808598060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 1004403883784994864) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116558232961156) (lf 10939760670) (lf 7674692308155511570480) (lf 116558232961156)) (node (lf 31339772813353) (lf 1080976068271767576) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728711) (lf 9371864823832450269238) (lf 1728711) (lf 1728711)) (node (lf 136355885498596) (lf 7674593206973476683784) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 125355399856260) (lf 109964250021960) (lf 125355399856260) (lf 125355399856260)) (node (lf 12819325111) (lf 113256140750878) (lf 12819325111) (lf 12819325111)) (node (lf 843877) (lf 109959485063240) (lf 843877) (lf 843877)) (node (lf 1148553160883421374) (lf 6789167508031340363788) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3277113) (lf 7231970434992514236436) (lf 1089541)) (node (lf 130304007577741) (lf 113254932578320) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772278987) (lf 94564442865708) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1004406080526581774) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 3482023) (lf 9002839861568947552294) (lf 42334217707533)) (node (lf 1089973376418857106) (lf 100059182333976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395921) (lf 927843783054671924) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211025) (lf 1044951124375568440) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269907) (lf 139648916504616) (lf 8707691962986127622194) (lf 1269907)) (node (lf 34638710399027) (lf 131949717749784) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 1116992771468492854) (lf 6510288921) (lf 6510288921)) (node (lf 17114783927) (lf 7010591485112017682440) (lf 17114783927) (lf 17114783927))) (node (node (lf 31339370061863) (lf 113262784905294) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 94561490010152) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9150666036628746534988) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 6789203536828359393292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 6936741473815424745508) (lf 13221601413)) (node (lf 11879637135) (lf 1116994970222805008) (lf 11879637135) (lf 11879637135)) (node (lf 112713566560397) (lf 7600896322462261133356) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1004403882979688484) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706443) (lf 3506559) (lf 8707655929791062081578) (lf 13892706443)) (node (lf 64325255864357) (lf 1116987273641295896) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 1144026463994478644) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856721) (lf 1099000917242314812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1810621) (lf 109962102112308) (lf 8707709980683172020280) (lf 1810621)) (node (lf 102816351084699) (lf 900814488306286622) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810643) (lf 9150512904345811009594) (lf 1810643) (lf 1810643)) (node (lf 136905641107641) (lf 8707800026287440527368) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1400875) (lf 1144050655733727352) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 6442876968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1117005965608026190) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 9002857861673805905932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 8707664933691781955620) (lf 13355835527)) (node (lf 1071961176731369638) (lf 1144026463994478608) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1695823) (lf 8855355984270085161004) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 1004406082137194534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389090457605734408) (lf 107214866432024) (lf 9002857878166480322602) (lf 10035389090457605734408)) (node (lf 93696104730989123407855638) (lf 900822184887795736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1144046255204073524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846348531) (lf 6936642379230459625480) (lf 16846348531) (lf 16846348531))) (node (node (lf 1368227) (lf 107214598537270) (lf 8560226102284798001212) (lf 1368227)) (node (lf 1548475) (lf 8321925150) (lf 1548475) (lf 1548475)) (node (lf 6510321741) (lf 1144016568390221882) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 6272631652368769122316) (lf 16846250171) (lf 16846250171))) (node (node (lf 59926672416811) (lf 3489906704) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 1080973869248479272) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1144050653250650208) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 8560136005003482988558) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 6789194534027151147028) (lf 1204357)) (node (lf 130304007577771) (lf 900814488306286608) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 139646433230888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 950349690724188172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3342697) (lf 9003056033251550101540) (lf 1138699)) (node (lf 1466419) (lf 139646433460240) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1116987273910353964) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 1004406082808283184) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 94568939094056) (lf 9002857881465015205936) (lf 3691241495)) (node (lf 66524279136297) (lf 1117005965339246616) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023647) (lf 927841587118587958) (lf 2023647) (lf 2023647)) (node (lf 136355885383892) (lf 6936741458422261956616) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 10847144912192706764834) (lf 112163273048140) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819341497) (lf 116556554731550) (lf 12819341497) (lf 12819341497)) (node (lf 827427) (lf 1117002667073142856) (lf 827427) (lf 827427)) (node (lf 8523849825) (lf 7674611223571009454092) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630585349) (lf 3277117) (lf 9002857866071852417044) (lf 4630585349)) (node (lf 130304812884109) (lf 136347495333904) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 1144008871808237612) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 1004403881905946644) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270329483268) (lf 3309941) (lf 8560136018197622521894) (lf 9887797121270329483268)) (node (lf 31339638579221) (lf 6442778648) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 102262903357492) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 1004407183125233724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627467) (lf 94568939520044) (lf 8707709977384637136946) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 139646433460248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 8855337977568157040698) (lf 14564368585) (lf 14564368585)) (node (lf 8121147449) (lf 8781478916191355863048) (lf 8121147449) (lf 8121147449))) (node (node (lf 57728185999399) (lf 1144030866671910996) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 918828887084204072) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 9372062994310682837068) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 6936804511016068513804) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 8707628904894762926116) (lf 7231862348606289805445)) (node (lf 16040468623) (lf 927851479636181008) (lf 16040468623) (lf 16040468623)) (node (lf 130306960662733) (lf 9150422824656682041388) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016382146554406048989228) (lf 1004406082002976804) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854093) (lf 107214866432016) (lf 9002812842170206535722) (lf 26939175854093)) (node (lf 64325524299797) (lf 102258474123288) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990867) (lf 113258019799092) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 6124949611188743929864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832607373) (lf 13087014964) (lf 8707908139066776682552) (lf 14832607373)) (node (lf 9224227824150620029082) (lf 1080958476085461022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827019) (lf 8855392020763685584954) (lf 1827019) (lf 1827019)) (node (lf 1121531563521802424) (lf 6789041407241773760524) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 90068884532266470469812234) (lf 94560952975376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 139646432870440) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 116556554829908) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 6493992582353198022670) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 7231952429390097743908) (lf 13745036271623)) (node (lf 1071961176328683662) (lf 113258019799056) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644900102929465414) (lf 927836087681400876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 950357389318963242) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 131952334995480) (lf 8707908131370195288106) (lf 3422724115)) (node (lf 101717107957911) (lf 1116994970222805016) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 837769592691966006) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 927848738104918074) (lf 8707908141265799938108) (lf 29140078370853)) (node (lf 34638576148511) (lf 100063880069150) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 8855355999663247949896) (lf 8389369933) (lf 8389369933)) (node (lf 8389566525) (lf 6936714439023520940044) (lf 8389566525) (lf 8389566525))) (node (node (lf 33538124898317) (lf 112155286552592) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874249) (lf 954875276826345512) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1144046255204171888) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 8781587005880947834894) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 6789203541226405904404) (lf 1204359)) (node (lf 103915460059277) (lf 94564442800144) (lf 103915460059277) (lf 103915460059277)) (node (lf 8560262142083443769480) (lf 136347764326440) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 950356287794053132) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3309933) (lf 8707628905994274553894) (lf 9597722763)) (node (lf 92487031319406406334308386) (lf 113254932398104) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523123217) (lf 918834384642424884) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 1062965522348212272) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 31337759285257) (lf 109964249595944) (lf 8560226095687728234544) (lf 31337759285257)) (node (lf 66524279119897) (lf 1117009263874179096) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023575) (lf 954863184882860086) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 7010555456314998652936) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282290311) (lf 1144026468625399884) (lf 12282290311) (lf 12282290311)) (node (lf 1564857) (lf 8322285598) (lf 1564857) (lf 1564857)) (node (lf 106994141370981130044981282) (lf 8855365009061525962828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389599345) (lf 6789194529629104635916) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 954863182198259728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 7822239236948668891180) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 1004393987374891044) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472325) (lf 3187075) (lf 8560226090190170095654) (lf 13758472325)) (node (lf 64325524299827) (lf 139646432772120) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595533) (lf 109959484866612) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584161841) (lf 1044951124644003900) (lf 7584161841) (lf 7584161841))) (node (node (lf 10403094669) (lf 1116987276527599660) (lf 8707718984583891894322) (lf 10403094669)) (node (lf 103916399648939) (lf 6442778654) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 7822338323837052616762) (lf 761931) (lf 761931)) (node (lf 8121032793) (lf 8560136001704948105224) (lf 8121032793) (lf 8121032793))) (node (node (lf 57727649128485) (lf 10939760736) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 1080958476085461032) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 954876379022393422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 8781478918390379118604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 6936768495413189017636) (lf 2617368583)) (node (lf 12819193999) (lf 1117002666804314128) (lf 12819193999) (lf 12819193999)) (node (lf 130305886822541) (lf 7600959372857044434988) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 1062965521542905892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398543) (lf 10939760656) (lf 8707691958588081111082) (lf 44533509398543)) (node (lf 34638441930803) (lf 136347495333912) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632900) (lf 1117009263874179124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 7674476113383164837896) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10551960982613777399822) (lf 139648916504628) (lf 8560145037491505184828) (lf 10551960982613777399822)) (node (lf 33539064504365) (lf 100059182432286) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056403) (lf 1116994970223116346) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 6051198665889813790732) (lf 2056315) (lf 2056315))) (node (node (lf 12550758539) (lf 116553869885456) (lf 12550758539) (lf 12550758539)) (node (lf 13490512007) (lf 1144014369366392872) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 9372026969911710318676) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 6936741461720796839950) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 9002839860469435924516) (lf 40134926082057)) (node (lf 62125695672337) (lf 1117009263874179088) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405666967755) (lf 954857685445673004) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584177088541573198) (lf 950363986388828202) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7748434236364146507923) (lf 13087244312) (lf 7010564485504485965872) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 954873077803057176) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 9371783759039157452854) (lf 581655) (lf 581655)) (node (lf 68727597867061) (lf 6789140484234552836104) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88255274414894044227608610) (lf 1080971125435793466) (lf 9003074060844199149628) (lf 88255274414894044227608610)) (node (lf 1432213954964701238) (lf 1116994970222805022) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 794719) (lf 8855365006862502707272) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 8707601870102859120652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 26941055082509) (lf 139646432690192) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 112158508154920) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 950356287525617672) (lf 16040911015) (lf 16040911015)) (node (lf 3260711) (lf 6789140490831622602772) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p35905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1340c749319e32179c0b682331e7a24c419683331e52475c00b818e926308d476f82331e7a3c640b491fb0f6305b48f691c1065a24c40f38d71031e005c8f48f530f62475c10e82331e523c641998f3ca3d305b46b8818f00a23bcc0268edf005e24c40f38c6f1e9647b416b8f3d043208cc78c8f4f2436026c22091dba3b607526b8c93103ce47b48e0816d0bc6179c6b88f531e3247a476f82311e7a0ccc1658f29243a3cc28f4c93103ce178c6b88f1904223c842ee8f4d1e9e1adc90d85c118de3d2c8f0c03b013611048f4865692630844790816d031606242f1804d1e9e478449851c382da470a8dcc16d2371487619683311e8e0bcc15582a90dda03e47a982d71de5482e07c91d68f671ecc4505209917e1fe28f6c1691e3205b48f68d710bc608740c551ed82d63ca40b48f1902da079c90581889ae31ec44988d711ea547061088f2102da47040f3818b0312178c0268f4f23c3081c76f51c198de3d2c1088f2102da47842f1818b031e08cc11a821d002e006c01780511e7a3b7c78c8ef301360b5c16482bd1ea63cc479486ed055a0b7417a92091e1e201440387a90f5a1fec8e0870f03661d347a651e198de3d2c0b68f4f0f623d4c90d89311ae23c648f6818f005e013476f809b088247828f6c7b11ea624c46b88f1924363d3c2e58c6f1e96084479085dd1e9a1adc8f68edf04623cf43be918f11321ea44029208a3db026c22091bb03ad31be0b6805523d928662e583ad007611041de87030cb124c67a782111e4205b48e8818b03123d2c2ee804d1e9a3b7c23386b7088231bc50c893104d21b6290dc7b11ea63d3c1088f2102da18bc3188f511e3235c48e881891e96013476f846704c6110450c4d7182da086479e82bf05ae3ca4779805101f2063c2d281db055d1ec67a7821102da179c0c5818f002e00bc026805500a23b7c7a584671de61f043d886311e32086479e82bd1e52076c8eb47c1a4363d3a3d8cf4f0b9a11041d685e70422195c44e889f0f5e1ec442487c1077a136c08180b501363c6410c8f3d05920af47988f291ae21d3436f8b0ea4371aec79052198f5e1ff28e2d1c51e31485e31881d2a42b199c909c6370c7215a2904c1e704224824790521182aa15a2907c285241b1fe445f8810a417013476f801504223c840b68203040e3cf47a791f1867e47c2904d20703a63b7c31882351e9d481e04d81ed03a147060cb85ed0be647042df8f51088218d47a752058ff6480e4608806a403026c0ec862d0c6618c47a88f4f0d9219a28ffc78306fd47f60998356a3f7026c0fb836703a24754419419182da06428fcc16d03151ef68ea87bca3ef0ebc02a85e907a147d62d98668a3e70ebc02a85e907a547c631d81e4a3df1ec43ea51d982da17740c551d5917e2012108c21123a946fe3fd88c1103515460a88f3c88db051476f446788da1544233421182da08a4112822704223d3c79e8edf1e3247648df8f4b23db17a40c751eba33a05628f4c0b5113e479e43c87c0a3cb14dc8f1c57b09dd47860eb91dba3b620128efc7bf23bb22e442451bf844e3b7c01d82291e9e11042e683ad044a3cf41088f1923b2026c318816903ce05b40c785a50bce3d4c3be8659113222743d487af100a21240eb83bd065a0ccc26e8f29237e3bca8edc7a92381476604d863102d2079c0b68017005e01540288f4b1de60eb42e68441016a1ef43df87a90f5e201442481d7077a0cb419984dd1e523d4c8ebc6ed055d47560b691d11e96474c0c580511de6013476f802f002e0eb40b685a50b8217742f185e71e9a3d3c7a9844109ba0ef442288490f521ebc3fc88890f7e475478c809b03f602d28eac24b049209147a88ee91e1e18bc2f7805f02ce167c0ce86e505ba0ab479451d382da06228e8c16d00aa17a40c651cf913a473645c87f0a397173c01e8184a393191405581e4a38f03e4376833f055d471619f8f3ca387179c37682af002e06428dfc0f9055d24ce1d18f3092633c3c3038279036630ac2f889311266005c017804d1dbe28648e18f1904c646fa8e1c09b23821ea43fc8805032e074416e8299065a0aa479451c18f7a02d28dfcf510d5a1b7463751bd8f5e22342cf51bb8cae201445f8898a3730aa415580170b4a064250ccedf1dd2035c50c4671846e19b633685a30ce146de0b4805f033146d62d58666a3671f248d8c8cb0fc146be5d18a8d019637226b8c6ed0e25295e7818f3d05a63bca249ca57236246bc254849314e5295e6b891af14ba125c52b4d719ae235dc24c8d7e9ae312c42528d70825f05cc0978133055d46c625b84ab093e367a8d7ca6514d2127452a462b8e7218aa8d6c05d0be20662315c6b50eea37ca314c62b0b4218a28d5c1b3034e3c128ccc587233146a620583ff0a41469e8cf869ea34b14842b486ef0b7e1da439851a38ede1db42df44218be2066a20dc4210a12106a8d0c3af09d217941ea519f8c7e18f42b4519d825e04c40164611918a219a307c6110b1e183a218c431091d466e2c383db085212f4244519987b612328cbc76b0f1946562148462a3271dac37982aea323049c1aac7e111961f5a1a2c345015207921a9c3550ace0d4a8c7c6310ca9463614c82eea317045c0ae51899ea23d3c3548f20814302840528568a30f01440c8518582d20cc40e9518381f20ab28c0c1650301) (ReplayFast.packedGroup 6 0x94790817302ca0aac2d286ed1ea60b640c187ef0fe2230445c88130f7e1ebc7a78bc712663c643198f5104d63d1c1bb8b3a926703cc781803d03ca088c0f38edf016a0a1421a86a10ccd1ebe318862f1e32098c7a847ad81e63c0c0b282dd05ea3c3c0d3819687ff026c0798f0300723d1c0b287ed07fe07540e885910c620cb4198833523023d3c79e8f29045a05cc79081bf0376069c7a68f311e1e17f417a81a50817007c15443ff8fda03cc78180391e8e05947068e1110121ebc40e8a191e1e1eb40c2817d0b2617042e785d30b9217540d381a91e9e3d4c7a68f4b1e423cc43a686d1045a18a43118f3d07fe102c2d685b10bf20cc429082f71e520b9414f42f785ee03ec15647ad90121ebc40e8a191e1e201c3d687fb0fda073c0798f03007202b47a392291e9e08f412085cf230206a4499522981e63c0c0b292291ea6177c91791810b1e17240cb8f4d05ca0b8c7948f310dda48c63a6870ea45f177c0798f031c1a38440d381a9035a3c847988f4d0da208b43a68f3d14ae188c31482bb0b5a16c42fd85f91e52460c38982f7245714dc290522981e63c0c2e982d523023cf40d3822d1e41286642287ed039e03cc7818039015a3d1c0b792291e9a17f49158f2905fe48c48c0922f1e9628647a792371ea60b3c16a82d91e623cf477982f501f20db415452378bae3d2c0798f030dda48dc3688f210e1e06ec91cc74d1e6148de2eb83ad0c4a0fa41dd84db0e2928661d680f31e0600e444c88450c6246ec2208a190d420ee47a983e9246b1764312522f82de03cc781922f047a090491a8f5307463cc41668ef301f20dc48eb52358bb617f40b780f31e06383470882cf05b23cc477982f5034a460c14880710de246a4312522f8bb617f40b780f31e063834708922f1ea60b3c16a82d91e623cf477982f5045a06948c1806d00e21bc413991a924671b14312522f8bb603cc9178f02a46303cc78185c10ba617547a98f4b245f1bb438787150e9a13a479882cd1de50bfe2fe816f01e63c0c0b28e0d1c2206142e085cf0ba617547a78f531e961bb41d785bf0cba188c312874523520bfc03881a4a45748a47a685fd02de1fb40798f030072059419a922b030a164c2e085cf0ba6175414f82a31e9e3d4c7a582dd05be03dc0d28f311de6004c3a691a10cc6188a915d2291e9a17f442280f31e060ad416082c31e623bcc7a9874d0bb2189c1f4922b1e9648b62748716a45703cc7818039075a17541dd84db0e2d48a63f680f31e0600e40b285c9230206140df81c31e423cc41d19222a44f01cc0d2522580a64682911c16f01e63c0c79e8a5705760b547948f5305ea224e37691828ebb0dc411f47558eaa142c3ae41379172224a09ac137026a00b2910c6bf050947be0b487f9100a06648c3c00903a9383e3588284864b0a143cc83249c173d441358ee8945b18cc7a847a9900a1ea441983668f4f1e9c00848b38eee0da243bc63b0cd11b8e2cb805f1e8e1b8c0cc47df8dda3d4a3e8c5e30cd11f0638a8f528f63059c0cb819905ca017c7a3825f1dd11b8e2f982611ea1165e0b382e3032e06542f9805f1ea2098c774445d91722272226d20d051510fe0a58ede886f136c26e8f4b06d70ebc108c45f07a906361d685d109ba0ef20c5c16d230d042622e844d0ad103ce0b680f303ce062c07982111e42178c7a78207040a3b7c0c48f3c81e728b479e87c11ea606342cb802f009a3b7c02a8f4b00a23bcc3bb80f281eb22fc40c40f38f62383c705836b09ba17441d688350f5e1f4442488b3020e04241dd83bd0e0a03cc07a8533087e10dc371854b10ee049c3dac7b50fbd22de382810723de22da90fc16d0bc6063a383c705086a487a2cbc21102da063c2ee85e31e9a1b7c2cb45cb84ce3d1a2cbc7c11ea628b479e8f4f0efa084479086b70f6233b20c6ca2d0f823d4c0c68edf0b961c1c2c885970ba23d2c8e8821d1e32026c0ea88050f5220cc79e8f530f621ddc1b54707945a3cf43e08f530eee1c1a90fc4db09ba48761ea8f4a80df01bc29047078b96178c0b68707031d486e1d783d48e0f28b479e87c11ea61ec402a80511e963bcc26e836b106a1ebc459873b0e0d470603985208b9731bc5168f3d0f823d4c7a791c1031a3b7c3d8816d1e96172c7798051031d47ee2fb8624a3db17dc31145cb888200ec1d6877d0b9613741b583bd23ba20d20c6c16d009a063411a91c1031d47a63d7883506d5478632a82851ae2226a8e0cf4f0f62084479085dd1e9a1adc0e486df17a106361088f2102da06342ee85e31e9a3d3c35b81c90dbe2efa516c7c11ea61ec41088f2118de3d2c2e88a2d0bba178c7a68f4f0d6e062476f8467088230ac10c91bb1e3106260b6804d046206228ddc63123c128b63e08f5318de3d2c2e883ad02da062c0c78219046208cc01780511e323b7c7a78ef302d2026c318844109ba07541de8805117e21123e0c16d0bce1f045168f3d0432062a516c7c11262087410d8a2d03b63b7c7a787b118de3d2c2338441195928b63e0893104363b7c10e8f4f0bce1ec41088f2102da0cb4637818f1e96119c00b844123ae3ca41978f4704be3ba406b8a2c9ae3230440949318bce47e23e0c5e702da062c2f3821102da24c46b88f1912623d3c31882110f8205a41188c6f1dbe3d2c04d84410b9a46ec0ea4d71847e)) (q (ReplayFast.packedGroup 6 0x3d1c19881d11012201445c88bf0fe20ffc0bf8edf0b9e08bc7a740f185ee3cc40798f0304563cf416387d51e1e03c41098f1903ce05cc0b281c31e9a17f41268f47066207444048805117222fc3f8883307fe041c1b48edf008208bc7a58f4f075e176c3be87df0b7d08ae1098f19073208aa3eac2131e320bdc79883a10fa920de02f8165106e06642c7859902fe495c0eb483782ca1fe43fd88bf11821fb4403817f0b22075a3eac0f31e0606a40f381651e8e0b8c1158f3d058e497445f87ed0cb305fc32c817d0b9e3d4c1088f4e8457079c0798f0302ca08b41158f4f248e3b7a3e0c8ab106d0bfe5048a070f4628320ebc09d03a903c60f382131e32075c78780f11dbe08bc7a7822b01e63c0c0b282f71e623cf42e782c7035205fc3f688bf0ff2201417f83a11e8d1ea62f991ee85ff0b8c8f841d785ee3cc40798f0301e23b7c1158f3d058e08bc7a785cf0c5a084c78c81e702ca0bfc0c28003049a3d1c19887a903ad0bfe0f387ed117e201417f809d049e3ba217fc62d01e63c0c0b281d481e318b41098f1903ce0bdc79880f31e06059401c809b01e23d3c1168f3d058e041c92287ec820f079c17b8f3101e63c0c0b2818502fa17240d48f4d05fe3c3a078c0f3015a084c32482411e06173c01c85b303ce0bdc798817302ca1f0426d8371055e03c407c8ef3059a1f5408347c181e6084c78185cf1e32026c01c862d0b6a16cc2d181e705ee3cc40b981650f8211048f48f4b002e014c77982cd030a1fb445f880503ae0cb415747c181e63c0c2e780390b66168c0b280b50f7e22e43f88185059e1f028f4c43508824872109c2151dbe084c79e81e7042e3d3c3bc80f31e0605942e7803905ee3cc479e82c7030a47a43f8526181e63c0c12282471e1e3d1c0d4859685ef0ea417b525f917e1fb40c1525d8ff220148f8518581e63c0c0f88165230a07447a8809d04ae3ba292dc599033949660a88ef2a4af47543f6525582e61bb4156525382e61bcc156484d90f221328e2c0f31e0607cc10491c4a4a3175c333524fa4121fb2926c1730b4a0ab2925c5a50b6619ba924c45108c215a23eac7d5030a21e43fa52478c62026c1ff9245a3aa0752921c1471de549062278568a47f1e0c33d523da45e0e8c79e522f81e63c0c104820b245e3b7a91dc20903e2082c76f8f19245f3d3c051863b116948a602f819ca3e30cc40e981d10b3200240ce48b5842a0792382c6a30e09102e1ef802c87ab0eb426e83ba85ef3c840798f0305ee069c78782f502e606fc7a685fd034a01c4039801f1c1a384415686f10a421d4419542f79e4205cc1ea82f508160cb445a8f1905ee06940798f030b5a17fc2fe8f511e9a172491442f7865a01b48f88ee90dda0bdc7a948b59e420f5420580f31e06097419f8f511e7a07f435888b4a45305cc0798f0302ca07a431981d3101222e43f88181007a460c77951f185ea05cc00f82ac85ef03cc78185d302ca07a404e81d1101222e43f882f702fe060479e82d90f5d463e00f82b088170f5417a817323e2102c8c751f187aa0bd40b985ad0555172e04e85caa31f0f5417a8173034946163199184916b0bdc41ac7ef1ae20a122e5c0f31e0607f40b281d5126618cc19885cb1ea10f5679080f31e0605941ea88bf0fda0bdc79e8a57116a20d40c048b581e63c0c2e98f530dda22d252bc17301e63c0c0f381ff03d2080476f8f191e9e028c8f848b581e63c0c2e085c924623d32459c0f31e0620d601e87af80721eb677981511dbd0bde0798f0302ca0d740fe86591ea60bdc7a785cf02fe060452b802f008203e47a584e9021d0bde0b986ed05ee03cc78181651c1a38442ef821102fa060452b85d50b92460c7a58f4d05f20ebc02984e923520f4a108c5df01e63c0c0178041007a00e47a58ef31dbe0ebc27482108cb305942e982d502fd0f567878f210cb20f52383cf4f1ea24624382c62f0ca9196640287f901e63c0c0b282dd0f5a06542cc85f30012017c7a88ee90e0a075432c470581e63c0c0f4865984c63c621eacf0f1e4205cc0798f0307aa0aa415686ed1ea648bc0798f030ba60cb40b284371e320cfc79e82d502fe1fc445c8835116510de40287f903a607442cc800903310f564028f0f1e4205cc0798f0302ca009400b802b01e203f407d80f91de600f43d79229055616942d986e10de61bc43768f530ba60b640c187f10fe622e4455889d0fa622d491b843703ca196479e82211e9e0f543ba870487ab03cc78185d31c1a384426d84dd1e960f4c1ea91a9086a3d3435b86568cb303cc78182d90ba6463c7a7877d0e0e19628c7c0f31e060b6401e8e0d1c22041c26d84dd1e9604241ea443781e63c0c01e816505b2174c0c187f311561f4c40287f91e423c648f781d303aa17cc004809b013a3d440ca8edf1dd248ec8c7823b086e041a8c7c0f31e0600f40b282d90ba6060c3f888b9113a08dc7a786bb0eea463a91dc26b1e8e0ddc5a4523781e63c0c0f381e903ca3c62914c0f31e0648a4917c1fd03d24712914c32d01e63c0c779803d02ca074c78c833f1e7a295c59d817c8f5f03cc78180f91de600f440287f91e1e3c840b285910b32065c0cc800900be3ba43d7832d12663c6419f8f3d14ae07f40c18b3b8fe2286645c883506cd24ce0b281e903a11ebe2c8862d01e63c0c07c8ef3007a) (ReplayFast.packedGroup 6 0x3c3c7a8805f05ca06743fe88b9107a47fa21fc0f11e5203cc78182bb02123d1c1978165030a1fb445f87f9100a074c3ea8f191e1e092417292291dd10ffe36885df042204247a380f11e5203cc7818165045a19a42d9863b1e320cd41158edf03e6480440488b90fe2061415a92390e1d08ae11686d10bbe19a431b866d1c1a3844109c143249105ee0ce800903b104260798f0302f63c6408481e903e23c841cc8f3c82f708ac0798f03048e096479081a71e1d042611580f31e06059408488b910120ffc79081a71e1e099c1328212821308ac0798f030212093478781a9073a3cc2084c109103a1fc411580f31e06059479081bb034e06fc7988f0f1e9a099c13285fd1ea23ba40eb880f108222840bd8f4f0e0e1dd47a9874d0bb210de36d862282f703c479480f31e0605940bd8f5305861b940c28005007a00e41518ef31dbe0ccc2a8417b81e63c0c0b28211030a0e5c9114109903a08ac0788f2901e63c0c0b2859302f205ec77980f705460ccc79e83991e4206ec084417b81e63c0c2e98f530b9e3d3c2ea8f4b045605ec2c8816500a6468421a845f1dbe026c8ed422b81e23ca40798f0302ca08ac787824d04b2099c1328f211e323d4477481e90c66075c404880f117221043f888a10f5e0b0416182b51de63d4c798833d0b8217542e483699e963d34274874d0e2d0cf60788f2901e63c0c3d782c31ea60b047798165030200bc02082111e963d3c8c491a1086a195a17bc1650fe21ff40c08001032908ae115833d1e7908ae17b8f1901e23ca40798f03057607c4115433d81e23ca40798f03067a08ac160924284570bdc78c80f31e061ebc41b87ed1dd222fc135822b1ea10cf617b8f1901e63c0c0f483991e410bde0788f2901e63c0c0b8824704c23c847a885f30f621fe445f87ed05ee07fc0fe82011dbe3cf47a7833d0b950bde0788f2901e63c0c3d782bb056a3cf4084c3971e6103c60798f0302ca0bdc79880f11e4206ec0848369087e1f7c3f688bf0ff210dc78785971e8e19c478c825f0dc63ba2338c5971e8e10dc787810906d210fc3ef87ed117e0bdc79880f31e0603c479081bb045620dc7054597886e3c3c0848369087e1f7c3f688bf100a1fe417b8f3101e63c0c0788f21037605941718597032e065478c8599230d10fe0788f2101e63c0c0fe8a571e7910de17b8f3101e23c84084836901e63c0c0dd817302ca10fc78c825b04ba3ba421b8edf0b963d3c8c485cf04020a1411b817e886f04241b482f71e6203cc78180f11e4206ec21b45cb8c76028c11181e4887f0bdc79880f11e4204241b480f31e0606ec0f487df0fda1fbc45f88c1100a204c14282830ce209a477485cb01ae10fc79e46719e421ac47a8443783fe035c3ef8283046f35c43f7410985ee3cc40798f0301e23c8419681091e320cfc79e82c703fa2cec3d4410985ee3cc40788f21065a03cc78181bb02ca07a470781091e7a1ea43f688bf100a10dc0e88f0f013a09a4774410981e23c840798f0303d20bdc798832d037605947068e1106860d0408487df0fda1fbc45f88c1100a204c9039217050a3b7c7a786a1249219c2084c0f11e4203cc78181e905ee3cc40dd81651c1a384416682cf1de63d4c459810903021fb445f8805240e485c0e98edf1e9e18b49248237238b177c337410981e63c0c7068e110211383e0788f2101e63c0c0f482f71e620cb40dd81651ea218cc0e988071182204c70747df85ee3cc40798f0301e23c840dd87ae8f530bdc79880f31e0603c479081bb058e08ba054c0a90ad10ffe12a8a2d07fd03c61d080f087ff03cc781816504a6075404e8ee881e30ffc3d491c51dbe03cc7818e0d1c2204cc0a58f3d041607c47a78f1906a249241ff87a9238a3b7c07882f71e6203cc7818165067e028c79e80c3058e00bc0278f4b0baa09149308f0f0ff206a492f47a985ee3cc40798f030f520b1c3ef47a981e22ebc1ff87a905ba0cb47a382f71e6203cc781816503523c3c1278ee9048a094478c8f51013a47fc0e88893907e22ac40547d5848a461478c47a981e21f5417b8f3102e603cc78187a9175d1f5617b8f3102e603cc7818e0d1c2206a40e18f0f1e9a17f40d28293003e01cc03882ad0b4a1bc431286230a761482084c5d50b9e3d2c7a78053021246823d7c0f31e060594117817d11663cf23d4c2cd059e3bcc4498f5287ff3d1c07882f71e6205cc0798f0302ca1f540d487af1e1e3c641278ee9013a0ffc79e87a906622b0c0e88315100e09444608f51231f20ec8ff43ff85ee3cc40798f0303863d340788e0d1c220ffc7a786d10bae47a2180c1730de20c048c781a4a3d319a433685b30c7218dc2be812f0ad120ce37887568fab3d1c07881730faa3c643ef87a906622eca3eac1730faa48bc3efc3a71e791f561b480f1175d1ebe17b8f3101e63c0c0d482451e1d1ea6079923b1e05196636885d70bfa188a1ffc0f31e06173c1b482f71e6205940d48f0f049e3ba41ff82451e3218c404e81d5101222e43f8818523961eba1ffc0f31e0607d41228f1886d30bdc79880f31e060b341678ef31ea605cc905422b8c661ea2109cf511dd2075e31981d6820f05cc15440f18faa3c3c1278ee904263c6404e87d51e1e0bdc79880f31e0608ac79e82c701e20934083422f81e63c0c0b28658820f079c0798f0302ca))) (q (q (ReplayFast.packedGroup 6 0x3c3c17281a700be0a0c906819483a308ac0e88f3085371794916422d8bae188a115c00f1e4203c479480f31e060ad40dd8283046e1eba0e8c0f11e5203cc78181d10582490c91141d18022003c79081091e8e03c479480f31e0605941158f5104ba3c6404e89331012201c45c88c10fe2207440981d11ea6174c3728185000a0a8a115c1650d621e0c1448815102222e445f87f1103a228c1088185000a0a8c2ce821f8b3619ea108c58f0b2219ea0e8c00f1e4203cc78182830512069c0df86a10d623c3c7a68f510bfe06763a6817b8bb2188a008c109001e3c840798f03002206ec7988f4701e23ca41978073874a3cf2008c00f1e4204247a380f11e520cd478c801104b63ba40398edf01ae03cc781803903fe0cbc79e816502f606042e78f4f044228020bdc00f1e4204247a380f11e520cd478c801104b63ba40398edf01ae02640798f03007207fc12e8f51065e3cf43f787f1118222e440987bf050e02cc35091890d5a10d431d82211e9a175c335407382123d1c0788f29066a3c64008825d02e20cbc79e832d001e3c840798f030b963d3c8c4820100e61fbc4608813050a3c840798f0302e2172c7a7820102f616ac2d19189043e067436d8c3080e7003c79080f31e0604247a380f11e520cd478c8171065a172c7a78201065e3cf40bd85ab0b46004412e816500e606748e59258833b3c840798f03037e3d340dd8f3101e23ca41618f530e9a10da039c00f1e4203cc78181091e8e03c479483351e3205c419685cb1e9e08042e7832f1e7a05940c0803d24b100460848f4701e23ca419a8f1902e20cbc79e832d001e3c840798f0302ca3c3c17281a700223ba41318f510be6065c3fc88bf11321fb40398edf0b9605ec7a7862d0b9e080419e407381e63c0c0d380f11e5205940ff80390b2e1ebc0c08f3105820b0c2e085d50b923bcc1b48f528023003c79080f31e063c3c0d380f11e5204247a382e5065e3cf419a8f19065a0594062805f04ea065432087f90ff622fc46087ed0f5601cc3d7829b02f63b7c01c809903021654008417b82e2028c10f81e480e705c40798f0303fe48dc0518ede801f04247a380f11e5203cc781816503a23d4c16185d30dca003c19683351e3205c4124824504963ba47878f5100be0b942f9819d0ff21fec45f88c10fda206c1508005030a060c0d4923d1e61003e0788f2903a23d4c37280f31e06174c16181091e8e05947068e1104223c640bd8f0f02de0944127822d1ea23ba404e81d9101222e43f8881d111a0a7c15182dd05be00140078f31030a167c0fa85ed0bde3d3c0d28f4d0cb201cc03887490ea214820bdc2111e3203c479481d11ea61b940798f03058604247a3816505ca0a7c40f88ab0ffe202c1158ee904ae3d4431985f302f508ae04e805f24b60762108c0f11e5207447a986e501e63c0c16181091e8e0594124824504963ba47878f5105ca017c2f9829f237e06720e8c0f31e06074410885c10b9e17247a78f4d0da208ac1ffc21710ed08ae0e8821102123d1c0788f2901e63c0c78c833507fe3ba41278f0f04560b9440488b902f108ae0848f4701e23ca419a80f31e06074410885c91e9a173c7a7816503a646140f98f3d04563b7a0bcc5930b1e05943fe881d032e05e414f43ff82123d1c0788f291e320cd41ff8f5101e63c0c0e882110b923d342e78f4f02ca031404e827703b2196440488070e9a22e44608f310ffa20ec3c1842087ff0744108858f02123d1c0788f2901e63c0c0b2824b04a2095c78c8f0f1dd20cd4172805f013a067490281d883a304247a380f11e5203cc78181650c5a16641168f0f05ca10fc7a8824b04ae0ffc78c8ee91e9e0cd402f809d0bbe1b240ce87fb1182201c0e8867183ce19a221fc62d0c6618bc78c8f4f042e177c1498668845b09141288a2d1e3108460848f4701e23ca410885ed045a0b9416f8f0f1e6209447a885ef1e9a17643a682930c4508b62f681091e8e03c479480f31e0605941168f510496094412b8f191e1e3ba419a85f100be02747a681d90bb21b3440488b90ffa06540d492390c4508b60848f4701e23ca40798f0302ca17cc7878245049e3c647748335013a076440388c1231d08461088f4f07fe08b47a843ff82123d1c0788f2901e63c0c0b2824b04a2095c78c8f0f1dd210fc172805f101248640ce422d84223d3c0848f4701e23ca40798f0302ca0ffc4608807087e3c6412482451dd23c3c02f82e5033a1ff445c88a70459165e0788f2901e63c0c15a81a90f5d10fe0b2833503ea485a210c1091e8e03c479482df24c23c6419a837e87ff08447a781091e8e2294116c7830d4a19ea108c1091e8e03c479480f31e06059410885df07fe3d3421f8f3d045a108478c83350b2e3c3c128824f1ea23ba404e81d9100e230445287830d5619ea2cbc1091e8e03c479485df07fe3d34108843f1e7a08b42108f19066a03cc781816505ca06b40cb87f90ff622fc46087ed100e060c90082c10f5910860848f4701e23ca40798f0302ca0924122824b0c763ba47878f510cd2017c17281ad0d4210842a8c7fd0f0622e4453867a887f04247a380f11e5203cc7818165057610fc0f88f19049209147748f0f00be0b940d68421249e060a1ffc21102123d1c0788f2901e63c0c0b283ff1e7a0cbc21f81f11e320924122824b1dd2) (ReplayFast.packedGroup 6 0x15fc09387db045d2eee021808a977317e43134bb78b0e0f6c2904bb59dba3e1c0dc8fc897670b4416c9072976320c43f14baf880a148259dc315022a1082424c65708bb11744244b398c0e1d6a555c5dd0c49295e2c2811302b928b6201809294331ec4093485191762142500c3d907f524ce3ad85fb0a4124663918756922f044c092485b80f2049a421c58506fa462a0bcc58902f11ff61ed87fc8f9f210c3e741299196216a090c12909f20482461c5891185232650e84a318e91fc626987f083a7134c0e948c38d221e32459c50d0a3e1d5a454c7250c261d4a450c5890e461e2a446cf1f214606ac83048858982466228ec51d0a360c1a441c293075521de2148568860b02fc0ac43038606147c182486b82261082433c5530aaa0d5a42fc4d323c9214e1778337104a20c64628830907b13441db84de9077010c06148239196208a41cc6951055110e2218bc117861e845de483787b220b6465886b0a0520ae394872d0b7d209e26991e2903f22bc42f481d80f6049a189c71d062646322c8d1a30b21206e26b85688b230e3c1ab8359054e164240cc5fd0c49202e3938756901314ac25a858c900f018c04747eb8ce609ca2cec8430fd5110e5de84430b3a2f12402c7e505de1f8645d88268fb721fc3d8c8bb0fb51eae39287210b7d17b628187d7119621aa221c5ed0b121c8c1a38bb308862edc3d587570a1214e429d8aab17762ef45da856d0afe2014117887b11961f8459c8a01025a044c0ae87b106ea1e3a402c589092212cc24d8bbf177210a43fec68f090d13ae08a837709d51eae1a3872306522ebc5d88bb30b12245c1d2839f0f162ce43b387ab17851b8e37187e089d714bc2bf812d012a0572221cbbd0ade1c8c2c485ed122e24641c684430f161e3c5da86990a7611dc30e875288ef1da43b385be88871c8c2c485ed071a1e2c3c785530abe19cc348869d17862efc5dc864b0952160421283d908ee216c465885308860ed41db8bbb0a7213aa277c4d30af213ba3fcc4d309dd1fc61df84ea8fd3175c33447df89a613aa3eec88511050aa607c82a8812b0d5409240938126004c04a43258c320c923eac5f70bae48ca3dfc6950d3216fa2f6c5ed178a1c8c2c4891712320d1c5d987d50f1e1e241ba83a107161bac59c8bb117861614096918b0fc2232c5de8aab10f615c429787bf0b1a2efc24886dd0bb20c923eacb390bda2f141a38bb30b0a2ef45558a0102261ec43f088cb10f61efc5df868f17722f0c2518571045d1efe3d18bc28f6304b42c2815b01961a745dc47af8eb61eb62ec87148f570b741bb82ab06c20a6489947a98d061a242df470786220bba371c8cb10f5108629484d1084119ae44382ef108620aa32cc7270c0714ec30f875a8bdb2ef42cec7971785165e46588c88b2b187c36f4593824e0b24091459183c216fa1c8c08b083905e61c8817888db04b43b18585022e0a641bb8337106223143f1815c887f0f6c20f4437918a230a210c4e1024a0da643388c50fb10d1e3b58723067b16241c3878a864b1c8c2c486130b7e1da4341878885ef032c07642a389a61c2c8cf85be853b22143f4429b8a721d5a117c52f0b1906060208180845714dc2bd84ec83a715e41df84ec83a3180c300852082f31dac397878a8213171439c860a80e74954376802b0b7d00460b78603244d003e2d985b701fa0aba002c0f11e5203cc78181651c1a38440078f21002200140f381e9040207fc0fe8f191e9e3b7c79e81710c76172c1a2834724920544779803d058203dc039810903061fb445f881905461b948e28f5282133844706800f1e4203cc781800504023d3c0f48f1903fa3cf40f381710c760d140ff8edf0b960d1c92485c10cdd01ce0078f2101e63c0c00282011e9e06fc7a681e71c2238340f48f1903fa3cf40b8863b068a07fc76f85cb068e4924006c5d70cdd0016008800f1e4203c479480f31e0605940bc807303a23c3c0028f4d037e1ebc3f688bf100a206408482a3001a03dc499829b1de50426039800f1e4203cc78180051e9a06fc3d787ef1182204c3f688bf100a0744787801102ca16740e98f1904ba3d443568284800b01cc0798f0302ca08bc00285c10bb606140208f4a800b01cc117822b1e6200440848ef3053a001214dcf1904b63ba406b846c800b03c479480f31e06059417b82a3000a06142ea85d31e963d4c3a6829a85ef03c479486e10dca48c47a9429d80e60a7479e801114322072084c00f1e4205e4039822f0f5e0a040e88f0f04563cc42fe801102123d1c0788f2901e63c0c0b2803d01ee472c0c28f4f0b1e16442c985d305463d4c40f874d1156188c45486c5247e3d42117c073053a3cf40088b3a845704247a3800f1e420a7479e8073002203c479480f31e060b7c0dd822b045d0a7e44287dc853b01cc008800f1e4204247a380f11e5203cc78183a51e620b7c0dd87af04571fb43f788bf118220e44168813064a0dfa039c0f11e5203cc78182b51e620aec03941d1801e3c840798f03034e03c479481091e8e0b9400881650f5e1fb445f87f910320654005829c82f300440078f2102123d1c0788f2901e63c0c0b281d11dd205e4787826904b63d4478c863303a6201c46088130d620a220bcc2e5034e0a0c40a88b902f20bda0e8c00f1e4204247a380f11e5203cc781816503a2)) (q (ReplayFast.packedGroup 6 0x44c186844300f2049c3eb91b123de31648df8c2696772cec2215245820630ba921d24324ae49145658c7f191a287c631807b16aa044c933d1bf185d1ebe194872f0f5e2462922d24324ae49dc285853d248a1e8c3ce856d15a231a464d84b3068e16345ad8a2510f646c4094926718714a1e3cb91ef15a60d1c5614c3d98d21e5c6354c39822646849438c39187a04b452b837525054a1e8f78c4f250b0e34941c69d0f1d49de9219257248a1e8c3ce92470ada31a464d84b3068e163493b8b5b18b221ec62391b123dd4a062fb847691d70a9401648e991d623a43918347158647bc560838b24ff0ca493ec78b0f1e24643ad87690ece49ee2fb85d90b7d49e608191bb024601ec634527787161cbc194875b0eae1e2c2ec92758ece1c52930c30d24c2110a938c377025a21ec8d88ee8a487490c29d927124e732343cf8c8aa4e3490c29d92478f4a491a937cb59188a315c096837714ad288e51287a11445210e3eb85412362210a936c04d032149ae2ef92598c6a16fa921d257248649646468943128a1e943ce8c9719361c8c3ad86170c3a11dc1c6878aa4b31e8c3cf879512722b2c49b8a1f1916323c391834716aa1d6c62981130c2e1874096844324b201e46208377062a4644774526980f20c84117526782260e2c39781790f1e3164096815b01961a7463d51eb802a47aa932c76b06ad47ae2be80bb23d5151e065854708f5498e096815a825703a40ad80ad02560562930c079045e23140898b4aa4bf07841ac525d8196056a92dc57d0ad149661c584770f15478e09691e2a4af495c564852f18fd495e29485251595490e92187a50f3e3232921d2431916491e3d18c96a487491418683290886490c59d5245990a1e8c63f5243a486311c5688c8d022a01e42b684b9045d490e3d18575188230bc56581150e06040c03c8bbca47f01e44624b3b9676287291ec84f0fed48ee03c857111892cee4eb8a1f144a284c508856d02061c0c59d485787ce1482223c4df10ae111a2a5c7630a9548e632483b508d547c68f8815aa46f16b438752338dd61c3a918d1db02b148be1ed8486a45b1a3c3c443cf809e0f3a914c5e507a5489e065815ea4470f4c2f08468a3430f648d05195897e465290ec6e30b19485e3918788a4170a9c37a52078852123a902c5e924354806257858ca3ff1384308887d0b1947c627f8478a3df0ddc0968ee88a8f151c0ad51e987b6132a8f2c51b091d478e1bd8a56a3b7013c1e851d78de631d28e5c1130196048c7a9c7b11ea547261ec80cb23923d4a5decbbd09c1472642883faa37f040c5de91bb8aea040c38184e0a35b28647a951ab8ac611aa1e2c5370e160f143ef51a1819622aa8cbc76b0f15464e3c5878906ea19cc0b0847b231f207c3f3518b820610828c4cbb308390da61b48120a30f10ac23151858142030a8c1c5bf214710bc34284869e9b02ec7a64f538fca21744554f5190561e227a7c1150622049a7a6c42d08c93d2e08a8319024d3d1e1ec84789e6301241e74f298bbe19a2456c11b115921a643d91b102b5215e42b88689e4317941e847178852121a388c7170b4a1c4278cd181046e0a32787c54708f13c0e397878a9783176c1e84bbd86d2048a5d9c51b0eb5232e1ed8416918b0c545de48c1917222fe04888bb808a012427648b9823622d6034852091630f243ef48af8bbe17843a9851b082d22b608c802c85471c2415148ab8b022f02039c17300e5228e0fd91ba91370b5c5d947fd89821ff2404c57f101106062ea81808e0b170c382489782e222d2445c1b123551e160dc91ac854305948e5415f8b0a057a0cac167032905ae0b582a08333059c0cc419782ce065a0eac16903a907660b481d887730eb41dc43bb875a0eea1dec3ad077905fe0b2817e830b05940c244798b0211e2270c4d109c1137e26884de82c716140b1415b8b0a056a0b0c58502c1160e2c1878488fb160423e447b8b0211ea0c1c165030505f60b2817c8f6f22e43db4873918221ca423c8c1108d1fbe46087ee9113230444d4857915e215a3e6c8af0f9921be45d886e904322ec41046e7918a1b9a438c8c510e1215646288548a97232c2a54841908222b243cc841112d213e420884e8f8f21e43e347b990f21ee241fc8ab107d20be455882e8fa722ac3e9459f917e167a3d3c8bf0f4d21d645f88a28f8b22fc3e246e791621b9a2cfc8890b3d21ce445859e8a9721cc2a5487190ea152a281c8710a0521be437850290db21b42814ef38be2066e0b3819a9dd3045c0aec58502b93b7e297858d8afe1632708c025055d1fc629b85790fe10aa60b982a88457134c11543018c020c020c6c03f0319075e0b481d69c1f05cc8eb4e0d8b12465a218c5870861382e0b99192831f05b40c743cd875e0f321e9c3af07a51bd626b86f4868b05c41a240ff89b203fa0d2c16f034913ce26984f289db134c27644f189a613c2219c3b308650f3e1d783ce87a30ebc1e844898b0e12221f3c3b107cd07960b881e48917161c24544878b0e121a246c5870919123e2c3848e8f2316243c847898b121e223c6c5890f1935c60798f02855f05cc15742b182e60ac2156c17305590aae0b982aa98eb05cc8c1478b8b121e2a3c7c5890f1d172e0b885ca978b05c48e44bc387ba14825e0c15b0a8e11e25dfc01f021d2ef608a822f8a5e) (q (ReplayFast.packedGroup 6 0x120c2654ac396521e94597431386262b0c8f744218206108293cc5630f1920de08a811316bd16062c08836a4e71a4436b526f80ea1062189c11706252b060818ac0a4cf0a641bb836122652b0e14e882882c72b0c0b144478ae60edc223431386ee0c4a210c5750841025608b80951dd131861ec8c60a4c33eb40f990d099b71bfc37e8cdaa4af495c6b7879b1ac1495e3c987a11ac5490e921926124ae43141048f8aa4c307a40ff81fd1f21495e0f881f31f41490e921905f1ee207dc8245243a4863dbc101904ea48f07a410081fd21d549160f881f52225490e0f681eb1eed480e0f481ff1f352efe0098bbea343014464cc5e70321320e00a8025021d21ae2b6886a98ff03041214c718226025452b4c6789821b72632c07b045d318603d91ca98a3103c20085208bf317ec2fc85209897178c11a8190988b347c5cb837d1bc91c6e38d871d1a4d30fe0578fca987b1bb463a48c7918e1dfa560c575158130ee0ed8358985b1c0437f8b209853480c4094c2787b6130420f4c25826649925acc3c7021a08aa32cc3290cb12d4e371927696a314ec30f8416958304543818ac0959f0d548f74acd854e1c52564c3890755202e194880a958f0c6464547d18c761f42562d24724e52b0e8c7847c95830c4421047db824a1f6c93b4a9b897e1b6a511c7b1024528761c488829433048c2c9812714270adc19b4a118642216a4f6c8230fad275e34988cf897e122a464c067177522f663a82ad02b2009400b80c2905b0ecc2b447d98fb222f223ac8c915a10fae1f58475105a22f66468c8f0f26322a416c3eb08ea1f663ec8c9b0f36325a3ecc7a10f2e32621f5c47524860fac3d7c72f07161ebc3a18c888f5f1cbc1c587af0e86324a3d7c72f07161ebc3a1c6910f1d0fae1f58acb15a21e8456743eb87d62d545ad87a116b10fae92b8585022627b44678c7f143e32346208c63191613442ba83190e3a01ec37e81270fae1f6414f882d0c2222f426f83eb0e85233e4f6811324ae233c6428a1d1906318461f85711421233e089856d119e288c47489d718d2311c64b8a11896a01ec18c822e93af275c25a87a118cd27b6089925713da31fc6468c41191615d418c86fd248a10824f6c9ed190a1e8464149ed8b12233c51188e913da316462391ef236221ec93b84af094631c463d84290ff927b6089844300f227b41908315188927b609387a10fae46c493749d7a4ee21ec8d887a124dd23a61c386911c19233e64987af8f42324223ad257248611d45648acb15a2275c5668a9b0f5e23263cb8ad28f5f15b43918347158604b43b187af250e23a4560853b07162b143c784b5101219cc347887b158e04a41ec80cb08f91ebe2c4856d0afe13443f191b110e221ec21192771012128c56287fd158d11d63d78a130f5e233c089924324ae1ebc23a89ed1192286450f48c9822615b45088b53119230945a8880910f621f443f91b10c221ec48f19279184d30960898c9b18d601ec8df8c3696a70ca45a74b518f2e31a24f6ca13119e044c4f68a190ada284461e84b5101249845a944758f5e490c23a83290e4e180c64487270652180c50844758f5e11d4509cb5516b61e5c5ae44758f5e11d4467cc8518fe1e5c64344758226161429d87af24ae490c26889ed16a232246468c41191e187c2ba87610e3e0df46128a1318a6180c3aa91e3025a146c37b87e30fca0a74308887110de233c26f8583076a11d420b84c118ed309664685750226495c61484c118ee032c0b087e30c2246ec6174b51822614ec921856d1422187c61284911852284c30187550a361bdc20b83b509be21948d88b5123c647bc6244c298c3e14ec1b781331852180c3aa85110a2e146c39286f7082e107c1d785e5009201d490d8bbd0afa04040ac844f0ad230b48d14c298c3e14ec1cf83a90dba1b7c31a88af0cde30a43a988a90a361c8420b841f075e0f0c2df8c2d8042022a614c7150dd61bb41ab4c258ada498493b8b5390f646c45a591ef169e2d4662d879718b12d3e1b78a209697311c3cb8c4894430a4c50ac3850755284664a8797192527b650f88c9944a1e5c51347afa4ae490c39188c907161e3c3d789ed0d222d5a4f6c7230f1e27b43488c8093db044c391878f068e27b450c8a11096a128c50a4a11942249da50ccc8d18c601ec9334a1182261e3c43d887d10fe46c430887b124f22844096815b019630c43478c2c942b31943478c5e942304a48d88c4b18aa46843478c4e93db1a4451047af8e460e2c3c587670a761eba464d257248623245088b5316b627b45a58b4f022a01ec8df8b4894230d1c5088c8518fe28746308c3f18a215c450a91ee9423044c5088a19188e30ec03d91bf1849286608983470e4628645a891ef0fc61f9430887b124f230bc25a8c289433044c50c91ef0fc61f948d886110f6221ec93c8c2f24ef15b42c64c398d1e121a5a8cc4b096a314a59dc56d101128666258c5918a615d4404887b236204a461c4a15a36221ec4044a13822649dc9444a11868e28945098a1523de1f8c30891bb1421232639192571676232450c8b5516ae15b43019261073e128c3c7868f16a123263918c8518fe32042b8860324c20e7c464928b8d1e1e3a50cc11314324a266238c25088601e48df4a1982260d1c39192770c0631548f784430fca01e418a8a18a4ef) (ReplayFast.packedGroup 6 0x255c1d7801b0e4e0ca44e0879513860e2c3c5878f060e154c28687570e2a13b40a383ab031e4b2a9b2c5bf26be4d944de4e3b826615a271bce331c760b1c71b536f8cd20d8c32690eaa5970a3c1288939124e0c0c0bb896505324b2a9b2c34713861e544e0535f8f4a1e7c4e04897840207d4106910521b23edc0518896a5fb4bf433386370f11232e26088ca98bf13a41e94a1b8bee18f42df4a178b0e285c50d8c77093e318a50dc4a3096a317a50bc587143e286c24d8a169cfb4d949af8e7d03fa390a9afc1eb26bd4d9674b8e4703e239d29aec3850b954cee2c4933b26de30843d08c169d6f397474b4ea1802600740614e99a6ba3a640fe820b1d413a6672382051cc10dae02785e106d5396672c8eb703fa3a6272dd3651cb54dce34686870b7d4dc65298377148d4dbe2c4936da676308a9b5cde71be64da63cb8df4a6cf05cc0b8835a9b8f161c2c48a791b8e12d46c246478c8e16fa983c05f260d1e160b38784a69f019c0454e139c264d3a9b2ce9b03fa3af29b1d2970c154d860b881e50b6a00b29afc1e91cad4d767648e970402395a9adc5dd24d94d6674782071d65389e9ac8e211c4e07f470c5359a6b2391c1018e56a6b307fc1048e96a6af04b452b53558bba4d4e0238190a6a321d444753438fea1ee40404c5d88823172758c47314e5156e2ad85591875397670381bd1cad384e7588e13037a3972758c1bf26853a762ff81a49c071e5c57d4dfb9c0637ec72381c11c0137ee0e381bb1bf5380e7478e4f037a380a735c413011d39a67358e8f1cd206dc74e4e7193aa1e6c4e04e6b9ce239ac0d98eb09ce306bc0e48e70834716bc0d1802ca69f391c70081c51d394d362fe81a4a697019c03182709c7f38fc7478e47035239a271fd34b1c7e06ec735534b835e069c72748a38b9a228a9a4c5fd268f019c0d253458c6207529a1c1cb1bf54d063ab8622a67f18bc32b533d9cae3a5c0d38e6e9da7395c3bc8e609d9f3b4c76787751d913b4e3bc87771da54cee99d87970f26304a99dcc1f0f36305299cc28f07554cde609879718414cd6927886ca6670174992533180ba066a997c63303a94cb62c3845b098d4a662e486ad0bde4a640bf532b8d5a4ca62f7860c90db017c99246e78dce21b2993c5f70b0e162431a86c50d3d4c962f98198a6471e6c6f452778a4a49da990cb47167e1e5c5a2531f941e281c3cb8a0ca63b066498dc60d263321e4401531780c6034a98ac03902f90bb616482cd21190bae176850105d54c4e29d8090a3bf00ec1dc91df01614c4601a9180a61f473c32b530d80724602985c40923ed4c2602f85f1260f0a1c9068198a60b163c2cc86568f77213c3dd501fa60a407c169906aa60b0af415d8ffea6070f6424d8478a6030b3415b905aa5ff4bfc16682b720dd4bfe83e82c1225d4bf631a86668d171a2c1f08486a5f715e421484bf0cbe0f2423152f9881a176c02483d2888f149c22352f78bae177c3a952f589ea13fc2c686e302b94bce2be80c102b142ae7d0905f041a444a81ec0490bb610341e84f33843a4b0a782cf3320f641140da8f049e673ccc0d481c11e213cce79981ab21553c2e78581bf0366072c77b4f0ba07a07140d68f0aa07b40f477d4f83841206b47c152f1a0d208247d650cda19a43a484381e92221433686681eb03fa4152866d06503e243327becf7d210e3f240ff91109efb4bc47d481fd1ef94bc6104820320c94bbe1f483b8a5db4bb484281f31f8d4bb60fb81f11ef53e5e8738f970412414a96bd2ed25ae3e440fa8f76a5af07ec96b52ed9f9642240f990eaa5d74bac0fb820920ad4bae7cc81f11efd4ba60d681b320bd4b9e362822ca5cb431c83081f12215423e97292e7211e081484052e783fa08048b052e5a0c24464105910aa5c7178c0c851ff8a4a47fa970c0ef25bf1f3c4434b538a4a2d4a96ec32b07554b6e514827b178d4b668428fc703fe443a96bc20d209d4b5602691d2a5a732d41bb8b6ca5a3416484c81ef20d14b3e7c09099040e41a281ec1b92079412e82592cf03ea07cc7d952cfa0de07ec7b9504ba1aa412c1068f8ca59b4b34967910103d241ba967c1ef03ea416a966d0d52182080482552cb861e41aa964d2c9259641c41688ffca5970b3c1669024a59344c480f82d920d5450e96491430e7644b2964c7410e7244c2963d2c71ee607a47ce52c783e607b482d52c59f1a43040ff904aa587178c8fc447b88f64b0629f858ca57f1e343c7872d08ed4af626386df09061b5a95dc05109e54ae6028805509d94ade2bd87dea56b0dd43398e0c98574ad4326864b18554ad6666864f186933ce679879719e14ace34686dc8a871f9c40f87e50b0a032c1ec886f0a8611e2958c6ed255f177c38752ad82023822955c79f19c51bc615586f30de21e2a612c2ad18494aa638785e509d915562a9855506b14a9e3c98ce89c131a443c7878d0a161cb42a984ed0ff2179423b45ed9c1217b2952c4cd0996074e29b81d2a5471e7c67352a18096013c27651d786b2475c1a9482b90561e3a625c04d18954a7e23b88398f1620e43c64c65896a319294ec4c10d1e1b7294dc5a505550cf63b5833ca533183494bc8790fed4a563cd87a1166d11b61b0846ca5272ec419b52918f2e2cd291ed23d07714a3e0ff820d20354a36575829915f14a263dc8894a50f))))) (q (q (q (ReplayFast.packedGroup 6 0x178490d4c5f806a173c0c1405380a6317aa28c84110053c862768f210ff1513e02891d2a89b2224452544b8dc64d5aa24c1fd2531511e0d89332a88b03148cd544382e605c41a9544180da06926ddc5e10bbe1f7a6c3c5ab0cd135f66be84b3093636ea6becd87094235f2a1fc63b068950f6637846aa877192479181fb040e430aa1cc1132322056a5d8cbb1067150de031802ca86b044c08b8aea876f2a0453083b714d9488e9118464879f11541e754338b4e00b2077c4b501dd50c61e484f2917704b485340a1814210ca02bc3c711764a8495c8056a85f143c2b4542da5f2119a915cb5924564e4a4eec5630aa648cc1e489dca857198c0608468a853158c2a987f1077e48cc4eec5df08c527663f883bf0e1e176420b449d893a129425b8afc893b276424e89dca84f2c0c58a849f13c550960898420a84704a42a354218e02335a66dc6910d3a370a42cc85919b6339a8c7c0cb084a463a10dc21b2789507e0f3918486e30dc40ac541d8bc20f3242cccdb0e02375a19bc2cb05720cda222c4b1015e216422254158d26122a8c7c161231e5052a0dc3590c8b19142195419a34615a2a0bd16508823f1aa0ac49908f1502e2888788842b441410a90d899bb502c66e8cec88170ec4205485981d61f3c42c53958e5e0e543a14445896202bc327844489f7161421280cb09324e540ad84fb10e21f8a8d6c3d9235918862eb8620a823154ca084ee98226025477482bd1009504e42683baa823159c0ac540f809a4f0a91bc5a1246d48ae456922aa81b454c169907ea03f407c839912b0582409aa05ccdd0e023772a04c1d10349501e2d385af0c4546d62d091b48b6316a42d88622a80b0e343a14ab5956a01f44ef520580aa4812a01c051031d50062098628a7ff014497153fd8b4616943b853fb81f20aba918c57b09e6217c9e69230a7f345fc89481fd21314fde327827f27eb02bc7d5522b87be48aa9f9cbc50ad14fc631d81e4a7df05b40b88238a7db0dcc33653eba7d60dec1bb8d26a7d7358c1be8cf6a7d331442674bc1880e2f029f3c1330ed60d629f2c63b0ccd4f8e028810ea7c3142c2868306a7bf1bac3b853718b4616cc3874a3da6e20dec1be8a3ca7bb018c0454f0387163c0a9edca3305022f3a08cc3030616046415753d9833e0c2a9ebc21527894976089925ca7ab0ad481153d38e5e1e3a9e8c5070ad14f3e2c48bc5014615a43b481e4a79b177c2f084f2a7972b6c1b08af28863161421853c995f20c4c57053c783b6475a9e2c0a301854f0e2f3818ea7830d8467b53bf8af64e6e42f939a9ea31a3c7a84acf959e30529dec7e50f6228429ddc3e3091d2b3e5678a10a77315ec2b453b78b0e0f6c91553b583b609ba954c57b2552209a94ec0a704e93d463fe929d0ac610bc30d8f50a7670e1c70653b194a228445f353af9a0601ec522538189824e029d6c0c5272d4eae14a83aaa75319742df53a794a6032c6a953a58ca202bc222454b8982152a8f4c41d23d2106a9d1c067011d4e861a982f504dd4e7e245848f07b6133a5f7ca0900f62fba66ec6fd0dfe33729cec36322c14e6e8fb84f294270b245095399894e29729cbc1130202047c0955395884a032c0ad918f08f14e4e085810d00594e4632786511acd44de8339245219d43c687c917f03e242621c9c3930ed630ee099837118750cce89b90f1227e0ccc8b05137a26e43ac19790d4a26f0cd41989136a71f0ec426a85208f2309441268790a71b091c122830aa5a34b449c6820103d243e29c6d12903ea434288ecfad09ba3d8a864d0c9040e07b487950c9a23a07ec864538b8b4616ac31353899ed63d7c1008f62861305cc0b78308a2c7144426b82af06114576886911709ba4062816d02d22ba13748b15387883e10642ed921a94e3018c021808e811312c4256849714e1021e04380010111152e349922e886304b42a540cf819e10c29c2c90f122200b29c1c1df03b6030a9c0c69323311fae06287eaa53306fc94c530983664c22210c703084146fe29491be942314d450848af8bae22ba0d1c16f03454dfe022808aa3ff15b48ff42ed85a20bb2922c1e924893d2e29a8f4a98bf179462f52e78bee4b9a9bec04723a53d362be8f4ca37714a48dd47fd8b121ff20c0c1650301471e0b991c689c3040c297856d09c221949bdd1b114ad4de6396872908ee1ea43c6522b89a648aa976d14f1f6e11048a4516da2da45fc2208fcea4cb14e495b504586de04cc1c392649e2306944454eeba59240ac15a900491173c2c775888b208a06f47884f97a5da3e5a9bbc28f15914dd603c822ea6cb05d496b820b25d50d2e1a58568a597489c86f82012185489e0f481f5220d429e1bd92269e473e7c7de81ef1f1d3bae7858f2320ca06ac8534b51875e0ec45a8495da5961e743d185bf26be25724d9c5390af613b24c7c53909d925762df936513aa27342c484d500560ec439183470a420abc29c853b0036008c046802b021e2444470895d136623fc4c78113097215b4081807b23fe3bac15c822ea6cb16fc01580230a1a147c08e9365139a0ca44ea85bf075e00ac8cb878b0f1e4dd41578553060613b40a3825107554dd64e68715065224629b2c02b004604741c589d496a72d4c0ae52cb8b7e4d944bd92cb12ca255c4e0846d12114b2e2df802b26ca0abc4bd935f137a) (ReplayFast.packedGroup 6 0x2cca945c4a3236204a4787878325155256a4987a30f3a2cdaa49cb2f0f2e2cc2a48d4910f461e7425c92771bc95246a478ddd1676364aa47c5710f2e20246ca548da336095c8f8548b86b215a4124824b0a1e123aa44d4890f461e746e954899b9a1e5c6e55487a90e1e8c3ce8a96a90f2a3c3cb8a90a6d3521c3d19368a90f37cc3ce8df8a77710a49dd54859ba21e5c6e75483952a1e5c54954818ae215b46f0547980f251e2475c53909dd22b605d80bf115a0c2c183819f11d551fe794846aa8fb19cc8f8547b80fe2312a3cc315024d480608988870f9e21fc3d8887b23624804093542f86522882787c1292362032c0b0815f09fe3c3a981c11302c11b6634993030ac612fc38b868b0762468c32f84630bb61b62981c587085212fca1787168b230e3c9818590a8eb186ca3a5477809a086aa3ac6150b7d20b626a882ca84350846df54739aa2032c528547191fa498c58c546f9202498c58d546d88d6119c21484cca1df45fc87781ef222d51ae2f2846aa8d310a4245437182660dc2425d3b125e51f4e3e9884a89bf15b426f54678972128c6895465818a032c4eb8d16919f031421488cea4c7134c2c38429097e1a2c93148778b0e21daa31c3cb09d9518606289d6a8bf161c21484bf0d16465432f865b1035517609691ef02b603140658d1913af10a44eb5415885212f47a553c988b6114424353b18afa159409d846aa607068413a52c1908e224295ac24b0f194a2e2518546a507032c934c54709fe11f2900d397024519962be80c10cca090c2f4846aa3e310a425e922e93bb04b48f78ae724ba344a23cc7e72362207c43d92c108f11c662c3868b103514fe1868916863f074c53143138f361e943d0852d06262a3c6fb8b2f02260c7c6b393b30ce6237c34e8dca863f0c4c3d287a1165e1e6c6fb8a8f0a5a04b429f8dcb0e3246c443d831f1b62150e2b79200863f1e843d283130f3637dc5978a8f025a14fc6e587190fca1ec4089852d0a86364c03d831e8e3347bc9ab8d2b06ea1cbc941431f863e049a2a1c429097a1a74917453f82261e943d0852d0946032c0ad87e50fce46c43d8881f10f649dc2c68ddd0a7e15bc9818db11b26074c0808917063f0c7c67643138f361e8418991f1152e2cdc08987191ba6150c6dc856f095e27722a1c5870f421e6c4ea89d3026615f421484bf0d16428c6cd84b50a861ec443f92771bca134c931d2fb2831428e25f84290d16161c1ed90a31036197c1e09194903716fc8d1881a8e33128c08987a10f361c642a089dca3e323a418948df8946032c46f858b10f6056c7a8c5410b19237e06591b10252058495a854686271e6c3d083130ade237c54b8b37095e044c4ee48df8ade14b446f8f5093b31cbc1c5878e91bf15bc09688df095e163443d91b1025247bc4ec84252327032c8f848df8ade237c4709193094e125453087fd14ed464e2c6887b23624e548f78a449ea3294457c84af022649a45f349d993b2044ca1a8b190e5e0e2c94549d982b605740628375272a345c34787430f1a146c2b1848e8ffb1a3c7a887fd074249e2189c79b0f4214b41898a97166e495c6dc8113025a276438c8dd3085212fc7a58d9b00f6464c3f291ad82b60314a0a51938f62049c18f8cf49e9715f47a5471982261e6c3d080cb0e32056a7a5c3bf03a6051423249d98f361e8459b8113152e37942b689d913bb49a461149d98f361e8425184b51ba6366c39bc4290a951c663f287b10a8728446114313a72a0c4a238c15b0a8e1504094887b1dbd0c4e23887a10a86351c68683131999150e3d08733245a150ca318d168a871e84399922d279250d429693b101961cdc285851b0e321ca44ec89dd1a0633f42a1926293bb032c4ee8af91a7601ec1ec8f531e95276626189d893bb0c4c5708733063213ac08092a88e6f1e84a1a8733245a4f249d880cb0a5a27748c98d0315d633f403d812d02b650e439b8542a3271ccc06589dd0f4214b4a2e8af9063234ec03d91ac93bb15ec1df81d309861fc40a2846513ba108c8c9545d819614b48f7847b8fce46c440f887b08f65166339838d0f1d4f26a2c93c8a45b30e428d922ca79314b453b8d51163212d40968d8303a6345c1bb831902020252916d3c92459516625193b1a8c22912238d39508e1347e065871d82b6162e3f391b1103e21ec23d44718f4250d42388a6d1a8e2c4468691ef0fca1ec45088bfe88e31e84a1a8471148a2bac68f856d0b1649a45ee458b894612d468b94591a0511c63d0943527621d7ca32851b1872517c38e87a10a5a162c238945ca8cb1e84399946528be4f2625f93c8a8bf517c18c946714a235642b6937517cd519e09691ef06ee2d4c3f28a810f62284460654658ebe1c743d0852d0e6612442c5847127925176a2e8b18a793158c347868b0ffa1e3c1d086db0dba197c31344718b0a128c5288a81025a47bc26887e30fca21bc2388870a7631e84a1a946128ca146c61c946309464ec49e454658d221e22a31ccd706263542a30ca3906262942a2fcaf906ee516a61cc429097e30e29d8c3190a5a4ec45408d59019604b4a1c807918194ec693b887b10fe46c43d891ef2761517653b8d5123de1f943d88a11180d516e57c89e716422c6409684a316a5516621487fc90d7040c4355457854a03faa2ac5f90c454de69bc878aa8a7)) (q (ReplayFast.packedGroup 6 0x12e418d83570bda2b321f0d443089e0c7c65481330f3a271c60d91a306360d5c2768acc87930dbc1c19443290e14bc08981330afa308403d83c907c2524434d8de487c3275403d84b506521c9c297811309a614e4405875b0e161c2430391c92912161c21485691436468c1f08c23091e0c6c9ba80c513690f26a438c2100f60dbc1c194430a5e044c099857d0f3a238ca44858708520f24a488ddd0d3721fc0818a228793271c19487270706134c29c856910161d6c3b6870b1436306c049831b1e5e1e0c79b4095889e521c2978113063e32a41e480951a6637dc18884b90fb617b6297811303a650540809489024a032c3eb87b1236221fc2f6815a812b14bc089879d1a560c4438f837d09da37740818125012a1f5c2a485972516160ca3e948889db14bc08981d3282a0404a44812525161f5a1e4c313089e4da4a43836f0a5e044c18f8ca9026615f461084b500f6210c4e989d51a6637dc1888f4f15a631943eb94890a8215b48d88587085250e46f28a57018a134c29c83750ad21dbc3b683e309da05148eb81df03b64e4ca3f93bb24ca1a6c1e4895c89db15f40ac845509d90f8e244800507c622fa421c07b0a5e044c3ce8d2b06223d3c4218c649843364c3ce8d9a8fb7379408187da915b22b45a8c14703a517b62a08ede889f0c7c099857d06260dbc227942f062615f4099831f06de113c2f68a798a76130c5a8861f070a0a4ca2186dd0dbe1a34343865f0b7e468c3908a7786ae1bb43a948ad8266130c0e98b591e96042c2b19367115917b62be8133063e0dbc65485ed0db30e1414994430db117b61b785ec91c70f6424d852f022601ec065928b15a6472c23c87c9272d17b61c28a21061a024c2f68a971b362b4c6e945ed8a5e044c4718a790e3e0df42f68a7700f6319479c85411dd117b629781130b0a0f645698a0d00fe17b47a74ad38a5e044c03d8c65019626d253cc52f02262914a3293af18ca26d62a0943891c714bc0898a611a062fcc6c1807925161f5c7a7444f8a5e044ca418df913960a4c51086d9061a5214251928b0fae21ec48b812724ee040403d8de103a6365a18fc3130f46113c18f89b511c50c7e2278179063e1e8c6548313136a0d1c6ed8ac11a5126d6474844f863e1e5c2b887a3026615f4189844f16622cd4591836f0a4a27a44da942f15d926d64808903022e26d458484c30c3e428c58d84a30b1a21ec8d881290a8e26de33982930db926d608b890111562c6c14986d8889f0c7c3cb87a31952044c2278ddf0842264618d8c1c889f0c7c3cb8ca9026615f41b78991022615c421089b7136a2a0c6328d8b214637042519375181d0c7e3d18313063e113c47488e3868e2cb2227c31f0f2e15c43d18ca9026615f41898b31166a240c480946f06de27a4251844f028a043408588ad295e2c245768117115522b629c84c30c3e0efca5648ab8946032c295880907b221ec23c81291155113e29c836f1202240c26981330afa056497988eb131e2b4c385845508be113c1b28ebd1b8e506218fc4d30f4604cc2be81130a5e0c7c2c4876b0ad210a4189834711d24ecc5468dc90ce6237a18fc8e302261e5c2b887a3195204cc2be831306de0e0ca21831f028a22b4a438df5139214e4393880b09d2307418d9375092212d47a684651b2a155c91548ad8706510c3cb8571295e520c4e88c2124c60c6c9ba84a31ba10c7e1b787970f4604cc2be815925e602fca18831f1bea2724456431f83a60e0ca21811309a6136c3cb899114f214e4393832911d6263c3ad870b075e115422f844f0c260c7ca0c4a798f2e15c4a418d99184212d49ba4991861a2882471c52f02261e5c2b887a319520c4c71e810111c6521c6968311024a1ec443f948f1dbe50542518dcc91c70c4c65481131c7a042c0a2810106de14bc3cb8571026615f4769853914f2158ca5e81250f6221fc76f849108ca3d2c1d784e9079222a48d188e31012264253cc1010a5e044c9b394bd024a1ec443f8edf14f20e141ab4a7998ea49542dc87f124c650a4531849b14f150a640484a31b093b4e08994bb070a130ca1487f124aa0d5a71ec36f09a6136c3cb85710f4604cc2be815925e6074c05f9431297614e4475898f0e160ebc22a845f089e0c7c2b48e3d290e34b4a5c8d949c7b52f46e391a302e6510c1cf901e9b8f184c392875b07521b7a18fced3063e38f41698ebc863f0c7c6e354bd86220c6c5ef54bb8f2e15c4a418d991a6252e625a807b062208baa5bc347166552d62f38714a96708fc90f8238a963081c7bb54af8a720e0c194872710160eac3ad84e90da21b5423354ad882e3d3420554ab93ce12d458354a98056006c08754a781f24f8aa52ca0500f62faaa51c5dd0315528630b875aa8ff13a4a3f549f8bbe1c52a18cc99286206427f1c3b3075e11aa456c36f070a510c1948727115929d66e484b914e93d6e7ad80e11fc52fc6505807b17e10c7e251849b063e2a0a95ac4d909ae0ab2654c13306de32a43b58179068e0e1c1ac92b525b9527654687a3152532a66548ae30f2e2b82654c313195233be91d8cf50f4633ba91dc79d0f2e33b2654c36f026615f4679838505262884a21830d0db250bca4e8cd9147633d45eb8ca9094648eaa4ec52f02261e5c51c8cd717aa4a2c03c87d7024d526e3ce94998f2e2cbaa4bcb350f2e) (q (ReplayFast.packedGroup 6 0x1e8c4c88c648787366c3d18d94827304e409883c3164615b41898b3507c62cdc1e5880916121964205caed08da2b8a1e5c7630ada14942688313166a15f443d887d236210c4308843723de108c576829307120ca41d5835d02962b8c38184df24721dfa1e1c52f022604e409883e307860f2c32c945d236221ec1fc84a30e6e196468c8dd308da33621e5c13902620f8c09683130b0a37e46f194810ec613441e587e3236221c443d842307f2128c20543cb8e6e22fa1e1c52f078610a425f83cb0fc646c4308887b07f212d46cd8d8b237633021fcd2770b1a15c46f243cb822604b48d643c38a5e0f0c8d883f910f615c4a148ede8787044c0968a1d02b61ec4065887f1b0a2cec6e0413982620f8c1898139166a240c4808a170a722c2459b8ae30a5612d42b8846d10122bb443f83290e4e202c428875b0e121c2c3038613157e16fc03e868514022c6a09cc13107c60c4c29781390226130c50b9415139e22fc1aa83be8273044c26980950afa0c4c1e183cb085212fc34592fb0d0a11e43f187e5086e1ec429f877110ee04e409d88eb131e11a437b83af0c9216fc4af89d306c215c43b1877e88f304b4a30815a879714bc1e591b110f60fe42b894290b190fe66cd88431ba50f2e089812d02b6032c6c28dd319b212d403d8571045e0c6c60443c3822604b46fc8d990ae222ac404948510f610a425f91b123590cde1bd812d0196128c85392f508f104c61fc879707c60dec3b280950262526c1e18b21066e1964575943523de1c7ca2d859d23e223443398582866f15b41bd8765025a2c1ca55833710122d4c58c887b0a0246c42cb85830db2057a1e1c797026223f447f949b07f20f8c1bd8095142e14e458394ab15c20cdc58c8429097e1a2c97d86850b7e1c2439088eb10161d5c154928d073e44ea19bc52b025a210c853413187c604c48f187e50f621f8c418852f02261e5c1bd87650f3a04b491d8a1900f2306a098c3e307f204c41e5853b0c3e0f0c261861f23c61f943d887e3106214bc3cb84fd094636fc19b8cd689fb46c443d879724ee36fc06589b70b150f2e1f183f90262478c8d8887b0fca1ec43f188310a5e044c3cb837b0eca04b41e584b500f649dc50c8ce08797478c3f287b10fc620c46c48cbf066f14bc1bd8765025a040c2708337122d04c68f187e50f621e5c04a857d09a6285c27e8429097e1a2c97d89b50d0a14fc3b88877026204e409d898f08d20ebc1e5866325c616fc0f2898d128612d47cb453f8a7214bc384872111d61d5c080853e8d0b12fc32d868505261b6a27ed1e30fca1ec43f188310a5e044c3cb837b0eca04b427e807b1086049c0918a1319ad13f650b87e50f6214bc089879710b632fa277c52b10850fe63cb83e306f61d9409683130b0a4da4a4b89cb022614bc8f187e30fca46c43d8887b07f2365c26183bf1bc25204268927710e2128c211840b8a9652121dfc3bf16b2074c29b8f4d0202042c205926f02450fe62ce88d1236221ec3f287b110a214bc089831326d21e5c2be84b500f620240938123290204042698843290a12fc97d83f9119604f4919887687f313bc2798509076a1c5c1fc867309fa160a465d2fb097e33c438782c9056e1bb489a4843896a032c42143e3812a0c4c1f18d6d119634f46b7853b15f61e8c6b4861f142e356c511927709460f0c6a94a2390fa18448dd8cb8919702541f18afb119635a43d18d6e919701ec25a852f022602541898d6d1ade15c440488ab10fa354c30888cb159a356a465c57d136a518490043e3812a1e5c57c87970f3a02546b380950f3a1e5c1f18113162e288c32c861f0a761e5c6ac8cfd06fa2ecc43d9277094635441e1d19b1196309c1e193dc97671e5c8d8928b02c251146a84a23942e359a1f1c52f02261e7404a83e3176634dc5118d5700f649dc43f87b10246040c6594bb38f2e044c69d8d59096a01ec2b688ab1aa212fc4ebc09300090f8e3cb879d012a359c29781130f2e025469d8cb700f60f8c404854113ae1f943d8812706362f9a4ebc15b018a275ca3943e3812a1e5c58b8d3b00f612d429c852f022615f443d887f110e46c494587b10f9e35440938123085212fc1f189b527592c5e3cb8095062635aa569c4b9096a3652566ccb9237635ba564c6ed0e2929e625c84a31a99288e25c84b51a6d216e5f9831b10b5287609681130a5e056c0658d851b8201ec091810319b1286e2848bb2942f14e4261861f077e074c20d841700d24dfa4dac4bf0852134c2be8147027a052c475887708d2196c9ef48e386522b2246fc329143922fe45f8dd123c62c5a467caf7115a044c2978122917f032c09690a702b6044c59a48ad9a7201ec57b484387b211e23edc66308d51d762518f0e8db319cc467469b897e1192276c0c10cc60f860ed82910eb90c7e7598e4f1d5a082c50b409586260c7c04a94b70a5e044c04a831f06260d1c9d98a930ce6237c34e8dce812b0c7c04a83e1089f526c59b43e1812a0c7c099857d06262cdc599836f07c250bc590943514f215b44f38b0711561b6458c43e1863e279c1b78313166623fc099857d115a51c4a558b0707b2032c2958479285e50d4575837d02c10f2608191fe812b0dbc227831f195204cc189948726d202541c187270652510c1e4853b10161d6c30e861707c227546fb8c232346) (ReplayFast.packedGroup 6 0x15bc2578ede95df1a4c36d436982060da48dd4ae38eea307a3e9c19304e9041608287d307792b4e53a91e9099d0f761ee841c959b00a400d80c294f3009c00c80c28bcb17948ed4a758a76133a217c42f091d288e00a8a22943b28743d287a11835288e05394b2943b30643d18c1e942f2eac3cb8ba894271e7c6ae4a019a2a353c66a846d1b9d2776637818f0bba10724ebcd2513a71e843cf8d20939f1e945d247bba5be03aa043c5c707ea021c3dd83b893971e843c9879f1bd5271690f823f23a526de5eb879b179d26d60b69433031d26b63cd87a119e926a6757873b1da1269637682aa932315f421484bf285522be2e387850772211c3fd43bb8baa1fbc42383bb030522b645788ac931b4a740f240578a6e015a4c0c64303c923f647e907122720b1c89848fd91fa423415a915291fb0acc15d907e8863128c21848ed87161cbc29c927e919f18ec31b835891971c544c7870e9187011c45fc5dd031d22f602f819891633ffc162907e915f22bc45881fd03fe3f2a458c8af1f56082485548af841608341008fa0915b22b44578f71041e42aa457c205296122b68338f7f0406422242bc1d110ad0bc638f82f091570a449b986d690e31bac9fe871490b704a48d891929087134c26b87148ffb128c3ae85470eff21ec0af47178e9a176491b86268db3005c00982ad0b5a06921ddc10307751a2e00b8015067e08640f285b3055d00c601885c308821a161fa83b88bdb0874971458ba04e40ac16a8ffe8b0b03449dd453f8e5e4a1227cc61d0c2e11da0afc16102be13e47a843c3825246c4941412b8256048c098853f094612d425c83c28a7f048c095853f0262161458c43c395fa0f0c58a4585877e1e8c58a453f82621c8c295887b24ee032c09180950afa14fc2c2812d02be51642a3458595f22bc42b887a310122bd450b8aee8a7f49dc39183750f161e3c3b386730a7e04b42a3815b09f216342b88b2111fa23fc29287be8a8f1f9c2c5881f09ea11f229fd27711de23b457c8af10a4a1ea43d18af48a57032c8d881291e1e0dd43c7867324d104ae0918313012a2bdc0988b330a560e343a1812a8a570c4c3978ae908da2b7a095c7a31659048e09881230e464a1409545258e1614e4458450192ba271226fc53b115d11ee1c688c288f31cac9054437825e22f2211c1fd1f050f8e2948bbc825704c4091852f0afa0f8c09591b110f6108c21b853b0e4616241c6878f0f161a642b185670ece11e424884b9134e26943df83c125ee118a23cc58d24ee15c46df89ad135e0a8c3f844378e4610da211c12b07c604c409187230a5e108c21bc0cb094611ea095c3e30262048c3918113012a10dc095812d23de4d5c0ad837501961e3c3c5876708f214ec39189ad135e345c3df83290c3a1d6a23cc12302621c8c1f18095086e14ec095935706ea044c096815b01961e2c3b384790652202c3ad861d09be0eac0a384fd83a61c5226fc3290e461e3c34c878b04a20c0c0b984770f46269a23cc7a313b904ae391812a886f0f8c09881230e46044c04a812b025a056c0658423884610c625c84b51afd108e26684230862360a211c4cd084610c603d89d688471e8c6bf412b94f204ac6a887a31a990ff603d8a1887c704c41df812287871c8c29d86030986285c30f83a9073e1d4c36f878b0bbe49d21dfc723280904ae08980cb02b605842a083751dbe1e3c43d86732845048e297811302620c4c095812d02460efca0a919b245a5204062815b0fc646c4308887b0b1a12e46f98ddb237633aa1dfc123025604c418983c3077e0f8c2518a7487c746c443d87e50f6214bc76f85712902373c0e980cb0b160404339891719e20e34188878f0e5e34ba1dfc313026204ac1e191b110f61f943d887e30c22048c297811309860f8c2c684a31b9e26a41df8dbd237633521f1c52f0ae252044e583be878704b408983fc824704ac297811302620c4c211922d07c60f0c3f291b10f6221ec76f85712902365c03d812302020e3434e878d0f1e1d9c28592a8878710a4096811326ae056c1ba80c50785108e096811308460ff60ad83fd019646bc3d18dce884746c443d84231b02373c2b88808884746c443d852f0946210c76f85711b2d0ff609691ef02b6032c9ca8d1487c712e425a8d90825714bc0988095062635ac2b8812b07fa353c1f184a324390ff64c189810ffa0fe63d18d6487c714bc0898d4f0196128c0b0858d06ea21ec09485470ce61e3c3978cfb247e2f92095c113026202542be83131a7222b425a8809115621ec43f88871a9e46c43d887cf0852233c080922d1aca0f8c09580ed06e609fc62b43e3818a0e341e1c69d027347943c74131826204e41e18b310f462cda1e5c31b26e90f0e2978113027204c41f1812d07860f2c1fe815b0fc646c4308887b07f212e46fb8ddf237633ba1fec0c50196466ca4443cb8226505467794890196128c0ad85ed23620c6c43d8edf0ae2308a1e1c31302724da4297811302620f8c04a857d078601ec1e5949110fe1ec409183fd1bca040c67743fd82261e8c6ef91bf19dd0f2e1e1807b15a614bc089853919de0f2c3f291b110a21ec443d8123024e3d3c76f8101061a15c44c78d33076a1c9c59c83fc879733bc29c83c3022647bc9ab8375079634cc194872710161d6c384870b0232068431243cb8ae2)))) (q (q (ReplayFast.packedGroup 6 0x15c3d78723071a2bfc34a8329067a1bc41df85970afe15243d18c4105322d549338377074643fc35d86bf227e42ac89e45978f5e015c391833d18a631643d183bf18a915fe6188c4318aa11b45ab454b8a720faa2a4cc2f0f4630d2281c045021d015e3d7832900ae2d2c02b8503144e015c2818797144915161be871f022a1d9414c8ee88a070c3423a8115088627b43eb91b110462d243d8887f15e22d3428187a30f2e15c464a937518ca214c2518c6b0aca152c63e450388ea045422189ed0fae1ec443f8af1061a46c44118b49169a326c1c2844313da1f5c41187b5022a0c343ce871f16b60df4281819305e1140e2cb91b10a5e15fc3ae8a5702c215042a28549018a4dd4281858309220f5c339848d04ea0a4c63c4b4da362316c5a68c4d0f3a0df43ae8c5502c251846274b49a3de2d745a4871f06f246324f6c52f128f0454a3c48538ae204544a3894922724dd46328c8718e6128c6358579214631f202bcc8f16aa1ebc1948c411596045438f8c2f08860c341be8c8d0ec21e54644805718a6048614c812d06c2214a02bcacb06fa1d8408a830d06de04cc1cf83a907d6287c03c805702c203140658c770d26221413a8c63032620744f682f080af287c2bd81150e3e1f942ce87b10fc22344090881d05e2160c0808c63032619cc0ac81d300ae4f14137493f926e24fc3d08942a31324e44a287a112811ebe3d7832aa27312bc91f513580f244d23d7cac50f5e1f6289ac12d287132964988ca523a53ba60968ee910a5321e6438421186d42ae2eb86c50cd1429e9608608a0e318d43648f28978311545e05027a7a61cbc1288118a04b176c8ed4d998be206dc02f8d988067047c01980849fff148417e94089f2f013c92091849f07079c8ec4f5183ce4d6a7a6c1b91e990c9e41783269e9f010c9ee4f4d8be20fd401b85cd115e1e14327931a87ab0134684403f807e0f527a5c1e723a13cde02e85f10372066a769c1e726f93b46032808a9d5f06b42f8805f26393ab6204808c88bb11743294e3d8bb637e602783d110be486a6f2c891112a0eec3dc80849bc717c46cc4ddb8876038c52a4dd38ea61c9c39082ac9ba347643aa4d2d83ce4b0a695c5e71a3134a62f38d2183ce47e268ed3710cdd344e0288d0983ce474a271c18b19321c5446584e325710d0e1a186f3055d22de26e803f01ee1b9416288b699f314ec8c44ca580aa4aea5edc3d9093e11f25bac79714712b9e39183250ea5290e391919693a71a7409cd279027125a62fc862492cf1a743c6471d840e3d02077c07b01dd18fe0818c70886718fc2194697948634ac34b871d1a591a5e6908b7515ce1a5c1ba838719f24d5c8d8887b15e2048c68446979a562dd457381130e3a34b434b8d1d15ce2f6c652471d8f2e348234bc57b12ce25a42c489d31a5214e43918aff0e3a1e2c34b8567054611dc3ef85db0ea51c765ba8d1301962b9c089834715fe348467c86730a5e519c096871c97b7108418d8bda9b9b1bac2b44dc98a76107a6e3c5dd28a937062f394029b7f05cc0b783029b7b1e743ca8c148d0b171c34240098be618cc0044d9983324c643054d97952a1e5c5434d8b978a18ec05481e48dff0ad48a246fd8dfe1bf26c4c4d7055d2e565b58b7d05322dd2380c6ff16d91bf637e8b6e8dff1bfc5d4870317291bfe37f8701172d2d9e1fa91de8dfb1bf45b34d8783f641226c2c5a11b0d0f9e201806907cd360e0b7817104e1337666e8df319d61c0c6ed4d819b02491c92290c49b03417c84481ef209d320603c852923224d5a53dc74114f52a0e0e081b52081226e85a81a92109162e2c5889b28192a0616a906a94ff0afc47e4a7d94fa0ae4167906c94fb41cc161912a94f71cec8bd4a5981f231d41c182ae949316241c5872f0a42157c3c54a3f87b2127c0658162946308949be4a0586521c9c18349f98ca2192c64049df93be29fc54087a114f5277e53d89df068e36024efc9df14fa2a043d18a7a93bf28fc6c183291462292432c83bf07122a0c4ef8a0514b2024c18d89f906f63cba6c1ca3f14fe2a043c9879f15064e5453e4d819b022a0a51fca4913f228fc518846d150136063cb8a80864b0c943b39216824b045418c81249aff197c2df4d5b8bae1d526a9c285102a48644364d51870a079257fc7230f1d191e26a84d70aba157c3234ab5956a2966a52807f00f2296255acab515fd353e2ed83d29a9b10e41f883b89a7b13746704d038b9e00f46818cfa9a73175c33844bb8d4e11cc25d4d378a1a0bec0384d19844a47e268ac5fd00e300440d280710a41340e3fa84dd282533ee16c82a099ab1dd426e8ddc9953473c0c24afd881a2bf25e9d335030526de4db8bd298af32a46138c5705aa0aec8124ca99952335484682c520d9335615e82d720e132a67fe9001057e401262bcc2720420b0c81b4c2785b20b4c160913898432e745cf8793174130265958b290f262c9a5f2d295292d2ef65de879b0f422a5a5deca8b0f262a225d9c01d002a022a5d5d2d725d6083c0fc8f6e96771aa499f4b39a21a420c0d390b2820b137401f8104966b1a9c99f4b21964200f4020902e9643400401f908296331054049480d8ea2103c31447c7813a075c06687c710192c5e2e48182960f06a40c141d59006203c004c1990012075257ec5db0c4d2076299881c95e3) (ReplayFast.packedGroup 6 0x15ae3b5858907661354099925a8a8f0b6c08889830ad626f2238c1130196128c2a384708ad7237447d856b13a21e5c4e6456b8266128c2c4876b105a27342b5857d1dbe266c43e842510aa4e941c98940822322c4088890d1162044447d8111116227344de857105b614bc410896b23de46c443d858d09462372410c113116204444de89cd05b61e5c4e889d90ce6208446e48bb82263202458c8bb13821d8c47a88b1103e04b416d87931386239c4cb857709f62362473c32d0b6a00a4011833703ca034c149869111b70e3413948bb8626207a458d35f137616d42dc85bd0b5e169c3d0895d138d207e48487a112211f6e7388793144914de87390cb03fa414a1fec537256d0c8629a832122690cde2be83af076603043ed411185b622c41fe84a3066e006c0118111011a207c47888e700fa1f9a40fc8b1066e0ff4088801b0046023416d84a30fce01ec03c891e82230cdc39185890a764e3c088802b0046276408e4111866e1c8c2c4853b271e22c440f82db07fa16d42dc85bd0b5e169c33988db022216d42dc85bd0b5e169c48588218a5e128c0968d1e87fb0cdc45883fd05b5207e29d83af00360ec430f8ed108391f9e1df882087fb23d43918589121204b4065811302b61f943d883fd0ce627644b285970a4651e449343fd921223d4089812d0196056c3f3881f0b6a16e42de85af0b4e0ff45ed898b0cb2231a1fec8f51212044c09689650b2e0ddc29d8a3f13150cde16d88b1135e0cdc3cb895711ea1d9445882db0b6a16e42de85af0b4e25744dd8909025a0dec089846d117625943f187e50cb220c43d8898b0a660ff219bc9c105b622c44d788ff066e15bc4ce89078262241a19bc52f003600ac0148023066e4e124d7c9031386275425185711dbe21ec8d8891511f304b492e48db92ba23e2458c9af11ca16d42dc85bd0b5e169c1df88da8c93192496482b9058622c24d7c9ab11b1236e4ae88da93571e5c47049a78b6a16e42de85af0b4e242e4ae890a93470e3499c497792ee015a4d0c38d075525de9b28baa92c32b14830905103da3de24a9c5170ead24d647e8935150229f249ac8fd059629f2491c1412421241e00d802b0052008c9c248f3803600ac01480230f2e4e1227dc11309f5231e4ae89ba9043133400242db935e0b6c4d587a1134519269648eeb056e0b0483f42db85b652a4479864912c2169c2dc82db0e2a26844a989af0e060ca4081902b0636248a324c95305b626844798ac1135d0b6e4d189af0c92268c4d78ad1065a254c4d782db1042241c2368960904316e4194838b204e0eaa16dc9a3135e0b6c4b0879713622d2c9ca89a685b7268c4d782db0c932d244bb42db92a60a641d789af0ec60cb401585b905ba0ab41ae89a30ae2006c2da80290b4e0dcc2bd9265126a07940c888f3131e1bdc188810102a20b6c82588210c92231a5a5c5b90b7a169c2da85af12b92d261a38ad18f2e26c2565c55f0ab21482563c62f0b9e19548e79310958b2b140ff81f3218d2b167d181e91f252a567ba8f8f03ea3ef23ddc7bb0b191a061b783528cff2ef454a45998cfe16643404a57841a4172449c3351125289e95c88be89df044c2774a258f42270a50fc5170a22053c09e9212928b3f043a08fd0928719849d4489386fe224c0ec493fa4261fa249ec5c507ea00fa49dc5e7159124e612f83aa926f3e7c7ba81e91f1d230615489a5104d215e94d818e90a73c040d890408fb34bfc81447b58ad2112c8c2472f87161cbc194857f0f151c1e08a82990e0d14c603d8531022647243a0877f8196127c1ec81131ea620723aed2b9193113be299807b239113868e088568243045c0904475819613bc3ae877e87d71c94309875a867b1c9439086df24d61b7202bc33d126e015c1f587970f4632521f5cc9b0f3a324a02bc33d126e015c61b87971869015e19e893708ea1f64221831b00ae326c1f58c49127204cc4298a2687d70c6c32c8c6b00fe19642b88b5d02261ed41174057867a24dc23a87d909c2187c1f58057169e24e21f5c29308861e5c634807f0636015c393838907560fac29c8b4f029e2d6c62c837b1181138623a80570eaa1bdc5a7879716b6015c62c8939025a0dec39384e10eb614e464249398a5e24e43cb8c59188e2d6c2a2c3110a8924e664d8c5b189211b45ae493788860cf43ec8acb191a323c3ca8c8907d614e449b857b185e0c6c5aa8057169e314c1bd846d18821c9c32c838911833aac79784d3118124de03c8a1e8f6b289c25a8c6a8f5f473c0c0433d867a136c1f5433d867a32144a1894500ae1ebc64b87230a720a6c3ad870b071a15223d7c33d16b60c4c19e8c8c8d0b00dc3424597804600ac08e938e8aff1c8c29d84f90eb5152e5418f0c8a931c8c57f92810f150cf602b833d072a4e546df854b127232242a48ac48a97015c1ca8dbf272a1e8c3d08c91127a152647683ea867b015c19e87a30f420e342a483bf0526462449f83ab07d6051c7044549871a015c648893b127a152219ec057126e24e419e8c89158a0e342a4c7230a9649f219ecacb18822d541df8ac711d2314c5658c41127224dc0968377077e322c29a838d07d64ab463840578b2e1ebc02b8723067a0c34194838d077e4a14378854915a2311c61a8b5b191a324c63d84a1053213ac1bb8101020644ec9528c848a93)) (q (ReplayFast.packedGroup 6 0x2c73382511d1209343c18e7e86770fa41fa83f71d020f3c7414323806a014c0dd817d0fea1ee40058e6725320c2c74482691c510c2e02d80db01050b8602484d324523cc41e98e8b086a178439e8e870d6e4c14305419b80a6002c733816f061a05d426a84d309b2144428281471c6a00f40cd8dfd00ce0e9c73981bb05c23a1458b87f523ce0c2c74587590e7a337c26e8e810296012470d802d03fe025c61980b5047a10d4a29430b874e39cc0ba898b1d0e08040a5898b061308f402b42e19ce6134c97c8bcd1d021374745814b131608f44d380568337051c71a80530382047c5564053858e0b342c78e7a80170c340c9800b00a60b1c15a859b121a39ec19d8e7680a7002c0d484d303361fd43dc82e10baa173c2e985c91d023a1c7458e8506d64be470d8dfd00720174185808301020fa408f80531c690b860cd800b06120b8473b84d705ba1364158833b1cf60cb43f987c1064639cc0fe836686470e840054309944a386c0cd87f3105e1fb490481a90646051471a8309023e37f44a58e2900be0652512c00b144a2a041ae80ad0ac2134c26c854f0a060562540c39b1cf5289600581a91bfa01741858a251c6a051c05681751cf608241d082390885163e0a38e34861703841d08e728337066c2e085d310863a2a005c1a903260c3426985110a260c2c73f82e30b36002c3fd87ef0b1e17542e785c91d023a1c742836b1c364c540f381ff1ce61b4434b866d12d6114c74486af1d05163e00587fb0fde1444186851303260c2c2cd819b960e00f401c8e35028a386a005c511061a144c0c9830b0b3639fc17181a909a6002c07a87ed15023bcc0cd8e850b1e2c1c02080351d024be46fe4a818352134c000805d160e2c5c6fe85d51d0a4be4740459b856a4ad473b400b9cfe0b8c0d481971cfe0b8c0d4859b150239dc0b5800b03292a06288830d0a26064c18592b49297010c26a84d9013e50da184c30d0a22144c0b9816f061239dc73382e1129529fe71c811f1c0929f628293d0944b06ac01a82cd023e4d0c5834a238356275225dc0dd087212ea4eac5f310da514433e49c983d63f2a4e1c1e703de062c7b049b19362270c7c581f91f41270e10781fb218926c67d590cf03ee444a4d7d43b1e4607b486f49aba876441a4d3c9a703fe081c0f69056934f267c7bf81e91f31267e0f782011edd265e0ff82071cbd263e8fb8dc10fbd1bfe16786fe9317177c4214935896a12e46bb486389a64ee241ec527107912c643184b1095a296a431ca55097235d22c5c3f11bb50bb62c5886305da4004167903691fb24d453e88fc926b29fc49a498999c64a8c67248638b160bb416382cb20090d360c088fb22d10d2e1a6834a897725bc1f891dd10c612ea4c3cfcd211608348be4983a23a3e9249bc937130641740f6904c930707fc0f990c292eb25d489286b5224d25d635286ab224523fe28f8d36915f00dc4574087806e021a1ddc03d077522de04f8a228a6b010447f41258a6a04922e8c5d1116d1ff629987fc92e715bc89c4475893e11d24b7c5cd1a99243626c890c921700a448549098baa24221a0c1ef06811f4610e87d092d718d4855403f8ba200fa4a4c04727852506110943e815702ac32245258af214922c8cd830b21111613f8444923f0e3c9d048978416225a24ec49d284d243628991629217009c8f5490980820ef2440c38926911f36261859482bf1f243e691b11102057a23cc76d08f124164568904920f40240f98f62920b090c02b48ff8baa48f40c048fb8b9e46021a0c09d268903f61a080fd1c1d23d683d873920fd23ce2bc946291df30446de8c1691cf33bc5e748dd91ba239c83181b32121239e0d681a7223d237685f90a5037e410a46cd07d040e3dd246bc2e520d5231e31d91c491633fec7af9003040e015a24ac49514e5219e8fc91d30b4600540f248219ece3db415c8f64903f173c988445d8b9a11741de456b979e2f543cb8bd685bf0b7c56a42db8a363722088c56b05b60c4c088836f05b616e401589c10f26270c1c3817918491ff624f8c608ceb3da47b181fd1ebd044616d811112f61e844c3456b903e0b6a2a3c2ad10cd0b6e2b58547022225ec16d834713850b6e2dc85bd0b4e16d42d7856b118e15ac088897b070a151c2b5811112f6242416d80290046034c46c80cb06de236400d8023285e259447a808b124e0df403c8ee68ad715ac2a3811105b600a401188d701a619d447388b10ffa261c482879711dd1ff61a3867305b6237423887fd06de50bc410837d120522c64798987070a0a4c45848f391ce1e5c47948ef894625d44c487230a5621ec57888ee91e723cc1df898891e70e1447d801b0b6a169c14988f304e6079c32880af278a19bc7ae48fb92ea0d1c4cf48f385260efc139898903b62522473c0cb11ce241242ac8870f9e03a233ac1110b6a16e42de85af0b4e215426580230052034c16d88d70b6a16bc1a3869f0cea032c4d34675894616d42dc85bd0b5e169c7fb895d0cea2722478c7971391239629d841c91af044446b834713562392458c2750b5e008c1b7942f034915ae2a3856b11c222c41a3879711c919d633a8797138d239e47983471229237647989148ad722c42b58095122a1e5c48348b18222235c095890490fb0e3457f485592ba25fa416c579131d20864b7879712e5) (q (ReplayFast.packedGroup 6 0xfd40188441109a227c44a93050c190a360058e410aba134c26c854f240a47cc02a8469021e130c71a89e3146a040c4ef42839d0a08c40058e411bfa143c28291d11d0210741fa828d13164ffc74582831c690a367408e1b02fa39cc2ae854f1d0e11ac1038c5c850737f40058e4123a23a041fa817d1ce6072c26984dd17d508c60058e41031200e2043cdfd0072002c720828d1c6a047c1418e85010e386c026823108860cec64c8ad905a23a2a043c2831d0a37f40058e4100720a3471a811f0a0a05f473984d30a1e0384043920523e6474420f823309863a1c35b89e2810f05f47398dfd01c20a0c742800b1c820a3471a811f0a0a071c2878e81083a021c1fa844115b23a1c168898b1d150a0e6fe800b1c820a3471a811f02fa39cc0e382831c3600e40058e410aba153c8ec8c6f04663a042358e8708822aca146c4d309b24f8a141c00b1c82177401c804d0462064201cc5610abe135c26c803906b20d6c1c182ac8073135c26c82af1cee39ec14184d709b20abc73b82e11c3600e46fe800b1c8201340be8e73117e3a140e5828c8887134c2878505083a107c22a9204807339ec0058e4118960a0c7438e7b001639042698949007231bc7458e351d021df469e432f808e2712170c0ad02fa002c72082e100a252cca2742e1815a15842a78158851b3a1403a800b1c82143c2828c6f1d0210741fa8bc8847b002c6378e4082fb002c720823d044a15842af84d709b205f414682af055a0bcc1ac428d8016390411e82251cf639dc141855f0ac20d6c0be82291d0e089c70d855d0a9e31bc740846b088232b4197859a8507002c72082bd057e38d46e08e8a82fb002c720823d04523a1c1128e7b1cf20a3474582cb0efa2f540058e41051a39e40be8dfd02da144428281b5039a399c74285fd0bba0a0c9a0428d8016390411e8227044a15842a78dc102b108f60058e4112623a2c11e800b289e390211ec00b1c8215842a7823d1d0a17749ad8d1902b108f671a800b1c82474474084dd0a1e14140be8607083a37f42698ab482fb002c720937d0016390401c85610a9e089c1128158816710242344039808e134c26c810e8017134c26c817d0016140c71a400b801639e41d4817d016638a41708e8b007a0a34742803902ea39cc11e81bf0086110c3f6920908a64d3c73344538be222f2059c2e11d1600f41468e8502fa00e40ba80b31ce606fc22187f710f208f4021894b100e05bc1f48e670d7e0f4a11ec98b04790b8601c81e7007a0a3474285c905b206143f6920905c23a042298e67051a3a142f881ad0b1e22f4714459b873a39fa2c7c17d00924f72229c17d00924d3a1e9c5c9035a17c430642e18072079c01e828d1d0a172416c81850fea2134170817c851b05f401c81e7001639e426992f91d0201042ea828d1c6a025c74582d9030a1fd442682e1807e0fa4049428d864605f2141c6d10d9a191a0bec17d016639ca0becdfd006a00e40f381bd08861fbc409817d1d06039c1418e890d660a1a141cdfd02fa3a0c0738035037a110c3f788130072079c1418e850d820a32141cdfd02fa3a0c0738035037a110c3fa87b909a617dc14182e102de0064733805d01060fa41f88d4f1d010a0e6fe817d1d0600d40de84430fea213413c803902ea134c28785051d0e08f44b78e810bb6013c1e980c1270d05f66fe8035037a110c3f7881302fa38a406d828282fb37f413c817d08a63a142c786cb07d2120c266458f9bfa09e40be84531d0a0fa401a81bd08861fb49048e89288e399c2fe858f0b361aa4743417d9bfa00d40de84430fea1ee41858e2902fa386c070808300ba399c1348e890d62166a0becdfd037a00d422187f50f720c2c71485d302fa166e2cd8dfc82fb1a84943817c8ba700e40f385d288a700e40ba833b08a608f22e9c43508aa14d4740459b806a06f422187ef102600e40f38284850700e40f382828b1f175c367862488a7134c1f483f51d02114ca0e44438072079c0058e792302174c2e48e8b012e3a121e7c5f705c10d9e2ed84188677134c19d432389a61364281419b87ea22ba01cc0390167002c1d48e78812f135c26985d90e9a1c4a01cce7300ae07fc70d814b1cf607f402b400b8016399c0cd8e7b06ce39cc0fe81bb012e00e43f7881301660a0a170c4d709aa175c92c40b39ce602cc7148269050a05f63588e888167035c06d80df1c3637f474180538086019c735403986ce39cc0dd819b1cf607f4029817d02fe00e42e78e86812f0d9c739819b1cf607f40ba80970476015a04bc0970073134c02080391d020dac70d40978016399c1918dfd00ce0d9c73981bb00a6066c73d81fd1d0a17240bf87f710f21ecc3fa91e702de135426984d9079e0124170840928a60dac0168e83086a386c04b80e501650f3e1918dfd06ce39cc0cd8e7b03fa3a140ba8e81079e08e402b43cf8016399c0338043028a38d41e783e901190f3e1b38e730376014c0cd8e7b03fa17240bf87f5109a002c733816f09ae1354a24803f1d123a2c2ff926a86473a141b38e730376066c73d81fd02ea134c221832304720fd41b58e8086cf066c0058e670ac2157c2ae850f0a2209443c8824f049a3a242478e291cfe0d641e7858f06ce2e0a2c7c783274d0f3e2b0819b0abe002c733824d06b239fc73d84d709b20cbc1578e7686cf) (ReplayFast.packedGroup 6 0xfec35f80ec8f231e449bc49938cb635fa2c9c48f02210cf619e8754898b198c36b41198f561482078c0f11b4e36843cb8da481e336840788d3f068e34da078cb0b170e34f46d187231b4a0cb46d08995132633142368d0507161cbc19489d90f1635cc3b381190bfe11dc2c993e11c16007c00b9395250a2fdc9898d7d098a01fc0784d379a6e368a6a6c29324e534f66d08d378f423692298c49f0a610b6e26182da8e630bf4398498fa572263c9e1939a9a3f05c40b9838506a53466023921e99db011ca594cad809a22fa654c1ad2151326e4af879712b532660fd8f34952b405c88482c521f52a0654090df152a07cc83e4c8f991e32640fe81ff1f9d32669789116991f423483482031f0132367fd82d720d114de29b8c8f03e23232647cc8f21091cc637487308dff326464b82010dfd326615a82b9259d325e7b9905b040e41ba64ad2c72589324e49b89cf056a0ae462d4c69935e31a22e2c5c50e72166a169c1f103fa0b4c8044c9198b209ba647c53703d6418a646d0e703d2443a243c3b10766121c0884c8b80ae321e6c08c87191607ac10290569917419c0fc9048990f3604923820b226d26c64d88056990b4fac5b98b7b06f22e8230ac68d0c2a1b72640c0a303c920f63a686268ae715cc41e4c7d82e2316263dcc7b20e643640f4910498f731ec86181fd209931ee0f881eb20b93166349811126e527264e481b303623b824e4ced703963e224d8c9b118b231ec0f689c898f7316487582031f313166102820703de3e42629cc531ff52ace62c8ab298f3011c9714beba1f641ac100912e95672fac82e49a7934e2aca63bc04726aa32643aa4c73840e4302638cc71201a438416290d298e331c480982b721ad31c616882b9201531ae15c8c6098d34044631d009040e3d82630d0d11f36081c87c4c5d83de3f4a4d7c9af03da07ec80d49af9ec607bc7b5418b831616949fd49aba5c61f7a345cc290d1606423efc9af13551d763ae87de8a1b476439387550eb6470c2868a0495672acc62e820d1b0d31767b881f51f1531669658c5898b73e040f6905898b341340f7907c98a72f5c0f79002989b31346298e188fb3080497f93d50fb131561008fb3056a3ef2629cc5304023a9415a8eb298a73a3c15a8e8c989b4d646268c4f9cc2081c7234c4d856a08347524c498eca04b41bd929323c5311e4c085689887310c6239017058243ea623c2cd056a4052621d05d26023fea620c603012530de15c8e48986b0b3470c4c3391b24172618c20720f930be7118e4f03fe3a3a614c5a30b4a38440f24bb1825a2ec48f74c258bce49b25fec2ab020e16cc01281e497df07d480d4beba44e430a5ebd011201208047fc4a9b8d262a6a5e6c27901ce036c7ad4bc980ae09fc51c4b3d80f62cf25d5ca09141e1e745034b5d8f46113a5adc79d0d2d2d5e1a9925306b12d565aa8a09095a280a5aac4b9095e2fea583cb07182d2d365f78ab891df23bc60d8b4b8f2e30725a4c71f162f1f943f08706960f1e8c611489f913e2874609489f943a227c60a482b8b4216ac41547878ac61e1c2474ad98f2e2fa256ac797168d2b461e884f085b7180c30f82da958b215493b486995e2044c4344ab3934e419c86781f31f550d161a293f295032a540fd820d2099273e4e78a8122060ad48344a81859e0ae482d4a259f3a0ae47d649cfa212417416190fa938b14448cf87aa9353173401d83b8929717240e29180926315e443b490d8a72148245ec5dd0c45106629d84189167044494f869e915f07bc06d834118520a1a44fc79f182122563b387690f7e20aa3bec7a30ef920be3e08ca2901f3d143ba8f4086cf0d9c31447f38f4633923e0c7a30d2d1ea60b7817104dd1e463b387690f5220aa3bec7a119d51d663d08a368e7b1e8495545619b821582221c4431e191b0629c86c08e270c3c80f46c18d661c2c3a9433b86220cea2c9c3290b1e202a27bc50d0b1e22ca175c299062204541bb91ef0fca0ea41d287b10fc243fc89982ef05d606c427b85928d6f36ec36b86b38bb617643ef46ad93b23492151c5670aa614e414d875b0bee0a8a323c9cf1751181e67687a519e1174e2e1862f0c164d4433d459b80be378a2c7c5d90eb5110e22190b68ac331bc2f388ca8a9f08e4282d24300ad140e11d8d8100ad114e78e81b92221110e0e29040883f42c488581a7036606c4840915f11863ce21adc4d91b110cee14c912a8647173c654865685c31aa431784410cad0a363ba86548507394c0df8ebe847b06cc2294233861a1d044d442198432015a118c4d709aa49ea0c6c5f3032d05f6319932f0d5a17bc4078097908219ea018c55f2815002e0058e410062230c0058e410062011c0be8e730aba135c26984d90a9e3a1411e8e810462386c4a48e8b012e0c8c71a921f09ba3a1c235844117ee33140d982c51cce39dc17a82ac812f025c0058e41006225247458e851cf21cf40be8e730392141428887590462386c11e8e810aba153c2f18e8708d611045fe4097801639040188087808e063a01cc047011500c60058e410072021c73c8dfd02fa39cc01885dd012e22fc745818923b231bca01802f1c36079c1198e811c6a03847438441031a02de42787c3016d00c60058e41007237f40be8e731d0a072c1188e1b01c20a0c0f382331d0e170c35b828d1d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67428181e71dae096c82090b9216a0c2e01a85cf01ce3c620cec50301461a240ce81670616417c8868e9722263a4c88a80350b9e0eb431786a50be61ef47468fe110da2f4c51187fb100611bc439884101561b8433d878322163bac8828ee705b20b0488b90fd0bb21d349b8923705e601ca775c2cd056a406487e834927f53a3602b9113222a1a9431785510a050c2e0ce868906163b5c7758e8c9de745f4100908a9dd73b5c344830b0a06028c9e280131d0e3ba623780d29dcf406409f81530696311a2a8c5f304be4ccc2a8908e812f1e0c04b4eb3829a04ec2b44e8f82e2468c4c04e8d9d1e3fc4746917c9d1f015c100908b1fb23a36a2380db08993a1e02b85031d0e45f4a2388031082166412f8783211d3a1e100908b1c3718bc70d47bd80ba1a240f3830b20be445401a834d0fda4824992430b83ce1ef435d830a8f7b45f48449447006a493c1a6430b83ce0c2c8458731a41e511a185c1e7006a20d41a6419d8616067402b87bd22264454352873117f51ef676b819d00ae1aa41858bfb1d664224398c65118351aa67439040833b0c2c0f387310d52079c34485fd0f7a417c88991151d1e1a945638775033a445a3deced703ce282406d87bd1fb11cc6281825b1d1a428435d90b88d53428485c90bb0d521cc2747c6890f7a3f8402d8689221a0214740c3e9099d1ef676b87bd1d023a3a770c1451fa93b5e35d86b122f90c2e281830b00ae3b84844908b208217f476b4ee18616015c35085031d0e17f47599113222a3b5e12c908f0f064f1400981a5272a308c3288c009d67015c281825b1d4a016c01a80db040245f412c908f0f060a2c40a88110f6e21d4041859907d23abe23784c69d57051481a4ea59fc208047f84e87a142080485c430b8d42079c746830b0e6120f67f58fe11fe63fc42ea8b3a8e63428482090b91fb6207c11b8e108617079c35086890a0605c42fe82590e62417c844908321163f647438e110c5e173401b881523c21edc3ba830b211a0fa42ec883c8e6300d474783ab069a1fdc3f787b31026384488687310baa176414647318bfa443474b91131d26445488581810a262b1c3c187ed0eea21d488b85990e9a11bc313811118a220e43984e8f9fd63f84742c83503010a368899115222e18bc1464e839fe23a143ba8ff4810b06043fa87b9006a0c2c74180849d1b079c281825b2142410485c8e8b906a207a744c2851fc13a1e82f908320e63f6406d80371c22016c40a87b70102047c0a290009d03036c7404e859fe62b1c7f847bd806a45a48868feb0b9e1ef2741d105023e051480c4e818baa00d478c47bd81b63c621cecf4f073a09da2c8c413012504d62eb817100ce4d2412d80430b9604d42c840b581361ef405a4e7f834e08042e78b351132227490491cd264a000447d4e7b84ce22ca73cc68525821a8a73bc40723ed39ce2e485f107a6223c44892090fde0664738c001230139ae99780032301399e01b85c706164a249954e6185fa1482720c7f710f21a8a201ced1011e100c2088ffe9c6b010c7354935887214d2256c4ad0c1b12bc49a4495892a29a20eac5f10c1a21e40ea4e29a57a133a70dd44728a21c02708c0db050d1a8e35193289bfb1d248d44b678bc608a49a940b78076081c22080b7118d2aae0238806896717dc55544ad896612b49cc4a558b8611045b344b394d212cc52a4dab8bc2476a2fac74900e101862fa8061033132260f380c298db01e463647878d1e1e1a254c4a914cd2cf659e8a9d00fa2a6259ec079167931b603d8bec970f278403e8b00801f003c2b448618e4629d4430464b8c9637a45c38daa8f7b1ef4997464b9bfa32243258c6c98a719343288db297df16948fa46438c861dc25ebcc5317ae07a45f744ef88562f146a884ee9c173edc83981f321b138267db9073041a453a6fec64d0ca236a26f2c4e7242530c60ff8c30961f37945978651161d3796326864f162130b63818c2d1665376e15a8f9c9b933dfc1618fb29b77422c7e681f321d9369e19493769b4b33a42368d629b4717f43c44d7f898235fc9db4cdb9e3a443c1f8910c898b032c66d4291852213126d0cf1d01aa3f826c4c63300ba17cc0cc94510cf51ace359862293531374886499f80f601f455f412186ee0482380c5f30cf91bf637e8700897700dc25d48ff840e267a289c51311fd252e01a894a918f11044d444f78a3e13da110c221118d2f0611492c292df00dc4b7490b803a242a344c04f17811a0e34486830d1e04442df4d878b0e522a6c1c179204d18fe01e8de482431d8c09045298a5218fa271c5e709c536062e48eae9a3b177c68e46fd8e661bf26bfc51b0e56460a568c47313a922561d883b30b2520e644a883891d723ac5684d7d8a721d4a4fcc9f900ad35de45c808a9aeb129ca3d4489891204426b9d2130cd122ae4a188aa9a7f1b3c36a89049a7b1c9439089429a6f03547db47898eae48d43ad47878f0e1e22682c44b08b215a2645c23b19150c264d3830889c3314427047bf8d3a04443df4cc588ee485a5fbd0b70d6a42e25edc1a721092e1e327805692cf0e344b34b0b8cc2186c36f49f993f2193c6ee49958e464a12430d2f725f921469cf84ca89df158c2b2835687f74e2c0f243d98eaa1c8438a40ed896e14cc03d80cb09de1aac25b83d917b6217443088510f9e) (ReplayFast.packedGroup 6 0x3bcc8458ed704b642ec40383e9082610248bc916b07020f4a040c0330a062414040842780ae4f1402183f39e0208047a040819dae00cc48281e7017a020478083f31fb24d3c6a9904087e70204844862f03ce3b5c28183b584b641042f9825f21021e0c142867b0107210440b408183ce3b5c01989050106020436b83b507e63fc485c917710da17146c087fb22fe0fa43f781450bca0d36590834c87e720d41bfc8fb007a08441bf8409099d0fb62f785f3216d0ed648280bd076a4d3c7a043b5817a079c41a88fb007a0dfc10880671d5908460a28eee81031a241088081076a3fc48b483bd90da493c0c043b58d1220d447d837f828a2c82108c68900a63a1479d408383ce3b5c2818083033a42e412f91610f060a1440a8811239a486443a9325042239c2041c503120a00cc05e81e71dae096c10a83b501060dfa1c0d29703010dfe8598f0d0812201a10ac081010720d447d8001050a483499240819d0a42ca01ac41314e100ce01980350db6020421a905f2226445488786a70c5e020c1bf821522250dfe8899115221e1a9c7f080dd00b502060198905010208de77980c78182015a040c035010242140738e8c810300d448280330db63b5c0608057040245c4073850300b6096c1bf90b880b73a94a348eb0806b00cc21a890508aa020482f9113222a44342e7803522220fd473c4035810224140199115086a417c889862f0d4a020c11b8fe108aa44341d685cf006a059402d90a10be621b45e987fb108e21cc1de86e10df6136c3d6911680b72414019844b010210d482f9113222a18bc3528083046e0c2c7f08455221a0eb421a905f2226445431786a50106079c281890501460964847878300b60a2c063430b8762164a145c5a30bb2079488b8e0d0eea2a5a063c25902e220e4507405b80b600d40b28e931d2e028c0a28eb3203226041a890fd058203dc62f87ed10ea1e9c0638598846f444c35282158c5e140c12d85512141020e2e7930f103d0206019890508aa10d4040808300ae08dc7798215210e420c1858fd8842b08047529177061645a2041c90508aa10d40f3808322f2422c8b583f50a69020676b8033120a115421a821500ae3bcc11b80811fb2036c145904106ff1134a23428ba112241422a90830b9a112c21a85fd211218bc72980571d32140c48280a304b2423c3c1828b1022204c43a88890b32194c2378775022242342ec8e8f1d65020602b8ea5120a115402b820122d210d42ea80db00b6015c1008035120a0a2c40a91cd23ba1edc0c183bd0102040c755423780ae3bcc76b84910a0608dc844825b0c5e1544820423780ae3bcc76b8503006a08047638ec322d2175412d90b9288e3a1c3fd884707720fb41f994470ffe20fc0628057120a028c12f8551211e18b4213867703ca3d1c196885d07020dfc08b82e910dd085663f80328107079c76b850301064224841862f0b9a195c44c87b32412205ca238e112082096c7ec408383ce3b5c2818035069a1fb43fb87ef24121ecc40994471c2220f4041825b2171020e2e78b3a806700cc04180570dae140c482821520be445488985cf22224f14025804f203244341fa86a311220eec587421580ae140c4828ef3046e421c10a8fd906163b9c8414215a112421c2e193c5009e420c1fa932b111e4824a238214846f015c4828503040245dc11b8ff106163b9c8b4430b87ea399a11bc5c904024f14025804f206a45a41fa932b0c7e017410ac25b0d51020e01989050a06079c10a8ed7010608dc8be91730616422a11bced703ce3bac11b867903ce1ee48b8917707ee17244a5929726551ee60f385cf103e1fdc43c825b216e42d41fb86a2810700cc0f382151dae020c3dc917d1d16422a3dcced70e611c164088284842b241482f9113222a44444ba85cf158e207c3ba87f7222e21e435183e907ea1794886408383ce00cc36b8905042a08dc8bc8ff32116252c02d80db006a1fd43dc8e81010508de76b870521123fc48bb8e11046e252a382ced70c5e1ef48438fd90b8617bc70888151022204c09b88751112182c33d87930e091ef676b85cf103e1fdc3f78879102638447f78e830d460fa41fa85e51fd50856281821504b642ea10aced703ce00cc48287bd042a45dc2e485ef12961fdc43c932b02120fa41fa917f0bca45a23dec5030cf3096c820421583ce3a2a0cec25b0a0500ce2818905033a1ef40198057042a443c88991150d4e18bc56885511fc10856482819d0f7a00cc02b805d1dae3bcca2388010f7208548b8908901ce00d404183e907e240948b44215a88e4824408805704024214073828a8067017436d89050a06073c0f38f19221e417c88991150d4e00d440f862f0b9e2b1c2f987ed0fea1fdc3ba8875109a1ee43d9911712de2cd48869025244a0fa480c8083006612bc24c82150cf21d343c98de69e33017476b8eeb22fa45cc84580e7006a207c3fa884d0f7225bc041916b07d24092775d4470ff648243f78811050e039c842881f22e11ef6482819d0a061ef4887905f222644548508eeb03ce096c7f08ee709764432775c035221e207c3fa884d0f7225bc886902507d2096c7f0805b01ba020a3dec905033a140c3de80570d52096c5118e8c9dcf013c9e247bd9dae24140ce86db0f7a288c5044e8d9dae1b6c5044a2381ce036c7f647bd920a)) (q (ReplayFast.packedGroup 6 0x254545408380663bcc2818001000600f41f981bd04b2423c3c185fd211209ec482808183ce4f1400981a527a629bc3288a968067241402b80c11dae0004482803301064224066904125d2421c81e90831e9e3f642c886db01024212066c18d0065020e76b8001120a06fc0d38f4f031a3f6c85b90b9207a42cc2c886db216a020606f843914d101860338043080500ce0008033211606f47a140338002000c01e85fd0a06096c72e8ed7120a00cc36d80611ca642248428f011fb2071c25d90732106144c2ed90251bfa188a030c25b037a3b9479e80df08e6096479c87830b32020c144403d807a3c040e59086807b06fc0de8f3e806700040018e5d1dae24142818033007a018472990891e023f6431781cb038e036c84390730d1217f4289880d04b2420c84085cd0f060a24408881310ea22242cc865508de1dd4270908d0e9205ea030c03d0002000c72e8ed7120a140c0df81bd03763d0479f8f2d04b23ce43c186891e76010440685fd0a26173c7028057042207740ed8081269a01c40118749060201840bd8c270309020617e93e8807b00cc00080031dae241428181710dae1a2401e90891e02420c7ec862f038e173406d907304b242043c182891022204c43a88890b3219542378775022242342ec874d0f2219fa01ec9050dae1a2400080031cba3b5c28181bd03763d0479d8f2d0082096402b85cf0bfa3ce43c1803d003e008c0ee81db033e01840c281071e4e0b0410840618c5e38140b887ed0fee21d43d985990caa11bc3ba80ab1e8a3acc2ec847727bd00f6317934d05ba0bd479381451dde0b0407b82a10fda03d443a821f02d500ce000819d0007214c0de81a71e19000601980012226445478e86a50006079c01a803d0db6443c0308fe128d211cc6014061807a1b6c24381e7006a24140219113222a1a94749817f0a0500f60f38035086a24140219113222a1a9482f85cf1d26140c0b88455089611648868041007a0184185853500a6019c12c9111233a423c2f781670f0637dc4e585d280c3417c02083ad22261a942e7862f02ca3a4474a850304b6097c850908f0be61e0c33d88a7114a473490c91dd237a22240c18061032e0ee4484865305ca0b9c17485270df6154201ec4590896115402180a30dae014c1c08534806b241402193c50a05000e00080331e3a241402b80030db6443c0609113222a1a9482f8905006a444481e910d08722fea01ad113222a1a942e785ef0102443401a889102121a8c88b83e90bc900d688991150d4a173c3f7888911f60a3401e92252031000e482803300023c740219113222a1a94317905f006a000c7f080cd0dae444410a806721422754739846f07d2132210ac5cf1d5a023488683e91c820602066c68900a644341de90a0806b173c21a84550cae1ebc88640038066000478e8063120a010c889911520be173c756910d03021fdc43c880707d2104c3519110800300cc48285031dae00d424386db0002000c0668ef3046e394c842821528d23f6406f8eb0846f03347798503120a00cc01a86db0002000c2438ed704023b148b88215000e016a10ac1e7120a010c0bfc17100c615f48ce825f211e1e0c60e81679c1a4f3a066c905018e0002003d17101be3fc2001c3f3018d00060198503120a00040f38426800300d436d8ed700662414281800121123c04021908b0c5e42141da8fd901be11cc5688a73208246649d14001806a1b6c76b8003000e00048b9817f1fe5000601a8003000e241476b818d000245c485c8ff10be6037c98340018c5e033410a903d07da20d447d8001007a059c14388151022486443a93250cfa11cc7ed42158c5e3a148598ad11fd503362e790b51fda017c41a818111f6459401e903d01990636464890482ff037c504416781be3b82003c90500863b5c281800722fa45cc12d90bb02ce45ac81e917914e20fa4739416782fe24d2003c9050086140c76b819d000e40f40b39177217239cc0bfc3e9100d059e317903d07da018c05180d308de19f443a8704819b45bc85a90311bc6489439c9174800f08547429168800700d476b80331e7a3d047a180071dca037c2398287102a20448e687c511f6000400180cc800f00cc76b80351e7a3d047a18007033a3c32040c3ef1269001e2e7862f02ca17cc73f8835087223ec0bf8f3b0002001c01e93251dde1fec912888910e63d1437c8654806b24140408237120a020422c844b1dae00cc281837f03ce3a642268f01008600d49a78e53014609d41a589811d6500d628189052112115484185cd075a18bc72a8e51086a097c12d908f20821e0c01a81670be619ec84388a7114a174c90c91bd11121cfc39a8739031a018432982e505ce15463b986e6889b3a640f3890508b2112c22a8ed70a06028c0b882011d8a3d048b4804300821754226830b0a6a014c03382590dae467484787b50f0626043b58c1c8a6b3a9474c81e701461aa413a8bd3069626040f287b50b4616cc09f812f1196315a226c503120a080422a9169086a096c354803522ee0f4c1f48a7087a7175402083b925820f4a1c0c063097e034a1bfc905018e020676b8033120a02048be908b1de63d0c02183811fe6113436b91790a6a42ec11e87fb0fde0dfa29ac0671d5a45ac0c087ef10264882226c6891d0a45aa1c0c905006602047a185030086) (q (ReplayFast.packedGroup 6 0x144425445d8afa158ca1e42378bba030493640978f362eb2031c001012e018c02386d71dae08dc9ee808b00ce0e7c13a445983922764195444da8220e7c3c64237808e0eac11b93c30ea90fee5df808a86ff1e5c6298c3f1b65018e04b86d700c60ba40008ed707f6100c1948c6f15a6106c079837f0022096c246440381021d5460d8c111b821e5ca08921718390fee0dd828d04b6087c1deca1d18210b9e90b87230ece0b9a1bfc0f308de0dfa173c75b0eaa14e4a5a40f3a3ee124c264916f22ca3f1c8b880f307ea0b9a04bc0011186025a172c2e509ba45b2172d0351ed2110481742e18a7215ec4c74097800231bc00085dd05ca500c17083e900c60ba476b83fb012e0e7c1de874d0ea20ca430f84f113c61a5c51a8a8f1582277a1dec0010bba018c76b816d077a188c50485fd06150ef636d84c1054204443c840979dae0a34070825b1f9a3f2c7c3862f288e17cc1cf8803012e3f0a172c00118de0eac17083e900c60ba476b83fb08060ef40e38a090c3e059a170c0010bba018c76b816d23ee1134a0182e50e9a1d4419484f1117e004c00a801b269a0b841db830b08b22822170c28d1dd20b82172c0010bba47dc03182e902da18a43138bb90db616bc2fd85fd05ca131c1da840f06163b747a08f3b0882299c535879b14dd0c2e0d88f87217242cc05b844100fe276a172d1f71dae3abc170403b888200ec26e845c85c30c2c76e8f411e860b9479d8f0d0c5e1734380944d05c1113600091f70bba018c1748ed70756113420184a70c4a28242fe83b8894f000403182e90756100c0b682590772234c22cc325263d11368fb85dd0c4e17f4201816707730ee479681af1e190ee60e383b8881f282c507879b140d100e12f828c880342f485984dd200d0ede79d880f076d0fee76e8f411e860b9479d88c70c5e11042e68848877b3edc8a780b722910ee685492ed0362280a1dac79104be1e1a1c0cedd1e82110479d437fa3ee133c1bf8a6914ba2a142538fc722e211048b2437f86160c8e76e80e501e50c2e0708fcd1f96386c7c3428d851a3b7406b8ee485d308fc4d842e781c202da172c71d1db90a865de8d9715250a3606d80e11eb10a2e0708f428107020c599406380c60004026821b2696022a143c3ab046f0e340e4418d831a203c0e5917a831b203c3ba81cb22ed018e0318001031a03d410fc2151e7e06cc7864215839606c485b406b80d6034a0c6c04d043609c476b818d195a1b5c6088c1b143a1e5c60e81dd873e2bfa0e4d36b13964c8c6fb41bb951e2a143d08a8c8157060c0558c1e833f3bbc4078f451e761374606419d8306065e03d8bf2831b031476b8cad0dae2fec50483ab06ea2d046088ab9260606163718af0830705ac636807b02ff1e5c5fa416b956e1e5c55f416793d6281c1898a0a82cb3b3475c84dd1c71002678b8f431e1a0a1440a88112432475400440ab815601ec6cd879b1b1d02ae55383131651020e9488b2680c7018c000804d0436020c07f80aa820b1e5c54240ff873e09ca07bcee503963fba07accad0001031e7f88feb1faa3fd47f287750ba102ae65680808107013404f806d010604ec0a280d30b0e01b40c789b50b42510428982f501fd020e45f808181023cfc0e3914c8103072c0e48f2c80c70004026821b1dae32b436b806304e60e7c01980350e823064a07875480c7027c0368c1b01a6304444f89951695016e2fe87510be900d67968fe7229e22bc86c4033a1d23cfc8bb88af1fdd000648280010066417c03180350102428497491110b22443c36d9113222a1a9406080571e9e3f84a34805b08e6370c0958b90806b00cc041910f0db6018c01a81e7120a010c88991150d4a18bc82f85cf02ca3a4c74b80010102428497485f3222240f458c8ed1221a17e41d6804108720c8c32b8899113a167c8ee890907721bec1f49235222d020e03180330002020485092e90b224442040c18d00c70004019905f010205dc0f38063086a44542818f1d035642840e2911104b2442c3c185fd04b6444c35285cf120a020c22a844b221a0c2c88a910b0f063a4c8898e9701460514759901913020d4474790fd0bb20a2c07b911700f20412040c063018e2412031c033222a140c82f80011e3a06ac85081c522220704882825922161e0c88986a5120a018c0bb81e71d2e17f4289825b04b23a4c88993c50102020c009807d269a0bf49e98c511981018e019850320be00040d590a1038a44440e09105120a444c88a86a504b2096c885878300c6020e7f091150db6443c06e8473152204e45394063828a406488a825922161e0c2fe91130d4a1a24886806301061d3457f91170eea37da041c62902f60fa4681911680c7444c88a86a50b9e3a4c74b813b028a053480c8063051a445c44e91cd19f5018e2fe851304b605c42ec874d0c4e103c2008c51110a0bf408880ab234900ce0008ed70066079c74c827b010603d40b386a925d2069c0d7908720e6422472989050a06018c36d8a85151e1e843ba949d0e9a4232031c0a3008615f47688b19089638d4209806900c6148413a874906960fea0b3c18d010503d6482807503ce109c28140cd840245da041c08300663bcc281800100060fcc0de8259211e1e0c74c81e704f63b5c4828e530afa04ec0b38a910db6112c2be80a302763acc0b3898113fe) (ReplayFast.packedGroup 6 0xa8413d800726b61b7c22a84c3017e15f40a293c309e602aa003c0c100ae10d4281825d04c61aa400386cb08aa130c03180a10336024c1f940a1a10608048b44063819a421a003c0070402421406f8fd8806700cc3488000807701340c74035829a0284759403380761a8400086930d1a04dc0ea86df0066011c9858ed107ce0a842638411006a022c174806704c20eac4a483fd014a2efc03140a58166035c05240b39f9206cc7c34063a676018c290832b05f226dc06380d71ed23f3c1628fb0814b3fbc0d98fda806b51dc1f480330542011c768811102da00040a6813b028a2ecc045822b0866019c1368389070a0e7c0528e690166179c01a40b3831e215c2e093fd018e15a47368ebf1d5208cc6cc40358e1a135c8d2403380660a341504033a8ee000433982a1006a01349e18145073e4efc1369205006603dc05982f5065500ce019819f01b63fc47ef8ff50b8607bc318877523c100d6040803500661d046098b43043f2aec2388c0483ab04dc000803b0d960a844618236826f000401d86a104d2098c1748145009a027c9ee93c301864efc0f39205117e1b7c71483e9043e067c14288152432477409b878522ce45ec01f9032826f42dc85e9007127a42ca052d477009a1c44031813703ce43bc0c891b901861bf49fe80c7014a032c2b48a011d9e508209bc285102a204409b921923aa07541a0860f047a29ec39c90ae868345dc1a090e883ab3fbc7ef8ff11fb618c42e181d487231e5c6db421181ce03847e340b381b6084479d8f27101e17447a2403b80021a44281890500761b7c05983910c82028c35081e527be097434981e708ba10cc2638eb307d20a0c7298e6d1ce63afa1c8c2a1069b2414281826303b6015c21380db1d4a3f62059c905029a00ec36f8503120a190405186a10722098c0f2825d0d26079c05e845d0866131c09d81450166000c1418ed1145a10442b48acb0dde1dc2059c0b300c60a142b4881527fa47346fc834c872304cc01d86df0a0624140518391098210cc12e845d08f2051422c44798006010c9c14459936e315c1a885691ca638e416c8ecc872300ec1c1c6df04631a4c263403b8a06241415082e7072200ec2fb85d90c4e05c432082310d96028c13181e518fa08dc12e80bd0dd22c64768840508ba148201dc5d90bee19040b88133007616fc8d186ed07060d5a1c8c905029a1b2c28189050c820a8405181710722098c0f2823704ba1a4c05e903d16323b440888433256e04ec22c840528ea135c22e85690dde148222ed33d26750e4636585030c820b9c0b883910c3600eca3a847906550e464829025072211661508093046e09a400180ab81260a840a280ab033d0e460a284f287070e0c19542e784c20eaa11bca231e7a037c77240b3a0823f6484385c52119018e75f8e6d1c5a1714766403b8b72316201bcb3100f22a42000c03b006e018c00080b3222a0e4457f8237073e0b9a1c8d1130d4a23bc1c8839f03ba1e0c885439191de44141c8846f22210ed66f48131174908de11b845c816700ec01b80630002444c88a86a50392276434b83bd01660ed4888862b222e37049e180bf08990ed62ee823728061132059d105062e0c54596403b8002018c01b803b016507765988df715221dd403c911712923c7201dd113222a1a9401d83b506521a5c0ee86a511de0e7c88581050f06101e6d98b3112e637aa1dad111220a0e4417388ee872307340db8f1d214203d6023934e8077445435285dd00761d343a89403222e209c63790190eea26a46ee403ba20a0eac1c691150d4a3a4c74b88ef020a03d43ba91170e961d141c88da9164a00ec18a80791f421a5c78e804d1aed0e4688a86a50f2e2cc418d8cee81eb36c46f48b2f007612bc578807925c102ce01b8063000202cc8889113222a1a940e4862b2766445c07a8dc12786013422640f5a20a0eac3a08a8d06ea36bc6f38d65095e2cb45d1856f28963b7a059c03700c6444c88a86a5000203d47d0803b016336bc6d487a11b6100ee220843d221a39dc887403780021b5c23786d7006e000436d80632226445431786a51cee443405885dd0e9a500c656911720323e843ba803a81631b5c30f86db1cee4434889816d220a0eac0498f1d195a3e84174844104b242840da892114062ffc1928182806f000436b846f00021b5c36d8063222600dc05885dd28064064203822b221a32b47d0844101e21374388911681631774a01911523ee44346568fa1089a1104049839f05423c748858783133e35ea01bc3ab00c6441400086db0dae444c05983e9080e104c8868f1d006e0e447d082e90882231c12f884f1fc21f0c06a809901610e4607a86d681671b5c2ee9113222a1a9431380930b5e17f478e80b321420a840da80aa81671b5c2ee816d0f221e0436d91150c4e2ee426385fb0bfa0ed43c390a1218a2aac78e81b51b11018e03180010afa129c0598c6f08064ec4237815900a2500c6e08525177e51b429d87530a360e42059c4a701663b5c22c4403809a03048e9428798de4ec2037c0a700d7034c035806e8167129c0318001050e12ec23787550afa3b5c2018dc1012605642b280b327610a1e76b828689773b5c060823709760a1a264cddd1baa1e5c6ef410595220414547445d88ba485a25dcc250ea9129e03186d7000211be45f8c6f23b2)))) (q (q (ReplayFast.packedGroup 6 0x10741d68061214217c4304888f1122167c42386e5007e43f463a901884cf100c263423d98de024c8868f1d0133026406a8a5484673f842cd90a0833f1ccc8898503120a417c2e7825d04c2098c8508fe100be08cc11e819f22220eac3a68145222e099c80c419f8d6a067a133c77505b233bc673423d8466140c12e90a104c63f8402f82612226417c2e789050146190439980b714861a6434e81e511660304265910f0d72124c0cf861d222108ce281825d2142098c7f0805f04c2444c82f85cf120a1ccc350819f2222187c1d5874d028a445c04990190eea3c7416c81ab17a9067e9748de2818f001c00080c7033e444c05b82330d320e3434e8695116617742f391110c56445a119c19f2226072435a80ab2221067e8898503120a417c12e90a1029a051480c819f03921a6444f81ab035a3c748888b1915fa05ec359910d19aa445a0cfc6b50d724444887889f280206660d58f1c830f36847d040c78002001c0c386912226066488886df0542031c7d082e904c63f8406a8f1d012625242618409222e443439c8775088236d2063c6910d260134150819f1fc24f0c88b87390eea031c0658dce833f013413490a127ba4f0c78e911703721ce457141998002001c0c386910d96443c1508cad1f420ba406c82631fc1061e34981110d0e1a4435080b70a06241482f826104ba098c1d590a11fc2017c0c391110dbe06b42f88d8103320fa43fd84c70126211c21a84551e3a1a148864187a0be3a4c74b86cb221e061c78e80dd0356103a0c3c043012610542028ed128ea1484395832a826f03747f040f385824062063c7390eea2ea205bc16d02e2140a052c7090535018e1088322806700cc0d381b3210d00ce82081bf216d001e000800700c600cc2be80a5120a0ba47f1816d04c202dc39188390f1617a48d540b785d204dc48240a58066030405f80bb00ae029405b827f04fa4c7a052c3470d2a079405240b78182015c082827b11dd02968e985028067029434e86990d2a02dc48282e902da098445985dd006502de0608057113e09f413d81ba814b02dc0608057039209fc15040638002001c03180a50e4603cc28182e902da1a7434c86950996503c063838d116617743a9853b0126124c3f3916f03962d32079c001000e018c052872302e219041a3825d04c2098c34e86990f1622cc26585530d82067ca3b85dd0bce219ca088753030e2efc29d808b01e5067e06385670abe154c3918905279e02f40cf808b01263b441ef853b1595067e11b80031411029603180070002067c48282e9015600ce01980ab077a06ec12e82630149067e0cf80ab00660ef4055804d03761a749e184cb028a4efc66e917b22ea072c06f8f4527ba3fd20cfc19f0d761b0c019908922e216447a081bd113d067e28182e7077a06ec13d8057017a0974131869d0006132c768819f11ba037c7ed81a71fb1067e3148b19080a292419541658bce1c3c91987290f15018e003800100c6241417480b7026f041c01988ef04ba098c0528104820f19040b685f70bba1a7c8fd82610b0e14ec1d5874d06521d24a0191d9117e165ca0881db002e16fc08386f4816f02dc4824063800e000403181650066067c02688ef020a09ec02b8da70d2e05340a28137080e4f0c63793bf03ab13240a2839f205a0df45c48b9b12e62a8a09bc04d0756020409d82670126022c734853b004604da0cfc0330a06097413088ef0756000c1948043020a1a5c20f9383080e0de41be8b7c82cb00040038063195a17dc281864104ba098434f83ab029a05143a687490ea238f43fc81650d76422481a90b922fe069c16c88e682cb23bc264800302ca010c0498ed1176d04de0b68755026e1d6a0c6d16f216a45942e38de2818f1aec361917080c7001c0008063016f02ac01981c8815717748f640638a0609740e486bb113e42240d390b880671aec35f9176800f000401980630d2215f4003890505d20974130826318de4ec405580b3a89e0562055c90508de1b7c26184ed0156369c049828d263e107c0c68a3d13f902ae6e0828725e5001e20187cd0a06001c12e931f0126000a031c0010d22000403182e9120a00cc35081d507060fa432c853b04ba09841318c6f0156179c1fe87530a361074023808b26fa007c5df81e707c2041c06380b7263e277c059841f05ca28f44fb40b7814a035c7e48fcf0b8a3e1a055cc6f031e47e402381e7051a02cc98f89c9042a02dc7a040558a7602ac02a819e846327a44f3879713c10756019806305d2241400086190c3e0b84461825d04c60f34146931f07721d3418583b6833f14ec1ee8047015502ce8b38feb261242ca031c0010d2200cc0008063009a02cc000803300c651dc02686cb046214eca0787550ea6144428b851b13ba01841cf93dd04d904de2f389c481b705140a6884311961bac75940638a06018c2ca825d04c6024c11b8003263d018e2818641014605c439986a10d9608c41f484c10a760444219825d0d1a098c0a6813b01b603dc2d285c1026e15a432181db069a015c213931f0396018a09bc2831d7e38b42cd8e6c81ef1eac2df875309ae373206dce571d8239bc6c08e2e816722fc36f40aba78622a2019c0010d2200ca050c179065500ce019800101420ba4482826305420a344a4809309861fc4a1686de814300cc06080570002) (ReplayFast.packedGroup 6 0x47c19343dd84a617dc00080cf0afa0b9c1ee8093291a104c20691870d3d0f7606780c100ae164c000425384a608f406782e7087a023c43e80cf04a60004060805707ce11642c54367828a152a129c0cf0182015c01f823d000202fc173825304aa095c1db827d06ce1c8c4ca878b0812124c1d4853505c60f7434b4409980628240658b4086cf033c06080570002094c2fb803f05ce23bc24983a90182015c2be8535035204ec7298e57012652348d34253847a033c173800110fa030402b88ef020a094c1db82771e9e0f9c22180790f062cc2129c25308f1023e209808e847b000406780bb01820b9c11e83670496091c44f81d503922fdc2818405a2ee1a948bc408f817e023c2c284cc86cf0004173823d06ce1104290889e86cf0004173823d019e030402b8409077908f600080cf01760304173823d0496091c44f81d5039210f4a00845883ab4ecc0ea423d8002033c060805705ce08f444f8521096d08f606780c100ae00fc00082e70c52501c2d883bd039206ec1c683b71072124ca008415080a0d9c0328a4907521a5c1718534844f0b841fe803f047a0f9c02ec05d1bc5033e11380ce8acb453c35a914c8aa3043c62b44a78d561ad48be40cf8002159417384cb099e0f6c253828f04a20934122824f00ae033c09c80c30096010c2a583e7075214d42a881c1023e2c3c844403780f200dc2cbd4991649159625382e70aca00022cac9b30e2915961478251048a093c02b843d00c209f42b28a85092a4664256456581ba23241f344ed89761ae484490b90352453a25dc89b2295129e000828f1d422eec00082e709da133c26583db094e29d41478acd14f21654125824704924f5c428842f009e158c2b28bc509762b4c1ab861d075216fc3d586ed0ead1656253800105ce13b42658995051e015c2c9c3e70926162e0a2854b0752154629a811f02d5152e807900103ea40d229ad0d9229e07d483944ed89da00041478ea100ae0b9c21e824b04ae09f45dd805700c2124c1f38b5501ba281a276c001051e3a8425382e709da132c4ca8bbb0a4d13b6000828f1d420b9c29a824b177613b229ac0010a6a010c7a793d708f114d6000828f094e0b9c276824715fe149e24988ee89db015c030849316aa304225dc4cf0c2e2b4a253c2e70002129c25d84cf09960f6c44f828f09da092c290c28f00ae00fc249940105c2140e35a81ad211113b6067883b08b1138627087a50f3e2a22270d49d150d12ee253843d0002092c173828f00ae227c25bc061007e1ae484481a90752453a253c2e70002129c26581c912ce1a741de856310a23d3c24944a785ce0724000828f071a29e45668ea1077a20e40dd85a3094e0d9c258c3a9033d129e12580a3276607921b3c28f00ae01841b3825704fa03745dd83e686cf0e343c784790a16146c7a7836689270ea422e4479874209da237c4b70961117622e854b2151117622e81ab150641ca22ecf0103523cb222cc4430d4a422485c81ab1e81110e85d908b03563d0a220c44122e21ad48b744418d721af48bb443d887a45cc3529170887b1abc35c917c87ef0004122810681674744235856501650fc65f6817f82fe2fca0eec3f107ed067e0ee819f229a06a484344399e7a3b7406c8ee4884f075c7ec424184823d0a20fd17721d207ec7e4440f87e2459c1fbc3f71e750fc61f783f11e7d102617083a9033d101e7ac8fdb1fde0d047ec4267868217c41338edc87fb170c2e4908885c30b848bb43f3a2de42140e28f3c87cf3c047a081f51e2d0f861ef906d056e40021efc2b5059a40821eec7270ab2157c04580930a7622e20cfc19f03b901860309170879b0f348438f01039a41ca1e6c3cd0382070c79f43cda29a071479643b9a0e6225c8a743b7a1c642040fa9160833f06dc0d69072818f031c8b8819f1f950eb684e90b91f0e228c8594383a1b23edc8a788a32291089e000822725a90d362f78266868317c42e4860b252e4c3211ec23d08850c8e4318714861742048b0820d1f8505a60b490b885cf0a4c00042e593b2093441581a4807f00fc85c42e1a10e07d4874423d847a06b40dc8f00850f29843cb8a5a82d705ac55e427d9fe23f640fa8fde84cf17240e293631295090678b81d71dc908f68438f3f035642da10dc4d31219077685b9041038642a20eac9810f19067e21d916882d33e1c1069040820f09044bb40c7a82e10f421c8fc4816f42d478680dd1fb5018687381f5210900fe82081f5213900ee1308838800f27e40784001818e001c88980b70002067c01f803b0e460d1c1c686990d3a1a543c583ab11661d9c19485e90bba179c155910d2222445c3a990fd0d6a1dd429d85d1172a2cbc5478dcb0ffa364a01dc0c7007e0004003819f0e66444c03091110d6a170c0b4819f009a444c88886b5020a00ec8e988ef0bd2179c0608da70eaa499434b81d503b9018601f8001000e031c0cf8061020e0ba2030c001000e031c656819e807f000400380c7033e1ccc88980b70d421a4c343806122221b7c2e1803f02d33e84174825d04c642847f085f118de08f488683e9214e231a030c0c70002001c0cf86cb0c3e11bc8878c6f012632b48868f1d0b163e8201fd40f222e1d5402691110b86044435087331d263a5c13383e90a76130c3a9821b0a361c8439387ab218a17a40b48631221a)) (q (ReplayFast.packedGroup 6 0x9bc1c68001263e079c1c28271018a1a841cf82db124e30544928d3d0c06060c0048f1c85b7000433183170f2e2d145f382db17fd0c5e3318b4717d2300416dc12d10d205aa129c25504ae09bc138854f013e0e341c4838502d205fc0218a712696030c8f880d282ff4c7c02b8e7d0a9e00041cf825308b60b6c29b817f182a0c2e5ec8b3f17c211b45e7417f896a05fa129c001060219bc0a681450276484c129816a8603177c6ad425784aa0a4c12b42e7a10e3f240f990e885c7420487181f31f85095e44f887d0061095612b84b107520952146c04507f5095617182550002117417383a10b222bfc14684bb0f061abc6f58a91051e12d4251866d1b2a47c4a4442e7a176422c0d4915085c712c412a80010bae16c4a03802107424afa146d147216206a4840427d95162a143ca8a8884ef187c049425584aa095e2a7800300864f74138425580021b4425840cf8066000c99e8e932142417c067805e807f443c5ed90b4806700cc85092e92221000e01f8003214108f61428815102247348ea8e6a844f36446c987a11b19078e5d38797173507462f393c30e9e210c0098017034a04742d681d10a9a15820ead115218a3f8488784730f8d02060409111220a073478e403d807a417c78e81c5222107263cb8cc0836744341fa9110826f08dc09b8f1c835f096c44a816f04b21e420bdc17b0871067e0e683a91a6e3f9a0c3c28d030d066e1c68838833306647804137826e443a079d0fd01e6417a0ccc1811e7505ee0bd8fc701aa3fb20bdc0e301ba3d62032c065116905a69b693370f421e4c60b40cf8e921d447688baf012502ae22981b303623cfa047c08f036206bc796408f9e3a06d4882405f8352069c882403f8006066482f4037891e1332018c0b111dd008601f81c8800300dc00082510042017c08380310002066c047405f806e09140004037815600c4000828f006e092c0674037800202ac01083a9006e0b9c0bd816900be37040ea41698042000414783a900ae00c40588169000202ac0cdc28f23b105ee00080ab051e00c4067d1d9011d02c66de8b068157008408380370062000414782470496015c047843d15fe261c1858783160e164422c403780620b9c00080370156067c128808e8157033c01bc03705ce00c401f802100020a3c1c680570752227c058824b015605a620f8bf7036e1592058c08f0f1e1cb445e403785ce00c4000889f09620ea4276940108b900c600082e7006200840bd80b1048a0944147803700ae03d40cd40c784a2093457f40b1804205ec01882e700020724058857d04a205a2058c2e702f6072401880c70161067e2fe88bc818f0084173800104a20934127828f0272031a0bdc031019f00841fb40b387520f3202fc723033d00c602f8021000200c42be828f016500c6018805f00420b9c00080cf02f61c8c0cf8dc10752075648c87550a7612ca0cfd41107421e2a0bdc00100be0b9c067824b18de00840bd88ee819f0004173802100be00c4637828f075221f402b810511de033c05792ed033e3e1c0db93551f91067e05792ed070206d47c3417b851e0ea402b83ad070605ec0da935503373c5c7a081fb1db900c6018805f00420b9c000824b077a02ac0bdc28f00ae0ea48e8841f075a06dc1c140c789964744063403180be00841738001039200c42be8169871a0a3c3c691d1235500c6173802100be07240dd83bd000202c40188589071a0a3c3c7805707524744285851f015e4bb46e38f87036e3f2202fc021020e017c1258000819f36a46d887971b65017e02f8001051e00040108107048e2bfc1738057130e0c2c3c18deb1bee2a44598837f02462e9a02fc2e700420004147805702d207241478057020e091c18593b313b2075434b81e305c6066a010c0cf08060082029cb2d165e1e8459240218002008412280010042094406780c100ae00041738021033e023c21e805307ce093402f8aff02320ea429a811f06cd017e2fe803f02f64ecc3c78301028a315c02f419f8042000412280210002094401088c90042033c060805705ce00041f3819f006f093457f8105006e23ba0cfc2e70392276434b93b3019e008406080570002093412783bd0f1a04e413e8769235e0c5c0cdc3a9077104665ae8b290f2a2caa02fc05f0f4a4a8a02fc7f319e100fe01f93691bde1e546f6403f8f321e943cf8df080430b9c000823d004200fc125824715fe017c047c4a70809017e25888ee808333bc671403f804208f43998001019e030402b843505ce00fc17083fd0be2023c12b827d00be110435a8455211243ac8b481ad008246dc0cd87fb07ce211c977809280bf033c0608057007e0004173823d0e660084047825704fa017c17083fd0962378a047c05705c2129c02b82271e9e0e7413b819f071a23ba010c23d0002033c05d80bf018215f4173802102e2092c123824915fe22540478527087a1164225816b04aa0ea444a8119028a04ec30b861d04a63a3c3da42559d921a94765425394fe3aa20cace071c0a3aca08cc4cd091e142428d85fb0f11023e2be808f1776024c03280690a76187420684630aba155c2158118804308f4000825304aa0f7439189950f1604440ca8bbb0126008427c4195819e030402b803f0002095c13e805f04aa08f439983e709260ea41db853505c605140ca854b0ffe) (q (ReplayFast.packedGroup 6 0x12c40184091808e000400186350bae17dc3ea869f291a199a03bc0470041017602e82770211011e00080030d92024403b80470cc21b1c36280ab263e08441318ced0a9d02ae0198087015501de00180010d8a1b24625803301224c7c0b48733016e19840f386c70d423164390821706d605ac03480cf050a20548e6819901ce01dc0c640cf8066428482f911119b639ca023c0010122198400186c50d92033c11a818f008e02ac0c3931e819f000404881e700061b1c36286c90d4200cc0b48733019e4c7c019840701ae0172067c00300021b143648033012215ac0b486c7036202dc69e86630cc218d43498c5909ae085c1b5931f00d2087411b81450de603ca05bc92b125e1e5c4924091800202dc63c800300021b14364803302d21b1c02b80912486098c0d88171016e1a8431a931f019e197c3d58bb31aa24fc4049868d18b2468c099853b14ed033e01980570cde0cbc2ef80af019d024600080030c6a1b2436286c7016e00cc048845f02d201a60498bbb0a7601a420b40918cde177c2f085a5008605a43aa84df065215ac048801f24ca0ab42a840b780024b0c00080030d921b1405586c702ea000c00086c50d9202ac02b86c70452117c20d81dd0002117c21a80030d8a1b2405586c70d424c7c11b80b720be444466d83d3221908a600180010d8a1b24055816900ae1b1c31a866f0bc2137c11481dd84c6433429b81dd07e108a600180010d8a1b2405581690c6a19bc18083290b821ccc02b86c70d424c7c02f82370466433210ec2371d2e00d2067c033019e3df210bc5390e121d4a0d8c3b10766122202ec1b11eb1002644f822d0065000e02e80090006000431d93b3048e085c10e8229011e00cc43e83bc8453085c0048001000605c42eb887d0739085e00480010c76000c02e93b3048e0874330825f0452085c24386cf0066249c49687a11251097e00080090c76000c9d9817100ba091c330889506fd091e1c6898c8453097c57f421782e2097c95f41099fc20364887405d80060004004863b042e017408485e3052621f40d3c4b1113d0426124889502e2091c95f405d8da21fa2001c001001201743e88003034e00cc02e803081af035c08441b19f42037c7e340cf819e323a0d3c0090002085c02e863b004219a4037c3a90601017600080091e660a4c000805d0cc6015c00186dd08b6085471384bf0222115c22484c30066197c004863b02e205a498f87ab012606c40c3898d0266206c302850900dd042601990a120be0d0488840cf9f0e17147ac405d80020174004822303ce000c149803302d21ccc36e86a1263e033c5d98109012613041cf82da821305c449c8c41112a34f2067c033019e0a2c08480e10e623e1a084cf011e1a099c79f40cf8066428482f8267222101760018293006605a400080090c7619bc180816b0652177c2f085c100ae0cbc39986a1263e02bc02f8f7d191e3f347c38f771f8a0fb46f1805d02120164049808b11220fa402283bb0ce901767c3805d1db9017e31d866f0bbe16940a2814d086e315c2b540038012000c7998000807f1e546744003800200240018229064e09f41b38031034e16440188021062e00fc08280e500be033c58c874d008a0124479915d09910d9e00080090452175c9f24327845200042eb83ff001109de07280d71fd908a600180010452198c81e800904461b3c3688277064d0cbe6008bff0f2e2fe202fd0a100be417a193c1690542069c01f8b3901b210ec07291151fc2097c88587831b7236dc3d08dac8453000411486d10006002431d8bb3012635448f882dba62e09d213ed35d00864f7413a42298002175c004863b0cdd069e7d08f87034e3dda006c0a31075000e0068229000600c210ace531d2607fc712400d8452000c00080090d9e0034111817584224c7a006c2150452000c00480010d9e121c30985d70c7605c4006931f036208444c68451234605d2114c0010bae002431d86d1042e19a210ac2290041084610a827d221e084479e427d81c6039478e422980021b440018168842b3e841088edc836318ec9ae8d51014e061a0c1c9c711e226ea047c3ad076d00260c1800100122d9c1974009864e21f4004808f06ce0656055803082eb116c09d81950706039c75d8ebd2491023e114800900620e0404740b585b61e7413e4009864e0efc004402f95aa2cfa004c00103060c9c017836701560024961402f8002060c1938c4b0bc605d436886cf00c64c7c04794030e9a1d44961921f18de079c01784f113be45740e3840103623c5c7a18f3b1ae210ec05a40ab8156085485042298002060c11491d8865f312c19743b7a22a1aac88843ad8d621afc8bc4215815608521ced40706ff0e3495f41bb89c206ea193c32706fe0082145c28b1f990e0e74b8e932491085610a8f0c86ff0dfc193c367064d071e7b48fc509ba3f3a047c08f1e1a42a40e390a087030e7c137437f86fe0d9c0c1838102d20a8419780ab176a3c3407090a0870300040c1836706fe1b3c15088c300c7018c78e8fa101c6443a1bfc0011896060a1b3c0011782060a193c38d04dd0c5e18b86af0d86445218bd10f0d6245ca16dca970f4609f2138c6bd0d5e45e212bc63910a10956297854484a7116c43041838306095c12a826f071a00c20c1c2570a9e0954138826f071a05a41298f4f0013) (ReplayFast.packedGroup 6 0x21478e915d156902161458081156a03840e340819e7e3b7478b8f3901361e0c0be40718462277c8168a3d13e227f456089ee80df000c004826900da00040378c4b00e2008444f89d9269a00f2038c00100de312c001800904ca09a403688e315fe4d3401e803080df000c004826902de000412d82650a9e178c037802113b220e42d7944080df0024001825b0a9e00042f18265280609a403688e315fe51049a68087243e31bc8da808f0db220b41a980aa80cf15bc6ba405d9e7e3c0478e8f171e86171c11e405980020024001825b0a9e09a436e809f00da198402c84c101a5016622d932d098e36ac240813b028a036c91840378b42035a019c13306b1002600180371192000c004825102de225401b806705ca00045b3828f00ae0a4c122824d00660b9c1718dbb0d561e0c5488deb0752382c3a08df50602286c3368df70cd210bc09581e2806f002414782930006094401980010cda00dc625845108be116c245841b00b2227c1f98271081e089a02cc00105260a3c336845b08be106c625800304a2031c02e803107e609c421880f2806f0024149800304a22254126803302de000401b889f00424afc1d485e3079900de004829300020a3c33680570006091412682510066031c043805902f6474422483a9143633e401b405d989602cc5d54059819e0b9c1718dbb0d561e0c60e819f15210026001808100ce2eec001808100ce01740048033000201bc36e8d190a9e09641d5937f0126022c5168411002e11340b4805900e2021417d8e60810b0474a04408180ba002401980010102312c01e81690d2223a41c685cb04e5020602e80090066000c0b78001030e0a840b38691071a00f444a85e30f2101760048003004201741c68067075623249bf806f089901c61418e9280df097407a854e80bf142c35b405d801200040dd8021026e061c1c6845b13a6132a02ccec11d2e06fc72b404786021eac30140098066000c004806711c606942d085ad0c02024c045853b0ea62d6438a40098066002402386dd0002238c1df80591896116c01e805d0446017a02ec047077e00cc0008059189600f498f80090dba116c471808f112a1ccc001816f04e60e141cf817f26421d540f38d3d0c06179405a806f1d120a140648f1d20be06cc0424059808e0efc01980090002061c98f803d01023ccc07f40478066000402c8047030d0166004887d010d00260198003000217fc00486c70d2204dc001800111c60694009921f007a4c7a004c00100660024023cc4b007a000401882ff04a604da004c00304ba000431a81870a9e178c00480868067000407b86c5112a1b3c36885d7000617f40198627008e0a8402e8137026a22041394047835e236a019c00101ee1b1444a86cf0da21a842eb80030bfa05bc192861f11c600449a69349091a004c00e8059026e4c7c0848c4b008e3adc02b80c30cb611444c987ab09ae01c402d874b07563acc0a282590de6315c29b80331456126c517410981ee000c0b780010d8a225419286d10d9e238c9a48137263e4d3400985d70212015c0c882150a9e3adc12c805b0755042607b800302de00043628895064a1b4436788e3269204dc98f934d002617f44a184d70212153c75b825900b64eaa084d21f000103de00080030bfa08b407b85d70c4a14ec147866d17de0424033934910164dfc27e4109800203dc147866d000617f411680c7010e175c312810902f6117c23084190a1e145409d893e8213000407b828f0cda000c2fe822d018e021c0188057048a116c1d492c3021105d63c188928213382c06781c11eee03547ec4105892a2a1207bc001000617f411685d702de238c9a69349004603dc6628105026e021a082c00302de00042eb85fd045a238c9a6802301ee33149a48087030e116c12b866681ef4d3401185fd045a175c312853b02de18d41e793270f5601c2079c40f1b19011e0f3822303aa0a2440891d5048206f402340d78b5619ba067c0cf1db902d68b5908322ce0d3479d406f902a20448e691d5008e06048b58feb03ae4392023d08b084e413a004c5ff02de1a7473d4003808e000c348800880bb0174209818680771a740888171007500ce5198713148100260238001000618d41c6869d0d320414004828f12d619a40d3806f000100260008003008e0e3434e8699020a02d4079803301ae00241c683ab068e0ca43788be318362f445a092670d2d03ce1c6869d022218d42eb896b24a220e406093ee816b011c1c6800100061a7434c81050c6a02d4079845b08ae112407b8008820b18d40b685e3116503de08885890e461e2c26685670a761d4c97b80f727de3ca2079c003008e1a7426540b58d3a044431a85d712d6494441c845b27dd02ae2648041076a1a5c0f18ac1012311b457a4087816a041203bce3b1b15011e00080f30bc6021c0008003008e01dc04880ab01e6065431a85f70faa1a7c0688485090600e4637841881e702ac0488077008e000c00080f30c6a17dc3ea826b04c61a7c1ed83ab0a9e120c3a68f4f0832051422f8e3c8157011c055803081af035c36186bd2221035e88786bf22dd02ae00081090bc6035c04880aa8213035c048804701e700cc01840d7808e000400186350bae17dc3ea869f2336199a024c09327ba14ec0248416819f3c5c0f98f008123011c00080911782))))) (q (q (q (ReplayFast.packedGroup 6 0x30ec3b6875f0abe04cc09a8393051e156c02d830d18ea4bcc1b880bd01720cac156801f01f62eec039805904be2ada039c539104e3c840ea807280b3016455089fb173e2e4c5b4807906d101660ed826500b234945448ce71be2375c03c810306fa3bc202cc11304760164129837d0e3e0bbc41487e1053a233412b816084cb2b945948b0d163a2cac56d81170e060df438f82ef02322094592861104d215cca04853b1601097e60a8bd918162b045e742539bb233a4381918a8477328c2108d1a8473094c69140738e1601ca0c7ced1116a022a079cb29164e1e4c0bc8b2a80b70e141b681db0aaa30ec2af868107260a3c2ad8d1f0266016c19482a505ea0be413688b700ce014405e80f303660344035818f028a097c0ed826d1e9e02b4062855502be31bc656940f273614f420d8491054201e45628b97062637820cbc1971419063e02d83290726063c0b441b383b609b445b85550ab600b413489b50b4e485411d418f8ae203cc1c2828f03b61a0402d82f504da0db42aa8051017a02b409988b7018a0a9448f8329026a0e4c0af8cad243e26d40c780d10b421a7c36f84911dbe221c3e7826b0541057e0ed8265047503ce02d832904cd0146028837080cf03049798051a966014411c405b870a0db40ed85550d020a5c61d876d0abe04cc1c9828f0ab60c3463a92f306e202b405c81b306562d5c00f80fb01e6016c5ee8c23168a28345ff81150e3e0df43358af080b7076c138826900b6502474e85390a7609cc36e80c50922019c03c8ac501d22e5c622815e80cf2914536806714c109c6138879d0466021c4b98db084e334cc6dc8973152d03ce2ad80f30f2e00c42b58bdf04d22b04a048539181d03ce2b8855b061a1e5c3d1827104d2016ca048e9d0a761b74079849102264dd4117807f14c509c611680871b66044c12c426b80f203a212fcc1f06262d120d9c38506da076c2aa8c3b0eda1a0463a8371017204cc97982970abe0e4c147855b061a06cc5538aeb16222cdc4f381170e3e0df42b784af05de113c5ab8829003e03ec3ee82690b1a148ca0441b3870a0db40ed855518761db43408c7506e202e4056813325e6157c1c9828f0ab6099c5ab801f01f600043cb87770ef208c412f8b13036609a4a0485390a762c8c2238b0884d3076c9da826d0d26034a133c39317c909960ed93b504da4b9c9ee888a84b315bc12c425f8f46524a12cc4af26e9091e1238d2284af1fac2c14253826e275a126c3911b69091e69387931a4909169e392f284830ab447e423d999611b468542378f2e2e0a02ec05d199d08d6488890f045a23b432341bd870a06f210ec4c1043908ce5ad8d32845b085c5d6879d174908a65b787970f422dc41a38b6c844733bc1a381d0843b180c30f833c842f1e8c3cb8ba6812f285c3d08096842309e43dd41e383c61e8406441e387f235aa09bc6970f4604da0eeccb70f2e32e20ebcb751475068692b81a11ad503fe07f87a101fe1e5c69841d58e4a2f0a0e8c77d0c0d071e3ac8a38837f0c6c03c8eec81ff03fc6994049822a28ec0d78cef0ad601e418a88c512e6319424884a3199e330466c853b0c3e466c1ed8048837b0db499c41b39206240425a84a3095e2c2458d90a3162506c62698930835f26b467941a78946301a0d0c7971ad902d624b80b482331a8408c419f885a13ba0cec4db185905f6103817c819f0a4c0674199858e0f7a052c7210149065628c8512831b09e437f4187865214320c0c559054505fe28b89c482fb270c47f417b8e4a24ca0bac3951b05059e9018c5a826f1e9469741358ede497a084d24327e222b207fc79b1a5d03de321856881eb17fc36e40f3971a2e146ba8b7881d707fc7b040e58f461e5c6b440ab81562982071c14b134d036e1bb8bb08093012421f408f811e14fc08840d7878621ea02fc29300bd033e348838d0f52017e348847b071a1d0c41c855300bd03263d28d66818f11b457b40b584fe02bc065842501d611143e4854110b502ce411870681031f8c0e78831010102ae03f8a0c81371f5c48b408f872a20e2042c7270eb6368c18140598aea0162031c8f92366018a040c765067101c68838a571f3d01be4d5893680c7129417b405d88da343a02cc57701e1015606f80e51da900f60718f5480733b6c64c8f14806b00d403c807d160900d652f807f13c900265f88aba8007267c5fa400180120004127800280030004001800904b601b401c88c90a9d00060378003001209a4036816f0002096c13283ab00aa312c02c81a1272a238c48f82fd05ea0bec1508169007a3adc2eb8627006a3c74862910b222a43f403c8783066a2bea01ac6cf090e175c150827b00ae1974331894309ae017491987111afe00d202ec09f0dea158c91780d280b3002400180550002312c132825b00de1a84134806d02de51049a685a10b5616b42d786010dba00f441c845b263e05a4337873303ce05ac02c836b0e2a02d43a9805d0a76067202ac003001209941d5825b00de09a4000854f00aa020416e939505ea05a496181e7010a0a8403186cf00e10216862910b1f42445487e809b0c6605d2040c0550012000c13292dc80e30a2c04080e103963f2202ac003001209941d5800104b6153c2f1940300de09a403688e315fe51049a692c3243e31bc36c805503ce0d4c0e8926500e2) (ReplayFast.packedGroup 6 0x6820edc313012d02ce0598ce681e70dcc07941d586c2076c11d41d183a226220dec2ab134a20ca0d9c3d90eb5057e052870b1155057652089fb149611b451941398ef23cd209bc03b037904a609b8238824314ec0ea41198e4a14eca5040f38076268a064ca7104e9019e2368ce4807f00fc671405d8d2e1e54693405197d233fc57d8a531a92045412c403b80ba01440648329007600bc5ea8bdd157a2f9c5a28c1504aa308a017c067005e03a607480f3179e11b45ec40f380921e5c5ef40498ae211b43cb804881d32b645f0403b81920efc01d40c9819201745a28c1f06263052072d27115e1032602e832b007605a41b9805113b219cc34780e501921e845a140e5979e04645f040c98626087c50540ad82322dea048c1a100e5017601d8051061a0244194805d0192039407980e9154e2e7c5b78b77175a02b44f640e982422ca46738d251be24fac0744121a86a040403c852f024e1f5c8d891e323de34ca080d435166e2bac570837b0e3e47bc946880481e706ec67e40e580760efc04840c993fa29444f38a89147229142978545077e2a5a02ec09100760dcc02880c9077e017409080f306e60ca40288121020203942b8829506e60304331824318de119c000849106c248fc5af4121846e2dea02ec329052a0dcc028830d02421d8c05e8079022604a402e93eb00024d5c1b087e50b3a331c6518ce90f6223440ae871f103a160c6688cbd0ce608d2094c39f06520a541b980510cc6048c3e693eb012600043bc8f48817b02f40d94121873e0ca414a837300a20c340908079022604a409c8d6327d6350467b815d1a961a4c0af87d7103a34d411ac61f18cd057e8d8882302c20bc406287d282bb044c24c8f0f231e1f5c27a81268273044c12c87971a9104a614a8051061a264433181230f9a352c3bf8d348243380c0d940c986e601440648091065200ec1b98051061a0efc05c410195521e5c55040f382322da2072c00106c22d7c4b98b62819327cc08c89ee80bb02f408982590f2e01746a440bd9c061e5c20540b9817a2a2c5198a4b0172290205ec0bd0f2e04a400040bd8f2e294a048c30d012202f45d48a93166608d46f640bd812200ec3508051017a27f45cf8097154e2e7c01d80e5171625cc9ca8b76817b0c4c6b08a89165202f419081211be21314356409180760dcc048800106c20324079837300020d840d78ce481e71e8495340c986e600041b0877b073e03940648b6d19ca28dc14a830d15be044c12c937518ca266c4cc84911af22c2c3c840c986e600041b087a116d20d841cf86a1025a28cc07983210192031406584c506ee04e44ec8d1081e701449e540e5873e0a541b980c1066e198c9f782430f2217746a640c9822628441aa815c812300ec028830d01220cac064939500e503263d08b7f149e044c09182591a890246028815f15ed00ee01d80c906e60144194830d01222f5460a8abd141a2f745f38b45022a04b41bb84eb23de14a408087e5236230343d8887b103a2bc45f981d317fd0246194830b00021e8c5f1836117a1019e55780f3156100ee04880c906520144072803b151e2e946f48b2f12e6048c6d8403b80a20324048830d065203940dd83a9073e00ec5cf8b2919ce2a241bb82eb050201e445d8f1f055226946eb885f012500ee02880c901220ca407281bb07520e7c1b9879d04a6095c4fe822d12e62bfc4508b8b0ac6159c03386650075095e19491ef0fca1ec44f68a39152e1bc41754253954e2b844f3844f06ee4a3414086f121fd06ee57c8b8114a235844b9819b8246351a072c697148a34945758cfd16ee0a0403c823300c6265468b409180a20324194837300020394020830d073e06ec048819b06c22dac6718a3512e6048c66441bb95fe1c8c00087a3279606ec1b08a3327b62da403c8063250a33420ddc7a311421d9c2a9872303b625e436087be81cb1a5c41787a3278101060dd80e506c20102072c0e51ab906ee3ca87a319d20d846b1419b92fa35740dd897f04a60394292819a84a7350c4b98a4c81232a8c0488adc847708ec0898b7283b732c45608d548193032418681db175237b45998c1f152608d60898259024636d20edc0c906e6014400081db0f46357c1b08ce483b733ac1b08d648377355c5be9425196504a61b08a3a81930cac02880c90252094c0dd8021113e08d46b08b9f0642032c0ed423586560c4c11a425382522b0a0d9cadb02322bca064c32b00a20c340648129158606cc5448b9f1bd2305414080bd00f237c403181db8a7e37120d9c6470f4a074466e886b1bb904a602880c906e600041b0873c819304a40648d6082bf1e8457941298f42284a090c11515122b3c6b0411986c20002068c0d11abd03ce54c846d155903a65a491ee81a3284c6b040bda3c6044c9de40b98e3e0482059d2a719c902b63eb83790e3e02ca039d2571abd016e367888a80b30464592405182660db41c281db051e0e4c340855500b20ca417a806700a205a405e805b02be0514a07939a80b70e140ed868100b20be414782f504da0db42aa8051017230ec2af855b0266347c1528067017a06cc068806b0a464f7406280ad123e19cc02d8393065205a4079830d0a7a057c6378cad0542106c03c849101d21f243e581290f62049c27f811308fa2e3a02cc38506da076c2aa8681052e)) (q (ReplayFast.packedGroup 6 0x2f60448a650972367205ccdc3092a12bc6cf40b7803600641d18399113e1d541809071257e00c2056d0c91f2902360f781fb1f4d01ee0b3926120d1010602083e080e705c40b693ef0a09006600c895b12aa326c3d087a312b2009e1df802a8033009c0398019005e015c2dd85b702e205b40b785a900f60e5c1c683850ee202dc0bb830f1c7e2acc49b8e4d042619ba03dc02700e60064017805702e205b40b9807b06de247414c814b192901ee0178057074a01ea013c027011a0e244b6408d804e02344b18797071a25c2046c389004f01cc013808d12c625b43d486910f2e25c2046c019074a36fa013c073003200bc02b85bb0b6e05c40b685a902e619a496689a7004e36fc194870f25a20b14041c15117ad01ee0b6816f02e605dc187907511ae40fa039c3a70031009e4b186970f4625b200cc02f00ae00640b88173004e0d4c000805186ca0d7c4c2402780320e840b8816d005e015c64385a90b6e19bc000836506be26fc4c28095121d006600c802b004e0e344af879d12a9009e68f894d003200bc02b85b702e205b42d48173004e0144198833520da07d4334833280a3347c4a68019005600bc02b85b70b52256c334864d2739009e68f894d00a2006646a802f00ae05c40b68019004e0a4c9218c870186116c29b8955094612d44a88737129d0146015895b005e015c2db81710b524dba026ccef007e339a015cce316d62b740158a35044632cc34b91ef0fca1ec44f68bd080572b7451a8cef13b219cc34e847119a500a696191d3009a0ba2011c35f0001006e028807b139a01ec2da85b90b7a16bc2d3895d138e01ec088801b0b6a16e401585bd076200a42d380230fb62704017805718721a0c2968acd11c201cc4ce866f112a4ecc2b780af018a4d84108808c80f7044400d85b50b7200ac2de83b10052169c01180830f421e7c4dd87db005e01ea041c0510b6a16e42de85af0b4e140401780510222006c2da85b9005616f41d880290b4e008c4de879713a201ee61c8683159a19bc9d9936105260232028c11100f6020c4ca83a7005e04442c383af00360ecc2da85b909aa169c3b88eb30322014433786690afa1a6a041c07b005e0d1c0418acd0afa02b42d785a70b6a16e42de895d030502b608883af0762465436493c881070dbc01783af00360ecc2da85a70322014433786690afa1b4c232407b805e006c01580290b4e008c03d8083018602349b0836f03220142046c02f00ae006c2d38191134d020e00d802302220ebc1d9807b0afa118c25e808d232a00bc02b85af0b4e02b41b7800111c6020c1b281911236189478840ad804615f403d8029005600bc00d93611fc6015c2d3814b0322321a03dc02f0b6a169c337807b0cd1020e00d802b0052008c9c280951381014602b810700a222b203dc111097e1a4c2434073938212bc4ce4067859a41a202ed1d10eb9014612582491129000e0018a0e809301ec1f1403b807612b452d84a91509010680f819905920acc7fe403b8c1a11bc6c684ab1b5100be1b9803b26ee00bc0798373007601046928a4516ee04c4686804927560dd45758af110f646c49ab813719f90126017804101e608cc6924041805e03cc033837300760104693896316e625945208761051e2b940898049275604dc1ba8cf7025a4d5c3f187e510621ec40288d070aee13ec688821d1a0201ec2998a191945014609b8cf700760dcc9d58375051e0304331823f1946073c1b08338809300bc02080f300b901063cb802f01e60dcc01d8b79148e2bb43e093ab026e0dd40988cff1a1e06149ab402f809200bc673804901e600bc6f88b9f06fa1c7c1b98b2900820e146b08b1726ad0106147803b075500be0248373026e00bc0568b68805f03cc024807300ce010409b80830ec20dcc01d815d005e0a5400087790eee1dec028895512ae331c658812d23de13ec3f28cd10f62087465e8533128e03a2028c31108da07544bd89790af614e405283eb037a250c897915b0576057c513907c805f0dcc01d806700824eac14a8073009203cc06086630f9a08fc121805104c2057414888c3005e31b40008315027101060798040810736945d04073809203cc5508373026e02f2020c373026e0102028c37302660e14122404980e6014402480f313fa00ec1b9822d27560dd45d6871f16de04dc5c0870710520a7c4f68b4480e701440248aa680a31e5c0288073009203cc033837300762dc45c18ac106c22e6419d8539118101ce3cb8051022a04cc2b8804901e6019c01d8083052a27fc489891516e20c445608c6517322e142bd86030c3e0f1469e807281070124079821680a31e5c02480f31551012602480830a5e03cc09b8051026202e4072854523c6061466640e583762f9a05ccd6f01ca36e2028ca39152e15145284049810603cc1b9813701721e5c098804903ba0c4402840b98f2e02e41888a3a8107020c09b80f315f22b84080830f02d5020e09b80f306e602f2020c041000101ce0bf86d680cf03cc09281370106348c6f68b9d00ce01ca041c0f3024a0a840d08082818f2ccc5748adf018e2a92092c373007603cc0ed871b000200846048247052a0eac1ba81250fca087c6104125822a0c643d887e1024a0bbc15e80b2843f4d5c09b807283b703cc0ed41a181fe025c098824d15e221ec8d8813723de) (q (ReplayFast.packedGroup 6 0x7c47224009806a00220c2ce9d030909165b48ce906fa328a106cad706c62b820aed171210a080488740e58582057410680e481e72f9460440e981e603a2121c02f00ae050c45840cf86c6000200dc01b019d017e00d805e808f006c023423f80363a3a11dc01b132508e600d87aa846f006c3c84233803620e20c0c01b0301089e00d857e8447006c397421f8036152210ec01b15cd085e00d88ec8427006ca3a4211803613e20fac01b28bd078e00d881a83b7006c38c41d5803646720e1c01b2345070600d85be805b006c01641bd86ca0d8c5e341ab9df240ec0da904c8353082c0d58f3503523c4a0d5c1c1035642b20ddc1bb212a07c487b41bb841607e482a41a18342070c65441a1a08206dc83940cd8342421c0669110834306840fe820b2245068684a820520c9067616b8e32833307ac77c40c381864b3a07fc0ff048d06468469099040a41a20c6cc8d20bd06169a686d68307016c01b81a480b74b0c02d417f8b42168c0f2801d0349024600080b306be02420b9c20b041e3dd20b2c5df1591057e0af8e4d1d6a0b0c751415f82be30dc731415f856a0b3c753415793163794a4f40eb81d6402205bc0b71c3104a61b78cb119d20dec5b4400f86de003a05bc1ed1c8d017661a8e14801f02dc0178bef001e527c29c800713160c0433486390c6e03846c2805d03a604a44d287270f11017629c802f000e15e402e804d00ae248c02c803102ee0c6c7274129805e02dc18080e117de003ca4f8539000e15e402e86690c76013402b808d08be0e9c092cc95188624dc15a82b701e1003e01780b7060219a431c863701c201340038755023e0dbc007812523b21922092c0b7023e00bc18086690c7218dc003857d1246050453e85110ead003e2be835b001d047e2838952816f00bc0e88057016e05dc44f40b7824a00bc5f792af03a202dc31d866906de30a405ec1470c9102de1b7801b024a047c010802f17de4abc0e880570032055c41c85d702be19240a880bd02ea02dc187812882bf006c00c80211072001c017857d024a2fbc95781d100ae1bc49fd8175279a227c0a5831d063601ec0ce8b1e82af0e340104125803600840178d850032178c33484770c6a0e343c6411f874e00bc5f792af20fe001c02b905d023e24dc31d87e90cd241ec2f086bf19ba15e40a384f2823f00bc5f792af20fe3614003845b08be41e483b86c319ba1fc4113862107de41ea059c1af0165045670e8e4303fe39d2078cff903da3d7a070c01b1b0a19a42db86351989031e3ef80b903de07ec51240ad818e318405684dd18c5031e0f781fb130502e66398f8c807700ec3ef408d8b6616549b84083811a020c89782c522b5020e04682d1056e451201dc03b057244a47e981ed21f100ee8808fb303da4352003c39b010600bc02b803b0042038400380b906de061a003c03b00b200bc070864b0106031c8d08021023e474402b831106de26cc08a822d000e13aa070c03b00b20384041802f018e4684612803b00420e941cd811f23a24fb402b810306de26cc0c391b9010e03c40578fbd056e3eca070c02f0106031c1d291a1184a00ec0108c77074e4fb477a901b1ed6038404340d1935e4042063c02f010600ec01083a51ba1023681c9023057240a201dc39b0106053c09281650106023408f839b074a0dbc0a7812502ae4fb4063803b13b102361b7802f23723c0c1a1801723a500ee041811f07360e941b78147029e04940ab814b074e00bc8e893ed00ae031c181851d27c24df412e841d0fbe31c401d84cf011a26bc15b9140818f034409482992286031c188912d226218ac8974157803600642ee8838824b0e941cd802f11421d9c2718dd0823f020c9f6802f005630ac1d2804d024a055c0e88c7707360e9c0a39119030e441c792901b0de2047c16f910082af00bc02b827f02ad020e0a58083005e015c1d3802b27da057c66393f71465057e1d393ed005e015c041802b0f4633349fb8a3882bb325c88081ff1f65055e5e487a3146504960268223068e262205cc6970c9e19346864059a92a0162041c36f029600bc02b808301722ff4092817718520064047803082874a3c9c44137a6b2388a061c0c3041a44a40ff80c2824b4fb404180b9024a00bc5fe8329074e00bc00c8bfd1852023c5e280571866051c09e88b105a24b3c37687150c8604dc4314139924604de6278e18824b00bc00c80b901062ff4614808f004102e69f6802f024a015a041d3ed005e015c05c8083024b0e9c4d340d183c60342041c3a50105001e0178057161e040c003408381724fb40178057074e4b3455982b7010504569c88d430c9a351a05cc3a527da00bc02b80b9074e045205cc3a727da051c01780571886049409b92ff040e04e415b8e4d01723dd209cce4901723dca09bc02f00ae400c718820701724e22092ce4f1c960adc7194105805e015c64b81051161045608a8151024a04dc1068ddb1f3d04de88082b5220d04960ff8c54822b1f6462141118ad229f443185111086163c3884105856e2362080ce45132e385a079c1ff041a44a4161910081d3030c6e482c301cb08047ce40c39fa608047d640c18c92273c0a8818d17d630c47e082c31ee902f66498c9481732f14051814302ae311a044c089017202f424c84a31b5102f60828089811202f425084a514cd) (ReplayFast.packedGroup 6 0x6422d865f08a208e40e186130c3e078c72c8e5b048a12d40e441c38dba1d4c34681c314f90586077802714420cac0a2814d070a078401783d505261d340b0876d035e177c0f2845f119506be01783d501de071c14980cf004e1b5c84780cd04ba09140d7800d1e1615aa0d7c02f0f9a04c40498b3d02bd05860998357256a4954376801704be036c74c828f0dbd036e2ef845f01b5049e014854e81df088c9ca80b2818b03bc067802f024e2d945b093810e6e03145b184af15e202bc42a4127838e20dc067852f024e0dd41c281610fca46c43d8887b0a8604c45e589ed193d049e0e388370526033c2978027075604c4186832b024e1ec443f81ae838f0a4c013838d077e4b720d7c543198632ec349823482c305849ab80c519564e0465740ef838e06bc1198837019e12d40778123047903be14980cf096a00bc013856f15e202bc117887b110e0c348d887cf07562884077837526ae4b6a11ecc9f1796333c4f6923f06fa1f5c2a0937a84672dc43cb8b6e835f06bc111c02711bd06be0d781c7804e0efc9ca832b052626820dec1bd17a9033e51c8a330f2e28ec0678347038d033e0178027019e28a2005c0351896002a10fc2c1177508760f58256843314e4475408d8b46023208dc11b0499023e0b8808e833f067c017421187aa00ba06fc6f301bd076e16d821883b30a2401741d7850a00ba0eac281005d07461c7944303860d5c09a82a70381073e30992b28017002c0e781eb03f23a7a0e7ce9303de3b120d0ca9f093e2a7207ac5fd01e9061e29a8187209a082c86f418783e207e483e40df86a2190a02ac03d1c8a397c1028e52807b00f40fe820b1d3d00f676282011d25001601e800501be015477140e7830e448201ec0e70079064e78281a1032606a40dc81cd207d064e0d48f051dfe06dc77b415f8326073c0af8efa839f08041028f0083273c9478381fd1e81061e105906282c710a432f81da82bf082c78e409d8c6602740ec412d83aa484a094ce011bfe15a202acbcd00a9045e23f8432822302f447e40df81be036476c40e781ba0b9a01ecf5b01ce00f2076c35b02bd036e37688ca81972ecc04984c1262d020619f82a480eb43748ab81fb1f75018e348821c80bf325403d82c505863fea01fc02720b6325416c81512029009e175836f0736009c0318ce900be04a4673803f00ea328c38f8117052632c43b1835d15b647bc06d87e50b3a073c3f088d10b0619cc137819305e20c542b540758526009c658812d005e0d741c48187029625840408ada80c7009c02f801900c6088c1c593d315b628cc9ca8cbd0d3a00ac0768cd080c7009c658812d005e0064651811706ee0efc12a8007146609fc1c6887d132a08cc450867315b6334451f80cb094a018c65e816300ea08441e083d711c9017e013802f003202cc67281d106de32c4519939519460ddc1c6805f05262164388911b04f62f3a013c36f004e044465a87a1196d0446088802703ae33c451b82eb025a006456f81130f4600ac9ca805f194e337c9698b53024612bc11e41d786260baa088c1af004f0bac17b821f004e0a4c017813d029e0e940eb83010262079431b8a1f0c72180c53e875b0eae3e0c088856b012637ea0e4c1c9197d0bde1df821e804f087c01780270f2e0bdc1df8a3b04f615aa17bc3a70296087c01782eb077e28ec0988ccf0ca24fd2013c21f004e0bac1df82f703ad0206040935685ef33d41bd8ae10a5e4d5c8d8887b0a8604c4666421f85d600ac003804d0f461c8c51c84b9074a087c670927710f614ac177c99519ad087e39180190a7214943ad839b043d0776129846a804f32dc3d1802703b90bae5b48b6f0f461e5c3d0802b16e20efc5b642e7979a3d6c06a8fa685cb19040ad42e398c244a40fd8fac85bf08e410d40d79a5a00ba029caa313c602142cb8b3100562cbc2b888f700a60d1c57a846d0d2e2764111853f0ce62c0c24e8b1501ae20220f3c1e71901016e0f3805a85b7079c345417f83ce05fa0c1c1e703050b1e0f3924a81c3079c070402983ce00a2084c1e71949015e0f38108805f00bc02b403783ce00da037c1e700dd0b060f38ea080ef079c03b400d83ce00320cfc1e7033d0af60f38bee847f079c11f42b583ce35ca159c1e718510aa60f394a28317079c0c5418783ce061a152c1e717f90a8e0f38344853f079c6c5429d83ce4fc214cc1e710cd0a560f388b08523079c49f428f83ce1ed2145c1e712d50a260f38d1c850b079c8e2428383ce3e5a140c1e71aa109f60f3898084f3079c4c6427783ce3ca2138c1e7063d09b60f392e284d7079c9ff426983ce4f12133c1e7279d09960f391a084bf079c21b425383ce2f12112c22500ad085e0f3866c83cb079c337415b83ce0792042cb2504be1a5c0428de7004205e44ec8d5d17362a1426283211821021612f869706522c946f4802f00ae26e401583650002001c0ad8dd50a72085c6f5836f17363574624829707122d44042415b805e015c6f4802b06ca000459291bb10ca46c4592825f0d2e0dbc5cd8d5d022604b48f1815b1bd6094c4ec425f805609546f4802f00ae0d94000425586de357401582551bd109661c6823284af07bc0f681e922c23f0c625908084ab11b45cd4253898a2a12126c38f27b1091e1af83651acd00d6005803503d607a472940359d26)))) (q (q (ReplayFast.packedGroup 6 0x17c4f489e7077e1e8c029409193ca279c3d089e0811b044c299871f0622160404d406f8752241202fc06f0f0208c4043802f0526017c01383a50296006498f817706360234002865b1a5a011c049828700fe3bfa046c02f011a30ca02fc06f0f02021c00088df00be237c149802f00160d7c1b28a8914a227f40998385012a0df4002908f0422344c008941106ad02361b78027005e06246948f4b1a263e0c14c92650eaa277c1d18103015a0342037c7810541017e5208797148900fe7a58224800b00bc10b8293000a0e9401f800506de00bc31d81e50566178c1108111004d016e0598214800b001401f863b005e0b1c10b81e50bc6177c1d580ef023900de269802f053e006c3214005873e00fc017806f053a029c00e805f058e4fec31d81e50bae085c01b805b011a4dfc04886c704ba1a44002888b263d0246017827902fe065450289d9012101be000802f00b6023401f863b03ca177c02f8149058e085c4748c8f00de002c15f82d51ee23dcc0cc816904f60a82037c03f005e085c474808d00b618ec0f285df0bae0b1c02f802f0412080c6478149013e1ddc00582bf20b6066415080af1b69017e046802f00b600fc31d8001042e07942ef8c8f00be080c104818d0015017e000802f0cea0b5c005405b807e18ec02d802e807f02340d4803f024e00ba01fc02f1a5a00bc01381a9011a017c03d803f028e01bc16c80ea80df009c01781551ff1017e01781a9011a02dc16381d7035605040ab403f805e059c0f68115058e0dbc01381a9011a01ec02f803f27f60abc7fd801705a20e94037405f835200bc046816703da009c14b814700bd059e08a8147011a06a47b8802f004e06ac7af816702ab0b441d28936822b00bc163836f004e06a404681f303d204540d5890705b23eb208ace1f016e009c0aa814127f6484c64a81d705863eb205bc115016e07cc0f48e20835700bc163949f0af6075c0ec85df06de001c01381a9011a232c1d28a1f024a180c157801707a106a60178293042d060e1d483a50a9d00a604f83a9005102ce70f81fd1c2d00a601480b3041223d439d8741212d027e04f802e82f3443c104906281f3047407c88fd001504b629b86bd2199023604683a9028a04b42e5836f0c760234625802f058e085c0f288e90bae177c0bc814d02e6066419582f503050666017832904bd05e6096800d005d04b6021812c82e7315c0054043808600bc5d98c88825b00bc0468c4b029600d473e806d058205cc1638217001604b462b82af055a05e419480f2825b0b1c00c85df255e527c3a781e50af64a840964173805e052c000814d027639f401a9213033248c410b81e50bae43340b9800a8307222c0b4417385a60d940b98183031a072c606419982760534017814b006a39f490982848307066477d417385a6040c0c681eb1ff102360178217189602340b0c14b0243051408e408d828a177c01781e50c6e085c16392af0e2a210c046857b0a724a848ed86030a2e507a08ec2ed001503be0058a5911f90226265808881bb453c0fd8fb681b309240838f4f01a5035613e856881a7061c22e81a9019e06ac0da81f9208d0226044806180c2034c0fc820b20a5034e87a81f12125033e77c81f91e0d00f601e8e08819743c40fc820b20b103160dd82e0816702cc7e8873b1f7502ce39c8944813f323c39c8f7c80fb0d94005405b8bc6079201ec1731f7a082483e402994f6453439c9152801703bc0178027003200f400582930052016c2a78e7d006a027c1a9855511d204cc0198b57119e1db400f80fb04be197c22d823b01ea02cc2b58bbb024201f204fc385001501b60128017191100466848d21002e4932005c027000200441ba8029007a03bc01780cf004e006402d806d0526153c73e800b037a0e7c0a6813b18f608349098091062a01e40238ca3193a2d7c23a80c480db0e34008405b81ae00a2008c029005e34b4013801100b60002008c03d004e0a4c2a780cb007a03bc1498273013e09bc03680d3005e00a40089441279200da065c0ef052600a401e802f019e009c36386910d2614dc64284a316ca32841be8cd880b700f4013802f00b60a4c972405b843a07f48284029807a009c1498c8b007a00bc0138028807b00f4077802f004e016c14c8d091a42344c1c28133002e16942a3815880b7033c01e802f01de071c2b58293004e241431d805b00ae07541d580010656035406c82630196186430f809300f9032e44580cb0db90366482827b04ea1b1c36288dd1efa108c7b880d91fad0356149802f04b6097406a800526921b7206ac9051a7e3df406a8093268e130c01b40d584f603547b881c51db103561048fd701aa3bea02dc293007a009c482863b005e389c07781c70ad6033c00c801d004a029c5d9811d000a060c02d890b0cbe004405982df190500f6067802f01de071c2b5827b0526009c05183d501ba094c14e827d029a04ec74c8569007a391206ec38503c200bc1ea80cf01de071c2b5827b0526009c00c8a210656058430986190c3e1d443a481c10126135c03e825b1a2a38ac74c932d1d360374700407d819e00bc13d80ef004e22341228229039204c403e81e502bd05860b080ef004e2884195814d02660e140f0802f07aa071c2b58293035e070c1608037001a3c420e1c385052603bc01780cf004e) (ReplayFast.packedGroup 6 0x3c23d829d002a17b400e80050afa18ec02182a3023e05a40458dfa80370064052853901b9001e0a5800706de094c00d83a50eaa030c01380990181006e1d2801b1a520dbc129814b004e471c4d282b30dda03f4121808f0c860c8c09b82cd189e017200dcd290296009c0a38040800f052c040836f0e224dc4269857b02b6009470780c70112006c00340c79a52009c1d28c4c8103051c0404097812e3082040c027074a00b4040814881870aa401640b388aa013c13440a9814604ec7598d050c8902260ad93df04a602a2030c5df0c7619c2014c029005d015e11d80048093015c45085670aa600bc03080490422344c0ac4061800e00ba02bc02f15fe0a2c45085670abe154c00c80b300ae0e943aa405795fe0a2c00288a10ace157c2a98723148602cc3aa8d7d1a5a015c03080518cbe08da024c8a115fe18f4521804903ce092c4824049991600043918a4311422bfc044805106ca0d7c6b08af91702044c1d48181030e089c5288d5905960b2469d856d0091022608387230186002c94280888187002c030c0c71142159c2a98a430abe099c64585630e462bfc0008019018602fc1d48227030201844ca84cc80c3018423186bd1a9e06ea063c8a10ace154c3918a4315fe000410b80e105160c0436080c300ae116c2e583a90259015e0ac83a91906015a061c247005502ee12980d4816308141078ed880ff02c403c807f14b602544fa40b180a62e1c09881a080774fe40c8820b0402445a016cd29004e00b40588d29004e1f7c01d8c6880cf019c16882cf1ff5019e033901c8173049c09c40839a0a131a01dc2d1010500e601d80c7007202e415c820705c502c619f81da81330d6c01380c301024fec379892302020b3c09b4081810230cc168829481073184171811518b9020616c8142808703b4013402d810600b41038155152901060408c42805b054c410402b801600aa00fc043013202ec05f857d02660a4c00c8385026a051402082ed0dda00b400f84d901f6515c5dd800106ca02c40e08119099a0464176804101b62b2429c817b1c6e0b2413840b18b42177c2ec81a5032628345a2812b182900b600c802d24aa1c9c08d4043829a0d1c149800500da0514021804105da1bb492a872701624f5c9c6804f09ee232a058c001030e0b2402c8031037e021a04cc34702660a4c2c3857d085252341c28d87028a03442af804105da024c2ec881901320a441a880d301610346a468429052605141768041029a04ec1d08d8701260d4406d8187018a02dc0e68030813352340a2813b029a026417680d10e8a17643a58819010a02543c491fb0bf6481c9e480d916810346376858706b6383c155806d01f6523443b80d10bb21d2c4b440d18e4e05d42c38a1b043621c204cc041005501c6051825304fa3aca003c00700e203440a083a7074a009c0a58147010304140728242800f03a40688141074e03f4376800701c6471c19f808104a60acc2be808f029611a438a80df03624a92038c3a5027a03a40688141074e001c37680fd004e038c0a58147029e0dbc040807104860444159808f059a391c04c413d81a20e9c0138147074a310a074c0e901a205041d38027074a04f44e741498296030a074c14701a205041d380e9027b038c19f808106b6094c15983a5029e04f4047802101be047c2b440e9804e052c06180e9192e0b149c48207200503460a083a7000e052c0a480d082ab055416882b72205055680e82b9202905261d28f4b1a52009c0a381490fbe045417182d1135e4022068c3a71a5205040aa80d118c2317417140d1804e0e9c0a083a502aa1f7c1688157028e03420abc7df004e0b4469481571ec60aa43aa862b1f51055e0be85dd0eea1aec39d87551be502e63ef803b144a07bc63580b882ab001c7a581410291054e0a98fb5056e3f020a9c2d1058a3eba0a4c36f029e077208ac02703da081c08a4141874a003a09cc2d9120d049e0ff81e905b23d8208ad0f9022a051c80841159e9643cc16882c521be43547698f1b1f06004487b82dd05ea24f484f88450be206e4904933082030544080813882231574421898b28d5042600c87090e160b7c1f281c08207040c7808f09057e3bf2081c1031e560b54793410385760b0c7a240f782da05c464540efa83615a2073c15d01ce08140fe909281d705e47d340dd87d60702067c57d060902ce2c485df046e0ad2001c0030166298c03c8b08816f0f9c067820b03e23c6a059c003133e01fc02940afa82247f2056c0f90482002a053ca4516ee04ac692409d82a60a0a04dc16f0346078a034c21f08be01a204cc25301ed01d636a8754807f15ec0844039950201d43ef809b007e00e451880991f1e07e47db409983f6083c86c403f813600fc3ef8a81014e02740fd909b049e02647ee409d9f0a3e3c0fc8fb7004e34a46898d211a123f047b385a5002e0b1449e824f1f5e21141288f57055e47547df832d0139029e04d8f4d007f1f7c54080a703f6083c86d803f21b1029e3ef8a811f723e3c01f81f901b9026e3ef8a8121be3ef40fb914f146200e404d8d2b22b5026e0fb914f007e455401386f71a26348468490290106169400b893d055e0044422832d05ba48248ea8f37215a093c1288fe9013a4562020c041203d016e02d821504060824722409180be2a5a029c9e10122)) (q (ReplayFast.packedGroup 6 0x18ec0a280611a7200e4018806900b6384c95a80128043001c011801f8142008200ec03100f20162008c001002200ac00383a9030600142288461005e011401a801d02763acc01182910ed601fc00f8084805700040088005000e00bc32d865f004615f409983a9073e060c00e8045009600cc22881e30eda03d46484011800e00041d4802a800f008c0038011009a00841c38066807b074c11583c704d1004601e8011004500f601183a10079005600a8a0c802300440318007009a0082031c24b1c19001e0118007007b0e140084007809a008c1a38001005e0e140998063000e01d401e803100b20c6c01c4007805e008c0008347000e00e203ac3010ce101365a78022800300bc1ea8000807f37b404a8ba8803f02541164001800200fc0174001800200bc011801f1a260e8403a401f8002008c00f802f07523e0c49d875504964ecc5a78020803f007c1d08033294e013200fc3a10d01001e003801e8053001c0144081800e040a02ac00700a901fe003812c80f7001c0b94077800e027a03ac007015d01ce00391fc80e3001c0e8403d800e00f2037c00702bd00d600380348067001c019406d800e0332035c0070319019e00393e680c7001c09a405d800e323a02dc00718ad014e0038904809b001ca08404b800e510a024c0071c4d011e0038e5a808b001c73e4043800e3a62020c007211d00ae0038c8a804f001c0ac4011800e0eaa000c00700462854003802300820004099802b005e3b4c1c28011065205a407982a104f601e40134011800e004401780231a2602ba008c011005d0106017876b1e060044822403b800e008c00580390ed60e1c0248f0325b900e6005804c8057001c017800504d6033c1364023800e00bc0118001005632c41b18ce680570d941af8d608047008c01780390f4600aa01cc3650059008e0038039005e2b840118af8807300e401d802b005e0c4c51c8cf102461e746668cf5016a0bba01dc007000200bc1af8039022629440cd802f06be29442b784af07962f9a01ccb81000e00bc0118b6e806f2d1403c8aa6804f02c4792401d800e153c22d8c8a80371a3430a80f5019100560d38c1480273acc1a880708013001c00492d8801f001c2ef8265028a153c713805b0c760794007801302ca067c00a834b000e0594a4f86eb23f900560038265028a153c31d85df0afa0792009c00704ca05142a7863b0bbe079402d8e2700e615f431d82770bbe02241c68236801f001c13281450a9e18ec13b805b1c4e139c00780370dd60a7a007c00704ca05142a7863b04ee177c0f2800f0d8e12fc22484e709ca016c713807300ee04cc9198239021604340ef834b00d6026c13a400f800e139c274863b0bbe079413b8465033e30f446f92b08013001c07581fd04063dea001c007001e05140038039002609a400e857d00aa3a6405181730006079c05d85b3025d000e003811d02e6007401c801304d2015474c8a9b0afa05c400a801b11d20d441a781e1051e039c00b82130126057c001800900fe1e4c0124017854e0caa009c007003a015474c8039002a012c0b9811d000e028c00b8027002602fc0a6813b00e20d4475980ef0d262bbc240827505ea4d3201cc0070526322a00ac007002a031400d800100821ce43bb8c1f0076232401c820b035a07c484f4039800e307c000804303f200e48234043983e40ec01cc007191606dc01c4041800e032a01dc007016e322c06281cd00730ea40c34015802a00761d48160802b001c02a8e9901461b5c36f80150d1a02cc2f5823f1d65006e00380390076006c6458e9900aa010c36f80a30c26186400e8041047e499409f809c8087001c090803a80370ea400d40418c3e186400e875109e2013c10c403b8076006e00d87548073001c01c890500ea00ee003806e807300e41d480748073001c01c8c8b1d32015405985eb007614ec36b80a305ca1a340998693047e020a01dc145000e00e40b9803b00da374a01dc00702e6322c02a8e9901ee12fc03180df015100e600e868924c900b60038000803b006c1d4801c804f0bcc1a482b10b66056a00ec0071ea2322c02a8e9900e23d440a286130c32187c00381730076002c00e8007191600ec006815f000e2ad4381802502ee063413d80ab00a500960cb8abc803b001c0058c8b069203dc11b834f014608fc02a8e990afa341443b809303a2039c0af8ab500060004268870300fe0b5c0538bf3180e2d140468abc8037001c00d8f51003a0a6c052872701590076003801b1ea2047402580f9021d006e00d80071f0634fa00dc01b003a001c366826105d1007600d83a10db5006e0038882801f0a4c4824007801e035c01783a5074e003c00d8151074e003c69482a9000e009c01c836f0315006e0a5802c80330114049808b051a3b4408487f0801f0e940178007074e052c1848005001e196c32f8147000e0e9c49b8309004e049400c807b00ce02e416880f080334ac400d8ac8800f00bc1d38006802b112c08b4007800e00541b785ca802b0e9400380050032003c32f8259003a001c1b7829d002a17b431d802701be4f7c05e401d800e0014007865f06de0a7400a85ed004a094c2be89410c76006453e847b003a262c0448e0f0a32145c61780410086011c00d81b30d9e488a021c02701fe0c44079404187120c1a00ec00706de) (q (ReplayFast.packedGroup 4 0x5600480bf029a004c0118007073e0ea40088001005e002c00a800300aa010c3e687170e8e1d3c0c786d700da01bc12e8f0b00490056051813302e2117c228845b03ea073c32f863b026605c411d823f03c601cc02386ed002a05dc732400f80260044011800911d205140a68001000e00b4099839f075205c401786f7000601ec31d865f08a2116c06f8a7d001e22a400581e305aa0672007c023005e03cc00b816900ae09ec03c801b025100260008007005a004c0118133073e0ea40088171005e014c002863b0cbe01442be8027001e01743bb801f003200fc04b8077012a1b3c00481631b8a127c6c7861500e20caa00cc01f0002001c01683a9005e014c0118133000a15f4013800f00ba1ddc008863b0092004c00c800b05aa007460a80951689007e0008007005a0ea40178053004604cc002857d004e003c02e8777002205c4009839f00a2024200ec27b1df601e401b80951651004e00880070752000400980530c760014017802d0092008c099857d004e003c15e805d1a721ddc014803f06520d1c00c803b18ea0164043803100f20202009c023000e007c0008007075200bc009814500460d1c02180550072021c018801d02ee09ec037806b17761d1c3a780648027008c00383a900220004017800508a2116c0108329068e) (ReplayFast.packedGroup 3 0x2f0046004c01688e90002017c03e8a968003004c0088023001223a40a28001000e00b41cf83a9005e003c002800d00060b0413480410dee013c00a83290e9a26cc00581850dbe0d944458491188a05ac1e48c14802b00bc037802311d203cc03c8168801f004c016802f00fa003c00980110046002405188e9029a04cc003839f075205c40178015007e03cc04b80950032197c22f845b03ea37142988d8f0c2a08ec11f801700e500660098023002200244748001000e003c00a8097012a03cc01f8145075200bc0018a9b1b8a14c4388803d1b1d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35905 : (runProg 6 (evenMask 217) (s35905,get4 s35905 0) p35905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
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
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h84 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u23 := (R u87 Z1148 87)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7193,(R u1 Z3 1)⟩,⟨Z1108,(R (R Z4784 u72 72) u84 84),Z1108,Z1108⟩,⟨Z1869,(R Z5396 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z5984,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z162,Z3761,Z7453,Z162⟩,⟨Z1220,(R (R Z4892 u72 72) u126 126),Z1220,Z1220⟩,⟨Z2026,Z5495,Z2026,Z2026⟩,⟨(R Z2812 u23 23),Z6422,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z459,(R Z4118 u76 76),Z7639,Z459⟩,⟨Z1401,(R (R Z5024 u76 76) u112 112),Z1401,Z1401⟩,⟨(R u43 Z2224 43),(R Z5675 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2962,Z6784,Z2962,Z2962⟩⟩,⟨⟨Z906,Z4542,Z906,Z906⟩,⟨(R (R Z1596 u23 23) u32 32),(R (R Z5266 u79 79) u126 126),(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5799,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z6944,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z7239,(R u65 Z26 65)⟩,⟨Z1130,(R Z4809 u72 72),Z1130,Z1130⟩,⟨Z1889,(R Z5416 u84 84),Z1889,Z1889⟩,⟨Z2675,Z6056,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z225 65),Z3817,Z7503,(R u65 Z225 65)⟩,⟨Z1278,(R (R (R Z4932 u76 76) u79 79) u112 112),Z1278,Z1278⟩,⟨Z2057,(R Z5591 u90 90),Z2057,Z2057⟩,⟨Z2840,Z6480,Z2840,Z2840⟩⟩,⟨⟨(R Z586 u16 16),(R Z4284 u84 84),Z7674,(R Z586 u16 16)⟩,⟨Z1433,(R (R Z5045 u76 76) u126 126),Z1433,Z1433⟩,⟨(R u107 Z2241 107),(R Z5698 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3028 107),Z6823,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u87 Z980 87),Z4652,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u96 (R u80 Z1659 80) 96),(R (R Z5306 u79 79) u112 112),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨(R u113 Z2506 113),(R Z5823 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3276 64),Z6973,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7402,(R u1 Z45 1)⟩,⟨Z1146,(R (R Z4844 u72 72) u112 112),Z1146,Z1146⟩,⟨Z1962,(R Z5449 u112 112),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6298,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3868,Z7567,(R u78 Z293 78)⟩,⟨Z1315,(R Z4954 u76 76),Z1315,Z1315⟩,⟨Z2081,(R Z5624 u90 90),Z2081,Z2081⟩,⟨Z2859,Z6584,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z703 78),Z4360,Z7719,(R u78 Z703 78)⟩,⟨Z1498,(R (R Z5204 u79 79) u84 84),Z1498,Z1498⟩,⟨(R u45 Z2301 45),(R Z5727 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3070 64),Z6852,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1003,(R (R Z4704 u112 112) u126 126),Z1003,Z1003⟩,⟨Z1769,(R Z5324 u84 84),Z1769,Z1769⟩,⟨Z2522,Z5842,Z2522,Z2522⟩,⟨Z3378,Z6999,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,Z7426,(R u1 Z104 1)⟩,⟨(R u87 Z1189 87),(R (R Z4874 u72 72) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1989,Z5475,Z1989,Z1989⟩,⟨Z2773,Z6336,Z2773,Z2773⟩⟩,⟨⟨Z365,(R (R Z4044 u72 72) u126 126),Z7595,Z365⟩,⟨Z1362,(R (R (R Z4989 u76 76) u90 90) u126 126),Z1362,Z1362⟩,⟨Z2178,(R (R Z5641 u90 90) u126 126),Z2178,Z2178⟩,⟨Z2893,Z6726,Z2893,Z2893⟩⟩,⟨⟨(R Z749 u16 16),Z4488,Z7772,(R Z749 u16 16)⟩,⟨Z1526,(R (R Z5238 u79 79) u90 90),Z1526,Z1526⟩,⟨(R u109 Z2324 109),(R (R Z5745 u112 112) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),Z6904,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z1083 87),(R (R (R Z4746 u72 72) u76 76) u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1827 107),(R (R Z5368 u84 84) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z5860 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,Z7109,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3521,Z7215,(R u1 Z8 1)⟩,⟨Z1112,(R (R Z4795 u72 72) u84 84),Z1112,Z1112⟩,⟨Z1876,(R Z5402 u84 84),Z1876,Z1876⟩,⟨Z2649,Z5997,Z2649,Z2649⟩⟩,⟨⟨Z167,Z3765,Z7457,Z167⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R (R Z4896 u72 72) u112 112) u126 126),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2044,(R Z5499 u112 112),Z2044,Z2044⟩,⟨Z2818,Z6438,Z2818,Z2818⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4236 u79 79) u112 112),Z7650,(R Z485 u14 14)⟩,⟨Z1410,(R Z5028 u76 76),Z1410,Z1410⟩,⟨(R u107 Z2228 107),Z5683,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2975,Z6791,Z2975,Z2975⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4552,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u96 (R u87 Z1603 87) 96),(R Z5288 u79 79),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5805 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3258 u128 128),Z6954,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7253,(R u65 Z30 65)⟩,⟨Z1134,(R (R Z4827 u72 72) u90 90),Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z5434 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2679 u84 84),Z6118,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3822,Z7522,(R u65 Z237 65)⟩,⟨(R Z1301 u90 90),(R (R Z4936 u76 76) u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,(R Z5597 u90 90),Z2061,Z2061⟩,⟨Z2844,Z6534,Z2844,Z2844⟩⟩,⟨⟨(R Z591 u16 16),(R Z4304 u84 84),Z7683,(R Z591 u16 16)⟩,⟨(R u96 Z1446 96),(R (R (R Z5049 u76 76) u112 112) u126 126),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u43 Z2246 43),Z5702,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),Z6833,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z991,Z4662,Z991,Z991⟩,⟨(R u96 (R u80 Z1668 80) 96),(R (R Z5310 u79 79) u126 126),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨(R u113 Z2510 113),(R Z5828 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,Z6977,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7411,(R u65 Z65 65)⟩,⟨(R u87 Z1177 87),(R Z4853 u72 72),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1972,Z5453,Z1972,Z1972⟩,⟨Z2734,Z6306,Z2734,Z2734⟩⟩,⟨⟨Z305,Z3880,Z7571,Z305⟩,⟨Z1319,(R Z4960 u76 76),Z1319,Z1319⟩,⟨(R Z2098 u72 72),(R Z5628 u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2870,Z6588,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4368,Z7734,(R u80 (R u78 Z710 78) 80)⟩,⟨Z1503,(R (R Z5209 u79 79) u90 90),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z5731,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,Z6859,Z3087,Z3087⟩⟩,⟨⟨Z1007,Z4720,Z1007,Z1007⟩,⟨Z1774,(R (R Z5343 u84 84) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z5847,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3392,Z7004,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,Z7432,(R u65 Z118 65)⟩,⟨(R u87 Z1193 87),(R Z4879 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1993,(R Z5479 u126 126),Z1993,Z1993⟩,⟨(R Z2782 u126 126),Z6356,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4062 u76 76),Z7600,(R Z375 u16 16)⟩,⟨Z1378,(R Z4999 u76 76),Z1378,Z1378⟩,⟨Z2201,(R (R Z5646 u90 90) u112 112),Z2201,Z2201⟩,⟨(R u113 Z2921 113),Z6742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4500,Z7778,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1541 u32 32),(R (R (R Z5242 u79 79) u90 90) u112 112),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u109 Z2328 109),Z5749,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),Z6908,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1096,(R (R Z4750 u72 72) u76 76),Z1096,Z1096⟩,⟨Z1837,(R Z5372 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R Z5864 u112 112) u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3465,Z7133,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7223,(R u1 Z18 1)⟩,⟨Z1122,(R (R Z4800 u72 72) u90 90),Z1122,Z1122⟩,⟨Z1881,(R (R Z5408 u84 84) u112 112),Z1881,Z1881⟩,⟨Z2654,Z6008,Z2654,Z2654⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3794,Z7474,(R (R Z191 u76 76) u84 84)⟩,⟨(R u87 Z1231 87),(R Z4900 u72 72),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2049,Z5503,Z2049,Z2049⟩,⟨(R u87 Z2822 87),Z6457,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z512,(R (R Z4248 u79 79) u126 126),Z7655,Z512⟩,⟨Z1416,(R (R Z5034 u76 76) u126 126),Z1416,Z1416⟩,⟨(R u107 Z2233 107),(R Z5688 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6801,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),Z4618,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1611,(R Z5294 u79 79),Z1611,Z1611⟩,⟨(R u49 Z2491 49),Z5811,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3263,Z6962,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7259,(R u1 Z36 1)⟩,⟨Z1138,(R (R Z4832 u72 72) u90 90),Z1138,Z1138⟩,⟨(R u109 Z1931 109),(R Z5439 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6174,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3835,Z7531,(R Z269 u14 14)⟩,⟨Z1306,(R (R Z4941 u76 76) u84 84),Z1306,Z1306⟩,⟨Z2065,(R (R Z5603 u90 90) u112 112),Z2065,Z2065⟩,⟨(R u64 Z2849 64),Z6552,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4337,Z7695,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R Z5053 u76 76),Z1468,Z1468⟩,⟨(R u43 Z2250 43),Z5706,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3047,Z6842,Z3047,Z3047⟩⟩,⟨⟨Z995,Z4672,Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5833 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,Z6983,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7415,(R u65 Z69 65)⟩,⟨(R u87 Z1181 87),(R (R Z4857 u72 72) u126 126),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1979,Z5458,Z1979,Z1979⟩,⟨Z2754,Z6313,Z2754,Z2754⟩⟩,⟨⟨(R u87 Z345 87),Z3886,Z7576,(R u87 Z345 87)⟩,⟨Z1323,(R (R Z4964 u76 76) u126 126),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5633 u90 90) u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,Z6682,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z714 78),(R Z4442 u90 90),Z7738,(R u78 Z714 78)⟩,⟨Z1510,(R Z5215 u79 79),Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R Z5736 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3098,Z6871,Z3098,Z3098⟩⟩,⟨⟨(R Z1063 u23 23),Z4728,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1780,(R (R Z5348 u84 84) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2530 49),Z5851,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3415,Z7029,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7442,(R u65 Z128 65)⟩,⟨(R u87 Z1197 87),(R (R Z4884 u72 72) u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1997,(R Z5486 u126 126),Z1997,Z1997⟩,⟨(R Z2786 u126 126),Z6384,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z406,(R Z4088 u76 76),Z7608,Z406⟩,⟨Z1385,(R Z5006 u76 76),Z1385,Z1385⟩,⟨Z2205,(R (R Z5650 u90 90) u126 126),Z2205,Z2205⟩,⟨(R u113 Z2934 113),Z6756,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4510,Z7783,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1553 78),(R (R Z5246 u79 79) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2332 45),Z5789,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3153 u126 126),Z6934,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1100,(R (R Z4772 u72 72) u79 79),Z1100,Z1100⟩,⟨Z1850,(R Z5387 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R (R Z5868 u112 112) u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,Z7141,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z7229,(R u65 Z22 65)⟩,⟨Z1126,(R Z4805 u72 72),Z1126,Z1126⟩,⟨Z1885,(R Z5412 u84 84),Z1885,Z1885⟩,⟨Z2665,Z6044,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3810,Z7484,(R u1 Z195 1)⟩,⟨Z1255,(R (R (R Z4921 u76 76) u79 79) u84 84),Z1255,Z1255⟩,⟨Z2053,Z5507,Z2053,Z2053⟩,⟨(R u87 Z2831 87),Z6464,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4256 u84 84),Z7663,(R u107 Z554 107)⟩,⟨Z1423,(R (R Z5040 u76 76) u126 126),Z1423,Z1423⟩,⟨(R u107 Z2237 107),Z5692,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,Z6812,Z2999,Z2999⟩⟩,⟨⟨(R Z959 u23 23),Z4638,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u96 Z1653 96),(R Z5302 u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2495 49),Z5815,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3269 64),Z6967,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3606,Z7288,(R u1 Z41 1)⟩,⟨Z1142,(R (R (R Z4836 u72 72) u90 90) u126 126),Z1142,Z1142⟩,⟨Z1955,Z5443,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z6198,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3854,Z7535,(R u78 Z281 78)⟩,⟨Z1311,(R (R Z4948 u76 76) u84 84),Z1311,Z1311⟩,⟨Z2069,(R Z5607 u90 90),Z2069,Z2069⟩,⟨(R u64 Z2854 64),Z6574,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4352 u112 112),Z7703,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1490,(R (R Z5193 u79 79) u84 84),Z1490,Z1490⟩,⟨(R u107 Z2271 107),Z5722,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3063 64),Z6848,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z999,(R Z4694 u112 112),Z999,Z999⟩,⟨Z1754,(R Z5320 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z5837 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,Z6994,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z7421,Z88⟩,⟨(R u87 Z1185 87),(R Z4870 u72 72),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1984,(R Z5462 u126 126),Z1984,Z1984⟩,⟨Z2759,Z6320,Z2759,Z2759⟩⟩,⟨⟨Z357,(R (R Z4032 u72 72) u112 112),Z7588,Z357⟩,⟨Z1327,(R (R Z4982 u76 76) u90 90),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5637 u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z6719,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z722 78),(R Z4458 u90 90),Z7763,(R u78 Z722 78)⟩,⟨Z1516,(R Z5219 u79 79),Z1516,Z1516⟩,⟨(R u109 Z2320 109),(R Z5741 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3102,Z6892,Z3102,Z3102⟩⟩,⟨⟨(R Z1068 u23 23),(R (R Z4742 u72 72) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z1789 43),(R (R Z5358 u84 84) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z5856 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3433,Z7073,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3756,Z7447,Z158⟩,⟨Z1201,(R Z4888 u72 72),Z1201,Z1201⟩,⟨Z2018,Z5490,Z2018,Z2018⟩,⟨Z2808,Z6410,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u76 76),Z7628,(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5010 u76 76) u126 126),Z1390,Z1390⟩,⟨(R u43 Z2214 43),Z5659,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2953,Z6780,Z2953,Z2953⟩⟩,⟨⟨Z898,(R Z4534 u112 112),Z7788,Z898⟩,⟨Z1585,(R Z5257 u79 79),Z1585,Z1585⟩,⟨(R u109 Z2360 109),Z5793,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3173 64),Z6938,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z1104,(R (R Z4778 u72 72) u79 79),Z1104,Z1104⟩,⟨Z1859,(R (R Z5392 u84 84) u112 112),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z5872 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,Z7189,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7198,(R u1 Z4 1)⟩,⟨Z1109,(R (R Z4791 u72 72) u84 84),Z1109,Z1109⟩,⟨Z1870,(R Z5399 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z5992,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z164,Z3762,Z7454,Z164⟩,⟨(R (R Z1222 u23 23) u32 32),(R Z4893 u72 72),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2032,Z5496,Z2032,Z2032⟩,⟨Z2815,Z6426,Z2815,Z2815⟩⟩,⟨⟨Z475,(R Z4120 u76 76),Z7641,Z475⟩,⟨Z1407,(R Z5025 u76 76),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z5678 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2965,Z6787,Z2965,Z2965⟩⟩,⟨⟨Z907,Z4544,Z907,Z907⟩,⟨(R u96 Z1599 96),(R Z5267 u79 79),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5800 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u64 Z3220 64),Z6947,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7244,(R u65 Z27 65)⟩,⟨Z1131,(R Z4810 u72 72),Z1131,Z1131⟩,⟨Z1890,(R (R Z5417 u84 84) u126 126),Z1890,Z1890⟩,⟨(R Z2676 u84 84),Z6064,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3818,Z7504,(R u65 Z226 65)⟩,⟨Z1279,(R (R Z4933 u76 76) u79 79),Z1279,Z1279⟩,⟨Z2058,(R (R Z5593 u90 90) u112 112),Z2058,Z2058⟩,⟨Z2841,Z6494,Z2841,Z2841⟩⟩,⟨⟨(R Z587 u16 16),(R Z4288 u84 84),Z7678,(R Z587 u16 16)⟩,⟨(R Z1434 u32 32),(R Z5046 u76 76),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨Z2242,(R Z5699 u112 112),Z2242,Z2242⟩,⟨(R u107 Z3031 107),Z6824,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4656 u112 112),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u96 Z1662 96),(R Z5307 u79 79),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u113 Z2507 113),Z5825,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3278 64),Z6974,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7405,(R u65 Z62 65)⟩,⟨Z1147,(R Z4845 u72 72),Z1147,Z1147⟩,⟨Z1964,Z5450,Z1964,Z1964⟩,⟨(R u113 Z2725 113),Z6300,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3874,Z7568,(R Z296 u72 72)⟩,⟨Z1316,(R Z4955 u76 76),Z1316,Z1316⟩,⟨Z2087,(R Z5625 u90 90),Z2087,Z2087⟩,⟨(R u64 Z2860 64),Z6585,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4362 u126 126),Z7725,(R u78 Z705 78)⟩,⟨Z1499,(R (R Z5205 u79 79) u84 84),Z1499,Z1499⟩,⟨(R u45 Z2306 45),Z5728,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3076,Z6853,Z3076,Z3076⟩⟩,⟨⟨Z1004,(R Z4708 u112 112),Z1004,Z1004⟩,⟨Z1770,(R (R Z5325 u84 84) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R Z5843 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3380,Z7001,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,Z7428,(R u65 Z115 65)⟩,⟨(R u87 Z1190 87),(R Z4875 u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1990,(R Z5476 u112 112),Z1990,Z1990⟩,⟨Z2776,Z6342,Z2776,Z2776⟩⟩,⟨⟨Z366,(R Z4046 u72 72),Z7597,Z366⟩,⟨Z1365,(R (R Z4990 u76 76) u90 90),Z1365,Z1365⟩,⟨Z2195,(R (R Z5643 u90 90) u112 112),Z2195,Z2195⟩,⟨(R u49 Z2898 49),Z6736,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z750,(R Z4494 u112 112),Z7774,Z750⟩,⟨Z1528,(R (R Z5239 u79 79) u90 90),Z1528,Z1528⟩,⟨(R u109 Z2325 109),(R Z5746 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3115 45),Z6905,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u87 Z1084 87),(R (R Z4747 u72 72) u76 76),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u107 Z1828 107),(R Z5369 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z5861,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3462,Z7112,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,Z7216,(R u1 Z9 1)⟩,⟨Z1113,(R (R Z4796 u72 72) u84 84),Z1113,Z1113⟩,⟨Z1877,(R (R Z5403 u84 84) u112 112),Z1877,Z1877⟩,⟨Z2650,Z6005,Z2650,Z2650⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3767,Z7458,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R Z4897 u72 72) u112 112),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2046,(R Z5500 u112 112),Z2046,Z2046⟩,⟨Z2819,Z6442,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z492 78),(R Z4240 u79 79),Z7652,(R u78 Z492 78)⟩,⟨Z1411,(R Z5030 u76 76),Z1411,Z1411⟩,⟨(R u107 Z2229 107),Z5684,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2986,Z6794,Z2986,Z2986⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4604 u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u96 Z1605 96),(R (R Z5290 u79 79) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u64 Z2449 64),Z5806,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R Z3260 u128 128),Z6959,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7255,(R u65 Z32 65)⟩,⟨Z1135,(R (R Z4829 u72 72) u90 90),Z1135,Z1135⟩,⟨(R u109 Z1924 109),(R Z5435 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2680 u84 84),Z6124,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7526,(R u65 Z239 65)⟩,⟨(R Z1302 u90 90),(R (R Z4937 u76 76) u84 84),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2062,(R Z5599 u90 90),Z2062,Z2062⟩,⟨(R u64 Z2845 64),Z6540,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z618,(R (R Z4306 u84 84) u126 126),Z7688,Z618⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R Z5050 u76 76) u112 112),(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2247 43),(R Z5703 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),Z6837,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z992,Z4664,Z992,Z992⟩,⟨(R (R u96 Z1673 96) u128 128),(R Z5311 u79 79),(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z5830 u112 112) u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7412,(R u65 Z66 65)⟩,⟨(R u87 Z1178 87),(R (R Z4854 u72 72) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1973,Z5455,Z1973,Z1973⟩,⟨Z2748,Z6308,Z2748,Z2748⟩⟩,⟨⟨Z309,Z3881,Z7572,Z309⟩,⟨Z1320,(R (R Z4961 u76 76) u112 112),Z1320,Z1320⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5629 u90 90),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2872,Z6592,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4422 u90 90),Z7735,(R u80 (R u78 Z711 78) 80)⟩,⟨Z1506,(R Z5210 u79 79),Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R Z5733 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3092,Z6863,Z3092,Z3092⟩⟩,⟨⟨Z1008,(R Z4722 u126 126),Z1008,Z1008⟩,⟨Z1775,(R (R Z5344 u84 84) u90 90),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z5848 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3394,Z7005,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7434,(R u65 Z125 65)⟩,⟨(R u87 Z1194 87),(R Z4880 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1994,Z5480,Z1994,Z1994⟩,⟨Z2783,Z6364,Z2783,Z2783⟩⟩,⟨⟨(R Z377 u16 16),(R Z4064 u76 76),Z7601,(R Z377 u16 16)⟩,⟨Z1381,(R (R Z5000 u76 76) u126 126),Z1381,Z1381⟩,⟨Z2202,(R Z5647 u90 90),Z2202,Z2202⟩,⟨(R u113 Z2924 113),Z6753,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4504,Z7779,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R Z5243 u79 79) u90 90),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨Z2329,(R Z5750 u126 126),Z2329,Z2329⟩,⟨(R u109 Z3147 109),Z6913,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1097,(R (R (R Z4768 u72 72) u79 79) u84 84),Z1097,Z1097⟩,⟨Z1840,(R Z5384 u84 84),Z1840,Z1840⟩,⟨Z2574,(R Z5865 u112 112),Z2574,Z2574⟩,⟨Z3467,Z7138,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7225,(R u65 Z19 65)⟩,⟨Z1123,(R Z4801 u72 72),Z1123,Z1123⟩,⟨Z1882,(R (R Z5409 u84 84) u112 112),Z1882,Z1882⟩,⟨Z2659,Z6012,Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3795,Z7475,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u96 (R u87 Z1236 87) 96),(R (R Z4901 u72 72) u126 126),(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,⟨Z2050,(R Z5504 u126 126),Z2050,Z2050⟩,⟨(R u87 Z2823 87),Z6458,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4250 u79 79),Z7656,(R u43 Z519 43)⟩,⟨Z1417,(R Z5035 u76 76),Z1417,Z1417⟩,⟨(R u107 Z2234 107),Z5689,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2996 u90 90),Z6802,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z936,Z4626,Z936,Z936⟩,⟨(R u87 Z1613 87),(R (R Z5298 u79 79) u112 112),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2492 49),(R Z5812 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3265 64),Z6963,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,Z7260,(R u1 Z37 1)⟩,⟨Z1139,(R (R (R Z4833 u72 72) u90 90) u112 112),Z1139,Z1139⟩,⟨Z1939,(R Z5440 u90 90),Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z6176,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z270,Z3845,Z7532,Z270⟩,⟨Z1308,(R (R Z4944 u76 76) u84 84),Z1308,Z1308⟩,⟨Z2066,(R Z5604 u90 90),Z2066,Z2066⟩,⟨Z2850,Z6556,Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4338,Z7697,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R (R Z5054 u76 76) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2251 43),(R Z5707 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3052,Z6843,Z3052,Z3052⟩⟩,⟨⟨Z996,(R Z4688 u126 126),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5316 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z5834,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z6988,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7417,(R u65 Z70 65)⟩,⟨(R u87 Z1182 87),(R Z4858 u72 72),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1981,(R Z5459 u112 112),Z1981,Z1981⟩,⟨Z2755,Z6314,Z2755,Z2755⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z3988 u72 72) u84 84),Z7578,(R (R Z348 u72 72) u79 79)⟩,⟨Z1324,(R Z4965 u76 76),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5634 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,Z6696,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z715 78),(R Z4444 u90 90),Z7739,(R u78 Z715 78)⟩,⟨Z1513,(R Z5216 u79 79),Z1513,Z1513⟩,⟨(R u109 Z2316 109),Z5737,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3099 u128 128),Z6872,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z1064 u23 23),(R Z4730 u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1781,(R (R Z5349 u84 84) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z5852 u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3417,Z7032,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7444,(R u65 Z130 65)⟩,⟨(R u87 Z1198 87),(R Z4885 u72 72),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2006,Z5487,Z2006,Z2006⟩,⟨Z2787,Z6402,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R Z4096 u76 76),Z7614,(R u1 Z408 1)⟩,⟨Z1387,(R (R Z5007 u76 76) u112 112),Z1387,Z1387⟩,⟨Z2206,(R Z5651 u90 90),Z2206,Z2206⟩,⟨(R u113 Z2937 113),Z6758,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4512,Z7784,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (R Z5253 u79 79) u112 112),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u45 Z2334 45),Z5790,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3160 64),Z6935,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z1101,(R (R Z4773 u72 72) u79 79),Z1101,Z1101⟩,⟨Z1852,(R (R Z5388 u84 84) u126 126),Z1852,Z1852⟩,⟨(R u49 Z2588 49),(R Z5869 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3493,Z7142,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z7234,(R u65 Z23 65)⟩,⟨Z1127,(R Z4806 u72 72),Z1127,Z1127⟩,⟨Z1886,(R (R Z5413 u84 84) u126 126),Z1886,Z1886⟩,⟨Z2666,Z6050,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3811,Z7491,(R u1 Z200 1)⟩,⟨Z1260,(R (R Z4922 u76 76) u79 79),Z1260,Z1260⟩,⟨Z2054,(R Z5508 u126 126),Z2054,Z2054⟩,⟨(R u87 Z2832 87),Z6472,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4264 u84 84) u90 90),Z7665,(R u107 Z558 107)⟩,⟨Z1427,(R Z5041 u76 76),Z1427,Z1427⟩,⟨(R u107 Z2238 107),(R Z5693 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z6814,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z960,Z4640,Z960,Z960⟩,⟨(R u96 (R u80 Z1654 80) 96),(R (R Z5303 u79 79) u112 112),(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,⟨(R u49 Z2496 49),(R Z5816 u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 Z3270 64),Z6969,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,Z7398,(R u1 Z42 1)⟩,⟨Z1143,(R (R Z4837 u72 72) u90 90),Z1143,Z1143⟩,⟨Z1956,Z5445,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6200,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3861,Z7536,(R u78 Z282 78)⟩,⟨Z1312,(R (R Z4949 u76 76) u84 84),Z1312,Z1312⟩,⟨Z2072,(R Z5617 u90 90),Z2072,Z2072⟩,⟨(R u64 Z2855 64),Z6578,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4354,Z7706,(R u80 (R u78 Z699 78) 80)⟩,⟨Z1493,(R (R (R Z5195 u79 79) u84 84) u90 90),Z1493,Z1493⟩,⟨(R u107 Z2276 107),(R Z5723 u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3065 64),Z6849,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z1000,(R Z4696 u112 112),Z1000,Z1000⟩,⟨Z1755,(R Z5321 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z5839,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,Z6996,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,Z7423,(R u1 Z89 1)⟩,⟨(R u87 Z1186 87),(R (R Z4871 u72 72) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1985,Z5463,Z1985,Z1985⟩,⟨Z2763,Z6328,Z2763,Z2763⟩⟩,⟨⟨Z359,(R Z4036 u72 72),Z7590,Z359⟩,⟨Z1330,(R (R (R Z4986 u76 76) u90 90) u112 112),Z1330,Z1330⟩,⟨Z2155,(R (R Z5638 u90 90) u112 112),Z2155,Z2155⟩,⟨(R Z2890 u128 128),Z6721,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4462 u90 90) u126 126),Z7764,(R Z746 u16 16)⟩,⟨Z1517,(R (R Z5220 u79 79) u126 126),Z1517,Z1517⟩,⟨(R u109 Z2321 109),Z5742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3103 u128 128),Z6895,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u87 Z1070 87),(R (R Z4743 u72 72) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1815 107),(R Z5359 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z5857,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3434,Z7086,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3758,Z7448,Z159⟩,⟨Z1213,(R (R Z4889 u72 72) u112 112),Z1213,Z1213⟩,⟨Z2020,(R Z5492 u126 126),Z2020,Z2020⟩,⟨(R Z2809 u23 23),Z6414,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u76 76),Z7633,(R u65 Z446 65)⟩,⟨Z1394,(R Z5011 u76 76),Z1394,Z1394⟩,⟨(R u43 Z2216 43),Z5660,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2956,Z6781,Z2956,Z2956⟩⟩,⟨⟨Z899,(R Z4536 u112 112),Z7789,Z899⟩,⟨Z1588,(R (R Z5263 u79 79) u112 112),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5795,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3174 64),Z6940,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z1105,(R (R (R Z4779 u72 72) u79 79) u112 112),Z1105,Z1105⟩,⟨Z1862,(R Z5393 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z5972,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,Z7190,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7200,(R u1 Z5 1)⟩,⟨Z1110,(R (R Z4793 u72 72) u84 84),Z1110,Z1110⟩,⟨Z1873,(R Z5400 u84 84),Z1873,Z1873⟩,⟨Z2626,Z5994,Z2626,Z2626⟩⟩,⟨⟨Z165,Z3763,Z7455,Z165⟩,⟨(R (R Z1223 u23 23) u32 32),(R (R Z4894 u72 72) u112 112),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨Z2041,(R Z5497 u126 126),Z2041,Z2041⟩,⟨Z2816,Z6430,Z2816,Z2816⟩⟩,⟨⟨Z483,(R Z4212 u79 79),Z7643,Z483⟩,⟨Z1408,(R Z5026 u76 76),Z1408,Z1408⟩,⟨(R u107 Z2226 107),Z5681,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2971,Z6788,Z2971,Z2971⟩⟩,⟨⟨Z908,(R Z4546 u126 126),Z908,Z908⟩,⟨(R u96 (R u87 Z1600 87) 96),(R Z5284 u79 79),(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3237,Z6949,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7246,(R u65 Z28 65)⟩,⟨Z1132,(R (R Z4811 u72 72) u126 126),Z1132,Z1132⟩,⟨(R u45 Z1892 45),(R Z5431 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2677 u84 84),Z6066,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3820,Z7506,(R u65 Z227 65)⟩,⟨Z1292,(R (R Z4934 u76 76) u79 79),Z1292,Z1292⟩,⟨Z2059,(R Z5594 u90 90),Z2059,Z2059⟩,⟨(R u64 Z2842 64),Z6520,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4294 u84 84) u112 112),Z7679,(R Z588 u16 16)⟩,⟨(R Z1435 u32 32),(R (R Z5047 u76 76) u112 112),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u43 Z2243 43),(R (R Z5700 u112 112) u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),Z6825,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z986 u84 84),Z4658,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u96 (R u80 Z1663 80) 96),(R (R Z5308 u79 79) u126 126),(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,⟨(R u113 Z2508 113),(R Z5826 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3281 64),Z6975,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7406,(R u65 Z63 65)⟩,⟨(R u87 Z1175 87),(R (R Z4847 u72 72) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1967,Z5451,Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6302,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z3875,Z7569,Z300⟩,⟨Z1317,(R Z4957 u76 76),Z1317,Z1317⟩,⟨(R Z2096 u112 112),(R Z5626 u90 90),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2867,Z6586,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4364 u126 126),Z7728,(R u80 (R u78 Z708 78) 80)⟩,⟨Z1500,(R (R (R Z5206 u79 79) u84 84) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2308 45),Z5729,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3080,Z6854,Z3080,Z3080⟩⟩,⟨⟨Z1005,Z4712,Z1005,Z1005⟩,⟨Z1771,(R Z5326 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R (R Z5845 u112 112) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,Z7002,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,Z7429,(R u65 Z116 65)⟩,⟨(R u87 Z1191 87),(R Z4876 u72 72),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1991,Z5477,Z1991,Z1991⟩,⟨Z2779,Z6344,Z2779,Z2779⟩⟩,⟨⟨Z369,(R Z4048 u72 72),Z7598,Z369⟩,⟨Z1371,(R (R Z4997 u76 76) u112 112),Z1371,Z1371⟩,⟨Z2197,(R (R Z5644 u90 90) u112 112),Z2197,Z2197⟩,⟨(R u49 Z2902 49),Z6739,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4496 u112 112),Z7776,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1537,(R (R Z5240 u79 79) u90 90),Z1537,Z1537⟩,⟨(R u109 Z2326 109),Z5747,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3121 45),Z6906,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1093,(R (R Z4748 u72 72) u76 76),Z1093,Z1093⟩,⟨(R u107 Z1830 107),(R Z5370 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R Z5862 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3463,Z7119,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,Z7217,(R u1 Z12 1)⟩,⟨Z1114,(R (R (R Z4797 u72 72) u84 84) u126 126),Z1114,Z1114⟩,⟨Z1879,(R (R Z5406 u84 84) u126 126),Z1879,Z1879⟩,⟨Z2651,Z6006,Z2651,Z2651⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3769,Z7459,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1227 u32 32),(R Z4898 u72 72),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2047,(R (R Z5501 u112 112) u126 126),Z2047,Z2047⟩,⟨(R u87 Z2820 87),Z6452,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4244 u79 79),Z7653,(R u78 Z503 78)⟩,⟨Z1413,(R (R Z5031 u76 76) u112 112),Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R Z5685 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2993 u126 126),Z6797,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4614 u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z5291 u79 79),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R Z2457 u16 16),(R Z5807 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),Z6960,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,Z7257,(R u65 Z34 65)⟩,⟨Z1136,(R (R Z4830 u72 72) u90 90),Z1136,Z1136⟩,⟨(R u109 Z1925 109),(R Z5436 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z6134,Z2681,Z2681⟩⟩,⟨⟨Z247,Z3825,Z7527,Z247⟩,⟨(R Z1304 u90 90),(R (R (R Z4939 u76 76) u84 84) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,(R Z5600 u90 90),Z2063,Z2063⟩,⟨Z2847,Z6548,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4308 u84 84) u126 126),Z7692,(R u45 Z634 45)⟩,⟨Z1466,(R Z5051 u76 76),Z1466,Z1466⟩,⟨(R u43 Z2248 43),Z5704,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),Z6839,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z993,(R Z4666 u126 126),Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5312 u79 79) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5831 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,Z6980,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7413,(R u65 Z67 65)⟩,⟨(R u87 Z1179 87),(R Z4855 u72 72),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1975,Z5456,Z1975,Z1975⟩,⟨Z2749,Z6310,Z2749,Z2749⟩⟩,⟨⟨(R Z323 u23 23),Z3883,Z7573,(R Z323 u23 23)⟩,⟨Z1321,(R Z4962 u76 76),Z1321,Z1321⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R Z5630 u90 90) u126 126),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2873,Z6594,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4426 u90 90),Z7736,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1507,(R Z5211 u79 79),Z1507,Z1507⟩,⟨(R u109 Z2313 109),Z5734,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3093,Z6869,Z3093,Z3093⟩⟩,⟨⟨Z1009,(R Z4724 u126 126),Z1009,Z1009⟩,⟨Z1778,(R (R Z5346 u84 84) u90 90),Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z5849,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3395,Z7006,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7435,(R u65 Z126 65)⟩,⟨(R u87 Z1195 87),(R (R Z4881 u72 72) u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1995,(R Z5483 u112 112),Z1995,Z1995⟩,⟨(R Z2784 u126 126),Z6366,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4078 u76 76),Z7602,(R Z378 u16 16)⟩,⟨Z1382,(R Z5001 u76 76),Z1382,Z1382⟩,⟨Z2203,(R (R Z5648 u90 90) u126 126),Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z6754,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4506 u126 126),Z7780,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1547 96),(R (R Z5244 u79 79) u90 90),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2330 45),Z5751,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3150 109),Z6915,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1098,(R (R Z4769 u72 72) u79 79),Z1098,Z1098⟩,⟨Z1841,(R (R Z5385 u84 84) u112 112),Z1841,Z1841⟩,⟨Z2575,(R (R Z5866 u112 112) u126 126),Z2575,Z2575⟩,⟨Z3488,Z7139,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7227,(R u65 Z20 65)⟩,⟨Z1124,(R Z4802 u72 72),Z1124,Z1124⟩,⟨Z1883,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1883,Z1883⟩,⟨Z2660,Z6036,Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3799,Z7479,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1242 96),(R Z4902 u72 72),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2051,Z5505,Z2051,Z2051⟩,⟨(R u87 Z2828 87),Z6459,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4252 u79 79),Z7657,(R u43 Z522 43)⟩,⟨Z1421,(R Z5038 u76 76),Z1421,Z1421⟩,⟨(R u107 Z2235 107),Z5690,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6808,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),Z4628,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1616 87),(R Z5300 u79 79),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2493 49),Z5813,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3266 64),Z6964,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3601,Z7261,(R u1 Z38 1)⟩,⟨Z1140,(R (R Z4834 u72 72) u90 90),Z1140,Z1140⟩,⟨Z1943,(R (R Z5441 u90 90) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6182,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3847,Z7533,(R Z272 u14 14)⟩,⟨Z1309,(R (R Z4946 u76 76) u84 84),Z1309,Z1309⟩,⟨Z2067,(R Z5605 u90 90),Z2067,Z2067⟩,⟨(R u64 Z2851 64),Z6562,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4344,Z7699,(R u109 Z663 109)⟩,⟨Z1477,(R Z5055 u76 76),Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R Z5720 u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3057 64),Z6844,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z997,Z4690,Z997,Z997⟩,⟨Z1731,(R Z5318 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z5835 u126 126),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,Z6990,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,Z7418,(R u65 Z71 65)⟩,⟨(R u87 Z1183 87),(R Z4868 u72 72),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1982,Z5460,Z1982,Z1982⟩,⟨Z2756,Z6315,Z2756,Z2756⟩⟩,⟨⟨Z354,(R (R Z3998 u72 72) u90 90),Z7584,Z354⟩,⟨Z1325,(R (R Z4979 u76 76) u90 90),Z1325,Z1325⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5635 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,Z6713,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4450 u90 90) u112 112),Z7750,(R u78 Z716 78)⟩,⟨Z1514,(R (R Z5217 u79 79) u112 112),Z1514,Z1514⟩,⟨(R u109 Z2317 109),(R Z5738 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3100 u128 128),Z6889,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z1065 u23 23),(R Z4732 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1782,(R (R (R Z5350 u84 84) u90 90) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z5853 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3418,Z7044,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z7445,Z141⟩,⟨(R u87 Z1199 87),(R Z4886 u72 72),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2008,Z5488,Z2008,Z2008⟩,⟨Z2795,Z6404,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4104 u76 76) u112 112),Z7619,(R u1 Z411 1)⟩,⟨Z1388,(R Z5008 u76 76),Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R (R Z5652 u90 90) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z6760,Z2942,Z2942⟩⟩,⟨⟨Z883,Z4524,Z7785,Z883⟩,⟨Z1572,(R Z5254 u79 79),Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z5791 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3169 64),Z6936,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1102,(R (R Z4775 u72 72) u79 79),Z1102,Z1102⟩,⟨Z1853,(R Z5389 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z5870,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,Z7143,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,Z7236,(R u65 Z24 65)⟩,⟨Z1128,(R Z4807 u72 72),Z1128,Z1128⟩,⟨Z1887,(R Z5414 u84 84),Z1887,Z1887⟩,⟨Z2668,Z6052,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z206 1),Z3813,Z7492,(R u1 Z206 1)⟩,⟨Z1275,(R (R Z4928 u76 76) u79 79),Z1275,Z1275⟩,⟨Z2055,(R Z5589 u90 90),Z2055,Z2055⟩,⟨(R u87 Z2833 87),Z6476,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4270 u84 84),Z7669,(R (R Z559 u76 76) u79 79)⟩,⟨Z1428,(R (R Z5042 u76 76) u112 112),Z1428,Z1428⟩,⟨(R u107 Z2239 107),Z5694,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),Z6820,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4644 u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u96 Z1656 96),(R (R Z5304 u79 79) u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2499 49),(R Z5818 u112 112),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u64 Z3272 64),Z6971,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,Z7399,(R u1 Z43 1)⟩,⟨Z1144,(R Z4838 u72 72),Z1144,Z1144⟩,⟨Z1959,Z5447,Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z6212,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3863,Z7537,(R u78 Z290 78)⟩,⟨Z1313,(R (R (R Z4950 u76 76) u84 84) u126 126),Z1313,Z1313⟩,⟨Z2076,(R (R Z5620 u90 90) u112 112),Z2076,Z2076⟩,⟨(R u64 Z2857 64),Z6580,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4356,Z7707,(R u80 (R u78 Z700 78) 80)⟩,⟨Z1494,(R (R Z5199 u79 79) u84 84),Z1494,Z1494⟩,⟨(R (R Z2294 u76 76) u112 112),Z5724,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3067,Z6850,Z3067,Z3067⟩⟩,⟨⟨Z1001,(R Z4700 u112 112),Z1001,Z1001⟩,⟨Z1756,(R (R Z5322 u84 84) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z5840,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3372,Z6997,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,Z7424,(R u1 Z91 1)⟩,⟨(R u87 Z1187 87),(R Z4872 u72 72),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1986,Z5473,Z1986,Z1986⟩,⟨Z2764,Z6332,Z2764,Z2764⟩⟩,⟨⟨Z360,(R Z4040 u72 72),Z7592,Z360⟩,⟨Z1360,(R (R Z4987 u76 76) u90 90),Z1360,Z1360⟩,⟨Z2175,(R Z5639 u90 90),Z2175,Z2175⟩,⟨(R Z2891 u128 128),Z6722,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4464 u90 90) u126 126),Z7769,(R Z747 u16 16)⟩,⟨Z1519,(R Z5221 u79 79),Z1519,Z1519⟩,⟨(R u109 Z2322 109),(R Z5743 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3104 u128 128),Z6897,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u87 Z1072 87),(R (R Z4744 u72 72) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1818 107),(R (R Z5361 u84 84) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z5858 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3437,Z7097,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,Z3759,Z7449,Z160⟩,⟨Z1214,(R Z4890 u72 72),Z1214,Z1214⟩,⟨Z2021,Z5493,Z2021,Z2021⟩,⟨(R Z2810 u23 23),Z6416,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4114 u76 76) u126 126),Z7634,(R u65 Z449 65)⟩,⟨Z1395,(R Z5022 u76 76),Z1395,Z1395⟩,⟨(R u43 Z2222 43),(R Z5661 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,Z6782,Z2958,Z2958⟩⟩,⟨⟨Z904,Z4538,Z7791,Z904⟩,⟨Z1591,(R Z5264 u79 79),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5796,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,Z6941,Z3176,Z3176⟩⟩,⟨⟨Z1106,(R (R (R Z4782 u72 72) u79 79) u126 126),Z1106,Z1106⟩,⟨Z1863,(R Z5394 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z5978,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,Z7191,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,Z7206,(R u1 Z7 1)⟩,⟨Z1111,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1111,Z1111⟩,⟨Z1875,(R (R Z5401 u84 84) u126 126),Z1875,Z1875⟩,⟨Z2628,Z5996,Z2628,Z2628⟩⟩,⟨⟨Z166,Z3764,Z7456,Z166⟩,⟨(R Z1224 u23 23),(R (R Z4895 u72 72) u112 112),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2043,Z5498,Z2043,Z2043⟩,⟨(R u87 Z2817 87),Z6434,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4228 u79 79),Z7648,(R Z484 u14 14)⟩,⟨Z1409,(R (R Z5027 u76 76) u126 126),Z1409,Z1409⟩,⟨(R u107 Z2227 107),(R Z5682 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2972,Z6789,Z2972,Z2972⟩⟩,⟨⟨Z928,(R Z4548 u126 126),Z928,Z928⟩,⟨(R u96 Z1602 96),(R Z5286 u79 79),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5803,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3252,Z6950,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7248,(R u65 Z29 65)⟩,⟨Z1133,(R Z4812 u72 72),Z1133,Z1133⟩,⟨(R u45 Z1904 45),(R Z5432 u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2678 u84 84),Z6068,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3821,Z7507,(R u65 Z232 65)⟩,⟨Z1293,(R (R (R Z4935 u76 76) u79 79) u126 126),Z1293,Z1293⟩,⟨Z2060,(R Z5595 u90 90),Z2060,Z2060⟩,⟨Z2843,Z6526,Z2843,Z2843⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4296 u84 84) u112 112),Z7682,(R Z590 u16 16)⟩,⟨(R Z1438 u32 32),(R (R Z5048 u76 76) u112 112),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u43 Z2244 43),(R Z5701 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),Z6830,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z990,Z4660,Z990,Z990⟩,⟨(R u96 (R u80 Z1665 80) 96),(R Z5309 u79 79),(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨(R u113 Z2509 113),Z5827,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7407,(R u65 Z64 65)⟩,⟨(R u87 Z1176 87),(R Z4848 u72 72),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1969,(R Z5452 u126 126),Z1969,Z1969⟩,⟨Z2731,Z6304,Z2731,Z2731⟩⟩,⟨⟨Z304,Z3876,Z7570,Z304⟩,⟨Z1318,(R Z4959 u76 76),Z1318,Z1318⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z5627 u90 90) u112 112),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2869,Z6587,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4366,Z7733,(R u80 (R u78 Z709 78) 80)⟩,⟨Z1501,(R (R Z5207 u79 79) u84 84),Z1501,Z1501⟩,⟨(R u45 Z2310 45),(R Z5730 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3082,Z6857,Z3082,Z3082⟩⟩,⟨⟨Z1006,(R Z4716 u126 126),Z1006,Z1006⟩,⟨Z1772,(R (R Z5341 u84 84) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R Z5846 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3388,Z7003,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7430,(R u65 Z117 65)⟩,⟨(R u87 Z1192 87),(R (R Z4878 u72 72) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1992,Z5478,Z1992,Z1992⟩,⟨(R Z2781 u126 126),Z6350,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z372,(R (R Z4060 u76 76) u84 84),Z7599,Z372⟩,⟨Z1377,(R Z4998 u76 76),Z1377,Z1377⟩,⟨Z2200,(R (R (R Z5645 u90 90) u112 112) u126 126),Z2200,Z2200⟩,⟨Z2916,Z6740,Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4498,Z7777,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R Z5241 u79 79) u90 90),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u109 Z2327 109),(R Z5748 u126 126),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),Z6907,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1095,(R (R (R Z4749 u72 72) u76 76) u126 126),Z1095,Z1095⟩,⟨Z1833,(R (R Z5371 u84 84) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z5863 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7128,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,Z7218,(R u1 Z16 1)⟩,⟨Z1115,(R (R Z4798 u72 72) u84 84),Z1115,Z1115⟩,⟨Z1880,(R Z5407 u84 84),Z1880,Z1880⟩,⟨Z2653,Z6007,Z2653,Z2653⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3793,Z7464,(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 (R u87 Z1229 87) 96),(R (R Z4899 u72 72) u126 126),(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,⟨Z2048,(R Z5502 u112 112),Z2048,Z2048⟩,⟨Z2821,Z6456,Z2821,Z2821⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4246 u79 79) u126 126),Z7654,(R (R Z509 u76 76) u90 90)⟩,⟨Z1415,(R Z5032 u76 76),Z1415,Z1415⟩,⟨(R u107 Z2232 107),Z5686,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6800,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z4616 u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u87 Z1609 87),(R (R Z5293 u79 79) u112 112),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2490 49),(R (R Z5809 u112 112) u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3262 u128 128),Z6961,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z7258,Z35⟩,⟨Z1137,(R (R Z4831 u72 72) u90 90),Z1137,Z1137⟩,⟨(R u109 Z1930 109),(R (R Z5438 u90 90) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z6136,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,Z3830,Z7529,Z263⟩,⟨(R Z1305 u90 90),(R (R Z4940 u76 76) u84 84),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2064,(R Z5601 u90 90),Z2064,Z2064⟩,⟨(R u64 Z2848 64),Z6550,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4310 u84 84),Z7693,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (R Z5052 u76 76) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R Z5705 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3044 107),Z6840,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z994,(R Z4668 u126 126),Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5314 u84 84) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z5832,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3322,Z6982,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7414,(R u65 Z68 65)⟩,⟨(R u87 Z1180 87),(R Z4856 u72 72),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1976,Z5457,Z1976,Z1976⟩,⟨Z2750,Z6312,Z2750,Z2750⟩⟩,⟨⟨(R u87 Z342 87),Z3885,Z7574,(R u87 Z342 87)⟩,⟨Z1322,(R Z4963 u76 76),Z1322,Z1322⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5631 u90 90),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2878,Z6596,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4434 u90 90),Z7737,(R u80 (R u78 Z713 78) 80)⟩,⟨Z1509,(R Z5213 u79 79),Z1509,Z1509⟩,⟨(R u109 Z2314 109),Z5735,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3094,Z6870,Z3094,Z3094⟩⟩,⟨⟨Z1042,Z4726,Z1042,Z1042⟩,⟨Z1779,(R (R (R Z5347 u84 84) u90 90) u112 112),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z5850 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3399,Z7007,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7440,(R u65 Z127 65)⟩,⟨(R u87 Z1196 87),(R Z4882 u72 72),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1996,Z5484,Z1996,Z1996⟩,⟨(R Z2785 u126 126),Z6368,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4080 u76 76),Z7603,(R Z379 u16 16)⟩,⟨Z1383,(R Z5003 u76 76),Z1383,Z1383⟩,⟨Z2204,(R Z5649 u90 90),Z2204,Z2204⟩,⟨(R u113 Z2930 113),Z6755,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4508 u126 126),Z7782,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R (R Z5245 u79 79) u90 90) u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u45 Z2331 45),(R Z5752 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3151 109),Z6933,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1099,(R (R (R Z4771 u72 72) u79 79) u90 90),Z1099,Z1099⟩,⟨Z1849,(R Z5386 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z5867 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,Z7140,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7228,(R u65 Z21 65)⟩,⟨Z1125,(R Z4804 u72 72),Z1125,Z1125⟩,⟨Z1884,(R (R Z5411 u84 84) u112 112),Z1884,Z1884⟩,⟨Z2662,Z6042,Z2662,Z2662⟩⟩,⟨⟨Z194,Z3800,Z7481,Z194⟩,⟨Z1254,(R (R Z4903 u72 72) u126 126),Z1254,Z1254⟩,⟨Z2052,(R Z5506 u126 126),Z2052,Z2052⟩,⟨Z2830,Z6460,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),(R Z4254 u84 84),Z7658,(R u43 Z531 43)⟩,⟨Z1422,(R Z5039 u76 76),Z1422,Z1422⟩,⟨(R u107 Z2236 107),(R Z5691 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6809,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4632 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u96 Z1652 96),(R (R Z5301 u79 79) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2494 49),(R Z5814 u126 126),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3267 64),Z6965,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3602,Z7263,(R u1 Z39 1)⟩,⟨Z1141,(R (R Z4835 u72 72) u90 90),Z1141,Z1141⟩,⟨Z1950,(R Z5442 u90 90),Z1950,Z1950⟩,⟨(R u113 Z2712 113),Z6196,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3848,Z7534,(R Z273 u14 14)⟩,⟨Z1310,(R (R (R Z4947 u76 76) u84 84) u112 112),Z1310,Z1310⟩,⟨Z2068,(R (R Z5606 u90 90) u126 126),Z2068,Z2068⟩,⟨Z2853,Z6572,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z664 109),(R Z4350 u112 112),Z7701,(R u109 Z664 109)⟩,⟨Z1489,(R (R Z5056 u76 76) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2270 107),Z5721,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3059 64),Z6845,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z998,Z4692,Z998,Z998⟩,⟨Z1742,(R Z5319 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z5836,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z6992,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3675,Z7419,Z87⟩,⟨(R u87 Z1184 87),(R Z4869 u72 72),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1983,Z5461,Z1983,Z1983⟩,⟨Z2757,Z6316,Z2757,Z2757⟩⟩,⟨⟨Z356,(R Z4008 u72 72),Z7586,Z356⟩,⟨Z1326,(R (R Z4980 u76 76) u90 90),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5636 u90 90) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),Z6717,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z717 78),(R (R Z4452 u90 90) u112 112),Z7759,(R u78 Z717 78)⟩,⟨Z1515,(R Z5218 u79 79),Z1515,Z1515⟩,⟨(R u109 Z2319 109),Z5739,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3101 u128 128),Z6891,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1067,(R (R Z4736 u72 72) u76 76),Z1067,Z1067⟩,⟨Z1784,(R (R Z5351 u84 84) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R (R Z5855 u112 112) u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3432,Z7070,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3741,Z7446,Z146⟩,⟨(R u87 Z1200 87),(R (R Z4887 u72 72) u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2017,(R Z5489 u112 112),Z2017,Z2017⟩,⟨Z2801,Z6406,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),(R Z4106 u76 76),Z7623,(R u1 Z414 1)⟩,⟨Z1389,(R Z5009 u76 76),Z1389,Z1389⟩,⟨(R u43 Z2213 43),(R Z5658 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,Z6779,Z2946,Z2946⟩⟩,⟨⟨Z894,Z4528,Z7787,Z894⟩,⟨Z1584,(R (R Z5256 u79 79) u126 126),Z1584,Z1584⟩,⟨(R u45 Z2337 45),Z5792,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3171 64),Z6937,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1103,(R (R Z4776 u72 72) u79 79),Z1103,Z1103⟩,⟨Z1856,(R Z5391 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z5871 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,Z7160,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,Z7238,(R u65 Z25 65)⟩,⟨Z1129,(R (R Z4808 u72 72) u112 112),Z1129,Z1129⟩,⟨Z1888,(R (R Z5415 u84 84) u126 126),Z1888,Z1888⟩,⟨Z2671,Z6054,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3816,Z7497,(R u65 Z221 65)⟩,⟨Z1276,(R (R Z4930 u76 76) u79 79),Z1276,Z1276⟩,⟨Z2056,(R Z5590 u90 90),Z2056,Z2056⟩,⟨Z2834,Z6478,Z2834,Z2834⟩⟩,⟨⟨Z579,(R Z4280 u84 84),Z7673,Z579⟩,⟨Z1429,(R Z5044 u76 76),Z1429,Z1429⟩,⟨(R u107 Z2240 107),(R Z5696 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),Z6821,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z979 87),Z4648,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u96 (R u80 Z1657 80) 96),(R (R (R Z5305 u79 79) u112 112) u126 126),(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨(R u49 Z2505 49),Z5819,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3275 64),Z6972,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,Z7401,(R u1 Z44 1)⟩,⟨Z1145,(R Z4843 u72 72),Z1145,Z1145⟩,⟨Z1961,Z5448,Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z6296,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3866,Z7552,(R u78 Z291 78)⟩,⟨Z1314,(R (R Z4951 u76 76) u84 84),Z1314,Z1314⟩,⟨Z2078,(R (R Z5623 u90 90) u126 126),Z2078,Z2078⟩,⟨(R u64 Z2858 64),Z6582,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4358,Z7708,(R u78 Z702 78)⟩,⟨Z1497,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1497,Z1497⟩,⟨(R u45 Z2299 45),Z5726,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3069 64),Z6851,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z1002,(R (R Z4702 u112 112) u126 126),Z1002,Z1002⟩,⟨Z1768,(R Z5323 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z5841 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z6998,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7425,(R u1 Z100 1)⟩,⟨(R u87 Z1188 87),(R Z4873 u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1988,Z5474,Z1988,Z1988⟩,⟨Z2772,Z6334,Z2772,Z2772⟩⟩,⟨⟨Z363,(R (R Z4042 u72 72) u126 126),Z7593,Z363⟩,⟨Z1361,(R (R Z4988 u76 76) u90 90),Z1361,Z1361⟩,⟨Z2176,(R Z5640 u90 90),Z2176,Z2176⟩,⟨(R Z2892 u128 128),Z6725,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4466 u90 90),Z7771,(R Z748 u16 16)⟩,⟨Z1524,(R (R Z5235 u79 79) u90 90),Z1524,Z1524⟩,⟨(R u109 Z2323 109),(R Z5744 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z6902,Z3105,Z3105⟩⟩,⟨⟨(R u87 Z1082 87),(R (R Z4745 u72 72) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1819 107),(R Z5362 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z5859,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3439,Z7098,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z7451,Z161⟩,⟨Z1217,(R Z4891 u72 72),Z1217,Z1217⟩,⟨Z2025,(R Z5494 u112 112),Z2025,Z2025⟩,⟨(R Z2811 u23 23),Z6418,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z455,(R (R Z4116 u76 76) u126 126),Z7635,Z455⟩,⟨Z1400,(R Z5023 u76 76),Z1400,Z1400⟩,⟨(R u43 Z2223 43),Z5662,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2959,Z6783,Z2959,Z2959⟩⟩,⟨⟨Z905,Z4540,Z7792,Z905⟩,⟨(R (R Z1594 u23 23) u32 32),(R Z5265 u79 79),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5798,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3183,Z6942,Z3183,Z3183⟩⟩,⟨⟨Z1107,(R (R Z4783 u72 72) u79 79),Z1107,Z1107⟩,⟨Z1866,(R (R Z5395 u84 84) u126 126),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z5982,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3503,Z7192,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35905 ok35905)
