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
private def s36457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 7674728314962298044424) (lf 57349)) (node (lf 57727112241161) (lf 878301994572759086) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 8264961083723387158552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 819750793585803310) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 3195205) (lf 6493992585651732906004) (lf 92919001325701)) (node (lf 26941189316623) (lf 954875284275494988) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815690) (lf 918821190502809630) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315497005) (lf 918834387863830582) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422773267) (lf 3424633) (lf 8707908129171172032550) (lf 3422773267)) (node (lf 11289920813158002606098) (lf 1116985076229275688) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729171) (lf 9150593953745941037086) (lf 729171) (lf 729171)) (node (lf 16443662549) (lf 954876376337989696) (lf 16443662549) (lf 16443662549))) (node (node (lf 14765211796) (lf 1008895936929988632) (lf 9445804923614265196600) (lf 14765211796)) (node (lf 136901614182553) (lf 113259362353230) (lf 136901614182553) (lf 136901614182553)) (node (lf 9224371956932425629850) (lf 95661404307500) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634747998) (lf 116009885581324) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597587) (lf 3309861) (lf 792714901499052044) (lf 1597587)) (node (lf 101716705222823) (lf 1008906383028650038) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729796874311) (lf 954846689523925016) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1008901980485582894) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3408207) (lf 9445669795834234535956) (lf 2885804043)) (node (lf 105015240155307) (lf 1117009268907638868) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125297806) (lf 819741997492781086) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110621361574202983892762670) (lf 109955995140154) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14295441557) (lf 3408255) (lf 8707800044979138199594) (lf 14295441557)) (node (lf 16443023509) (lf 95667175817262) (lf 16443023509) (lf 16443023509)) (node (lf 2023635) (lf 92367298592808) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 7822338331533634011208) (lf 17114783975) (lf 17114783975))) (node (node (lf 158336117375006) (lf 107212987383838) (lf 9445777915210640457808) (lf 158336117375006)) (node (lf 69823350956079) (lf 711652308303462424) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 1008906378532012076) (lf 1040479) (lf 1040479)) (node (lf 2105473) (lf 1071972721200316458) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 828759092217905164) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 13087244346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 918817895189413912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 9371900848231422787630) (lf 7047028777) (lf 7047028777))) (node (node (lf 43433863667727) (lf 3440987) (lf 7231916400593078714404) (lf 43433863667727)) (node (lf 131404458746023) (lf 819738704729260056) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858316945) (lf 86869740568606) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449944113) (lf 954875276826345530) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671546515) (lf 10939924544) (lf 9002866888664269963312) (lf 10671546515)) (node (lf 101717107859607) (lf 100065222819894) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 1116985074618155048) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456441) (lf 927853681746493516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15369314469) (lf 92369915838504) (lf 15369314469) (lf 15369314469)) (node (lf 140200551768223) (lf 7822176175558769311768) (lf 140200551768223) (lf 140200551768223)) (node (lf 876645) (lf 116553870213164) (lf 876645) (lf 876645)) (node (lf 70926889394241) (lf 7674485120582419595272) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1122313) (lf 3277113) (lf 1153055653616320524) (lf 1122313)) (node (lf 59926672416811) (lf 136352529055808) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 1143997876692549656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 927841584031465526) (lf 7315742763) (lf 7315742763))) (node (node (lf 113811198828687) (lf 3309929) (lf 7674611237864660615206) (lf 113811198828687)) (node (lf 35737416605737) (lf 86871082795038) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 9371846796239801221150) (lf 1745107) (lf 1745107)) (node (lf 16846332147) (lf 136347764326458) (lf 16846332147) (lf 16846332147))) (node (node (lf 972861642219094152) (lf 878288798956634136) (lf 9445831940813982957616) (lf 972861642219094152)) (node (lf 66524279136281) (lf 136349106503744) (lf 66524279136281) (lf 66524279136281)) (node (lf 761883) (lf 8265060171711282511912) (lf 761883) (lf 761883)) (node (lf 8389615731) (lf 9371954909019137376334) (lf 8389615731) (lf 8389615731))) (node (node (lf 127005338427527) (lf 4496818220) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 6715398552731947221016) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 112158508154924) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 7674611221371986198536) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3424537) (lf 8560226073697495678984) (lf 548883)) (node (lf 31338833158153) (lf 954870335063883822) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 83567179153432) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 8264961095818015064110) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187435657) (lf 3162439) (lf 6789167512429386874900) (lf 110511187435657)) (node (lf 34637770743847) (lf 112161125793868) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523139599) (lf 1116979577059901470) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307833233612) (lf 927841587118587958) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 46730922074131) (lf 3539321) (lf 7231916403891613597738) (lf 46730922074131)) (node (lf 1089971177395601554) (lf 9664151596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 680007) (lf 9372062969021915398174) (lf 680007) (lf 680007)) (node (lf 1117027414004498644) (lf 1144027563506122816) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86441664369572064459407374) (lf 89620399226904) (lf 8560226103384309628990) (lf 86441664369572064459407374)) (node (lf 11585104751532957909034) (lf 116557897236564) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389402717) (lf 927837185984806956) (lf 8389402717) (lf 8389402717)) (node (lf 141304358985975) (lf 1153002877057916948) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 828752495148040204) (lf 1409359877)) (node (lf 97318121808009) (lf 1144021519950659638) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 1143997876692058136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 9150485876150976970798) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3539279) (lf 6494001601647080685604) (lf 11476885643)) (node (lf 97318524477583) (lf 1117015865977405536) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523156041) (lf 7822239229252087496734) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452463) (lf 123151745286202) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220741) (lf 3539327) (lf 9445804915917683802154) (lf 1220741)) (node (lf 31339772796967) (lf 1008901983707070510) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 783718702461075496) (lf 1630359) (lf 1630359)) (node (lf 2039929) (lf 7822347338732888768584) (lf 2039929) (lf 2039929))) (node (node (lf 417827) (lf 900827138461597726) (lf 9003074085033454960744) (lf 417827)) (node (lf 69823216705591) (lf 7822131139562495524888) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 4295442476) (lf 2089183) (lf 2089183)) (node (lf 70927023841345) (lf 1153037514895786032) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 1062946276330831884) (lf 2617319431)) (node (lf 90067113590792198824411146) (lf 109964249595968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443769480) (lf 9150512885654113337368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 1116988373421981742) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113809185431691) (lf 3408225) (lf 9445525689442251440164) (lf 113809185431691)) (node (lf 8781505959783715651750) (lf 918817896531591192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 927828389891932190) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315726417) (lf 1144026463994478650) (lf 7315726417) (lf 7315726417))) (node (node (lf 12282159239) (lf 112163273441356) (lf 9445615768031868780592) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 112159850332218) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 927833887450071080) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185305) (lf 954875279510765644) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 30239724199943) (lf 107213658521640) (lf 30239724199943) (lf 30239724199943)) (node (lf 139650795946142) (lf 783709901133545496) (lf 139650795946142) (lf 139650795946142)) (node (lf 942183) (lf 139646432968748) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 6125057697579801018376) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740205152082650513412) (lf 3506491) (lf 6494019603950962294798) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 13087244352) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 756691603112132638) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 100063880151094) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 3375473) (lf 7674638259462424887334) (lf 7600842271574514024582)) (node (lf 11215908654132681343016) (lf 954849992085504030) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 9150503881753393463326) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 927851479636181056) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850651272) (lf 878297595049787416) (lf 7674728341350577111096) (lf 972878684850651272)) (node (lf 66524279021593) (lf 1008916277358231624) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608356753915930) (lf 8265069178910537269288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 1008922873085821012) (lf 17114816755) (lf 17114816755))) (node (node (lf 8486322021408760414342) (lf 112161125400620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042054213) (lf 7527055291976643887128) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990819) (lf 113258019799084) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 8560081958509419560968) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 9445669789237164769288) (lf 1335429)) (node (lf 57728186064937) (lf 107214061666350) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 954846689523875864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 954858784151781422) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 8707655917696434176020) (lf 7379382255801213173892)) (node (lf 61026049810447) (lf 954876383787122766) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 783713200473751582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960527) (lf 954863184882860086) (lf 7449960527) (lf 7449960527))) (node (node (lf 1243039678052057092) (lf 3391869) (lf 9445525692740786323498) (lf 1243039678052057092)) (node (lf 2007219) (lf 113259361976364) (lf 2007219) (lf 2007219)) (node (lf 974871) (lf 92362869407784) (lf 974871) (lf 974871)) (node (lf 8121147495) (lf 1144030862041055296) (lf 8121147495) (lf 8121147495))) (node (node (lf 999903581552427150) (lf 756694358199435294) (lf 8781713133058793504830) (lf 999903581552427150)) (node (lf 35738356244535) (lf 1144037460319125600) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 95665833492524) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953151) (lf 950357389318963242) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 792724797103849484) (lf 4630618117)) (node (lf 101716705222793) (lf 112163272884282) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595147973) (lf 8265042148516679974936) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 9150503890549486485550) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217674757) (lf 3473749) (lf 6494019616045590200356) (lf 42334217674757)) (node (lf 131403519221903) (lf 1144037463741677664) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 9371765731446508404766) (lf 5436465225) (lf 5436465225)) (node (lf 1076488969238724782) (lf 918844280247222330) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 107212585435160) (lf 7010591507102250238000) (lf 1237015)) (node (lf 34638307680295) (lf 100065222279222) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 8264961092519480180776) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 9150539933640156676168) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 954870333990141982) (lf 1466531) (lf 1466531)) (node (lf 34638307647519) (lf 9371657641756916432920) (lf 34638307647519) (lf 34638307647519)) (node (lf 141302345474257) (lf 116553870164012) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658083937) (lf 1153044112502423608) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 882806686598234124) (lf 10134560903)) (node (lf 129204361715851) (lf 113262784528448) (lf 129204361715851) (lf 129204361715851)) (node (lf 7181279307) (lf 9150539907251877609496) (lf 7181279307) (lf 7181279307)) (node (lf 136904835670185) (lf 918834384642457654) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938927759) (lf 3514795) (lf 8707691955289546227748) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 1116976280136253464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229322191048) (lf 86869740617758) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577380159482921549904) (lf 1144027563506122810) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 3825410069) (lf 116561319952468) (lf 8707908134668730171440) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 136349106503738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 92367298756648) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812360920) (lf 9371954907919625748556) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88859811120682653817520134) (lf 1008898686447255592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592305) (lf 900803493190008856) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 1008916274136809516) (lf 1925349) (lf 1925349)) (node (lf 141304291852512) (lf 8707601867903835865096) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 84122371432583) (lf 3375425) (lf 7231916388498450808846) (lf 84122371432583)) (node (lf 11068532859376786292772) (lf 927851487487967304) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 8264898036627138740254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8265042165009354391606) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 3482023) (lf 9445525690541763067942) (lf 114910844559497)) (node (lf 11879694480) (lf 1144001176435408926) (lf 11879694480) (lf 11879694480)) (node (lf 102762089264516544363790356) (lf 8265069173412979130398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867109) (lf 109959484866624) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959644171) (lf 89620398735384) (lf 8707800052675719594040) (lf 3959644171)) (node (lf 12416639129) (lf 954875280852942924) (lf 12416639129) (lf 12416639129)) (node (lf 1810587) (lf 9150539916047970631720) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419804) (lf 9372063005305799114848) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31338833174565) (lf 123158389325868) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 9150368770466037219352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 116556554731564) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 7674674271766769500168) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 9445795890026731372552) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 107214598045750) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15503843527) (lf 1143997876692008984) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 900815587818078254) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 3440973) (lf 8781505944386189901844) (lf 7379454317793767399556)) (node (lf 91276186993368266130636814) (lf 113262784905294) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405666967695) (lf 7822203200455068467230) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 9371954895824997842998) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220755) (lf 3506557) (lf 9445561721537805353002) (lf 1220755)) (node (lf 16443187349) (lf 9664692268) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 927833887449907240) (lf 1777863) (lf 1777863)) (node (lf 17114800375) (lf 136347764326464) (lf 17114800375) (lf 17114800375))) (node (node (lf 6510092319) (lf 878297595452440606) (lf 8707908145663846449220) (lf 6510092319)) (node (lf 35738356211759) (lf 711652306961285144) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810645) (lf 900819985864507436) (lf 1810645) (lf 1810645)) (node (lf 9445881521099733975230) (lf 950373881993625642) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 828755793682972684) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 123156241842234) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 7600977376260437671960) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 8265069182209072152622) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3473751) (lf 9002776810074652622884) (lf 9887797121270128132100)) (node (lf 105015105904783) (lf 139651063988348) (lf 105015105904783) (lf 105015105904783)) (node (lf 6510223437) (lf 927828389891883038) (lf 6510223437) (lf 6510223437)) (node (lf 8657952877) (lf 1117002666804314170) (lf 8657952877) (lf 8657952877))) (node (node (lf 10268893331) (lf 107214061830190) (lf 9445561724836340236336) (lf 10268893331)) (node (lf 93696104703966975552176150) (lf 927841588460765238) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 900812289283145768) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445950812216) (lf 9371954905720602493000) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88255274378863047984037892) (lf 1116999920575774750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96114251527134608856891438) (lf 756688304174596120) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1153045214564942040) (lf 139646432919596) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926889590881) (lf 1153051255569743955) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 1071957873766367244) (lf 13355835527)) (node (lf 128654337392778) (lf 123156241842240) (lf 128654337392778) (lf 128654337392778)) (node (lf 13758980235) (lf 1008889887736987672) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 100063880101942) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124955787) (lf 3260771) (lf 8560226089090658467876) (lf 113810124955787)) (node (lf 3288719405) (lf 86871082631198) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 7822320294045380313118) (lf 1728595) (lf 1728595)) (node (lf 13577380159482652917808) (lf 1144030862041055290) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 84628054252196339615170568) (lf 136352529252472) (lf 8781713125362212110384) (lf 84628054252196339615170568)) (node (lf 35737953558553) (lf 112159850332224) (lf 35737953558553) (lf 35737953558553)) (node (lf 9150593986187708924056) (lf 7822320299542938452008) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302006923448) (lf 8265096221399022469198) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 127005338443943) (lf 10939220012) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 1008889885857513496) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 927853678659469356) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 8560036922513145774088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187370119) (lf 3506497) (lf 9002803819577788989454) (lf 110511187370119)) (node (lf 34637904994347) (lf 1117002671837872200) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323589) (lf 819741997224263710) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 7600977392753112088630) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114361021636750) (lf 3309941) (lf 7674701309857208188966) (lf 114361021636750)) (node (lf 32439284424723) (lf 900812294115098664) (lf 32439284424723) (lf 32439284424723)) (node (lf 8117540287063797563540) (lf 8265096195010743402526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936103172250681444) (lf 1008918473160097856) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671579283) (lf 918817891968114712) (lf 9445777902016500924472) (lf 10671579283)) (node (lf 136901614297241) (lf 1144026465202847820) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728667) (lf 1116985074887098408) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 950352988990685192) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940786663433) (lf 13087244332) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 7379517368183718068248) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1144037459110920236) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7674701293364533772296) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 8560172030501967134728) (lf 155653)) (node (lf 31339370061861) (lf 107214061174830) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 9150404799263056248856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 819750793988456494) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 3227973) (lf 7231862348601457147924) (lf 110511187370117)) (node (lf 61026184060967) (lf 1008918477656555596) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 927828389891768350) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 9371864823832450269238) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 3449251) (lf 8781695105466144456742) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 92368641425448) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 729159) (lf 1008893186271871006) (lf 729159) (lf 729159)) (node (lf 16712114405) (lf 1008919572671742016) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1008913529116033048) (lf 9445831945212029468728) (lf 1302559)) (node (lf 1116994424628641944) (lf 1144027564714475598) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1810525) (lf 95661806960684) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 950352989393338382) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 882786895388639244) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 1008913531129298998) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 1008889885857677336) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1116988373153087534) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403045515) (lf 3440975) (lf 9445777882225291624468) (lf 10403045515)) (node (lf 97318524510351) (lf 116561319788628) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 819741997895434270) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 112155286831162) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268876933) (lf 3441023) (lf 8781695107665167712298) (lf 10268876933)) (node (lf 1098979476094877844) (lf 918829991159496750) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728663) (lf 1144006672784916520) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 9150503904843137646664) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 89620801388574) (lf 9003074071839315427408) (lf 303139)) (node (lf 69823350956063) (lf 7379409281792660979736) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 1116992771199516716) (lf 778271) (lf 778271)) (node (lf 70927023841401) (lf 1098994318964588586) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 882795696851320965) (lf 3457327) (lf 855780690384781324) (lf 882795696851320965)) (node (lf 1400875) (lf 139648916504634) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 9371864807339775852568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 9150593962542034059310) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593097067773902854) (lf 3490139) (lf 8560081973902582349860) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 83572547862552) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573321) (lf 1144001175226892318) (lf 123709085573321) (lf 123709085573321)) (node (lf 8657952849) (lf 1008918473160097850) (lf 8657952849) (lf 8657952849))) (node (node (lf 12282159251) (lf 13087408192) (lf 9445588746434104508464) (lf 12282159251)) (node (lf 105015642841255) (lf 1144014370574942262) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 92367298707496) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283625) (lf 9371873843126332932172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1026913085091496068) (lf 107213658357800) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105015575691422) (lf 8264898033328603856920) (lf 105015575691422) (lf 105015575691422)) (node (lf 942181) (lf 123151745286188) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 6272559592575707807752) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40133852209157) (lf 3359035) (lf 6493920524759159963662) (lf 40133852209157)) (node (lf 24741897609229) (lf 8322023459) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 756691601769955358) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 954863182198341686) (lf 7449960491) (lf 7449960491))) (node (node (lf 6420178585566483398790) (lf 3342697) (lf 9445498668943998795814) (lf 6420178585566483398790)) (node (lf 3288703017) (lf 900806796556959774) (lf 3288703017) (lf 3288703017)) (node (lf 1728707) (lf 7600977379558972555294) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1144050653250650170) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 89620398571544) (lf 8707908135768241799218) (lf 972878684850667668)) (node (lf 35737953443865) (lf 9664692288) (lf 35737953443865) (lf 35737953443865)) (node (lf 680011) (lf 9150503887250951602216) (lf 680011) (lf 680011)) (node (lf 8389615723) (lf 1117005965608026190) (lf 8389615723) (lf 8389615723))) (node (node (lf 6715398561535624495238) (lf 13086752812) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 783709901938868248) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1144026463994478636) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 8707628889501600137224) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 8707800026287440527368) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1008913530592428078) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 900803493190123544) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 9150404811357684154414) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 3375433) (lf 8707628896098669903892) (lf 110512261177481)) (node (lf 25841409253391) (lf 112163273277516) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 86869740453918) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906717900) (lf 9371873831031705026614) (lf 15906717900) (lf 15906717900))) (node (node (lf 46730922074117) (lf 3187075) (lf 8560081977201117233194) (lf 46730922074117)) (node (lf 1515699) (lf 9664200748) (lf 1515699) (lf 1515699)) (node (lf 974931) (lf 1144001175227432990) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 1008922871206674496) (lf 2023543) (lf 2023543))) (node (node (lf 999886538786652302) (lf 83571205759000) (lf 8707800055974254477374) (lf 999886538786652302)) (node (lf 11585104751532957909018) (lf 1144030863249358932) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 954858784151683116) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985967) (lf 950352990869733412) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 855774093314916364) (lf 2483101701)) (node (lf 128104984289445) (lf 10939269178) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527523827993837576) (lf 7527172385566955733016) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 900815591307804718) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3375445) (lf 6789149506826970382372) (lf 13624500363)) (node (lf 131403519221927) (lf 123156242071648) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 8264961087021922041886) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773255855) (lf 136347495432250) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295408773) (lf 83572547674136) (lf 9445831937515448074282) (lf 14295408773)) (node (lf 31339772796951) (lf 1116988374764159022) (lf 31339772796951) (lf 31339772796951)) (node (lf 2023575) (lf 819747495453573160) (lf 2023575) (lf 2023575)) (node (lf 66528440393785) (lf 927851482723237960) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351843) (lf 918841536971112478) (lf 9445795942803289505896) (lf 1351843)) (node (lf 34638576082975) (lf 8264852997332330070040) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 109955995090988) (lf 1826975) (lf 1826975)) (node (lf 8658083961) (lf 1062950674377629752) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 1071953475719790604) (lf 2617368583)) (node (lf 90068884532267570048622626) (lf 112161125400640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262142083443753096) (lf 927825094444171288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 1144009971320455214) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87420906365063) (lf 3440993) (lf 7231952429390097743908) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 927825095786348568) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724066449) (lf 954849988058808350) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315726385) (lf 954876376337989690) (lf 7315726385) (lf 7315726385))) (node (node (lf 6715326495144419672198) (lf 113260637585486) (lf 8560226095687728234544) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 113259361976378) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368537) (lf 954855485616947240) (lf 14564368537) (lf 14564368537)) (node (lf 141303956185273) (lf 9371900864724097204300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88858040197222780681601030) (lf 900812289282998307) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356228145) (lf 819738698689380376) (lf 35738356228145) (lf 35738356228145)) (node (lf 876611) (lf 918844280247222316) (lf 876611) (lf 876611)) (node (lf 141304358969569) (lf 6493992579054663139336) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 6567833601843698991118) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 139648916504640) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 7379454321087469649950) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1144014369366474806) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 3408241) (lf 8560081975002093977638) (lf 97316511015049)) (node (lf 97318524493969) (lf 1008893187614048286) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327403610181) (lf 918821193724297246) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867123) (lf 954873077803057216) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1269787) (lf 878301993096364056) (lf 8707746009480191049784) (lf 1269787)) (node (lf 11511056563710617518104) (lf 1117002668415320136) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810643) (lf 9150512894450206359592) (lf 1810643) (lf 1810643)) (node (lf 17114816747) (lf 9371954912317672259668) (lf 17114816747) (lf 17114816747))) (node (node (lf 8486322024707295297670) (lf 112163272884268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734143692805) (lf 7600842268271616311320) (lf 46734143692805) (lf 46734143692805)) (node (lf 1597603) (lf 1144027563506122796) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 8707655911099364409352) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 8781695088973470040072) (lf 1597573)) (node (lf 57727649128457) (lf 100066497347638) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1008889885857628184) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1008901980485533742) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454313395251101828) (lf 3490121) (lf 9445525680646158417940) (lf 7379454313395251101828)) (node (lf 34637770711055) (lf 1008919579315667022) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 783713200876404766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960495) (lf 9371900852629469298742) (lf 7449960495) (lf 7449960495))) (node (node (lf 1243039678253408260) (lf 3416479) (lf 8560118005998136262698) (lf 1243039678253408260)) (node (lf 1515685) (lf 116557896908844) (lf 1515685) (lf 1515685)) (node (lf 103367511432038938879508502) (lf 92363272060968) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 1117015860944044096) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140077751713934) (lf 878294296917508126) (lf 9445795919713545322558) (lf 8191210140077751713934)) (node (lf 35738356244527) (lf 136349106536568) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 1144009971319816236) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887615) (lf 950360687853895722) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 828753594659684364) (lf 2483200005)) (node (lf 128105521225897) (lf 113262784528442) (lf 128105521225897) (lf 128105521225897)) (node (lf 110514274869385) (lf 9150485864056349065240) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 918829989817319470) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206988890263601156) (lf 3490133) (lf 6789167521225479897124) (lf 1206988890263601156)) (node (lf 105015105904807) (lf 136352529088632) (lf 105015105904807) (lf 105015105904807)) (node (lf 6510223439) (lf 86865714036766) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696787118) (lf 927851479636181050) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 2080579607) (lf 107212988088350) (lf 8560118009296671146032) (lf 2080579607)) (node (lf 93694038668630720082395158) (lf 100065222328374) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 9150404808059149271080) (lf 5973385289) (lf 5973385289)) (node (lf 66528305946681) (lf 954873080487510088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1351717) (lf 1008895937332641822) (lf 1351717) (lf 1351717)) (node (lf 69823216672815) (lf 756688303235072024) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345441489) (lf 123151745237036) (lf 141302345441489) (lf 141302345441489)) (node (lf 8658083905) (lf 1044939574134595646) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 11208302727) (lf 3227955) (lf 936849882931986444) (lf 11208302727)) (node (lf 95668988559498) (lf 116559171977280) (lf 95668988559498) (lf 95668988559498)) (node (lf 5167996939) (lf 954846692208443416) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129425608) (lf 954863182198292534) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113810124972175) (lf 3539297) (lf 8781478931584518651940) (lf 113810124972175)) (node (lf 1450033) (lf 83572548403224) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 1144001175226941470) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577380159482921549872) (lf 1008922871206674490) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 31337759285257) (lf 123156242235488) (lf 8781695110963702595632) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 9664692282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 1144006672785080360) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360888) (lf 1117004866096398412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88859811120685952352403462) (lf 1008913530189774888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 918817891967926296) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1117002666804314156) (lf 1990885) (lf 1990885)) (node (lf 17249059040) (lf 6494001586253917896712) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 8560081961807954444302) (lf 92918464454791)) (node (lf 11068532859376786292748) (lf 954873085252239432) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827885064449117683724) (lf 9150341752166807830558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 9150485880549023481910) (lf 16040943787) (lf 16040943787))) (node (node (lf 96766755192968) (lf 3506545) (lf 7231952430489609371686) (lf 96766755192968)) (node (lf 97318457376912) (lf 92368640770088) (lf 97318457376912) (lf 97318457376912)) (node (lf 102762974726248130400632852) (lf 9150512888952648220702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 1144024264971190336) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302683) (lf 107212584779800) (lf 9445669815625443835960) (lf 1302683)) (node (lf 16711622839) (lf 1008918476381487180) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 9150593959243499175976) (lf 1826971) (lf 1826971)) (node (lf 14020102025499227619436) (lf 1144037459111149664) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 22542605918217) (lf 136350381572140) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 783709906368053272) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1144030862041055276) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 8560117987306438590472) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 792711602964119564) (lf 1597575)) (node (lf 97318121824421) (lf 900819991971561526) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165191) (lf 900803493190172696) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 918829986595995694) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3457357) (lf 7674728321559367811092) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 1144027568137027662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 8264925058224903012382) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735087) (lf 1116992771468492854) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295408787) (lf 3539325) (lf 8707718980185845383210) (lf 14295408787)) (node (lf 1351829) (lf 139647641436204) (lf 1351829) (lf 1351829)) (node (lf 2023641) (lf 954855485616783400) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 1144050653250650176) (lf 16712130743) (lf 16712130743))) (node (node (lf 6510092313) (lf 819744752982736926) (lf 9445777908613570691140) (lf 6510092313)) (node (lf 35738356211743) (lf 6420178589958019465240) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810637) (lf 918834384642424876) (lf 1810637) (lf 1810637)) (node (lf 9445881521099197104318) (lf 1044928579018317866) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 855777391849848844) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 123151745310778) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906181) (lf 7822338305145354944536) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032805) (lf 927837189072076846) (lf 8121032805) (lf 8121032805))) (node (node (lf 1171471) (lf 3490135) (lf 6567833613938326896676) (lf 1171471)) (node (lf 131404458746027) (lf 711652313672171544) (lf 131404458746027) (lf 131404458746027)) (node (lf 6510223433) (lf 954849988058759198) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 109959484866618) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671562903) (lf 100066498052150) (lf 7231979457584931782704) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 954863186225037366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 918826688061063208) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445145505848) (lf 1117002667073142856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10773348921001831055364) (lf 89620801880094) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015642808479) (lf 756688304577249304) (lf 105015642808479) (lf 105015642808479)) (node (lf 1153045214564942032) (lf 109955995140140) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889590849) (lf 936823494652559368) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208417415) (lf 3408183) (lf 1062953972912341004) (lf 11208417415)) (node (lf 1053937981793255562) (lf 123151745310784) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772278987) (lf 9371954879332323426328) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129196200) (lf 1144014369366425654) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 113811198697611) (lf 3309923) (lf 9003074047650059616292) (lf 113811198697611)) (node (lf 35737416622121) (lf 783713206245113886) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 8265042151815214858270) (lf 696403) (lf 696403)) (node (lf 13577380158383141290032) (lf 1117015860944044090) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 84122774184073) (lf 10939924604) (lf 9003074054247129382960) (lf 84122774184073)) (node (lf 66524816023607) (lf 113259361976384) (lf 66524816023607) (lf 66524816023607)) (node (lf 761939) (lf 8265042157312772997160) (lf 761939) (lf 761939)) (node (lf 9445854496202495295672) (lf 9371900865823608832078) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100616656707719) (lf 13086703660) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 1116976278525018136) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 954875276826345516) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 9445480638052814864392) (lf 3187075) (lf 3187075)))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 7231952417295469838350) (lf 84122371432581)) (node (lf 26941189349391) (lf 109964250021960) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 86865311268894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7822338321638029361206) (lf 1941613) (lf 1941613))) (node (node (lf 114361021636744) (lf 3252619) (lf 8560226090190170095654) (lf 114361021636744)) (node (lf 63225878470707) (lf 918826692624613416) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002018649834406036) (lf 9150539910550412492830) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724918087124272316500) (lf 1117004865827602496) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671579275) (lf 918841536568459288) (lf 8781713129760258621496) (lf 10671579275)) (node (lf 12416524441) (lf 954876380364570702) (lf 12416524441) (lf 12416524441)) (node (lf 2056395) (lf 9372062974519473537064) (lf 2056395) (lf 2056395)) (node (lf 14020102025498824900700) (lf 950373879711924232) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 57727649128487) (lf 139648916504620) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 7527091320773662916632) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 136347764326444) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 8707718961494147710984) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 8707745983091911983112) (lf 90119)) (node (lf 26940786647049) (lf 900827139535339566) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 819738703387082776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 7379517380278345973806) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111941) (lf 3260741) (lf 6494001592850987663380) (lf 110512261111941)) (node (lf 34637904994319) (lf 1008918479804039244) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062970472298815684) (lf 954849988058644510) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307833233612) (lf 8265069186607118663734) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 6789194546121779052586) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 95667175669804) (lf 12282388627) (lf 12282388627)) (node (lf 974937) (lf 9371954882630858309662) (lf 974937) (lf 974937)) (node (lf 16712114389) (lf 1117005965339246656) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080563215) (lf 1116999920173121560) (lf 8707746012778725933118) (lf 2080563215)) (node (lf 34638576115755) (lf 1008922874427998292) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 900815587817930796) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186097745982) (lf 950356287928270862) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1089541) (lf 3162407) (lf 765702099425329164) (lf 1089541)) (node (lf 128104984289447) (lf 107214598537270) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 1116976278525181976) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 95665833639982) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3457359) (lf 9445795896623801139220) (lf 11476787339)) (node (lf 131403519221931) (lf 1144030866671910996) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092016033906830) (lf 7379517371482252951582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485231) (lf 113254932676666) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235077) (lf 3473791) (lf 9003074050948594499626) (lf 117108257235077)) (node (lf 1499191) (lf 927837190414254126) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 8264925063722461151272) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 918844283468480584) (lf 16577781943) (lf 16577781943))) (node (node (lf 319523) (lf 107212987432990) (lf 9445795929609149972560) (lf 319523)) (node (lf 34638576148527) (lf 7526983234382605828120) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 100063880069164) (lf 1843423) (lf 1843423)) (node (lf 8658083965) (lf 1153037514493132842) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1105927) (lf 3522863) (lf 882802288551657484) (lf 1105927)) (node (lf 32438747504683) (lf 139651063988282) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 7822347312344609701912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 1008901982364893230) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 87420906365067) (lf 3318163) (lf 8707655926492527198244) (lf 87420906365067)) (node (lf 131404458745999) (lf 83572547911704) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858284177) (lf 900806791725056030) (lf 114912858284177) (lf 114912858284177)) (node (lf 8657952817) (lf 1117004865827602490) (lf 8657952817) (lf 8657952817))) (node (node (lf 10671546503) (lf 109962102702152) (lf 8560172052492199690288) (lf 10671546503)) (node (lf 100617327796375) (lf 9664200762) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 900812289283194920) (lf 15101272277) (lf 15101272277)) (node (lf 141303956283577) (lf 8265096220299510841420) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368103) (lf 878297596123529256) (lf 1368103) (lf 1368103)) (node (lf 139650796011694) (lf 9150341748868272947224) (lf 139650796011694) (lf 139650796011694)) (node (lf 827459) (lf 136347495432236) (lf 827459) (lf 827459)) (node (lf 8658034753) (lf 7674512142180183867400) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 6493992582353198022670) (lf 40134926082057)) (node (lf 59926403964965) (lf 10939760704) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921925) (lf 6715371534432717832222) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 1008906378532094006) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 6789194543922755797030) (lf 7600770206283894702214)) (node (lf 4362477613) (lf 918821195066474526) (lf 4362477613) (lf 4362477613)) (node (lf 1990867) (lf 7822338308443889827870) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 139646433460282) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822186296669536392) (lf 107212584615960) (lf 8707718987882426777656) (lf 7969822186296669536392)) (node (lf 66524816023593) (lf 139647641436224) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007691) (lf 918826691282436136) (lf 1007691) (lf 1007691)) (node (lf 8389615675) (lf 1144027563506499662) (lf 8389615675) (lf 8389615675))) (node (node (lf 8486322024707362447522) (lf 109962102112300) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412161093) (lf 783709902341521432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 1008919572671741996) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 9445498652451324379144) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 8781587002582412951560) (lf 1106053)) (node (lf 57727112224777) (lf 1116999921649516590) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912811079) (lf 918817891968040984) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 819750798014988334) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 3408201) (lf 9445498659048394145812) (lf 110512261243017)) (node (lf 61026049810471) (lf 1144026466477916236) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 1144001175226777630) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906668748) (lf 8265096208204882935862) (lf 15906668748) (lf 15906668748))) (node (node (lf 1243006692703223812) (lf 3219847) (lf 8707655929791062081578) (lf 1243006692703223812)) (node (lf 1466533) (lf 109960827043884) (lf 1466533) (lf 1466533)) (node (lf 974919) (lf 783718697226567720) (lf 974919) (lf 974919)) (node (lf 8121147507) (lf 1117009263874179136) (lf 8121147507) (lf 8121147507))) (node (node (lf 999903581552459926) (lf 107212585271320) (lf 8707908142365311565886) (lf 999903581552459926)) (node (lf 11585104751532957843482) (lf 1117015862554853472) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369941) (lf 1008901980485435436) (lf 8389369941) (lf 8389369941)) (node (lf 141304358985919) (lf 950352991003951142) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 882795691481792524) (lf 1409392645)) (node (lf 128105521160357) (lf 13086752826) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 7600959361861928157208) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 7822338317239982850094) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820593553129611) (lf 3391829) (lf 7674593222366639472676) (lf 909820593553129611)) (node (lf 105015240155279) (lf 123158389555296) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465229) (lf 9150404802561591132190) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 8322023482) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1745045) (lf 89620399390744) (lf 8560090987698906873904) (lf 1745045)) (node (lf 65424767508531) (lf 95667176308782) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002143725928598) (lf 7527091329569755938856) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621122665) (lf 9371873840927309676616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1368227) (lf 927831144039825438) (lf 9445831971600308535400) (lf 1368227)) (node (lf 69823216705583) (lf 9150296712871999160344) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 112155286781996) (lf 1843297) (lf 1843297)) (node (lf 70927023808609) (lf 1062965522885083192) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3326257) (lf 1098975073886666764) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 112163272884288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9371873814539030609944) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 100059853570102) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96216999387271) (lf 3473761) (lf 7674674287159932289060) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 954846693550620696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 1008893184392560670) (lf 123709085556881) (lf 123709085556881)) (node (lf 8657903665) (lf 1117005965339246650) (lf 8657903665) (lf 8657903665))) (node (node (lf 1253401) (lf 113262785069134) (lf 8707800048277673082928) (lf 1253401)) (node (lf 9076653869361651925142) (lf 116557896908858) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1008898681950699560) (lf 15101272265) (lf 15101272265)) (node (lf 141303956054201) (lf 9150593979034708475980) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88859811120685952419553314) (lf 900812289283219496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592313) (lf 83566776385560) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 927851479636181036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291852512) (lf 7674584199774221926408) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 9740205152083657170950) (lf 3211583) (lf 6789194530728616263694) (lf 9740205152083657170950)) (node (lf 59926672416781) (lf 139651063988288) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 7527028273677414498334) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 7527172402059630149686) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 3441009) (lf 8707655927592038826022) (lf 114908697059465)) (node (lf 97318457376912) (lf 1116979578671136798) (lf 97318457376912) (lf 97318457376912)) (node (lf 64327135043605) (lf 9371864810638310735902) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 1008916274136809536) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3959676955) (lf 89620398686232) (lf 9445615772429915291704) (lf 3959676955)) (node (lf 11511308765289750265880) (lf 109960827469896) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810635) (lf 927833890537193512) (lf 1810635) (lf 1810635)) (node (lf 139654823035114) (lf 1117009264142909524) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 1384489) (lf 116561319460908) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 7822203197156533583896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1008922871206674476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 8781442887394336833544) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 9445777875628221857800) (lf 1138823)) (node (lf 57728185999369) (lf 107214597996598) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 1116976278525132824) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1116988373153038382) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3375437) (lf 8707691946493453205524) (lf 7379454317793297612932)) (node (lf 61027123585063) (lf 1117005970372755534) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 7379481342685233922078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927759) (lf 9150593966940080570422) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876947) (lf 3441021) (lf 8707691958588081111082) (lf 10268876947)) (node (lf 1515669) (lf 123154966773804) (lf 1515669) (lf 1515669)) (node (lf 1777875) (lf 900812289283031080) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 123153624596544) (lf 8523800631) (lf 8523800631))) (node (node (lf 4362330137) (lf 89620801224734) (lf 8560226106682844512324) (lf 4362330137)) (node (lf 35738356244511) (lf 1144050654458658936) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 100059450884140) (lf 1843421) (lf 1843421)) (node (lf 140204578889919) (lf 950363986388828202) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 1062940778772611084) (lf 4630683653)) (node (lf 128104984289417) (lf 116561319460922) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614601) (lf 900803496679899160) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 9371864819434403758126) (lf 15503777959) (lf 15503777959))) (node (node (lf 1207006482449645572) (lf 3359063) (lf 7010528450110397169700) (lf 1207006482449645572)) (node (lf 96218744414351) (lf 1144050657881211000) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 900806791725006878) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712428351662) (lf 954873077803057210) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3691192343) (lf 10939924524) (lf 8707691961886615994416) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 900819990696493110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 819747499480105000) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943320) (lf 9150593976835685220424) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10773096719422698307588) (lf 1008913529518686238) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 69823216672799) (lf 6420223625954293252120) (lf 69823216672799) (lf 69823216672799)) (node (lf 9445746397716005191888) (lf 136347495383084) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023611969) (lf 1153025966802100286) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 1044936275599491084) (lf 13355786375)) (node (lf 128654538793122) (lf 116561319460928) (lf 128654538793122) (lf 128654538793122)) (node (lf 13893214411) (lf 9371900836136794882072) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425576) (lf 1008906378532044854) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113811198713999) (lf 3162467) (lf 8707718976887310499876) (lf 113811198713999)) (node (lf 26941189365801) (lf 1143997877900525592) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322158224) (lf 7527172388865490616350) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577299093589848621104) (lf 1117009263874179130) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 3825410057) (lf 123158389719136) (lf 9003056039848619868208) (lf 3825410057)) (node (lf 1515577) (lf 139647641436218) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 7527172394363048755240) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 9372062994310682837068) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100617059377319) (lf 1116985077504344104) (lf 100617059377319) (lf 100617059377319)) (node (lf 70922862534705) (lf 927825091356885016) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876163) (lf 109959484866604) (lf 1876163) (lf 1876163)) (node (lf 141304291852512) (lf 6789149491433807593480) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 110510650499207) (lf 3440961) (lf 8707655914397899292686) (lf 110510650499207)) (node (lf 1433647) (lf 1008916278633300040) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 756691607138664478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 900819989354315830) (lf 16846250155) (lf 16846250155))) (node (node (lf 114358941237384) (lf 3178869) (lf 8560118003799113007142) (lf 114358941237384)) (node (lf 11879645328) (lf 819747500822282280) (lf 11879645328) (lf 11879645328)) (node (lf 134704470204565) (lf 927828392979054622) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306045013) (lf 927853678659469376) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269907) (lf 900827138058944536) (lf 8707908139066776682552) (lf 1269907)) (node (lf 101717107875993) (lf 1117004867438575692) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728715) (lf 1008898683830009896) (lf 1728715) (lf 1728715)) (node (lf 14020102025499227619420) (lf 1144050653250683000) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 57727112241189) (lf 136352529055788) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 819738698957897752) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1117015860944044076) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 8707691939896383438856) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 828740400519954444) (lf 1204363)) (node (lf 92919941079177) (lf 900827140072210486) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 918817891968090136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 927837185984954414) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3490125) (lf 8707745989688981749780) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 1008922875703066708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297862) (lf 9150368773764572102686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 9372062982216054931510) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876933) (lf 3359103) (lf 9445588743135569625130) (lf 10268876933)) (node (lf 2007205) (lf 819750799357165614) (lf 2007205) (lf 2007205)) (node (lf 1777815) (lf 1008898681950535720) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 139646433460288) (lf 17114783987) (lf 17114783987))) (node (node (lf 158333969612824) (lf 878301993499017246) (lf 9445795923012080205892) (lf 158333969612824)) (node (lf 69823350956087) (lf 6715326495137909162008) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 927841584031383596) (lf 794719) (lf 794719)) (node (lf 9445881518900173848766) (lf 1044951123436044330) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 1062942977795899404) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 123158389325882) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 8265060162915189489688) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 8265096203806836424750) (lf 8121032777) (lf 8121032777))) (node (node (lf 43432789794827) (lf 3359067) (lf 6789194542823244169252) (lf 43432789794827)) (node (lf 131403384971407) (lf 83572547747864) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858317001) (lf 1008893184392511518) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449976881) (lf 1144024264971190330) (lf 7449976881) (lf 7449976881))) (node (node (lf 10268893319) (lf 107214598701110) (lf 8560145030894435418160) (lf 10268893319)) (node (lf 105015777091763) (lf 1008906381753581622) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288921) (lf 954855485616898088) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955257345633878072) (lf 1144024264971616328) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10773348923200854310916) (lf 107212987924510) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551833775) (lf 7379454317788934766616) (lf 140200551833775) (lf 140200551833775)) (node (lf 1153045214564909264) (lf 112155286831148) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 8658067553) (lf 1062924286097981448) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 1153025966801928204) (lf 13356032135)) (node (lf 26941055131685) (lf 123158389325888) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 1116976278794076184) (lf 13893197963) (lf 13893197963)) (node (lf 1117020815994978472) (lf 900819985864589366) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 96217938911367) (lf 3342691) (lf 9445831934216913190948) (lf 96217938911367)) (node (lf 3288719401) (lf 819742003264143390) (lf 3288719401) (lf 3288719401)) (node (lf 942163) (lf 9150485867354883948574) (lf 942163) (lf 942163)) (node (lf 1990771) (lf 123153624596538) (lf 1990771) (lf 1990771))) (node (node (lf 101715094462601) (lf 13087408252) (lf 9445795912016963928112) (lf 101715094462601)) (node (lf 31339772715033) (lf 116557896908864) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 9150485872852442087464) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 9150593980134220103758) (lf 2056315) (lf 2056315))) (node (node (lf 127005875314855) (lf 4295327779) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 83571205570584) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1008918473160097836) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 6494019600652427411464) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 8707691943194918322190) (lf 92918464454789)) (node (lf 61026184060971) (lf 927853686511222860) (lf 61026184060971) (lf 61026184060971)) (node (lf 990906280989769924) (lf 86865713922078) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389501005) (lf 8265060179407863906358) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 3375481) (lf 8707800042780114944038) (lf 3422724115)) (node (lf 11289668611578869858322) (lf 954855489643642920) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9002984002601856041108) (lf 954849990743326750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781798484) (lf 112158508154944) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269909) (lf 927848735823216664) (lf 9003074058645175894072) (lf 1269909)) (node (lf 16711622825) (lf 1008919575893114958) (lf 16711622825) (lf 16711622825)) (node (lf 1663131) (lf 1144006672785571880) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 1004417075240370184) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174537) (lf 139651063988268) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 7600878297068635340824) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1144050653250650156) (lf 7852564549) (lf 7852564549)) (node (lf 3211535) (lf 8781505937789120135176) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 9445615746041636225032) (lf 155655)) (node (lf 57727649128485) (lf 918841538044854318) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 9371765728147973521432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 7527091332868290822190) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001391241) (lf 3293509) (lf 6494019607249497178132) (lf 92919001391241)) (node (lf 61027123601455) (lf 1117004870861127756) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 1008893184392396830) (lf 1695823) (lf 1695823)) (node (lf 15906717924) (lf 9150512902146787754038) (lf 15906717924) (lf 15906717924))) (node (node (lf 1220629) (lf 3506553) (lf 7010555475006696325162) (lf 1220629)) (node (lf 16308953267) (lf 100065222246444) (lf 16308953267) (lf 16308953267)) (node (lf 729111) (lf 1116979577328959518) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 113258019799104) (lf 16443547861) (lf 16443547861))) (node (node (lf 4228112399) (lf 83571205496856) (lf 8781532989073698357310) (lf 4228112399)) (node (lf 11584834533905444192282) (lf 1117009265485086804) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321741) (lf 918829986595848236) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711701987074490430) (lf 950352989795991572) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 872488965) (lf 3211559) (lf 792723697592205324) (lf 872488965)) (node (lf 128104447402121) (lf 1144014371850010678) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 83571205734424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1144009971319963694) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3490127) (lf 9445804903823055896596) (lf 13624270987)) (node (lf 105015240155303) (lf 1117015863829921888) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 7527091324072197799966) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 116553870213178) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295441557) (lf 3506559) (lf 9445795908718429044778) (lf 14295441557)) (node (lf 34638441930803) (lf 954858788178526254) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 9150368779262130241576) (lf 2023623) (lf 2023623)) (node (lf 9372063017957968363702) (lf 9371864833728054919240) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 352291) (lf 900809546275553310) (lf 9445804936808404729936) (lf 352291)) (node (lf 34638576148511) (lf 7600770210677578252312) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 1144014369366392876) (lf 1827023) (lf 1827023)) (node (lf 70927023841377) (lf 1071972721602969648) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1044931877552914444) (lf 1006706695)) (node (lf 58827831877675) (lf 109962102112320) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560262138234951729288) (lf 8265069170114444247064) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 9371954891426951331886) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96216999387275) (lf 3375457) (lf 9002803831672416895012) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 900803498022076440) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573265) (lf 918821190502973470) (lf 123709085573265) (lf 123709085573265)) (node (lf 8657936489) (lf 112158508154938) (lf 8657936489) (lf 8657936489))) (node (node (lf 12282224791) (lf 109964250185800) (lf 8707746005082144538672) (lf 12282224791)) (node (lf 135801968418983) (lf 109960827043898) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368585) (lf 918826688061112360) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238713) (lf 9150539935839179931724) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 92369916002344) (lf 30239724216359) (lf 30239724216359)) (node (lf 139650796011678) (lf 756688308603781144) (lf 139650796011678) (lf 139650796011678)) (node (lf 876647) (lf 8322023468) (lf 876647) (lf 876647)) (node (lf 70926620958785) (lf 8707529810309797806088) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9740061028098481635332) (lf 3473723) (lf 6494001589552452780046) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 8322048064) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 756691602709479454) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1116992771199598646) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842263877932630150) (lf 3342703) (lf 7010555472807673069606) (lf 7600842263877932630150)) (node (lf 4362477609) (lf 927828394321231902) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 8265060166213724373022) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 918844280247222336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850667656) (lf 783715955561054232) (lf 9445588750832151019576) (lf 972878684850667656)) (node (lf 66524816023577) (lf 954873081829687368) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007643) (lf 9371864816135868874792) (lf 1007643) (lf 1007643)) (node (lf 8523833403) (lf 9150593983432754987092) (lf 8523833403) (lf 8523833403))) (node (node (lf 8486285992611741450374) (lf 109964249595948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530505183301) (lf 7379481339386699038744) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990851) (lf 1117005965339246636) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7674638242969750470664) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 9002947931467330224136) (lf 1138821)) (node (lf 31339370061833) (lf 95668451377198) (lf 31339370061833) (lf 31339370061833)) (node (lf 4899528711) (lf 927825091356999704) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 95661807058990) (lf 15906676901) (lf 15906676901))) (node (node (lf 6198790635083801870468) (lf 3424585) (lf 8560081965106489327636) (lf 6198790635083801870468)) (node (lf 34637770743823) (lf 1144026468625399884) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 6715398556030482104350) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 9150539923744552026166) (lf 1957999) (lf 1957999))) (node (node (lf 10182981044251920580612) (lf 3375485) (lf 9002803834970951778346) (lf 10182981044251920580612)) (node (lf 1466517) (lf 112159850332204) (lf 1466517) (lf 1466517)) (node (lf 581655) (lf 819747494782402600) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 116556554731584) (lf 8523817079) (lf 8523817079))) (node (node (lf 999903581552459918) (lf 1144021517937393688) (lf 9445777905315035807806) (lf 999903581552459918)) (node (lf 1564735) (lf 123154967003232) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1116988373152940076) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 950356289807319082) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 1062939679260966924) (lf 2483134469)) (node (lf 128104447385737) (lf 109964249595962) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 7822320290746845429784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 8265060175009817395246) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674763) (lf 3424597) (lf 8560036937906308562980) (lf 42334217674763)) (node (lf 131404458762415) (lf 1144037461594194016) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412361) (lf 819742001921966110) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 139646432968762) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408773) (lf 83572547936280) (lf 8707664940288851722288) (lf 14295408773)) (node (lf 34638441930791) (lf 1144009972528431150) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7822239234749645635624) (lf 1777753) (lf 1777753)) (node (lf 70926621122617) (lf 8265096218100487585864) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1400995) (lf 927848736225869854) (lf 9445831973799331790956) (lf 1400995)) (node (lf 69823216705567) (lf 711652312329994264) (lf 69823216705567) (lf 69823216705567)) (node (lf 106390194929471084095537232) (lf 113254932627500) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023808577) (lf 1153037515432656952) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 1153018270220419084) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 113260637044800) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302231115) (lf 8265096191712208519192) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 900819985864540214) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113809185431687) (lf 3490145) (lf 8560118002699601379364) (lf 113809185431687)) (node (lf 8781505959783715618958) (lf 1008889889079164952) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085524113) (lf 1116979577060065310) (lf 123709085524113) (lf 123709085524113)) (node (lf 7047094321) (lf 113258019799098) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677893641) (lf 116559172468820) (lf 8781587024572645507120) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 123154966773818) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1116985074618204200) (lf 16711950553) (lf 16711950553)) (node (lf 136904835801273) (lf 1008918475039309900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811084653856798556166) (lf 918841537642201128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 70922862583865) (lf 83567179038744) (lf 70922862583865) (lf 70922862583865)) (node (lf 1892581) (lf 954873077803057196) (lf 1892581) (lf 1892581)) (node (lf 17249059064) (lf 8560027915313891016712) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 9740205152083657170948) (lf 3350935) (lf 7010555459613533536270) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7822176178857304195102) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 7600959378354602573878) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559503) (lf 3457393) (lf 8781442903887011250214) (lf 114910844559503)) (node (lf 11879694504) (lf 86871083286558) (lf 11879694504) (lf 11879694504)) (node (lf 102762974726248130400632900) (lf 7822347315643144585246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 1117002666804314176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3959644179) (lf 107212584730648) (lf 8560226100085774745656) (lf 3959644179)) (node (lf 12416639145) (lf 1144024266179592264) (lf 12416639145) (lf 12416639145)) (node (lf 2056413) (lf 8265096200508301541416) (lf 2056413) (lf 2056413)) (node (lf 70926889558125) (lf 1117015861212676192) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 26940786663461) (lf 123156241842220) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 8264925054926368129048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1117009263874179116) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 7674647250169005228040) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 9003074032256896827400) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 100066497396790) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13490512007) (lf 83571205685272) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 95665833590830) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399558) (lf 3391821) (lf 8707718968091217477652) (lf 7379454317793767399558)) (node (lf 61026049777679) (lf 113260637421646) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 7527055295275178770462) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 1008906380411404342) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268876947) (lf 3473789) (lf 9002839863767970807850) (lf 10268876947)) (node (lf 2007225) (lf 136349106503724) (lf 2007225) (lf 2007225)) (node (lf 1827033) (lf 918826688060948520) (lf 1827033) (lf 1827033)) (node (lf 7986798647) (lf 1144037459110920256) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509813785) (lf 107212987269150) (lf 8707800059272789360708) (lf 6509813785)) (node (lf 69823350956091) (lf 139647641436284) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 100059853537324) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 950367284923760682) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3260715) (lf 792726996127137804) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 123151745237027) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 9371846792941266337816) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 7822347324439237607470) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 8707628904894762926116) (lf 9887797121270128132100)) (node (lf 131403384971431) (lf 139648916504700) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448841) (lf 918821190502924318) (lf 5436448841) (lf 5436448841)) (node (lf 7449976937) (lf 1008916274136809530) (lf 7449976937) (lf 7449976937))) (node (node (lf 3691241495) (lf 13087408172) (lf 8781478938181588418608) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 918834389206007862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 92363272175656) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950943288) (lf 1008916276016054344) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10773348923201055662114) (lf 1116982328389730334) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 69823216607263) (lf 6715371531134182948888) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976714764496) (lf 8321974316) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8658067577) (lf 1071984262045827155) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 1062950674377408524) (lf 11208351879)) (node (lf 1053937981793255562) (lf 123151745286179) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772262603) (lf 9150593950447406153752) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 1116992771199549494) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 3228003) (lf 9445588739837034741796) (lf 96217938911371)) (node (lf 35737416622125) (lf 756691608480841758) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229187940496) (lf 7600959365160463040542) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577380159482921353264) (lf 116556554731578) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 5973155865) (lf 136350381768824) (lf 9445777897618454413360) (lf 5973155865)) (node (lf 35737953558569) (lf 109960827043904) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711884953) (lf 7600959370658021179432) (lf 16711884953) (lf 16711884953)) (node (lf 9187586568371679461560) (lf 1144026463994871884) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 96218610196615) (lf 1116999921246863400) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806492703664705568816) (lf 954846689523761176) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876131) (lf 1144024264971190316) (lf 1876131) (lf 1876131)) (node (lf 17249009888) (lf 7674593206973476683784) (lf 17249009888) (lf 17249009888)))) (node (node (node (lf 92919001325703) (lf 3473729) (lf 8781442890692871716878) (lf 92919001325703)) (node (lf 26941189349415) (lf 1008916280780783688) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 783713199668428830) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 9371846809433940754486) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845489248256136) (lf 3277173) (lf 8707691956389057855526) (lf 936845489248256136)) (node (lf 1466419) (lf 92368640933928) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 9371873817837565493278) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300565) (lf 954875276826345536) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269899) (lf 918817891967852568) (lf 9003056044246666379320) (lf 1269899)) (node (lf 136901614297257) (lf 112159850725452) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056403) (lf 9371954888128416448552) (lf 2056403) (lf 2056403)) (node (lf 14020102025499227553884) (lf 116009886015530) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 31339370061863) (lf 10939760684) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713432342661) (lf 819738699360550936) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 123153624596524) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 9445561702846107680776) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597579) (lf 3260709) (lf 738671705165299724) (lf 1597579)) (node (lf 128104447402149) (lf 927848737836482614) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 927825091357048856) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 954858784151830574) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 3359055) (lf 8707800032884510294036) (lf 2885787659)) (node (lf 97318524510375) (lf 1008922877850550356) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 783713204902936606) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 1144014369366966326) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253525) (lf 3383707) (lf 8707746001783609655338) (lf 1253525)) (node (lf 2007189) (lf 95667175768110) (lf 2007189) (lf 2007189)) (node (lf 1728711) (lf 1116985074618040360) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 7600977402648716738632) (lf 16577880247) (lf 16577880247))) (node (node (lf 158336117096472) (lf 89620801339422) (lf 8781695128555888640080) (lf 158336117096472)) (node (lf 35738356146207) (lf 711652307900809240) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 954863182198259756) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 1062965521945559082) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 801737494051029004) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 136352529055802) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 9150503878454858579992) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032745) (lf 954858786836348974) (lf 8121032745) (lf 8121032745))) (node (node (lf 43432789794823) (lf 3391835) (lf 7010555471708161441828) (lf 43432789794823)) (node (lf 105015105872015) (lf 783709907710230552) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573325) (lf 1116979577060016158) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449944145) (lf 927853678659469370) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282175639) (lf 13087408186) (lf 8707718983484380266544) (lf 12282175639)) (node (lf 135802505339063) (lf 1116992772810670134) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901705) (lf 1008898681950650408) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300009) (lf 7822347340931912024140) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11342749829) (lf 1144021518340046878) (lf 11342749829) (lf 11342749829)) (node (lf 140200551833759) (lf 7527028270378879615000) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 113254932676652) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 6493893499862860808200) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7305658333200028598407) (lf 3227961) (lf 1071986461069115404) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 136350381572160) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 9372062965723380514840) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 918834384642506806) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955783) (lf 3211625) (lf 6494019617145101828134) (lf 113810124955783)) (node (lf 4362477615) (lf 86871082745886) (lf 4362477615) (lf 4362477615)) (node (lf 679955) (lf 900806795214782494) (lf 679955) (lf 679955)) (node (lf 7852679219) (lf 1144037459110920250) (lf 7852679219) (lf 7852679219))) (node (node (lf 828746454143238280) (lf 139651064135806) (lf 9445804919216218685488) (lf 828746454143238280)) (node (lf 66524279136297) (lf 123154966773824) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007709) (lf 7822338313941447966760) (lf 1007709) (lf 1007709)) (node (lf 8523849851) (lf 1008919574550937678) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005875364007) (lf 10939269164) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 1143997876691894296) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1117004865827602476) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 6789167505832317108232) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499205) (lf 3178821) (lf 8560226076996030562318) (lf 110510650499205)) (node (lf 34637904994343) (lf 954875282128011340) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697860) (lf 900806791724892190) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389500973) (lf 9150503894947532996662) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422740499) (lf 3408249) (lf 9445669805729839185958) (lf 3422740499)) (node (lf 11289920815357227327522) (lf 1008898685172187176) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9003002017000365523092) (lf 9371900839435329765406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114419) (lf 1144026463994478656) (lf 16712114419) (lf 16712114419))) (node (node (lf 1810581) (lf 954870333587488792) (lf 9445795916415010439224) (lf 1810581)) (node (lf 16711622809) (lf 1117005966950203470) (lf 16711622809) (lf 16711622809)) (node (lf 2056347) (lf 819750793317302316) (lf 2056347) (lf 2056347)) (node (lf 70927023726655) (lf 1062965519663857672) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 57728185999399) (lf 819750800632234030) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 7822239225953552613400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 139646433460268) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 9445588724443871952904) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p36457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209c0e681cb0c42012c8068fc105764802423c3131fe20bf47f387db07963fe40d582b304aa19b491a47db8c1e0bf43ed80a501ee2c2a3edc7db1ff20bf442382bb246646c2423c1ab04a51f6e1898ff10d1207b417e8fe70356211c3ed882523fe3f5c0d2827f065e23dc0e681cb0c42012c90151ffa46e02948ff52378d12087c80482fd1fce06ac36586c12016403433682b704ad47fe344821f2012183c17e8fe71f8203dc1428b05056e47fa423c847246e0bf40d59233236219cc12c52378c1e1a240f682fd1fce02947e0828505d148d633991b0a4671a240e09210a463189c402522d834a0ca417f48f984ea23dc0258ff911f2073a90fc8251216211c17451ff8d824032800c7dd001523d60d28275039a073c198804b1ff20ae47e0460f85fa3f9c30788f491f3188415d900c91ef09d40d2832f039a072c310804b201a0af47e048f585fa3f9c47b8fbb05fa3f9c12f921e8d130bf47f381ab0d1223e40e18fbb04be23d47f048f98d120bf47f3860f8c1e23de805826d1f75213e485884e91bb1e4c1e241118dfa04443f4c7e911f11cfe31681e90caa016c02e87490e7e14b2203c3dd080d21fe02e852c900b1e4c35747e591ca23da344c3131fe20c347f7831b1f8a0c748078fbb005a481c80083d90bfa13b43f283f108c62014237900b0c1e1a22402cfbb240e400418e900f06363f1401684ed061a3fbc1898ff101fa0bf40d58fe111ba47fc30781c3001a20143ed87ff0221201604f831b1f8a0c347f780fd063a403c36f81a906263fc417e8fe7035620c44278805049a0c04916866306523fe48068fd70c620b040f347e581fa1b7c0d4887f110a1f6c3f2884f100623dc9188300a3ff40047dd8fe7201611fc2378d1723fe361c8d881f705863f5a918c6fb06c2043a917c05703cd48a64868848a43709d417e8fe703560a0c140920291bb3f8417e8fe704ee09ec46e80571f8123767f082fd1fce06ac13a827704fa079c318900c902f242c41247eb8fc620a2317c5cd0fd6237224dc8e5102d01661ef8059093618bc20e52178cc2092a334c6690cd61602907c14906a123d67dd800f05fa3f9c0d5826d242e402a402c09f04be09222fac827121a20ca17ec31b1f8a0c4c7f881ab241e086c9039001246220147fc82a705fa070c00681e703c618b4192834320123fbc2fa80fd063a403c27687310dbe48a41804805a41e48c4919880485fb0c6c7e28613201e483c10d92070c12111490d83131fe2402439885ef0b9e48bc7f09231200200d41ec81ab03ca079c02280571f82028417e922d1ff20d0c7f780fd0dbe002c37d88f50fb10bf6192831b1f8a184c807920f0436481c304844524360c4c7f890090e6217bc91888051ff20d0c17e522f843606ac9175231843606ac0d39230a467086c0d5922d24633f84917c29f2456094c2e8800f038548b61c29214a4570a7c12a42fd9fde1b7c17e92298df6213c47ac90b11e920161898ff1100a0c9c90a48058636483c10d920720020c74189830d1f8a403c27680351fde03f417e884f0fb61ffc402520fa41e489e18e900e85fb03f417e5225813e093c32f86610d0e402a910c28924423f82911c7e510a9488613a82950526480a42ec84f1216217290fd2111fc148761ee80410c2a100a90dc4e909da400490cc3dd0082185420252178cda0962907d20f1fad20168d9810e8fd31fa4402520fa41e48561868feea427242c41852118cda1a1a344c66d0d11483e0d2831b1f8a0c4c7f880fd0dbe0ca4180884f0fb621fc47a920f240e40041ec85fd006a13b437d83ef0e521cc420f865b2011483e1898ff10652069436f831b1f8a03f4180884f0fb621740f6822b20121cc48d9836ca41b209c4868850890b001c180447f890a15b423f520b8a8e48262cc84fa91071fe447d8882a40f06ac02086150385481647d881c8cef17ec01981bc815719dc0558258a4073f048069201814a1ad28ffc2d301ee2c3a346c5910a8a16da345c68b0ba21a328fec1a700960a2c0e7480f923e203a8fdc61107fd47e62be847c976f0d941ad8367176d47de1af836917ed47d60c38ad8a3e72b1c5ab819515c547c668f86411ba5040e0d891d70046040c0c051ef815616028f6c0a50cda096a3f7c901120621d232ec65d18d618fc66e47ed920a241c3f687ef11222034216850f02b147ae27084fb09f21ba41f1873d085e47a648291e791e2224213bcfd71fce09dc7f051e58b4a153426785b6a3c72e8c31e8baca3c3032c8ed465d8c8218f4639465b8cba173c32d51df8b4a13842a2852c9f9f07ec0f78fcea3bb169425f8455093d476e0b9818a8877169c8e14431887610c429646718cde1ab2225c17b004511162258519088919be338866f0b0147662aa8164a3af05d40bb8022a3ab15540b351d39192474648988aca39f05ec05651cd922623228e5c45d094947260d581ad04791e562d4852d0f2a16028e3c699124e123c453c7ef114d47162d3841308aa12f424f51c38826128a2dac5a50992164c2da46b58ce6096a359c6b50bb21aca0b4c3790aae059a0afc1690a3a057a8e0c0a904b146fe3028652a37b150c1b08738a3772d845c691b983322bb28dad1b5199e3c4c0cb8c24a36b46d4680819518ad46de0b9818ca36b066c0cc8baca3673f140a88ff0a363403480586bd1fcd) (ReplayFast.packedGroup 6 0x7bc7eb41b7803a08b47e681a3036e23ec41a83451fce07bc7eb82c1057e493a0dcc22d1f9a068c12d41b7836e20740dc425b863219dc7e241b9845a3f340d19258836f00741168fcd0bfe403c0db8fe7040602e20dbc01d045a3f341538fd703e202e618b8ff0803b08b47e681a3003a3f5c15382b305820afc7f38fe1201a3f0412e8291106a23ec40e85c0813f068c40e8829037200040e5401d813e00747f0822d1f9a17040db88191f82242c162828d2019027e00e8fe1045a19ac7e6401d802e3fbc1168fcd05420aec7f3900d0c4223d4412890b10321f7c2e04017845a3f340d1830b1fe2005c7f382030796027c40c890b104a00747eb825b01723fe413c8fe1057223e47e0427981723fe412d801d1fae0f2c04f881912160c2c7f8822d1f9a005c7f38203051a06dc24242778aa61d5212dc30b1fe208b47e680171fce080c00e82370796096c13b8d0c84b7096c3978fc084b700747eb83cb013e2064485882506163fc41168fcd002e3f9c10181a3050206dc0258fe1039e0a1c310861d1ff240348048673246240447dd83d504f100761e5809f1032242c41880171fce0c2c0d8822d1f9a068c7be80b91ff20d0c13d91ed04fa0074147825b1f823f840508291049a40343308631201607ac0f2805d04821ac4301849f08aa1a128f6c0b91ff20f2c04f8819121620c41168fcd03460acc16082bf249e3f82147c057051e09040f143cb802e211c7f340b986163fc400b8fe7079602e413a8fbb04f30c2c7f8822d1f9a005c7f3820323d902e600b8fe7050e3f8413c830b1fe20f2c1168fcd04ba080c05c428786163fc400b8fe7079608b47e68203050e3eec8f6c26901711cbe00b81b1014a47b435a91b08dc748a440d4287802e3f9c0d88287050a480a218c32f0c424912147c62d24b902e604f881b121a2124174409f86163fc41168fcd002e3f9c10185c0802f0c3c1168fcd1f7600bc0d18fc5002e402c13786771032207448588fb104a1fe43714017802e08b47e68fbb005e0a3c0d8809f08623f8492f868b04c6207423188fb0ff202e2218c2a10cda09521a2c2af24360d1200ec1b100390d161168fcd034609d4156824d01423f02147c01706163fc41168fcd03e2082c7eb872f2011005e7fc8017051e07b42189009061e08b47e685f7068a2064485881d11f61fe4412822d1f9a3f140198fbb0dc748e41858ff1036223dc129809b016510c600b822d1f9a3fe4147830b047a06c492a900b08623f84335c2631f7510c6336922a868b08b47e681a3244e06ea147c1ed06163fc40d882251fae0cbc91081b1051e49841168fcd034607340e58621009640347e082b11f76098c1378fe123da402a147c1b1045a3f340d1925f1032242c4128831039a072c2e38621000a012c126900d1f823f841529200802f3fe4929830b1fe208b47e681f11fae082c804862d002e06c47bd8f7d051e402c92d86030cae154c18887550e7e0d14343868b086219ac1a3c59b08f9005e0d886e3068e005c0f45253a4a63fe41858ff1079a0c3c8d98bbaa4c32094485881924bf08b47e681a306220c3c8078fc50bfe00cc0dd525d80ae07aa92dc60324af18b41128654851f08b47e685fb06163fc40d881a303da07c47eb862d24823f0492a92571fc21984050828f049a20d447d881d24b3489c0de5257853e094c00a81e6a4ab08b47e6826f1f75494e185830f02bd1cbe0d883430c5a089415381e48df31cbc37c428d8cc60a32928c7290f9d493e8068fc10523198c14880a104994906154862d044a48ba2e0c22d1f9a068c92741b780960a2c0d185c1039e16fc2e381b724821f8a2e0c1a3104a209c485890d103220cc0db85c10fc5493e91981b4a49b1ef461347e381420a2c126428d851a18843f1524b9006239440f52498b2213ea923c5530ca21d5a922c1a303e20a540e648f7845a3f3414f82a11fae3fe40f888f6a487171c0e95241a4262062443c8c5110d027e04d809f013a3f847e0866d0546095a91fc6030d0948f640b8818a477068c0de4221844207a291ccfe1013e02ca20bc417004548de41a88fb103a06f291ac0a104911f6e41a88fb103a06da13ec1b10bb217840f58017802e0c2213dc1b104ea09ec00ec015003a07ac2ed830884f709d40d8827d03d6005c02b83091f82178413d87da84fb09d42ec863104b6403413e8fe0a46708b47e69227805e3eea90fc09d0165211e1168fcd0fbf09a47dd42498346097412447db84b63f823adc5470a591d4e7f887470ca91a2602e81e885fb1d4c28d875a845b1a240e082fd1fce08b410f90090d821b2c806900b0cce1a1a116c3130fb60bf413b8fd71fc2069c34481ed1fe208b41868fef0652073441387df10a21f6c7f081a706363f1407e83010dbe489a3f1c1a7104a20c40e78005049908b62e4868905fa1f6c13b8fd71fc2069c0f687e3061a0c6c7f78fc5045a03f40028846a42b487c0e547e39fae3fc419492148c1f17843434485a01a0b147e0422d8fb60bf413b8fd71fc2069c307868903da171c2e4861d049a40244198835045a1f7c3f18ff1104e214c19484850395486e331900ca3ff17843574847860248340e547d98fb2002a3edc68903da0bf47f381ab06263fc43ed83cb1ff20c6c18e830d1f8a403c7f780fd0dbe06a44238fd724360ca418088510fbe)) (q (ReplayFast.packedGroup 6 0x16ac8f091db018a04541bf8162822b047408a802284430b442d285950a9e16dc2dc87cb1a42348c110838f073a0e8c6878c63028e46da110c7cb1a46088448c88d11166244448989210b42136c14780b90a0a346427784c3097e34541f28d1685a3163469042c18b2a16e215bc91312210ad6457877512062452152c42f054722b414fc91311190a4648188ae851f16843af87a904421e0c146c91112262482140c13b02c509f6313879684f74734488425b827e058a127c8d11025092e46788d1120d092648f8870845b04fc391834c84431ea40e9c75f0ee906f62d2868c83771c640dcc7050a921d520dbc5470b3213e207bc59707e613e205cc7a10f96348469186990ebe1e1205bc6350c6614b2050c7230f31027e0d686350d1100262f285d900a6079a001c22d1f9a00247f387df00050076468880c800700247f3801d1ff20f440014017909e2062001c0b700123f9c00e8ff904ea005c7f7822d1f9a068c07b8ff100063f0404f8fd705860ad48068fe10cc6092c419890d10920ba40f682070d8a46c480480b92021027e19881ef05d2212c47d825b013d000e0048fe7003a3fe413a80171fde08b47e681a300063f5c19881ef00964852001c0f71fe2028480881b711f6000a0dbc0f71fe2028480880b700123f9c13a822d1f9a20d4425923505d23f840f68207056e40248d880b98c5a1d2c3018654800702dc0048fe7002e3fbc1168fcd0346207442985c1040e402431680030e9617040f680b881ef00247f38275045a3f3410182e90dc61702050c0b700123f9c13a80171fde08b47e681a30d8a403415b8fe10142092441a883311f6243440e8853109203dc001d00f0bfe1b7c0de8003060503de0048fe704ea08b47e682e903da07bc10386c51fae402480686310e8e02e63028654816f00747fc80171fde0e147f080b9056e0ad400480f71fce08b47e68fbb04d202dc0f682031fe2081c804862d23623f047fc80171fde0e147f081af1efa19b48e08259002a07a41a0819323e902de0048fe71f7608b47e682690b8200247f3801d1ff2005c7f783851fc202e415a8fc11f7602741168fcd005e09a415b900d103a23ec3fc80b723621b04231866d247e402205cc01d1ff2005c7f783851fc200247f38275045a3f340d18fd7066207bc05c8fc1057a403431081cd104a242c40c8fbb045a3f340f782690b8102e60048fe7045a3f347eb81ef002e3fbc00e8ff9066209d40d1804b039620944858819108e1702004c01d1ff209d400b8fef045a3f340d180b9201e17fc36f8009070a3f84151829f054a3f047eb900d00960cc431081d3104a209c485890d10322144180800301fa06ec7e281f1062a3fc2004c0171fde02e480786df045a3f342ff801d1ff209d40d18f7b1efa09ec7f081b71fae06b415582a9037240347e080a1049e20d447d881d10a6235c17f8303064a0c9c00180091fe206f42e682650c32186c80582212012496c02e805b0e821d3c29641b784f63f8400b8fef0172403c36f822d1f9a00747fc827503460cc417f885511ca20ac41b827d1f820ac480686630c4206da13ec0a10096490c127427b802e3fbc05c900f0dbe08b47e6801d1ff209d40d182a3053e0a947e08fd7201a0cc4025862105fe48340e940b9845a3f3413e80b90bde17ec805921104fa02e400e8ff9002e3fbc1168fcd1fc20e1413d8fc105523f5c1408331106a23ec12d4281803a3fe400b8fef070a08b47e6827d04ea068c335824a84b7170c0d1825a84f700747fc80171fde3f841c28281201a08b47e6827d017217dc80485fb201609d40d180bb01420b44127925b106a20cc3a3874311f624347f89011105221b43bf827a850309f405c85bf003a3fe413a80171fde08b47e681a3054a0aac1588fe11fae3f041c28331009602840e985f5049d09f632f85c70502403413e900b050f182c3434281802e3fbc00e8ff903723f5c19885c70b96197c13a822d1f9a068c3318fe1035e0a8c9198fc10096074c413890d0fba096404d800b01fa0c7c7e241b9853e0aac90d8fe0817300747fc8275002e3fbc1168fcd034602e41408331064e3f5c7f8829f05560aa47f0900d1f820e1430d80a12012093c3a3883524b623ec805881d04ca06e2140c619003a3fe413a80171fde08b47e681a30502403415282ab05623f847eb8fc1070a187402580a12012093c302883511f620a40e581ed03e21d4a140c5c9003a3fe413a80171fde08b47e681a30c423f5c14f82a91fc23f041c280a1049e20d447d825b90a60bfa05cc25b201609f405c900c84fb00747fc8275002e3fbc1168fcd03460a9415582b11fc23f5c7e0827d0662012c41a87eb03a502e612d900b003a3fe413a80171fde08b47e680b9121a206c419827d1fc20a7c7eb83171fe23eec137822d1f9a07c42e0427d83460e14132921684f700747fc8275002e3fbc19388f7079e3f841c283b88173096c80580b90d72404205cc827003a3fe41168fcd017240243028743062e3fc421892571fad02e6413825b201602e400e8ff904ea005c7f7822d1f9a068c47b820b1fc20e1413287db242d09e60d181ba84b7182c919801d1ff209d400b8fef045a3f340d186870cda3f841c28fbb04c648dc91241b783a60014127401d845a3f3400e8fe10cd606da00ec01d045a3f3415082b31fce) (q (ReplayFast.packedGroup 6 0x36f46e08dc5013218fc4f18dbb0cb60f948d491fb233148ae29d87b9245548ce1af87130e7148c61a58774a457346c3ba522991fe1cd2579c37115e5489e3f783d6a44b09241eb522190ea486e481888ea42f06cc0838322a42b04ec0448160a42312a46ee520d8e7623f4905c91f0b4224743c1485391f6214a904c7670b420ea438a87828c331b44247867b0c311a362d58413098a1a32901c2dd1b0548061af91ed8e261cea877c5ab13be02640c6818b077e0f043c980cb01a6365c6c182ef03c636fc16e869d038e43ba8f0c0d31b7d02862d583bf0141473622784ab0a76167432183e50816109c24891c7913e222a8e1c5ab01c2470a278c4db09e146c62d285b8a29f23a436c500d855e0bba7fcc40b08593fc66df91dd1b793fbe36d89011fcf240c4764fe18e321d527ebc6991b7d3f366de83e51b813f0625c84bb096636f46dd91c51b7d1f9e00588c50fcd3eee38587130a5a04fc6cb4f7d8a520582405d1e7101522ce46888b29ef716942a885b8913f247c44f45078a0e141419d44f789c213da07bc4e101ed23be47888ee9a4714742958754908b21f44224d21838e0cea68fc925108723c4421422d86e208b268ec6b70d7e462a68dc73906970d2c4884d19856e21ca689cd150e71343608c812900451b8e09786e298c714a4293834c976711542c0484b89c21664096884a8697244c47f4349869214ac1a547478e8e1cd2579c121027e270e2a581629383136c37984f2906715443f5c13f06e21faa3a7c08923a9026604c8c630e9e2ecc0ca8d128e9f20cc68e8d0d0aa21d3c09f89c113862bcc08f816100f601c468bd1d7030134568e888fe906702644198c629a2301ec03880229a1f1d9415a4d0d8132318c2ca8d1d1067066468940998e9e026468f85ab02e6051c0c68d13071e0efc6888d230b421c3c3d787670f06247448f88fd106634742ca8d0d1766150c1b38af30e76479431e8d149a1b20cc68e85950b561d3c0a389c1138615442db8af311f316ac0b9818b07720314076811502c123de387828e91eb1384905485b866e0e2c42d88659226219246bc4db07ca13ba45ac75f05fd216648f8858915f1a9442a48a5879e057a448c7390f0621ee1a088fc90db247c45a851290ab1c7439085ec90a31384904484b8a9613ea3a9c87d10f51d3e3a98d0f0132347c689835b0e261d3c63185a3026e06540cc8bb315e634742a885a50b2a16dc8f284a7098e345468c853f0c7a102c39d88fd120a247c47888b51122144c21384db09b20f8c68d812109f11d3e3a98d0f0132347c689835b106634743a78af2908f249441bc8f111491d3e2ca81730b56026468f8d0f0e26479468a853f0e9e06f42db8d1b0a3a154426d91db1766034c09a8d190b3e102c41ac513116a247c47e80b88e9f026468f853f0b56129c26384cd1a32345c31e859f0816113c39d88fd123e227c248848f01761a7434c818f0e9e3432419c1730b561d4c04c8d1f1a2627044e1859d0a76066c5d98af302760ee48ed80bb018a03440698d0d1a3220cc2a585551a3634542c284af081616bc463891f113e1a7424a4833822a058c0b0807b0046139c18581048ea7026468f87c51a251d3e1e08d228b8f14fc05cc63d0e75026668980990171088602a80928133026468785c71a3a08842ca854f0b4a051c2db8753236d026604c8d230b8e3474689839d044216542a785a50e9e16da418c0891057047c0af48298a7212ec2d7482581a6471240ec62d0cad172e27085ca8b8f171c689481381ae008a2e3c5c71382270c0cc819b18c62ecc57985ab0aae04ec1dc816323b6031408a480d8aae1d5429587eb823e058a110c2211a3a0b062d2854f05811d1e286842c8443344c2e38099044206640cd8c6317662bcc2ab87470e361d523efc0d523891f7627092488fb7164c26685b68eff03b40b3472f92062022371c11b0045171e68985c70173318c04c8d23074606540cc8bb31a3a2bcc2ab85a50b2a16e405c85b68b8f344c04c8d230b56171c39786e31a3a16542db8753236e051c687839d0e9d1d4e1c7874f95e602e625380991a46168426391e5099a346468a8d170172102c22791c68493092448e47478b5604ec8ed91b70e8303441e2472f8b561b8c1608d1c8dc7344c371819b17651b8e04c81730b5604ec1bc91b703160f140688af28133026468946c58ed61da42f646b989ca1da4373468d81a6127a344c4e10b2e13ea335c4e109f5026604c87cb1a3a2bcc2d489c1138606640cd8c6317660ee409d8557236e476c3c983c1018a034c68682ef022a346416f816109661a74076914e89ef0fcc27b465f8b36130431ac45508f9186e30186868c33113424145f589c213da2f7c8d1119d172e09084fa813302642e3c5570a9e2ecc0cd8d1c81331c641108755013234740cd837f1765026638c82210ea22bcc2d485b90b7a133c2668d210ade164468a8d170d161e5c68d867d07ca189c3df86570c0e467204bc097001a02622e1c6030cad170635286a90bd9121637f87030bd910c63b2877487ab155c0b143cf80e201ec8eb43cb8aae096a1dcc14523c10d160bd80c503150d0648f891c864f168438a839d0f050bfe2d08715076a1e0a110c2210e0a346a168c715073a0a3a110c6e91382270c68982211a3a066c0cc8bb318c62bcc08ec5570276) (ReplayFast.packedGroup 6 0x24763d082c0922316942a785b886330cf45e783191616371404c863f0b2a16944f185b923ca16ec2a28dbb0cb613346e08065202a36f41f2891d23350c6618c8b0a90131cf48c08dc686330cf46e280990c7e2f3c1b4859523ca36ec32d80650632146428e85450b6624444048383226645bc7f984b7096203ac7f849118b2a47946dd809905a60b746c18911096e12c46de8dbf01aa4772488cdc1179e02646dd806513c640244888dbd07ca465448ec03d0801244607c804f012a00e401e88cfa3f24062404c59523ca36ec2d289e3101212dc2588dbd1b7e477432f845501aa1204177860d1fd200f42024809a012452c17780eb20fe476c63e818723120ef48068dc909463f5c8cf4319979e02642ca91e51b76019419e865b1b8a18fc2a183690b4a1f6c9218dbd1b8e1a2c33e918123f645d48d4831923d5143e01e847c867b153c2ca85a5179e02642dc87cb1b922c2c2d085a50b6e129c3ed91e5098e36f46dd8dbf0a8201943209248831f0cf4287818e8e7f041c0c0418f9b8642845e78dc3032e31f42d58b0b0132063c1ae8d971f5e051c3e991b723b60eec0698d8305de1acc6df82dd0d3a457a0c7cdc3179e2c2c0cb8c7d0b560ee40b980991012365c39f8dbb00ca063c7fb8095007200f445690191f9a45b239fcdc3032e31f458588091b2e478429e859d0e7e45cc2658dbd0b0e16bc463891f123a43bc4888dc88e7f370c0cb8c7d161620246cb80990e7e063a404c5ab01323ebc0a391b723b60eec0698d8305de1acc6df82dd0d3a44da0c7cdc3032e31f458581351b8e370c8f081730b5614f42ce85890fa616bc46589031012056408390191b7a1a2c33e91711fea03c40769135031e0b741e08d828e7f370c585819718fa478429e859d00c2480c6de85870b5e2324467891311a2225c479873f1b8d43be9048da88e7f370c03092031b7a161c2a991e102e616ac04c89df0cfa1f4c3458fad1f5e43bc29492590c72192c39f91a4a407132c07d80f5239f034417751a59b7a1a2c33e86db03f243da89cc173028e0eec0c9c5ab032542863de8dc69f6316ac8db44fb8a9213ea488cfb10aa602644ef89e30e321d543ac86050c8e121436287970f3240343529203227113ee2cc84e1025a13ea287cdc31b8e1ef4287488f826604d463e8faf1b2d143e6e1833d179e065c63e90a11b8224446dd8099179e0d546e3858902e642846e080650a7a167425d86411052232c481888f101210bc21683e50a1e36f40ac90a5820e4062850c59921fd24465e78dc3032e31f40b98b0b1222371c2c4853d0b3a47842d788c71192232c48f8913120620fc44b8809214242941b990111b8e0d545e780991b2e04d40ac8107203236f4345867d234a10fc21c80f1235646748ae84ed040e0c4c18b90dca033166c0c050119b8e40442658dbd0d1619f480c50a59b86065c63e85ab16160ee40b983550a7a02644ef89e30fa643bc92d8faf0262050403f8d9702b2008c08380c50302063c2b6838f07821a348e78d831b7e090c0e382dd0d3a0a6a850cdc30a7a16746e385891616065c63e91e10b5e2324489889702e601840a7925b062a371c85084cb1b7a1a2c33e90a4a4b7370c6e3858924b61f4a92cd25f1b7e112422384cb07c649646de525f8826131422451e1896647847e0525b8e9643bc2948449088e129c26584c507c636f46df92598cfa460e227847089f71c1427d49119b8e1ef448850ff862a3f6e0b9818092232f3c2a98dbb0e9a147428b8373013201944ef8d97032e31f4585817303160ee406880d31b06078c6df81c7095e43fc0768fda8d77065c63e46358b56063a19ecdc3179e02644ef89e31b8a0da435d83831b8e24446dd86430c6a065c6e08c7d1616138409685ab02e6051c8db83b9068a22b419e8105004524461b48911230222463dc853d0b3a065c63e85ab028e46dc7d7838f1b5237243b2870f112146063798dc11fab138492c49118a8e370428b89109f5f16a492f46bb81322f3c6e283691b861aec28b851d1f5e36ec2ac80651b8e1ee40cb8c7d161605cc8db83b9115a02547ea87d11fed3f5604c89df077e0f046cb81e31b06071c7ea4faf81322f3c6e283691b86151c7d78dc70f72496a7d7c5471b8237146e18bcf0132371c7d787d08d7702645e78dc506d2370c35d8dc70fa216242d48faf1b82138492c819718fa05cc922922b0e26365c0a383bf03193ebe2d4891186d2244235dc0991b8a0da429e859d1b8e16243dc8faf0c7e45e492d925923061cf430289010caa240c2ec862711961a1c8c085af0d7645fa92dcdc5013218fc8bc8dc71b821bcc8c186050e12176c32a49118de6065c63e87b90b1214f492d8dc91222244c47f87390e26365c92fc147077e46da488c91124bb49143ba525b8de616243af870f245549662cc86e9025a13ea92bc135067509f6390827c915b166409581808c6b161426d853d0b3a1ee4379873d11fe24044898903115a232c27785af07c60f9425384af1b7a36fc2cd8634a4ab14ac0b152538dd21d5a927c16302be14ac03087570c7210ba924c40b089e1a6421691c7091d0d162d58344a46b169491a52458eca36a27f3cfe7111d2276468889ca487169425384b70b6e164c6de523f9166246214fc29f112d48e61518426a46f03140658022a46b164c26485b6a3f7)))) (q (q (ReplayFast.packedGroup 6 0x31f40b983b9060a063c4f089df13ba278c0838151203236f48b48dc10212042c6e3900100fa022c07684011b763fcc1f281470282365c0118da901361d94005837d1b8a1bcc83dc7130ced002e0f6907b20a2487c3fc9205001606d402590cb043a43ca800cbcf1b86065c63e810722d237046e38173203236f42c3814f0a7a48546e290010f7248ae8e888c90b5d48566e38dc3179e065c63e8173020e40646de814f02a2063c345867d06fa3fd2907c58b07ca48e427852039176249a8e0c48f0da2469645388f2853f109c14f8470a137165468b500f8282008a7e2c70f1a1f1d7c3c148db81a203ca448c51d1fe5223e09885110266223c63e8dc91f621a643d8838f0f0d0c160c78bcf11220c140de8dc10a6e47040aa91a51b8a06f46e0859523ca16ec6dd87a11f8a04a418f900f00e6371c6d486f30b1a343c46d500fa01e1bcc6e34fc593be278c7e2807300fa475c84d48e58f9e16f2182cbcf1b8623946e08197237a31f2082c305020947ee2cc91d709f219ac80c91b38c22100a472cbcf1b8614f48e091b32382370c5e7853d031e37140cb88e518f9476e3d082fc91cb16146e388e5011636ec8ed859b1b7a42861f290a109e1476e0b988e500fa022c84d8dbb1b8e0ee42c288db2143474446487bd0b5d236e4ef89e309e20f8c1f28dbd0232236c23e509b9b7613a480c8dbd08020f9484d48e58b0a239485085aea38322440a88bce91232f3c44891a51b8a476c4488bcf037a370429b91a51b8a041c2ca91e51b76233c6e381bd1b821bcc2c691c123ef345427748cf87c60f944678dbca3b7476c6e351eb88aa12728edc1bd1b8214dc379858d09e6474447f85952381472e2058494a38347942dd8dbb0f4218f439e51a58a9e22b62ca85b691232f3c6e188ad1b8a22448d28c7d236f46dc6e091bd825a45a28dbc53d236522464568dc5179e370c29e8107032e31f48b48dc10b0a371c3dc86f30b5e22444658d9711863f3a8d9cdc7235316143dc86f30b5e474c27951a5832e2f3a456c8ad22e713ec6e0516982e6242e2cc818091e305cc08c9018915b370c4568bcf032e31f40b988f11b8e162429e818f0f7a16bc465872f02b2223c3e9837d22e523c6274818f179e041c80c8dbd06fa46cc03e808b1b7610041f29168915b01845e78dc30a7a063c0a78197115a31f2337c66f0d6122b66e189df13c6371c2c490a10b5e232447282b71b8222b46de8dc31b8e162433e92450eed22b60b988ad0772406407a811b018a008a472c8c71192227c8e884f107c623c44728dbd1b76166c32f847d121603d46df844d232b02ec24840b98f8602e28c4c7e7117945be3b38782a2db07541a8514b83b6483a48fc91f0e69404631e842ea003370c2c28dc51b8e1ee437984ef07ca36ec3eb90109f9f1ee4379907e909b18bc426491f8a1a109a489c44f091d24362b28776921710242058dbf01a6240e22a849e87671a6c1d987869203113433d848091f707541a448f187c60f944728dba91cf1a6424748e58ca21112471c60707fd236e22c802291b300e401e84f891ab015429648d18c1618343a88527088121f60a180228fdb12b433e8471091e227c44a46198b3e18623f1c557249d19de2c4922a87db15043f641a5834a1f8a181c36523ed07e60fc8fce8603068c33b41cb834a072a0d4c1a9060109360d48302839f06940e741cd834a07320d3c1a704990f661ec83ec87df0f641f743f187b20fc2248c59f092113ce26d84f289df136c27745af8b3a16ba3c1c5a10f0506262d181888f0b16843c247818b421e0224ac59f0929123e2cf848e8927167c24941b5834606d2435c87d10d522ee46888ba8fc323443f0489391a2224a005c8fb0015200647d880090bf23ec42f48c5921a4002440c90d1101206e486881a913723c444d483d91e220f2444c903111120be481882e9187240c48048b7922622da44bc913112d20ee489883a9173247c45c4863923e218a41fc91f107d21be43788e6918321bc47147f5918a1fd2430c8e510c1200e4728802917f242c45f4411921610423ecc90b0fb1173646c85cc917f23542e648bd91b617322b4c8c10ad122ee4618568917322f42b448b7917e15a2289c8b90a25222645b85128fc322ec289441191121042005c7e1001544de30e81d1834a0742414c59d105113de2a3859709ed43be0b9813b03191e1e2d08786a0ff1c4c8de427d8b5209f23edc5a50fb540362aa921487970de41e541b789c206da7fbc1ad245d0ee62d583b89fe716ac8ed4ff18b4e472a35ac1af0d690ffe1ee83fe880b0f7420246e789ca1b9a7ebc1af238104162738104838706ac0e141e9835a07a20f5c1ad03d5094e0d782528b7716942dd45b78b4a16da0f3c1ad03cd07960d681e483c706b40f144ff89c213fa27cc4e109f113f627084fc88c30f84230440187ba1002201c3dd0805127e2d3849e8b7b16942de441d87be107212ac1af04a909660d7825884af06bc12b44a18b4e128224ec5a70939128e2d384a2894b169c252479f8b521e7a3cbc5a90f2d1e6e2d4879a861306c41844169827e05a20c8c5ab0321062e2d5818a831b16ac0c647998b521e623cec5a90f391ae62a692348b6b1c7435c433d835a4902055c1af01550c662a685b4831f063c19e8dc506321edc6e34fcd8b2a16e62d2854d0b71) (ReplayFast.packedGroup 6 0x365e08f81808fc749843f14b0b921e1dc23f1cdc71b822c2c6de858b09b6002c18285510b2a20cc94d85b71b2e1f8c29985351b76371426187cb1b7e372422792028fc7002c18285510b2a16dc25388331b2e162c6d48dbf098636ec1f2929d0a1a1f8c6e286f30c7a34562778d150e691f8e18287cb1b9222d4490892323a2486c3f14da9889e168c2c584db00160c14419929b1b2e480c6e487cb1b8a1bcc6d4525d8eca22e444a4da9a4ba36a448792a18eca22e2901c5a30ebe480c45a529d860a002c4198d97026e168c2c584db253a3714379871310da243c92e52919186486c444873b085a04c41aa9290a53b0c1400583cb0f96365c94e8dc8a53f1f84483529d826e22d438a888912454a6e0b68da896170c1400585510fb62c2a94bc61107fd21ae435891a9f831164241430580160c144ef89e31f82152c0908599251a0dec0af80811a2d47ee1bd815e9f83002c182854b13be278c09085991f824a5c0af816311b247ec94cc13d01254a5e182800b252b152c0909292a3f704842a5807123f54a4e2cc83170cd53f06182800b0a9604842cc84f907f2277c4f18fc1060a002c2cc854b0242277c4f18161027a345a948c06102cd4a3e209849ca51b01dc945c13d02c14a26461921b123d465633e919508e149be03b813d24dd4a1e030815ea50b02240af5283889e22e2940c51b0a56058293fc57d090149f62058912911f161429884b507ca223a067c0cf004549ee2cd865f08aa49e6202860d090149de06b80dd004549d63219200a4bf0e048d4c08702bd370e09d8345077204521e7c7190f2d0c166e183051b7612ec6e085850a62002c6e387bd1052232c46183cf1b8a18f437991a907ee1cf4083806106aa057a1e7cdc3060a36ec25d8dc70f7a37042c288291192474429888cb24361f8c1f28dbd079e2c2a3f1c00b09e213bc08386e906fe1f8a1e7c00b13be278c9309019079e497a939c7151a1d49c632685ec87ef486c46183f6a4df155c1c08164a4db1854203526b82763fca934c8371199499e09d8166a4cb047c92f526387c6111a182cdc31b820c145854fc180f2345a7ddc341113e1d7c34c87810a1a1252292c68f0f3d0c16005855501120c149318dc50f8614946e348f9827623e2182c00b13be278c2598fc1097236fc6de80cf0192045418245258de61614298800b0b5e46a44658107118605840af85230a4a14a41aa8fbb0e71498e005808924be498608f800aa4bf0dfc0af525b80a608e292cc3e30dd217d2927c527094949261df818ca48b20dc4928786a487024401c8180854b0f942c582a509e1490668984f2a47304b40c05235825a13e2917d23f0ee148ae8e8873f09e116862d081350e2a1f8449387808017002c585521f891e211c3c0521581be3fca8f6c8cb243610ba8f0c52b0319474e05d91b7828e3fca8cac5650ee146060a38723077e0d328b9c03d012143ce39183bf0f3d432e05d8192a003013c04849e18f6e1d7c38789e09b0713a41f286bb2339204641b8810979f1a6c3c249e18d321e0238fc71f060e1b9a4eec5650f01233e204886c914f10bc0a1c2a309dd04160a1810490fb229c48c484d86c247b2404c413093d1d8622c847c8e8f102c24846bb807a10021fbc6f30c7a1d1a1f3c60b0ead002e1f3800b07ee36f425b8dbb0c3316548f24149829221f21fbc3e700162f3c3ed854f094e06f46e085930b7614bc28c85150d7236ec2d284b11b7e11548ee849d0176034c06a8c7d1b0604cc6e28dc70f9e1e2c2c0816b07ee22ac4078189075636a21fbc6f30b1a13cc2778107119d0fb68e984ee87cf2f3c6e1800b23c21aea182c59b0cbe06041fb91d6831f166c68b40638116154c328925e80170c1400584cf1b7618646e284cd1b7a131c6df844f179e15040c781ed13c2277c4ee89e31b8e1a2c2c7867d109a23c46e0806300e601f4096909a80c71504227858f0cfa23c46e0806302aa04b47e340638a82113c2c7867d11e237042a291810f6e18f420589e113ba202447e88ff07da227c44b82b700c6123c248847108ea1dc490f86950d220f9c3b088bf0fed213633e87b70b1e18f4227840b0a8205440a7842d1116223490d91e7113e225c4768905091e11c436d873b0d3a1a5434883e70e1a21341744619860a002c2668dbd098e36fc2678dbb0c32371a478c3e509e211c444d88b08c3319f42c7854f089e102c2ca91b10f421f2c6e4875f0d32123c4508897056e11c43b883e307ca1ba42fa8dc080172f3c6e1819718fa002c8658bcf1b86065c63e83052002063c045800b1b8614f46e386191b7a13ec6e088f109a140065e78dc3032e31f40059001219746dc6e250a1892a211c3c2500180162f3c6e1819718fa14f4182818f1b8e18648b98dbd1b8623c46de8dbf089e370c2c484d10f7a154c32885af118e232444f889724b214a420491951fe523c62c484c5214236ea447d22b09e118666e3858902e60ee429e859d13be278c26584c1203236ec6df840b0f7a16bc46388c911960d048e8921b0e5e223c27d8dc109b623c4279861910da1ba421681590e1618e41aa81290eae008c28e83448c3314f46e385890f7a16bc46688ef11924744463889f081605cc80c859b0772277c4f188f109e20f8c211861902521a6434e80231b92360c06383c10c69002e5e78dc3032e)) (q (ReplayFast.packedGroup 6 0x3f229d3c6b912914e961d78fc4a747153426188aca74315142c885f4893b0f842f183df0bba131c24e849e88f70f741f08593099a11ea9cfc3dd273b15142c89234a7370f741ef85dd0baa153426784410886022c32a53998de646b29cbc4cb26fd4e561ee8fc8a727133423e53918eda16029c7c5330a7e2a829c6c6f3245d4e2e3b3875f14814e261ee83e10905127606a86af09394e1e265847ca70b1abc252537b8c7a3f9a97ec22903853f664c2863d12e9084e2c392fc83f3084c9bd81f9215e08147ec538387ba0f7c2aa8446a6eb1c8c9ba5381a70212ac25a8a70a70329f42578a6e9f93152c7e4537f87ba0f7c044855508854df69be87c70f6a2ad29beca610f5a29b29bdc2131fd2430c0f990eaa6e317b49b893798f7a1f2453453778aae138c1ef871b26eb04fc2965373828e0d429b8c5ed14ba1efc556536f832a26d29b6c2d922194dae3e187b715594da652683e514a93f9e2588ff91fce1b6a9b3c0c908ba127a9b2c5310b5d48be2c6922f09e5159e2c884f889eb13d420243898f520c9a1c3c3890ace0e1a938c64924e11dce3b9855f0ef54d8e33f86d6a557150c955884c8673150c3898135109a0d8447e885906714d8608f8160a6bf0f240ea834e8c1318b410d8609038600340f3535d9e2a33440cb8c26a6ab094c12a800f26a94d6e202847ca6b3176412b5357835e09642f18022a6ab17440e1535383362e629a8c195190d4d3e0ca819917b14d3631681e4849b1b7c126534b840e09a404c53499bee1ed46ff4017802e09e24e9c9d313a23442117c609045e00ec0e1533b844e4cea9a3c397196d4d1641087f500cd4d0e31881e8816702cc91d41e18bba0784011534180a6013c165533f99960f94662532da65a334a99ec3af1c994cee316933980a607a299bc6991c75015e02b81e2a66b014c0f153338c5a079a91ec04700cd012e91e804a8ff30e8c1ce8397194102ce3fc80b2a6630ed41d48cb2a65f0c7c3ab532d874e3aba995c7c90f661efc7b9532380920742025c04b052e4c8a994c05300454c9e0aa8066a64b0dc40b353238c42073a990c36f22d93fde6a68d490956351a441c6311fed06d601781b4866b155c3ac4333866a144419943d980620f6444180b4a127199c318849921254c7e2a887daa63b1a7c3c2531b881612bc24853198d3a12cc24953178e1e1eac3c04f1f897212cc25d8f1e82b701440ad9304a62b0f9425b91969f8b1e8c7e2443d887a181c01e8404a62714e425785aea62314e42c485aea2931d9c8a4530f8a7e18f4944530d89661a6428187810a0a14342d79269091d140e4928927106e17bc24785030b5d4c2e34c88e70e2a4912092c54b00f604940b053098242242a983c5390976482a97fc64d0ead3f4e36f922c9f9700f4303843d08053f2609084f884273f2c10381fb04263f227e5cfcb041a07d47e94fcba5fe3f2a8f8c0990c7e47c2982c03901294bf629d84b925f929de554863d14ed215600c801b10a9408e0198037005e408a97ec7c32565436e12292fca17342e486d8261218d4c0e05586731fae1602958d2b10e754c063398254a5ff080485452fd85aa42c2961c5910a8a46c2957c77d255e4b0a8b7c70f22dd4bee2c385aea5f31d9433b52f78b0e4bd625c85aea5e707ac39086310f3d4bc62b2848e9027249441b88e6825705e48b48fb102e618d40958145102503de2a380f6a5df230c39d523782f248dc225c179032218d40a2844aa5db21543ce52eb818e033401152e982ee05d4973c07d00e6008a457c6c50f371e64457879aa5cb034c07c52e38ece482a970c51d0a52111a96fc26b216905e60bc814103194b7639c834b0ef523863fa88e0a5b7113c24952d98af61e6a807c145201d239e25b844f0816239a96bc0d10c694b462c992d0a5ab131c2dd4f5b8a6a14fc6174e419eb61a74720529fa53e1cea969c54d099e16f2968c4cd0b754b3e3b2867d0eed20464088188a59b22ec48c52cb81d2131c0715205874a091488e42bd84a6096415e876b0f3d1fe690287f8a5931a0c3bb52c78a3a46c2315c53b0c554b1605d8188a5871c54601487b90f61cea315c5350a86313a314c62b0c5214b2960c6ad05954afe2c284f2a57b14c429b85331861482e90585aea5771c3c3898b42a5730f9427852b78b1a163c7a352b58bde16ba959c7392563092c2d752af8e1e1c4c60352418a6a1bcc2c69240a55b41fc955c87b24114aa615b8774a3ab02341ba813f23a90fe61fc812b036d482e90588c6a54f1bcc39c52a58c5a07aa951c00f01214a7639886d291e314cc478529b8d361e1a408c81109294a4e1f08580a4c313bc1f1847c8c4f189c36252038a56064a8a4c3ad179d193e362879683af075c11b43f58c9e0fd4220509385861ac27ddc3690c7e1cf26e4c6510eb11f8e33e9146860b4524276909280170c143f187a1001637162a88c7c93bf1a9c35185ec8fc7002c3f1812113bd37060bd80d90315278e34c875f06823eec3c280bb071e06424efcdc50fc60c1400589df13c616442a884f90cd618446e0840311b24a4c0af4dc18b22154433584f907f237026e3c41d0a5937164f189df00160c143f185910aa219ac27c83fd1b8315446dfd09b027a36f618b81628fc7002c18285510fc631f62ca91b08fc7002c3f18c7d060a36ee2ca8da982e6) (q (ReplayFast.packedGroup 6 0x483243dc70f10f64522a4bc6810db5525621f865aa6db0914340936ca92717442e9876ca92304b447a548fa26a5236868826920ad106e20d852ca917078c0f2805b016d52262a287dd2366159a201c43911b2100aa43cc61182e30d49f98c4aa90b02ac2c044778cda09620ebc07303ad11ce239855d08ed520ea3d8ff4a37f090411b862d237d356631f8d58a7834f0448b54818a6a27026abc619098e355aa3fc63d11861cf20edc51d0a360d3ca1181da8dc31b843b653a98ebe4ea261bcc5507ca30da2f0c5d10bc21c22a3dc15102aa3f1a9f3c70f27cd51a6a3d9468a8fb1c8c3ce4b0b8eca4a8458553a9a7523f1228bc5170b0151ee2e985e10d093fd684a814f1fe951e631e9444a8ef1c8ca12879ea543168c95054758a6a14fc79754738b1e033c39c868311fe119c6f654718cda0952a37c5ef28d551b60968cf8a8d712ac97d54338c56270462740cfa8661ce2064c0c9019d51a63058708a8bb0914a2e54679d6e190c69f54658c86162c1f291f6a8c71d7c7e286832751076e0ed8022a8c3166427f525ba4b60902a2fc465116613baa29d459048a514aa2ec8630719516e1d6920aa8b31d94964525ba4b60242082c1750209515e25a8b34a8ab0544917545390d60e32a28c3af22dd513e6e1900ca89b034c7f951898176129237ac5550fd5119e15b91d10b1e14d437984ef08ce22da1f6c4b507ca0fb42d744d78942129420984d68ddb1a0c3b941df83be1b12233c4670ee1114e374884a88a318e4224440f848a0e32206c4f10216042445b888909de1144229840f081a1bd43769188a5c70ebc971544b80c2041c15254498242449446c8160a88f0b9c581544586961cdaa21c2df07261a741eb86d911de21daa20c6f3281950fe16f82e517914f2e31e863f15f1396e1cd83951cb51fe63fc93cb198550f637486f327ae2ffaa1dc3d71a321dcaa1cc69d25b550de7f7873aa3470b9c1728098a13f468c84f84ed232d50d639a943386961dc29f9c44f08164fcaa18c1af21354ff608f93fca583177c0d785e5258150be1ef84e30a5950b634086d6a3ef14d48fb49d193de06644ca4991932206644e8542b99fa06647b4542985560a9c3cf51259f92152c8d993faa21f14542918160a17342e4887826b04ba4492887d15b04ca443a884d10904da097c88f5109a28e099c88454278a2a148c0b152558a3649520f0c1e103d150962b7857f030111760bb845d0159508e0d881ad069d3df628c8f7ca84302249dc9382a7970e549e5541f8892110c3038406a83b047c7e485990a964fec308840311b2506e18b815ea83334c41708da0a82f05d40d883090bce475aa0acb8f28270664577541195d2503e0cc8b84916f136c2c588b6a44714fc2c783e50de6050e0a184268b9b049ca04406fa4461732036c06d000201ba992c13f26491cde39b85050e790a9625b863d054950362c5853528194fae389835b0de64faaa06c63d07ca47de8fb873ca54305b495041259f924fec09291b2a81704fc043837502cd4e3629a938ca2db0ef4391813f06ea45b24cec395133950261bd91a881b7036c7f8499da662246c3a983d727e20b9c04c499b9336267401154078b462cc459c8b41259e1d940b6844f259950161ca839b1661500e4dd89bd0045500609e807902c14ffe03d807121354ff604691faa7f7048442853f9823e0dec0b153ed872e4fb2963c635032215c4963428f8e1e0e8c14753f787464fb29fac58f0a7616bc46482b70de61dea404c4c510114fce38787670d32487a0c2c5a3089e102c213888b113e21b40c28490885f150c2e3863d11fe24148e891e709e2053c21753f185ca0f5a9f1c4ad089e19f431e93e2a7c319f49f08772a7df19f431e84b7089e102c8e053ed8e1e162c379828ea7d714d496e53e98a9a130c2db53e78b1e0f9468953e18a7e12dc48a8917118623bc9f053e58dd24f5a9f1c53f0b1e1bcc1f29289113211c29f0c67d0c7a1cf41e986da8a4b102c22784db0b160f94213888b113e22e4247875d0a494f5e2ca93d6a7bf163c37983e508624f7691f84eea7b7131c25193d98a3216da251c0d50d56128a8f4c66b0ace1ba41f1873d23d2109a9ebc545025a19aa9eac14707763ec29e9c69927a312b436b53cf898e16dc28c851d093e15f40c552b98b164ae29e6c5df035a06bc2f286ad05912ef631f863d17794f2e1c8839719614f2655d8199159d033617580cd00e603ca998c58f259d0af605282bc9f77150c7dd40b98a7202e2152c5330549483e299920e91a3180c46841e1835a0782426c39d26610ece38a83b28823150c42643db87b610429e3c7af278d4ef62d493bca5ab165496a53658b0a4d9227ac61109e90e263af83889eb7150c7ad47618b361d82924c1472491159e2a28566a78f1d9c1cb93c4a5e31a649788784a78b1c3c3c153c3905212ec46693c191de1b6a3adc4e10eb5344e3798d1309dd346e3878d1b03a51fb6227858f0fd948d61ee859924694efe227931aa77b138c1ef85570e3214b2986c76726194eee1c9839114014b5e0b992d6a7634ec44fc868115154ee62ee85d50ca94ede0438656a76b178c2ea8687275d4ad695a8918a76714c42c686f30f720ad4279477b8b1e1dea9d8c67d0cfe27aa9d7c59b27114eb62cd8482a757047c1e553a992420adc3b84fc98b32) (ReplayFast.packedGroup 6 0x142c26e84df113e52d444e88c30e6a124434a869108e211d431d80bd017e22f401887e6a7474e8c5f352cf87463f128cac3a327512f9e2c782a50cfa53a48ca8be7259e30bc61684db0de6113c5858c0aa59f3d6c9678c1127c6303a967c63d0cfa163c96793df29ce31128cacf5b0b1e2b3456383e50de618f425b928923292f9ea7494c1054a165439492d50f9e4f6c5f38c0b18221bcc9f04be79eb605b41ca94ed17ce514c5e854ed8b1e4b3c48b88ef0cfa18f425b93df0db60b7c5f654e9a9820a94a7694e929dd53c6205829ea9df538433e8c0b181e4f9429f863d29ce1dcaa74c1bd094e538433e858f259e246444e94ef185a113ca7454efa7ca4f82a76c67d0b1e2b1c25b94ed259e2b0aa76cac70c7a245c47786db29d70b9455e54e988e20f8c9ce54c1854a2b14a1ac2a5184e163c2ca8619183614fc33e863d286a53045f293db183e4f8c61094e718121d949f28770a9cf102c22784b7121e246448b889f112623bc2488ff90db602ec03082d301e553061528c27181205b41d594c0a86b186460d853f184e1ca461494d70e1e1d7c61086f3286953961789134882318f420854db8cfa1a0458c54bf8a8a1f7220bc3df082d496615b87729feb1e5c2e083c294cf1834301844094c7230c90d873d24b2109a152c1950549223639183bd0f3d10be31e86da881b102c8f442a59fea3ab45338a630a8616545b186191de252fc787858b07ca103478e84b7054a18f4217850d084e223490d889711da002c34086db08e20b642278e2527b63c1a206c3e50b16136c0b681330a86168c387840ca97f165423193d7273a151409681bd0e0e100c005868b062e1a04a4154418eca163c5ae94410de60a4448a867d0ee151062c78b5d16ae4e9637988d6a32b226448a91949feb3fd49d2815128822d14a5f8b5ca88305442ca86192882536c00554bf8eca52faa6dc15502a2150c34194db271a1d941528ea0a9b71a0c7538eeb298a12dc31e8919122e224c4778ff90db63c0416c93db1c3d510600594d50d064e347888ea7075e531414693c4a74b3fd42c78595274a536c5a28b5d09b61bcca2093e916b619f4a6fc44f161551065ae944116ad536e2ca861929be163c2a1846300161a2c34194c51232245445988c329b63bac26d86f309de3eec58594dd20fe11946a284c71cba0dbc8b854dba9be531448b88ef122a230c48786830b1e4f9c37984b70c7a171c36d850b05b24a8470f844f27b63c029f3c63d0e6d4e967fa94d5274a2d145b294db16b94e967fa85430c324f9c9d2800aa7cf3a9c75793e71d414e96a62890f12320d0445994e50de64e9478854e58b1e346c78888d71de53fd62ca846327ae4e742a2812d037a1c1c2018ff502a20554231800b0d161a0c7e34ff588c616540de8545273a4f5c3838403025a19f418b868b1fe9538e1f186e92741538626381bca9bf3a9ca208ea0a8ff1dc49c6891528fe3baaa6ec58f25ba1dcc285891511861cf4a6e844f161618f475054dd8c7a3ba2a6dc467075e24849e254d9820e4e32a6bc7cf258553563af87651d5d47be8f78252a9a7230ca67c71306b61ce2a5bc63d286d194e3018652856b041c0968c4f28661bcc15a4247a99e091c60994a918462f64a5b8c58a9a30bac07954b782da1d94a2994c517de243c48d88630ea60e2c17b94b718020d6c9f854b7877a4fc41aa8365296e0d22a67c24717b2091c6098c2318b64f1c49082b7298a3162a66c44f116d532e49494c98ea64fc2a62c58f28b1530e1d1839b1d3152be1ca94aea97b0b7c1728d8ca9630b7c1738d24848f065412351fd825a1baa7c4c6f30ee9091e7c482469f6b136c9504f899e2a530c75487650b1e0d84732872902a2002ca5e868328b224849c6890f1e1604b437883bd0e4653143eb8f8925411bc6a588fc51e2d091e78a8fb51cca091c75446eb8e0e2142123c7130b1e296c52b81330a8605b43b283a700161a0ca2c92dd121e245437486f30de21bac407885910c6230c785818906760e34208812d0c3a091c47a862f1dda20b432191fc9f6b3c547da94c2a98f1f5c3cc4fb580163c5475494bd12421d940b6858f0a86168c39494591232531c9e28f170e460ef4a6288bb0fae3ed2a63cf151d5252f447f876502da163c2d18729071e52cc39194c51176136c28594ad0e721cec09686e911ea18f477654c5889e3c0c35587d70f39530e754816d294e3884a60d453001552fe33e938ca8a71d942c79452a97b1d942c782b72592002aa5dc68305ae50ea21dc4c5087552e631e84b70db152de0ea8bc2a87312b40609438a5df065475451c18da24704476850d25dd52d6227889f1172142448954b3a9623aa41d18edea9630e541d78f16a95f0e6c72a54ad9e160e5476954ab832a304aa54cc23072a304aa53d4a7073e0e5470954a79d520eac710477b8cfa1dea20cc1eb083218c425254a58bba179c393942ea58306b496053918bce178c1f09390a947175c2ef8652a94317542ee86528c5318a432953858bba0f7c2f183e12709527e2eb85df0ca952662eb85df035a06ac3298238a8c7163c6bb94630131119e2d1816d0eca119a936c63d29310106020926ca02b45e40aa9014854b05440aa82a4a93b0f94608549b916e24822b4c8890ad110363b383af278a248449191d1081952663878767075e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d14379867d06be356ca2040cf848e0a942ca8833017a14d426d85510b6e129c06784cf098e002c24686f31cd23bc4783871307ca18f40c2448d8d0214d421994dd1de1033e2c5853516c62ccc5a286f30cfa1c4c3b280ce817b091c5f380bd0de6047c246835506ca0d6c0af8d35010e2d02246c247054a16542a885b717ce02f408f86f30a6a136c25385a3091a1ce426394092346272c389839b026e1dec31e9437253e1a042058de88ef71dec75d49cb8a6a39d47448e591b4a0f9431e840b072a4fc491084268e732f9c05e848d0de614d45b69405168218f4389873b12121d4c9f88b18891b0a942ca8be7017a1bcc29a84db23ca4fa439c940516a62e043898137091a2c623adc40b253d02f65f382a5048e15442ca85b7094e10cc08f80bd06aa0d6c0af8739143628749ff8b348e73162c26d91e527d2501a05ec247054a165408f85510b6e129c2198be70b1614d439c89cb0cfa1d6c05e940927d62cd24e5c739048e0a942ca85510b6e129c2198be70a6a136c73a8ebb16da1c4c1cd8137098e1dee795848d1ba91ce612382a50b2a2f9c2c5853509b647949fe93e9280e5014389873911fe242415b87530ef6511c1eb40bd848e0a942a885950b6e2be44e589cd1a7202f46ab475b85ce18fc3ad4d5b8b2a162c26d93fd27d234dca6f8d488867162c1f2843297cf0a9441982468fcf14d42c584ee8eb73fbc39e469186ca0d6c6984501901e04dc0b683a7254206242269188886718f428042a5854a2d7c5c7858f08662e143798be715fe1d6c12386f50fcd10ce1528b8f0b1e091c3f3855516be1a447e4812127f61ba45f38aff08661d6e59e839b026e2d3c38983650862243c48a891b10b2230c3a9833b0e6e07ec1eb44338b5204fc39183710eb610cc8ec4be7848e4ff43f345018a7e14023f3c2a516d22d7c1238b8f17ce2bfc1b286430fce2e1437994648fcf2da429f854b27f61ba43f3873c97cf0a945c78b690a7e2f9c5c293df169d2f9e1528b690a7e2d7c12384630b32152c09093fb224a1ba446c8be7167a1c4c1ad87390fcf23fc15b87e7169d2f9e09f837502c912360b684ad0b464fc4172887110ee203c43688ef03121234a1648318aaa04841fc94011f920f74375463b85c20f5a215cff50f310a9612382a5085618ec1aa88308c77091c08f824717ce02242aa8161027e465429a94090c7635d474b8edd1bee0b8490e887511861a5631f92008c771bcc29a82470aaa02240b0813f295e18ec389873911fe0adc3bd463ba8323684341943a88570a94123869508560d541b2863b023e46a231dd4751ade356c6ba93df1a7d10ae123811f28ea091c31d91bf0de6502479b8d7507ca37dc170842b10ea3b7490ec39507ad10ae32188c32436480439d8e970a1a0dc421551bf848e46567b494091bda35bc1708ed3295a531482ecd1907ad18eea3a82470c764172890c71325b918ee123940922423cdc31d8edca243448475b8dd11ab60e5434182e1287544862c583e527be519c8fb505da8ea3da479794091bda35bc34186430ee60d2c39e463b8b164f7c1f2863b1ae90a9612385a31e2a047ca048d4d054a155494287eb06aa3994389831727f63aa4785816d0eca14d43799472854b047c2c784631dda5074a3a86431e161bcc1f284ef054a47dc458850d06aa479c215d2870855347ea6593c6917b0dd48d446eba3ae4c22348c69122421bac5c78b9127ee2e12375c2470dd61a448908d1f0aaa047c39487d10306118c94287eb0d16530c18983c72326417486b826f1bf237dc45e8db2a2431a44123854b27f61a543748be7171e2e442c7867d23292f9e2a593fb023e0c5c94246eb8d22091c20f86950dd62f9c76e46918e521f44123818308c63c545af8f170d22047c776867d250a0dc43458e65076a0f1c8c94d1f9e6e3ce49fb8f2e97cf14fc123858f1dbe1c3c1d18fc50ebe248449191d1056e230c68a8be7274a2e125f3c11f281237b43798be69a2b163c9644be78e720d94a3146eb848e047c1ca86eb278e24a43a988bd171e50246fb8d75123f0b841b283d6917b4f1c49082b70b1e4fb4a2c8dec8fcf163c21846eb8a7e3dcc9ef8f6a8d2b118ca0e4691883e118c78a8b5f1e2e163c387811f283a50247858d4d0de60f9432182a48c77190c8fb45259a3e0a72152c5351a29091e15282468a130b94a1644df83f2026226ec58b24550a9615280bf15a60a9405f94c10c3230d426e86e927ae314c26f835b180a0f9425b863d0a7e168c60b816d0a121c8c31d8c4b0816149421383bd11162fcc44f94388c77186461a84b70b2a131c9ed85b70a324d9c5f9846317ba1a2c1298681048a4482284c619186a12dc39487cf25aa521a26fc3e5096e18f429f8bdd0d020b94a1b86db0a1a23cc449842689bb02fc1528619186a14fca60863d096e13741b28bc709be314c2c583e50a0313bc45891d123ce23fc48f44df89ba0d5430c8c35096e18f429f859508c61ca42a281bd27ae4e7409686eb07c648742019289237e2f7447682d3292d137630c8c35096e18f429f8595281a314c2a294e1025a103462544758c7e1cda05fcbe70c320a94497892b08ea2b3437993a3017e2b2a23acbe70c320a949d18acb27ca1864495892f017f2b0c05ec4ad0cfa113c2c785a302da1d942188b0b121e246448a85010a12) (ReplayFast.packedGroup 6 0xb841eb88751186085c7a285350de648ca10bc831283902fe0378217032a060c05f822d15822b244bc835b07361ae48f9863d29d63b5a116c2170b2a065411684cd0fb606f429783eb06b60ad462a926118310ad60ca85950c321f6c29784cd037a1ffc31e82b524c50fae2ca8bf5287a44945ff42b587a60b947f78bd6845b085c0ca819927d60faa10bc1950332300405e871306b60e6c61e8c130eca0ad49a782e507ae21d446185c7186203dc3158c4f018f1bcca67406f80de20cc0cc806f15e61ca40c180c728222e442c686f3169e2c540b683950eca10c44878863045a0e341228b28818f066405e806f027e0dc408f92552846057c063807b00e2085c558818f1ea1085e1b8815f00e201ec45e8199017a04fc92a942300c22bcc3948d251c5e0d940b683950eca0f5c438887510c620bc116838b05ee0d3c0e281e7042e173c2ed81b307d31c24191406fa53a0c940ca8183017e25dc497892b15921ae456191f302da0e543b2853f0c7a25e45de8acd09b61634218890f1232245443192a11166230c1c6838b0cca13cc277873501fa0fa4388870d00de06a25dec1bd273a129c1f18abd261e19fc48a877292f31ba437993d7159925de94e8595017e031c0ca87290c3225dca6b93f692ef18642ca819503322ef41b783eb099a1f6c0de851d0a5e1ffc31e9263079a25dc0b691bf24c21d945eb867f17da09141c6886711de1b6c369922b0d1e355a4bbc63d18222f342c686f30cfe1dcc48c8917116623bc27786db07c612c432f8c0e8fff302c9308c2e87d71864606897712f230ac0b683950eca14fc31e927d177e30ec26d858d0862243c48c891510c64a8445988c3071a0e2c33284ef09e61cd41f483eb01fa1c4438688bf0ffd2efe30c8c2b0c7a14fc0de939d094e0f8c9448bd311da19fc36d4bbd8c3216545df84cd0fb606f42978bbd24c60d945e092611771498e26681bd0c3216547f78c1117ae05b41ca876527e219fc438887710c623bc1c686db048a498a5dfcbbf181a35541b2839507ae21d4461873724fb1ba437993d724f94a76063819503321ca462d87232952304c0b68765056a50949a792b317de09141c6886710ca218c4778873121e0f5c3eb87970cfe1a3c94e8772856b04b415a8d778b1a313a063c0c71066031c1b881991aee048c08f88bd02be254c03b933c9aef031c0cc93e31aee0b846fc53e38332047c1738d24818f0654a7591a3018e4f8a9fbcc551eb6310c37984cd224a3062063c36f05a6065439480bf0c3252649f584cd01f203ec03e804f276a426ca1f8119018e008a9f5c2e517a54f8e172934ea7c300ac13c4d3586ca0d6c69a5279a4f211f29efc2d716594f66347869d1aae312a091c0810246057a9d4c4cd037908b61de92b3045a1d7417b838aa74b34fc6b7858d27471bcc218533d817a25540c78b729c5f28f40c78ec29a4b0dc409f872328464e8c69294a7267a1bcc2c68d3f02da1d94218890f28ba0262692c37102be282c69280bd010201dc0c78e2ea7471ca49afd42525654cf65798d6f28122e12964d35f06994ace39183bd298d0e7e1cf8e00a51711542608480a50f0ed472847ff8ffe04328fbc3e30c7247da12dc37104b549f61da8c3aa4c748ac9ed8beca4c31bcc892522b985e12c4622477188e2538c3b85221895249f28f5c5c1111946fe0ea8723077a0d428cac593232946662c69480a32b1f3c7bd428f8b1a0a3a8c4c71306b64a7a151c6f30b1a102c29f91890e6e0d540b18167020e0184a4082a3085946262c6853f11fe24148e891e729023fe4083806102c144962c684db0862243c48c92a11feb22cc22692609fdf1bcc2c6873723ee23fc1f191d108fa52042be90a4882f4c242a581211f9205dc0ba83fd00463444945440d837a15142c884a7082e2ddc56986b9097e04845b6840d1701105e0de84a70b2215143ed91e5098e31047928f410242103629f863d081901d61f98547082e01d42214f338816136c94f4ed7a44e1cda6adc58d0861356645184949aab18fc31e8d549aaf164c25f93d923d5351625f85b69a7314ec959475b8a7e168c5c48b411702136c38981370eb52f9e36c91a50929286e1729362939b163c3bb856508e1272e47789168fcf102493147dd896e10ca123c35b06ce301205ec247054a02f42a8812108c63f242ca85b70fba1844201941a817b02f41da8247054a165475385510b6e3c3c3f38eeb0a7e19f431e8b5d098e3c0400594e7298926760af808121351f9e2ca91e516b90ed612382a50aa216542db8463023e0ed47e487dd0e73507421c941a876b091c15285951066047c05e85510b6e129c3f384cf2812272c4e68713076a468c50d899d1be21a0439c4a1b9d6a3b5c29f867d286d2736748899d1ca5272e1b2835b1a5d1f9e12382a5106602f44e58247054a02f441987e716761c4c5c48b67169a171c1a5933093970d6c59d47e7848e0a9441980bd16760d6c05e824727fa2e244ce8b4c8e733ccc39c8e908ef71c4ca1b47398e2613a629f94b6891b3f248928121007a057a1dac63d1ab106161da933c819f0f943f340bd89d2091c15285510b2a16dc2318729017a047c41980cf06aa057c0c284cf281201ec005868b0cb61004340848d07ca18f48cc448d9cba0d7c6a24185819e091c1528833017a14d42748b631666)) (q (ReplayFast.packedGroup 6 0x1384096885109f203dc80c86e907fa306c2b9817723ae1dd433b89190e161c4c2f78bf72626052420d8c1e8c57091c216c1bf18120a9429d858f00161036a2c89190bde4bd2123c22d037e0a3c1238197081a150c2168ea90c563c2a206c247037e04b442886e91d523994005816d0eca0e9c83f88fd11fe0c7418b8863056e0e343b9826504ce40a2123c1bf032e091c2a18ea91e161034315c7651dda1566379858d28f21dd2123c1970a8606fc270812d0b3248d442884f91df2296407b901907fa091c2b9817723ae052418b83110e4621fc1a7442d832e3be47548e651e16132c3b287130b1a1bcc920810707f508b62168729045a156429781bf0c561c466048c23183a30843b2858909961bcc1fd810727650fee2cd83fb203118ae216822d037e0a946048c2108ce232425c9364885b1ca411685590a5e06fc147840d881a041c0cb8ef91d523c2c2cd84cb0eca136c2c686f3233248bc215c8ab0cf64a842268480881b065c77c8ea91e16166c80c84cb0eca163437983fb8afa11f43ba83e327b90fae1f191f8851f065c152422d837e04b42a3852f051e08b42068c1b0b32146c394818312e225cc6048c23183a2fdc1f5816d0eca1c4c09b83a70cee509442d86e905ee13fc37383fb0fae10aa206c547025a0a3c28d81bf0e52060c00581971dda3aa47328713284a1f5c33f85c70c7a23f4482834111de1bc43cb87990d1e0f0c16282af01f2129c368428f8a8e14bc0df828f048e306c1f5cc091846535461485890e1e0ebc9834247837e091c0df81971d5249b478b428f825a151c29781bf0e5208b41478c1b284a4acc0058c2317ca162433f863d076b0b649e1428f825a151c28d81bf0e52091c1479019284a05ac959800b032e3aa471094a70eca09143eb838d0f2e19fc31e82d910ce1a3c47786d2851f065c77c4247832e3bb2116c1bf0b1e0a940cb8c1b096a16bc46482b70016531460441bf8332065403781bf040a2b4c2a888330b2a02f45a085b716ee0d6c25f84c9081a2db431e875a840b06fc03781990b46165405e8619040a047c2a8931f106650242db8d6515123c9410b8e81098e0d94321853f1e921c4c09b8f331e8108160df8199017a01bc0ca872918824b443e781830e5206fc0378199017a06546208619099a02fc0948119020e305c5ee8395186a14fc3ed82e5040a0d541b28bc7048e06f4629851d0a3205b44c691bf17e60914116828f10824f6414e428f90ca47441c683870abe0bdc27881db07c61d82116c0bb0182477462542058c7a06fc3ed8519072a05b429f84cd00de06549f8887110ea203c461921b0e7614442868189017603d48ee8061189612c421640bf8fb6146c26681bd0c3216541169019284a15f40bb847d0902183434384050cce003401e8d570f3e03ec05f80f4837f01bc0ca8199030650541da8aab155a31647a7811f082e502480c8edd285637dc6ba817702ea0e5429a836505c234441eb815f1efa21d41b888c31d2e1c349008f370c721554265844880df08140df806f0efa06643948595017a0a3c2a8919510661ce42db428f840a06fc037877d032a1ca44bc94d7051e2b3215ac535254d08160cc81bf056a1ca4037877d29ae06541168204856b20cc388422d8f9e4b42102c0bd24fa0a3c61d41bf80de4b3c4948753032a06640c181bf279225544a980bd16e62d3c58a866515fe0d94170921c837f1ca4037877d0fa24b3c49082b723a20e8c0ca81990306247c0df862b045a502480c93b50d220f1c0bb817507d6459c15a8313082e344486b93a5040a3ffa48fc107023e04b4627858d286518ae0cc80bd0e5201bc3be87d1259e24a43a983a3037e0dc409f88bd02be495403d8071284618ac80c93b523ad18ae6ee891f1ac106fe0cc80bd259e24a43a9892110ca1d7c1d181951302260c61e934f20320b94a55816b07ae0e341b2824517862fbc17580cd209e475c13181bf219103a637987dc817f0ab4074406f817e18ac2a8806f03321ca42ca80bd0b6e129c38894050e721ae4495892f0e260d6c4a583d710ea230c4bb85c7128a251c332497786b60f5c43a88c30e2625dc2e38af892ef4f2c1ad83d71dae21d437988c30e1a2d9a4a5c11f0aa21ae416991a306f64a34091949921360b9449b492f960e2cd459d82e50cfe18f437993c10ee524ae2a885950b6e12fc08f86b90e523f24425923507fa0c5c0af816300c204f4049909b293224d44a2894b05a619fc29f937a8e732cdc5a4873916e21ffe29a858d0de6533c1a584308e73047c7e4873910951c4605e811f263e1864a04941d1aaa1ffc1ad839b1256357c8d1871092570b9c1ad83d71dae21d437988c30e1a3c823ffcd2d250e39ec1b291a3072a1c463798ed68e1b14fc93a462b817e01bc0cc8183023e02f43158b3d12aa254c5b9835b07362c543328aff05c20f5c43a88c30e1a504429a80c68e1b212c07b86e916d214fc91946658b36047c1bd815f024601dc68b462b817e047c0378199281208b49da91a307d70664348901902d652bc0c183eb07ae21c4315880f0aaa0224265816101ea04c4962462ba8ea21cc43a82b711864e94315858d0de610c49198e548c5751d474692751e5d0fae425841701ee1ba44c88a7506ca190c76b42b593220b844e8422d823e502405e8d611cfa2a0c6ee83650736) (q (ReplayFast.packedGroup 6 0x39a40668f0f003a309c78a85851052232c461870d08550ac60df80bf019a007461380890aaa143c98f84cf05620fa46a842b18e52143c96987cf23ca15bc267801d037e02fc613931f0aaa022412d8e690e2604dc0668f0f0a6a136c2d1835f0c7e480494f88fd08122164221941f054a00fc712928101ea03ec15885cd855a1e7a287c0bf037e3c5405f81bf019a3c3c2c2801d184e022412d8e69026e14d49fe8d510c7e480447e89071d5a203c2f7816d074e06242d780bb094e03d2215cd51081b047ca04425b817e06fc0668f0f003a309c206931f0aa23bf42158ef1264a512c12d440d803a06fc05f8c27019a3c3c78a842b1de2161429a8a6514d2047c1b89409081a057c6a88efd00c2190c25a83e523da16ba215c0890aaa4c92066c01d037e02fc61380cd0b5a4c7c151c0bd1df9033600e81bf017e309c78a854b14ca29a42cc841727f620c4a248efd0dd23bc4246813f0b0e12d41aa850f1cd102fe15185cd003a06fc21582a3030603343948c09001602fc3b2867f29b110ae151842b0b9b4c7c066442b854600740df8c2127520332151c01d037e168c06685cd0856307477b855109b61bcc29a86191dce18f41518e5f026e1c4c39a88fd10da102c77a84c711590a8e31e8551027e22b42a884a7098e0a8c77a43e986f6048c1f4874e8c17102c25484288b9b033400e81bf085630740de84cf1dce131c77a840b0a7e18f425385910a8a173457981271a8e397c1af91e8885703342d680bc86d318f422794f0854b04dc1d88d20849f183430585f4803b06fc39481830266065c00e8f15054a1f6c35c84cd0a3a1514778824f0c7a18ac1aa836106d239a46a891bf001602fc712812905b249ec78384b108160304215462b8d723bc431e85430e521ae477887db0a8a133405f8107025249ec78384b108160fec030806501f603d46a882d305d602ec712842b8d3a2f9a1fdc15910163fe2127c01d037e065c78a82a50fb6151478784db0d723bc428c854302663c74756870f0b4605b41d78767278a248c4938889049e102c0c48f0701764772152c1bf003a065c78a814d286a3bf2123c4b108160304123401d854a00742c684db0e52033496887cf0fb6151426686b90b26150c0df818307f60d541b0836902a205544e088ab08561d949508901271910ae3ed85450a3a133435c87291d42393469b863d0de246fc00580bf1c1e04a416c927b1fce3a921fdc6f30b1a136c7f7863d1d421d941fd8107138210aca3f401d8e52033415292d10f9e1f6c2a281bf030618ac00e8ea68c571f6c2a286b91dd618f428e84cd0a861ca41aa836106d205547318d4b0de246fc00580bf1c3e04a416c927b1fce3c0200ec765037e03343ed85450d723bac31e872925a21f3c26685930a8604cc2d18183001602fc33f8107025249ec78084b1081600743bb855b0aba19b48e08e630d1e1a7470f888d0af61dac23e84810c1a1a1a00ec919122e007447781590db6018416980fa854b06fc066814d054a06fc0cb80cd0c3202f4773863d0e0e18ac37985430eca1ce447f873d02a21bc49c647398eca1bcc2c692a88e0f03340de84c7099e129c2c88545037e065c2a180bd1dce3bd431e840b0e7203342c88545037a06fc0a8815527ae4e7409686f10e0e100c3458fc68e7304b48f446f18cfe002a336c54306c21c4c94f462b817a3bda152d4351d45040e2608902819b06fc08182a5019a1ca477c8a5914ba105c78586f3023e4064206800b0fae18aa329c5d90d0d17a62cd901902be10342be807b0bae4d6a233c16d08371d9420d440d914a40621f4c529283d08b62578f3e820708b406681bf0b361ca408f901900164ed40bb8175081a119c37987d70c56057c03d80711a22040c2eb81ab0bd20fa2315c3170626418486e826f04c646bc89585738cda3f5a233c40d023e40640ba8177001650242c4853b1d4e294c6a587651a22057c1aa83711cc61c4c33f863f0eee0d2c39d440d823e50244258af3082e1ba450b8a2b138e1c4c1af92f8845b03340df84670b1214ec08f9409081a1bcc1168a4b149a3a8c6a387650eea246448a85ef118616bc91984a71cbe0dc43f58105250a057c28c8ee71a2212bc9b38ef4845b1bcc08f800b0b1214ec34183ed045a4fd475084a70aaa02249428f7d088611241aa91f6881b002c2c4853b1d4e103477b450f8e2634e2233c84b0dd2048410b941d15e628ac9428a170eca0d5483d442d8b3615f428791d688370eac122867f071a21ac3bb428f8bde4c4a13ec5e50d0d091e1d5869d1021033606681bf048e30246118c1d0eca162413e8c1d184614ec60487650ae509f609680f71836002c33f87770e222462123c0cd085908b629d858f09b61bcc23388c926ca002c34194591616517c48c40cd845a0a3c0df80cd032e3aa478587650b1a1bcc3ba8919116605448cc40cd86d20d840df8729030604b400581971d523be47328a5914ba35340b6876501ee509477687d70c7a19fc06686e90ee6243c43183410de24acc71094a7081d0336a12901901ee16641aa885109fe146c1fe91d700e6452c066947b202a0f2413e8652845b091c11681bf0c56106a388c5ef1051106e6048c23183a1d9429d841b0ae730843888c1b0de6162429d93b30eea041c48c83fb0bde129c988441b983a166c2c4897312e2) (ReplayFast.packedGroup 6 0x50440cd8acd02763fcc877817312a2253c5a683c51a2e035c06e8b71022a40621bcc77d0fa62e245c287b50e3650440cd93d5159a2c9c5a683790eaa45243748921056e240a83dc1471f61396e1c783a31cb5092612492089cb743bc5744da99b8a06545664d93a4061e7a215c8d9085535ee2c888d9291135ae381860305f9358e25592fb1cb6231a3cec7190f3925e64bc8f170f4a3c526aec6070809027e2a885bc80b7027c0f4805b0a592c065808d5d1c861eec7104d5d8f821ee47114b019c9239143e38e248097012c13c488588de2212180c2650601069613281a49073102c91146618f8e4022037c7bb00dd06962fd923b1032484c33081a4905b1b7c0d447358bee09e20e7c3290e69069e0f88278800b20b441c81cf000a069a4eac1471b260fe62bf819282371ea44e3407589960fe407b83f30ec2046c03a86e2842f2c044ea8d73042e2f146a7819518e618646c48d5d1ad636a46b1907b0952113c20588e7244212446bd869d0176349c1e08f2ea0f727546b98217178a353c30c819518e605cc2ca8181020e36a46b18d5d114247445de812d1ae136a64ea8d73042e2f146a7819518e618641dc8173099a1f6c80c851d260a3fcc8e780fa93ab085c5e2819b1a9d085e10b8d7313aa31cc0cc8d4e93ab2c0410b8d731a9e275483d8d6a8f0f0d0444f869913ba061c3c34217960216546d48c730aa216dc2538d79263e47942638d631aba35ac2c7844f0cfa085c6b884db07ca11c444a92a11a81275e070913893ab275c4ea819b178a05cc10b813b289e370c6b88ff31aba40642c28531017612bc6b1844f07ca4efc450889f112e4744463847109de4c4c3b78d78a0f741ec5808d891ae6066c8414d89898e3622841d26b178941ee0698b00a0c304540c04217842e27544eb8417160118460b1929902bd085e4ea82168807212c7e48611024216642a5815f080606f2092c54b1062105c09247e9960201bca23410f81fa13b436f810f0fd21bf2442c10f110a0fc2827cabd205b065456c410d81fa0432811c00b03362c5280fd3c91589105620a844688b7116c2524841895a210280ac44f09b64b32808cc750cfa31b2804c53b25613ffe120823900a607aa39ac817109e4c8c2e481a8849714ec31e882904961cd27f7c0a504a53f1e39f8bbc9efb05b409b83a7031108ee189823a8b97152c2e5491f8b5605cc48f4f418cb647c417a913c93bb227c1a089dc8eab155c3aa4f33a0463ccc80f803520593cce0168031210507ee85e90cf03f642aa797c1730c69371e05b8dc69da319d412a4e5b8b3e161c9414e2f8e2a1ed49054c37986e310a70cc3a12535364e391879e93bb1254249850d13b9362606993cf0ada15c424f85290315298e09d81908fbb36446c3858f0cfa1edc3ee8d8b037a15142c884a7098e133c6c48d850016084c205844f0a7e18f45e4829f06ce0f8c53193a1122a1ba43b947dd8f6e361c37987dd0c32361243ecb051b2636443d48d910cfa163c6c9875f0a9e165430c85b71b0a131c43e4d838a9e1f2c8d8487d9b121ddc43e88e688eb014c11181e684271edc0058d870b1e084c6c586f308ea35fe47f82b708623602109cd8715e635fc229871300160d6c33e858f0f6e084c6c6859125ba14fc6c291e5160911d63db86f30a6a533c3ee84751afe36148ea80989ac3153c3e58c7c9a971ef47124d398f7a39a2696c13f0e360de4a1146478c96191c3624d259a4a0ebc1ca8f089a4b3a941d18ed09a431a6475747f98b121ef42d341bf837e1fe268bc7bf266123462a988d0985714c495f48df8a62237a5dfc53b28e92ef629992b8976714fc94849e38f4a278a1fbc53307ed2dce20f8d8293a7021c4e94b698f624c1a453c533114d2be63d8930c9507493c3ce4a75887a00f420286110ead294e3e48f0e949719049e149d1a4e209024e3c75f0eed270635589008f0f1e1c28692f093231ef478c49798f621ef478e49778f7a1ec47ba485b8976216a0ebc2eb03ad252e2c485851ed91a262a486888c3f1a3c25e42a58e460ef415291ea817f131405f43db8c3e0f6a4a2c3e5202124be1d58e4c92571bb4751491f89c64a4a23ac36508e9241e25d8b56920716240e9490181aa130422a84a091fb0d9c5fa48859006221246fc58509dd139627384e50611169e3b2867f0eed13e62d38bb287fb0ff427c48819102237a082c119020912f622a84bd251d1c1e31f870691cb49a498948a5a01243640f990fa91470ef4a14835090cb18f49e1485b89663ba2091c37b0245210634c924512252046451921b0c15202e09c811702c11f461b791be8eb712ec25c8ee68e7b12d470c4739a9464722383c2e3292d19ae37494ce8c570d6c1b38c008a1f0f9462744f58aa2502a221c03f09e90e7e1cd839e885713e48d9866a88131c3c90643e9898249ea158d49d18190a960d881ad06a5096e07980fb0176129c24841bf8746396a066c0bd185502fe20984a2803b06fc00e80bf14d2299461380cd1e1e0ac4778863d07d24c7c2a88efd096e096c6a8808706f650240918167020e045c294813d241e008c2058f07098e4d9a12dc01d037e02fc61383e90aa20ac4778863d04b639a43898137019a3c3c29a84db0e52168c386835f11fa4a7c42c840908160a947838e25098e128c47243e9837e02fc1588ef104b6)))) (q (q (ReplayFast.packedGroup 6 0x430c86090bb0be613b42f843318662411c8aa9145225a454427685ff0be303f44424331a3e20cc4137914722b643b427681f515f90cc68269045208640c481f84ed066207d4697439f872a0e7a0dbc9dd1cb652542ca811f211e06dc1ec8083007647c484081812042098c13790870ae642421ecc0ed009e165404984c30302028e051817301c906de2a88dc51cb61654419810f0bf22774a4a811f211e060481086b50442069484090870d16098c26491f0834b165408f81810aa2371472d8595021e20cc2fc811f13ba05dc0b981750d6a08845b88b87083e186403c8439087e1ae40db8f33170a0f640b981a5227e18cc8fa41a5a762475c0d68701206e069481843d9a04e4314860809d0be211bc1ec4b878cb62e1432e91f1059e061c85f4b7187861e4c165934103c108860bb857f0af2047c41985950b524c0c1298fd70442178c5b84b85a11e411c8a890c3005a1c0604e80b28d6b047c2a881ab0626070c0b185d5140102ce13785fb016517e608f800d001e2364041807b007a00ec32d9425030215f40b985e1211e430c8239145017213b48aa828909064544137846f161d178632e91f10bf2409c84090c1017213b486385e105120964862865384ce42c22fcc5790b5217e4319826f04ca40dc98186b7209518ce8a390492122098c05c910d09da3f5c2f0915a8bf315cc16783c30f260b2c0f484358b9e194a167c2cf04c6061c82142cf830e441a144c5e1050d043e2ca8e5b023e17e40878083024600ec32d90652036060483991f104de098c83a857320d1043e2fc811f284a20cc1448f8513ba37142a885a9021e4fe411086a90d561e3c20e852c844315446e2870113ba16a435a93ff059e1e44296843504410b3e3cf82cf0c664ce2380c5a900361774a1781e90f221e3c167410f8512047ca12870120c620cc72d814d027604e45b885d50bce0f74184870920e241ac83c85fd09da00d40878aa1136201bc52a4b719b8a2dc450087930d692dee9dc949f140117e608f815f0bf20c5c83c45f9829a277472d811f1f7e057c1bd8b7b0d1641d483180290bf2418c80d830b20d60c4c0869065100609bc40f923a96f7418c01484c90cb60c2c839906b062e0c4c086907920ca200c2f9820d103e09e2380c11f0aa2371491a87010f261ad45bd929502bd2dee2ca85cb0aa2047c46c8dbe8e0316542e587010aa248d48fe811f16f623645b88dbc96f7154494081610f3e2dc400885c096e304f45009431035a0b1a20ec43500aa1072500c13d213527fe2ff93e08d6b06b40d782ca851320cc14442959c1e324c1d38e0285132dec7c285510b2a0a248338d970afe05f45c342898b2a365c6e28b7b20de16b42a88595051241dc14a8a630afe05f40ba879f0e3a4a04184906b0662380c50089ff191e4ffca024289a0de406c7c2878b1b2e05dc0be86b520d22e1c8338289170a41ac1868b7120c92e1e2d492f3251a522a5c2c38505120cc47004b7b96f63fcc1e14b7b827e04ec1e14b7184c621f61098d8c8fbb190404c42138fba084c9688b0484271f741098d8f0a9e2dc2109c7a10fba364400582131b164ea4582421384262f241b387dd0d72361431e86f30b1a35fc39b47dd90fa363c3ee8b0484272c1498f82131b1e21f66b0887d0015084e2a88d9104262dc63ed8b0490fb21f46c348a79da24c043cb488188f21a2a42ec3e5114d108e1b6885d10590fbe01485f3084613b41f788810c892d9e44f8341122614343c0424b8f621c3c1254b5d8b2635125a6c63d08112cee15b85a6817302e45ae4b278a7212d4a62827b84f64bea589c765081d171e3af8bce81af1a7c2278503263902e605c8b8b0b8e035a574c0a10afe492205ccb1315d22e242e38173249202e45a64b13a81e171e56687a10b8e36a45744acd97122b344eb8b8a959b2d342e38ae90efa435c5898b870a9e06543f58acc9627171c0378ae893af2e242e38ae91ac201bc5c345c793ae2e1c3e28b131712171c5a64b1393ae2e1c0a3817327aa3ec49248b27071e2e2c5a693c70f5e24a43a98833159a0d9c16f83d693af2d344eb8b8880bb01740f349d79ac22e2c3d48b85028e0e5c2a789d71242249415b88371a2e2dc42ca8ff30b6e4f5435c80bb094e12fc5938b6716f61a6c8e549d78ece1e148a48699164e275c5bd45c796762e145c3835b0722171c5b88d172106246a2e3cb3b170a2e1c1ad8391162621d44618b3b170a2e1c389835b0172171c35c8b66a1af2e2c59d8391170a2e1c1ad92731252420e3a98b12970b2cec1c88b85171649cc494875321062b341ac8b13a7e22c4a841cb3b07222e145c59273124a23bc49082b7017227742538d1716e212fc5bd869914362c4a5c2cd610173420c5c285890f822cec1c887652822066c566813b21de047c0b1894f1fe614bc2aa8b8716ce0d6c38990d7164e43641eb8875118602e286cc2d71625435e1e080e117162dec2578e2ea1072e141aa8b3b03362b341bd8afd28221f041c8908321930b9c1eb508382763fcc05d90ef072221c441f834124122e2c1e08b2705b6071c14c82451625396e3e58dc493bb154445649518276253e08f837986fe0f5206bcb8906f22cec1ce80d686f32e145c485890ebe066c5668e5b06f22e1c3878b690dea2d9a481c9dd118d035e5c28b3b0f6a49cc49082b70efa) (ReplayFast.packedGroup 6 0x3bc078931f0c32131c9359361026204fc18081e9003a0cc4211835b0e260f62211cca9194a32bc379843287b300741ec8cfd19b219f427443d9803a14d42c583d919be101e33e86f325b90f662c58535003a18f41f294371a261a04645433199aa338c6728ca70a7e18f4205859f09b646220f4ce5b0aa2371418085950f422774253800501be03c498f8619098e03bc9359361027e0b4c0f48ce91ea639fc1cd92b706623b146ef83d7073f34642d341e983d20cc61aa882a8603186498f941c83d304fc08f82d3030205ac0f48f631e763db46838e9b089e14cc1f2840b0b160e6c1eb887110e621d444f88972436488423886b7084d07a6169833103d233ec74783011da90cc66798e871d9a0c061cd905d1a2d07a626d858f0b3e113c0f488b906021d9465f4301913e113c26d858f0cfa4a84a1c8eb91c2a14cc1f2840b05d60a7c3208d4083d3163c33e8895121e11c468b83e51d71037e00282d313ba129c6e287a10aa2396c2d680df01de03c498f8619098e49ac08f815f02c20d5409f81e91e323aac77d8f05199e163c998844f283a243c7da8f0c83d300740f48cc719a2328c29f863d0cfa1dea06fc0df023e20cc0028e5b00160bd41bd93fd004a088c11083010362175c2f28a4714ca285c343863d0cfe458c8ba832922010c060028dc505ea0094030855127f204e4294811f251a048c9fe82f100b6002c06f82d30f42396c4ee85ad0602134c35580db0046269405e8a4c860337143d0859513ba12fc84d939514d22924528938f059f19fc9bd40df906616540028dc50aa2396c4ee8a5f14c2037c33282f481bf297c1648e671d563c643d08efb0b1e50742698f0d01be136c667800b05e20bd4a6286ab27f2243c294850085934ff417a42218cb608cc11a815e83d33b9c05e8cc4834b163c29983e509de22c4148889b122a27320c3c13b0315037e2d4817321de04ec0c580d90f22037ca17906081cb2d040378adc800b00142a885951cb6047c0c0817301ca061c0d2837b27fa048c946949923ae0b940f0c9f513f201bc4cb4187823e50248d140e5823e37143d085ad0016039498f940905c6061c63440e5823e1544072837b27fa4fe40919499128628020d2c2e715ae37143d087e8830f353c05e8d46821f468c00580e585c62bda02dc3c121dd00160028e5b00b60394046808100ee07b42ca814d1066047c1bd8181293215f4a0b909b0baa179c2f183dd29421c243438323090608749d890ed22b642448a8912f226a03f4398832908450396046808100ee154491a812121360deca4c405b804a0012021cae1017a2d62012c11f23f500162a885951cb62774002811f02c2057c09e813b030215f40bb8313062e212c01284c9263e12fc32d80e5021e02e4021908f170a22040f44043a796125a012c005023e057c18b884b062616540c08177061615440b0813b027a443c940880b106637143d08e5b029a16b42d4868b030e186432d81e1004a010c1ff85cf0ba2016c7eb81f9034a0cc432e4187800a047c0af831710960c4c2ca818102ee0c2c2a88161027604f48879281101620cc6e287a11cb605342d685a9030e08845bd92e12706101c2eb91d6844300142a8811f02c204ec2ca818102ee04f44ee85a90b5a053472d8dc50f4220cc4059281221e057c1858313062e212c0c384c301ca043c3458043086e2e1411082c9017a18fc57d42c98c7e2b5a110c551023e00140b0813b1cb62bb40028551023e058409d8595030205dc09e89dd0b5216b40a68e5b1b8a1e84419880b2502443c0af830b06260c5c42581870986010c1f1816b094e168c05c8b1716ea2d445c98b7f09b6163c227868124ba11c20c3c68b0cb6078402183ff0b9e016c0fc8187042d078632d935708023ccc0d2865d0592085c0fc81e12915061e0c380bd15f506de1cf81b719420e4c64741b787220e6464841a5a11e430c8a8910b225a0c04925810c830f1974808915082bb1794230402d8b524dd2002c9dd036e041c002808307b21ae4016400593ba0014076931f005b1a2c0d24005836e041c2ca818102e615e46e28e5b0aa216a4002810f005a19740c3815d012618442438791062642fc11082cf1e810576002810f1b8a06dc0838595030205cc72d802d0cba061c2be87a10aa216b446c803d093217e4241815d227602e427682892281126605e8497842e19045b5441d87ca3bba0aecdc5007a15442ca81b7020e06040b98e5b005a001408781770afa50944ee84bf090610d43c8803b007a236400685790b521074296813f0bc100b6002810f036e041c2ca81810afa15e44ee8e5b1b8a52542a8814d0b5a16a4823802d013a057423180b50ff6126c0cf8187227a1e44243809311b200f40f480b8890f04f446a41e9a28a120c276828922a905760838d7b01721aec8a284ed22aa0c74a348b84800b06dc0838595030205cc0bb857913ba396c6e294950f4215442d685a90efa013c05192cb0126121c24c84bf092e09d401288d9007a00ec0f4879105720afc296815d0be218cc823913321d6454c88581f10c42198c13186a110de0012319c65d0bf202f410b81f5041643922fccd55042e190479145f1a18642f4854865d03fe0cc610b82c9817a35520f4c107284a22340ba814d0f3e1c8438e925503d20c2416483170ae60cc481390c7218a)) (q (ReplayFast.packedGroup 6 0x2c6227ec12709f9123620b848c823b047400548a39766248a23ac723114611d24fcc3c101a2298a4fbc40b09520b7c34e94b9234a244a2fcc1270bf104764fc89f716e237c45bf8df70332322c09d944f24d65134203840d023a375405d8de91bc202648e68dfa96ff2bec24c4b719062105ca0e4afb963216e42a788a90fb637842ca88ad0016360c2638dff1bd22bec34c88e7106e24943c287671b6d2bee1cb8db6951b12b433e8a8c93cb2d9c487477ba59a4cc22dcc77b0b72001430c8b0913ca1864005859513ba12649f484a712a22c6c4548b1116322b643c389e7921e345a4f2c6190d722c3a3bdc5b909322c342dc8dd51cb6375c3af89dd094e002c4f289e70aa222a498f88f9098e372c63f8dcd0cfa0e8c34c878516ce249447488370dae4b6c16991a301761dea2dcc5b9161a16e46ea85b900162bec6e587db0a9e374c4228c7f2752373c29792d111521bcc3e78dab1f5e356c6cc94d312292bee2dc800b0b5a22a46ea867d15f62dc463f8d891b9a12b45bf887d0d3a0b7c36b88eb056e345c6d54b7f8b722dc463f8afb1baa002c4058dab1b32345c48783410712375c5bdc3c125ad2dc62dc88f717a12bee58685b98b722bea57ec5350de6448257dc61915792a0e8de8bd68b7315342ca85b7094e4fa42dc86190d72002c4548b19161e536c588858f15062c6c546c75f0d322d9c487811a9507002c8278b1911521f2c7d78b17160e0d9c3898301237a275a500c1471b3526ee0378b98935b02f458b47918c1601843c849a7877e51f243fc87f1b8d050e29983e50952102c0a148d58b1a23524c8c19b17b5052e00d8021029650ba470c7190aa6191c3ac4207a1ea081c87248d58a6613ca313c7190f3a189c3cc48a991aa22a46b088e092b715fc0c648e191c2002a4abc03f080122a63d088a905822352454c8a90015240e0cd800a91ef065400548e18f7e1f246fb48d580161f1400587bf1bf522e62ca85ba91631b945ed48a9a6921f043d48df8914b22942579210914b37442558dca9137066464446e5832a3222370c6e10eda1b9419142878cce0a1a0e7c0fd039d2076112881c849b03f4126488180764bf2035c64511c201aa088c4ed006a03f436f811090df1cfc7aa8a8f151a21bc6218dc3079622043df8f5690df066c7a883b902e616ac39f8f55151e2a342ca86190a9e22b463e8d891e4e129c3d08f4308160604440871b028e4f547f983451c6a1acc05d80ef01da1b8c16f869d1f4e2f9c7a58dc70c721904437823f1acd157e043855e91033a0c4408f4b0e7e13ec7aa48858d820f5a440c88118860d647ab858d1d920e446f1839f873e4fc2440c1730e7e3d545478a8d0aae49ac6e1888526120344140925f1ea23d2c71a83551ace0b6c44048858b2a365a39fcf570f76226c7a5806f19da1cfc45288851ea1229639f889b1e9601bc676813b1fe6163437987bb151e2a345bc944f01a63c9c7a1931311920adc452473f80de33b40b98c4303363d442ca873f11363d2c37987bb23320a4448a88a59ab63b2244dc7291136535c7a8489b80de33b40cd8c430a96048494a8280910b154408f886f05012206877838f151e2a341eb887916f217bca2780d326ca3c9c2578f4290df21bc7a8819b0332310c6768b7921de49ac0688371078921be7ab8ec906aa21bc7aa85350de6356c15b88ff299e1cdc741836f1ace190c4288f2690df0dfc621819519da165487f48518a9a1f3c63e43778aa61c6c1bb8dc8908b1f1400e46638cc62ef2415d2490afe43ca405c0d122711fee3e280bc8fd3403c296455f8aae157a3c8c40b089e096a3bdc08701e51c863bb828d0f091c7634f90a08d6b240c9b2455f8702059a2aec7ad0a7612bc2ae931b113e20dc46389250b5e157c9e2455d8a761c3c2b2855d24151a8642288a88d133fcc2d5801b003e52949ea80e68cc722ac44f92208c674b6454145f98e0a1a222f8c719248d17862ab837f02c91736347878489d30c2419144c3825a214224dc599247112666e28497800a1f3a201c84b0e8a100a230c5530eb110de303875081af161c25580d688671e846e244078b3605cc6e18180836306c40d683488403101c85682011149101e0d9820d11490f661e080e10f3e15ec2bf84a50a52064a1bcc58d0de623da179c139022e0de2164c7c3132107a609e9214800b396c00281e90066047c2a882f502464a344ab8959213507861cd83951cad037e22c878d0b0100ce01981e901be00142a88e5b023e0bcc0f0806f05ea048c946895b12ba426a0f0c83305a637143d082c903c233aca0e83d90de633920f0c11f05a637143d089dd0aa212fc17a8123004a4a34030840703c226ec4de909a83c314fc31e81e1213626b4219899483c307844d784338cfe3f9a203c9a9134e426a1ecccb7194e33541c8835b066318f476b403388c600cc94a840284430584118816280670f644ee8331098637143d085ad017a118c0f480df000a129c2a885951cb620cc08f822105e6108c1ad840703da4fe4012822304520dec29582f10d1619f435590d121ee42548ba917b0bee00cc025818120fa15fc2e6440783d20bd400243d99b8a1e842d680bd03d200142a88aef05e704ec02d93f905e50cc600281e908c6277416484d28603162c29a840683d3037c00282d313ba129c6e287a10aa2) (q (ReplayFast.packedGroup 6 0x4e423a0cfb10e823fca455cb89217e42d412f902a8867035c010834714d210cc9da8a4c886729742f185e70bd617742ea937107ba3f2452a853109b61d946b1816d12a2269206bc02101ae25ac4d240d780420d1c21980d68d131a643f64433889e05b42cf8a69128610cc45085950c32360c52488e714d910ce3b283dd116e4e7452a40d7804229342a787db1285008645580d714a200840b683950d120d1c4c6843313ce113c2cf83dd1f9200145518a711572526c4be49e795164c7c4ae44338d12035c4558433131922ae06b8a5100421a241a388ab0a9e279c4bd87db1261279e3df85e30baa118c227858f0d0a2a3468b867d131e243c3e58fb9254122ae06b85a526ee294401083470bc617744558005078e1ab42ca8005072a178c2ea89e70cfe1a1c8c8869927122a3a4f3c937263e27aa455c44f0b1e22ac26d92a113cd22ae1ee87bf1b8a1f2c7e4858f151a2a9206bca510042035c3448347130629f42278a9115591dbe2c784db07ca14cc9508895115611c43b784ee9523163c1ee8d17121e3f2495084db153d29f606b93b5150929c63b387651571294606b868912a2260c4b5c54f0b56138c2ca817318fa1f2c9c8491d86ae4322010c0d7136a1a244b080210026006c00f85a526ee266c1c88bdd1362006c00f80130042500c2c6899b0b4a0d1c1ee85e309c617742ca8005137e1ab41e393910d320b448c384ed02fa426206bc34701ae24740cc896b137928961cb897c92d728942c487c10aae179c0108199137e24cc1cb8a5112d61fac1844a5194a2243a512c5890f82155c1ee85e709c600841ef802d061206644998fc9136225ac48c85ef26264d944d484a726fd25ae00985d508621ba41bf811f081a070c191491d81ae1a240cc896081af1a241a3891d01ae287c4c685890eca287c27d897f0922232415b87770cf60f741f08d17275a25ea248c4b326c9035e48e8689068e178c2f38a250eca16243b68951131e0e5c0b9891f0b32166c4bf897b0a6212ac22780d728d638bc9058969118e25ac28683bb113e1242512c91d0b561a2455c898d26ee289490489270bde0d1c25983dd26ca3f245514a51868225f248ec7c10d1224744c68a1f82764ef248ec7b50b561a244c79377027643bc7f983c501a2257a344c5e70bd6175434485e30bba24749b84811828e007c00d93d501ce3fca3bfc3e50a6e198c910814f10211a261a3877f0d12287c5288195033624cc4da854f0fb626ac2c78a8c94a306544df4a1f8bce1dfc2f1876d123e165450f83470efe179c2f186890eda247c2ca859b0b06066c5468a848d131dfc2f185e7032a26f43b6891f0b2a1a22248c491028e432a519c35927e1287e0cd8ab092fb1d9c34c87848eff06543bf819b1ac226d23bfc77f1ac2066c4be49af9f5e4eea4becfaf14451dfe6b0835907221dfc0cd89f1276a2a14a62894da992246a3bfcd610d13066c55643478d122a6c4a683471ac22a521a3c689153625343bf834712fa29441ee836714e226bc5198a991f5e287c389939d18fd1a263448a9894e30d1c4be819514a11a264a6877f068e25f45288a93152229f448789150682230c1c48a71143e2a5438d854f0d1129f65498a910b1a294408d894d0b2a19ec33e938914f92a4e1ee939d12991a265d98688929b0d1c4be894d14a129c61b3870f05691dfe1a3897d14a21dfc4a6c19b15251dfe528877f0f662a6a3bfca511ac22a543dd8a988d1306544d7434797162a6c5288689135e0e8c1a38a930aa20f742f185d50efe3f24548894d0c321f6c5388a7d07ca2a64342867d078e46123bfcb8b1536294434489af068e2a4c2d29377152a1ebc00e894c8d132e2c1a38a930aa2169409d942f1916287c38d907b1fe61a2419f877e99172e2c1a38a930aa204ec2d2832512a2529263fca9111ff0ad437988ff056e356a5c5c347000a2a4a1a3ca99068e2a541ee8fc915222944379806f135e43bc1c78b8b06f22a6a5c5ca5100de26bc7d78a33143e1d94389835b0ced0d1e528834715364ef409d8c7e868f2a642ab8a51068e287c38d8bb318fd0d1e3af83dd1f922a442c2853114a20f841ce8e2f094e25341a38b8a98ff06644d744fd8e0a13f22c8c591272913f62a584fc97bb0f747e44bcf8e362ece2d58147285d2e2e253937f270101fe03f80fa97132e241348263220d2e26821825d2075075617881d505e92e1e814903904ca415a5c2ce4707263b7a44ccf090d3a389a212c6690c3501b6212806c885314dc33e858f089e12b420583e511e211c444c921b029e10a23f6c40b07ca1fb232fc7b727dd183634586670d0e173c306865f0d6103a63db80e893874104814825d2071222e4ab81808c17102c1f2844f0c16471c2484791824e270a289c59f0816136c1f2886d0a26222c41b87908eff15443bf89dc96ff04eca264b19846e4a94120455f8276157a35ac4b30d321ad257dc35906b62f6a481c63d288521ee0f89132906b1acc8af411d823a2f7441a89031bed20d657d8dfb0b7214fc41a8da51632322c6db811d17ba22a49ea8faf001636446ff83670c7a21ea58cc11d11ee2f7241ac11d17ba20d447b8c8a94c7136c3364835823a2f7409a8a631bee2bec6fd871306c22c6457d8dfb0b7214fc4548d891bd2167c20591bd1be2136c41a4a63823a240c5ee411d823a) (ReplayFast.packedGroup 6 0x3ebc45b898f151a25ea2c8c811067114fe00f801b0b5604ec8778ff30a7e52921a5c34b2745156e55684e30efa4fb49c88599153d14fe1e080e689ff1554a059420888f04ec3a7434b86960ad2214c0210026111c554834703f210a41c28aa10aaa2aa41f085e30bce138c2f583df0bba17549b884b326ca231c4648341056e289455a8199137205cc09d90ef15661e5468b859b150d137e3d98a24888f00840fc861912b107e60fc802100260d1c2f185e70bd617742ea87d7088e4dc426f8aa914f2252c55984b32622232415b85a713e9137e2f385eb0baa07e42f185dd0042004c3eb844726e21c24a5084df14ee2ab49cc8a9e89bf179c2f585d503f2178c2ee802100261f5c22393710e1252841ee84df14f62a8c31e919b235a13b4851811f0759137e1a38021002607e43eb844709662efc2f385eb0baa178c2ee93710b1216bc46482b70862169c37989ec88f7051c3e8444780420d1c2f185e70bd617742ea9371088e2aa453c8ab309664c443b2858911920adc68b8777150e19ec2cb9388888f166422385e70bd617542f185dd26e20084a508347272a260c4ba8fd9095e46849da84d0888f179c2f585d50bc617749b8802129420f741b38599025a13fc223831722f1111e0cd8a76888b1bcca228d5a886704d433642578eca167c227877a83f31694271859503f2095c0b9939084af07e40098021068e095c53c8ab513721ecc5128925106e239c0ca8a87130a4c7c4ac42578bc617740fc86ad0042528400983470f8a095c4d489bf096218f434c93f3233e26ac266893284af004c0fc8257108a06541a389310c7a12c420587c50b3e0f742a88fc912be2b349e3870f09b6228a12bc5ad0ff629bc0ca8975263e251a0fcc013004207e453c87c5000a25d453c8543273e29ec53981950de6356c4d489151f5e230ca678a1c83f30084a508013068e102c21981f9273e12c412b847b088a211431e89bd1362488c4d544458b3e2acc4dc8aa1150e1d942c78d1702da405212bc59507ba0f842f185d527261a120fcc5950bc6007c2ee85d500363ebc48f844501a2095c0f589af088e1e342dd92d101de03b4342942506360c5411b81f9013227149b689ce888f165448f8fb10a3a22b407780ed284a0c6c18a82371156137a219c347081600142ca80210b3e007c00d84331022247c9cf844501ce0f047d8851d026231f449887a112b202e449e863d14c511167f98f2f0a3a1e3463e4433800a24c40ca8932830f03440c3442983362612207c19b12fd0eb60cd898c86730664499428b825a518204fc393081d02563f7870c8027250c145802114c20ce452e83ad00262694223801d14c1004e4e48a61068e004c3d0939b088a18fc5248a190a7e102c258870d120a479c7fc842700ca25cc98f859126d1004e4e48a6107ba004c2ee85d50036027c96992d1258625cc5248659012a4da4321806520050eb60108a6114da1eac1a3802114c20ce452e8a6d075a1c3c3b385a5051610a4a10813b263e15445248a4d294a102c254844f1016487c34f8a0288530d1c0108a6106722974536828b1392004c2f185dd0baa006c4b9939b0caa1ab431f8699149202540329012875b27544d24339804229841a3843326fa12cc21483390b0e29340b988b686732984536870f0ece4df429d920b07520eb419c44338042298429d85ad051627241a3936b096610cc4f585af1196230c34a8a19088b178c2ee880b0d6220aa219ca610b5a4dac21443858a8e48d2145c943051610344b943399432202c501409fa63e293404f92d32586129c5248a5514d218f441c428b928600845308775004229842228a1906c204d438984330a86250c1a3859f07ba178c00f8a511492102c258828b04ae03445388339253e136c2ad8a5520124e7452e43398bc6179c2f585dd0baa0e12145c3471286008453085430866111450c871306c22944524840b294204d42cf85e30bce17ac2ee85d50516280c06882eb14e20b1c0e28339070b1e84963937086730d8409a87130a864a7c19c8f9b070a3eca538c38f078229b43b387ab08110a2e5308a190e260d1c2f185dd003609d40f586b1051529460108a61068e4e6c52e936b096640244f5c58914d10a2e34e859f2942292489191031f6e102c258828b11123562222c4331286008453083470bc6007c2ee8445083e52843ba880b1406095c358869d2246091400549d58f5600723bac9a5003a111e3db8a68848f05b41234445804229842a1894314924e6c9b584451f5e10a2222c34700424e6c52e84b30bc629849b585dd14da1ab43ea87670d324c5c8d38927099617bc97d8a4c8867250c0108a61068e0f742f183df0bba18e431e8a492736022c52e936b088e4b8422284b30a8e132c52a8a4d0b0a4d9422788c715f2227c536843314320dbc8df8a030d62065c98c89a501760efc4ea4433a6ca232c4618fcf14d110a600e89a487f31dd415b922887db0efc050814707f1035e29883ec8043035c01083470bc6179c2f585dd0baa29744a189eb149212bc21493af26e219ec53487650b124c4446482b70eed10a64f5802114d229341a38a49086625cc21484fb14a927ae219802112e6035c52e853d068e178c2f385eb0bba17549b884b314d216242d788c9056e279c9988a4c93cf0f741f0859b270d22de2d584e30b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c08081d1039618843128275034e188c7d084eb0fc221a41c687650df223747d241a787e211a423686fd0df61d9439587330ad1044e0a884ed022500fe41087f51f0200fc00084e1034e07347bc843d08721aec7ce840508f2173c2e88f9f0d8e3e9435b86cb1f423e3c1578804839b00bc0f88049264d069e7c0802f03e2069c01fc03d007e3de47c3804903e5069e7cc8823118220843fa857509c215ac0d38f9d0c3a073420f92790801073632286c90d7e1cc47cf8fa1050e3e8a0d3c4e1087a35747bc841f009201a2015c02b09c2069a000c4e10002069e30085fb0bfe17dc7cb8f9f1f463e743458463051211e47d087431f321b0c7d240018002209c40d802b834e00bc7c040019f2a0cbc0f884e1039a213c40c8001226e07447ce85bf034e00dc0158f97087a3de2000c1f109c2000402481a70e6a3de43008f9d087a3e5a0e6cf95065e14841aa8523038a0d440f884e5039a4c8c13f82931ef23e3c7c180eb079a2cca272cf95065e14841aa8523038a0d440f885c909ca3e440d4922d000e072c1c983ab0af2148c0c68ca289cb14841aa8523038a0d4427245178a2a145a0f9c1f30056054c9a281a684bf1a7c134826d04be42da34fc69f205e097481e469f84c209ac81245fd8bfa3bfa342c537245d19b61b2835b18c9196629988d68cab1ecc3df8f748c673cec3e08f348c37166c93c45fd8e7e3d522f5cb930f522e522f3cf4f0f763be22e3cef107ca3c3a2c8c9c30b2242f412f90b28b2309a41319104886f0ffc94b8436819f1bcc06745878b0e16445038385127116462c38013142216445068595273e4fa450480e9140916462c88d610b0d16462c383fd1271161e50589391406004c0cd819912d22dfc4cc455d92860b7c49c4295836e0a52059c02f0165156e01787008a7f0dfc40643f7896e0fda281c027247901fe265807e822317f408841438b16050a274c5451af5133e39188a6893b1ecc70c407593ce01d206bc58701ad118e333861a88534e1400943fd893a004a1fdc54107f50fde29a894487b31edc1fb43d188c62dca1a3c7bf14350cfe3e18864860b138c9c843018b1623c20c2c3a303090b0e2ec81ea840f09bc131910c83f70b0c44141f78b2e0ff20fac30522c107be0688fee81bb07bc06e81fb03ee07fc86141ef83de081c101820b21d507be85590a9042242ba06ec1ef03ea21ea007c1af02f2003c9ab825300360374225401f8b561604291818c801f06bc007801f014a112a12cc5d1001e09620bdcfef04a605ec31a42978e8613a2141c28304d609bc818904b052e406a141c28321da456414b9074850709a481a828320bd0ad66688ccb0de6333a073c7bf0742171a019c6ab07b100b61e086ab01c218cc1ec87891b25009637987368027004c3d08025005a00742144013802600cc0128a3d145a37142674033802628b40cc8025805a00cc009896f004a28f42c881730b2a247c3ae8a2d06ce039c9248a41273e28543dd8a350e2616340a5c6f324620ad2073c59102e6004c0128a3d0b2a138c2d59390818f031c1e683d3227d031e89a83d122c900ce2c88025005a004c51e80330b2a17740168729027616ac2a8942f0bce1c9c2db8173027616ac2a8942f003e006c0c6818b07760cfc07380ed24cd00960098a2d0a06004c2c88a2d029600b429d834707ba04ec0b98fc921de3fcc51a838f017616140128a2f262615744658a451186492452080c7142900962c8802d0e521554012802d0e52204429f414b805a004c3e38a2c805b156c00989a10bd600b42d283010026052c9bb84cf832a25ba0a5c013142a00b42ad830100260d1c0a58a41148a0e6c2a787a90b2a16dc49f84cf0fb628bc9858a308297153c2d287190f9637140a5402d805a004c51e45eb802628b22f1c54f0fb5156e0168301002625ac51e402d8602156c0168013148a28b450f8503833625ba016c02d0bc60d1c9bc84ab0d324e2c28145e3802628c22adc5910026156a2eac08923b1164600989a08ab7066451645038b0e113c2818b670f02231c28285ae805b00b418044ff8d321c543c0402d805a10a6009893e805b004c016896f033628b2016c013068e28b42f385eb0baa16b42f185dd26e24e5c51784af07ba3f2451a9365118e0d0444f840b005a28542148a45143e06644d04429873a4bc2016c5e70bd617542d685e30bba4dc49cb8a2f095e0f747e48a3526ca231c2c2855709c60f7c5e7802d08521e1c52244298aae4e5c0b4940b135201844c98539095e4c4c465921b081f19047fc43ad86820e221c2c3dd07c213342c9847c8603004c51f42d58e1e14ec3b387ad28b507e61228021838e0b5486f40138042004c0fc8429070a13fc3e283ad2736164435c893d12921c4c1ad8851273e257418089d6875b26d44aa840f0b5605cc1d6855b15610eb63e28faf075a288c48d835b07221d4c9f889f08b234e6c408893289ff1fec207939b274d103e4aa89e715090eb69cd89e7150a345c556438583f2004c01084ff070a0eb42aa853f06710eb60cd8930870b10a400981f900420d1c4f38025070a12cc29d87c725f6066c4bd4385875a0e1420743ad91920adc3e3858527460eb2012c089004a508227fc655002607e4010819b0b2213fc4c646558852004c3e381f900420d1c2c4806f0336164427f896102e6) (ReplayFast.packedGroup 6 0x7ee13690d083e707cc86a825d223507ce13092de83e3113c18041e78e3211820f0c82b03f6064206cc0d91fe107462ed91fe839f05cc1dc83451a1a06020e6c5b70b76153c3e741cb962619fc431890f0ef106de25385e8836b23143fe41a784be431488682632091052e2c6875f0f520d9c387814a834707846568391197d064e7eb948482cf06dc14a8167074a0ec46594167925e328a0b2c16502ce42d4133902a82cf09bc132903a82cb416c86a82632235040604e8bb70201009e0138afb1b4504865c3826704de42ca089d11722321cb4889410186c60d5c60140ff85b60f5a07ed01f01fa066c0ca8aea81fb2d7c0cb8ae0813b02745dd8bb71789027604e8d2b06c2353a04ec359176e34ca047c7c91a9501b600986b1115e1ab2034c7bd00d101ae3b4876b0b824bb2034c4b904f64cc2024c1dd06a1011e30386050be901160a380d1032500f60028049008a00f42dc931f023a27746e284a7098e1d0c3a28403008e01ac92f832100d9011e08f8046809336e4022803d07fa012408e931f0d161ba44548431123222cc03482d3011e378c33e91a30702157c27a83c7018d023e01e85b9263e0114374811d05a202749d587051b3d01a602286e9023a22a401e83fd009210c448b88ef123222cc2dc931f00d20b44047809d1b3e376c33e84b70db613d43ee409d91aa196408383cb1b35023e382804480db021c175824080d31ba44548431123222cc6f186590e0a37ca024c5b9083e4c7c08e85830b1a163c7bd89e91bb61d14246403d8aae00f438c87cb0b72360c2de841f0ade164c3cb86ab09a500f658d803d01320e0449a8937023e49bc4ce403d83da01142ab80491b8a04847e484030e8a058c0af803d07e601440494049809207b417a810f008a371441985b90e861d146cf864106ae44ca024c04910662c1a024c11d0b1a011437482d0808b011404c8049064a0d5c002806d021e0bd4034406d93ba129c4258005008a02642dc811d263e131c0368de31bd637cc33e858f0c82102c227853307ca0a7a036c9dd098e4c7c2538049008a16e408e806b91520e74939892511de02648d188a90c821b6436d86990cfa3762034c95106fe06fc1e3913080cf19f49e08d168093047ca5f8047823a00144ee83cb0b72369c6cf8b07263e131c6cd86891b3901161c0811f235249bc49a893713390106200825907fd00fe15c8fee80570df497f402988721aea013c36715f62f2a003c23901ba0262000c0011f16009c11780011f160c4c0008f8b004e0c747d180291f2e3e740038f8f09c2148428a8f930eae0844398831b1f0e13b405c8d71010e0544628402989c200047c59219004e18547ce803b0a42148c28a81c3063a0c4c186821d01163e8c3ab8f931f220d3c7c6873106522cfa013c0011f1600a40138f9d1ef200047c5835506363e1c0a985150a4605940038f8f09c2147c290831d1f461d5c3988c5109da3e5c5ed8041243211247c0847904da3e7a013cf7900023e2c1aa831b1f0e054c28a852302ca001c7c7820f09c23e04013821f17820c747d184ed240e3e5a013cf8d0092009c0038f8f041e054c03387f1000e3e3c10780011f160c340e78f90800f00047c5831d00023e2c7d1831b00023e2c003802986263e4a003c0071ef23e1c01480011f161384291851506aa054c0b2802b03da086c1158f8d1f3a012430e85f30e620fbc7cb9219083e01aa015c0071ef2054c0008f8b0aee15d4270851f0a42481c7cb84ed178207f410a8f8d1f3a182419e82ab28523e842528c550d323112003c0011f160c6c7c3802b1f2600047c5803b045213842908515110208bc90386131f3a3e5c7d1875709da1cc46b881ff1f1a509c003402b80020c4c7c5400180023e4c18a802a800f138c27381ad00a6008c2bc8575011e03ac0564001800e3e04017803f1ef208240008f9d0e6a20843fa802b1f3a3de41aa85210a46145418f8fa30eae1cc40348f8302ce05540368ad101de3e62000c03f1ef208247c0802f000e00047c6833d1f06011c04e804500d30554281404583461fc43f9881b04f227fc2e28fa30fb20c4418f8f9101fa3e1a01fc00700023e340d683550af215dc2ba84e309c2139c29085230ad6014c111803f04163e74316833d087a4cec0f380ad1f2e11d415380231f2a064c1a6803906223e1c7d184ed008a180c40e868b087e11f2022cf971f0215d4270856b1f3e120c2378ec11e960ebc672403f800e00047c6822300a606b42bc857509c6139c015831f0072008c01f833d015900fe7d183550a4214547ce87570e62085a015c5790ad60602003c0011f1a3e3c10183d31f0209a40da881b10920ba413a800700563e7436586cd0d821b3c7cf8fa51f423e6431890930cce3e0c35782850f263e52003cf8f1f0209a410183d3036a206c42482e904ea20843fa881f10c200bc0008f8d06aa3de40aa800706d6019c3168325008a07aa015cf8f1f0209a41138098800f3e747c78f81036609049a5400183e2138401588210fea000430085ff0bee3e5c7d18f9d087a3e047bc802f009201a4033841f02a6110c7c340019f0207c4000802b1032205c4278821007e3e5c01b881f10061f9444380071f460c447c8831f1f0e05440864007871e07141aa8f7709b2148429181131f0e0c3c1a78f91065220b436f8fd301fe)) (q (ReplayFast.packedGroup 6 0x1220ffc147077e1c8c0ff45e98822336a2f2c71306b61cea2f0c2e51919172e34b8693117d140e461870c8853004c069842885cf140c17345c987220e6470945c58de616f22cbc5970b950e861d08397192117061ad88fc81ff0d9407f45bf8f8a1a543f7891c885f12c421745bd86b6489ca67434388b249e20ffc34303fd16861ad834a8b072b7c2b48aee893b0b7c24e83a12449149616f849d0d3614921a5c58d069515ae2c7856a80571c0c015420784d2081a2b4c58d0ad115de9958978857b00fc15e4045877601121d8c3b113a10d2e3dd834a8aeb163457e456b8f522a321f8c3f1170915a63dd93a28ac71f144fb420180c208022afcad300de2aea29cc5a50d722d7443f452d8b960c5c3c845218cba1cda27bc0f7063e13da28fc1951a150ede1db8e4b07263b92281c39107322c7a023c0470c5113f61e0806a89eb0c3c18894be83ef0c5427a412f825e07da27ac317297d13ae40984de89cf2394264c44f0991139662e83591d3501ae035879a89c709146fa44d98faa20d223ad2c30171049e1bf85570e0a049c2fc84fd02be495423a44c989521d1a247c37f0e0a123a24fc3bd111a06c4190448f9a46123a249c6810cfa047202ec31100b9123e382812709fa0dfc2fc85e11f960bf2246c5b5064111d67e5875688e70e5c409897c876f0e841db446f8e360dcc3ab446d9c663a040e38d6488c3127c009444b86b20d8c69844499dbe391c1228df883731c6c1b981b8888719a434344138a6612a4305440f8d32198a200c59f25050fd61ce83971ca90fce58d82d7165d0fc61d083971c25017602e834e87df240467840b7996a0f9465b405d8a5a02dc02e43b7872e385a124c24912390ece1c8891c876306b40d58236875b0eb4487405f827e0dc43919423077e07fc0c881e101a6004c02f43818d3a4f421bac3e519b90db605d829886d70b5c1708d2686a30d4472b83991c290d4e59f839116a108ce64e8393197d0896119822503fd0d461c983911c150d0e185835283ff1c8c1df937282f30f041a18179002607fa1a1c3c1006603842958190867b146c28e895b0f310c8635580130b810ba636283ce85cf2cc41c98b1c85b7210c43b42c385be2c7215cc5530ea10ac65fd8bf9104a2ff2115c64106d9076e19490e28207034c0814117896208aa065c4a70941017ea058519117a0dd4043813f068a048c08b923703b6008c1a180cb00bd0aae36b88e911d6227c15b890d09250a9e25e841307ea277a02cc3bf028e1c8c2d484c9249220ac0c885790afe016405085b30a590a56340811c85270a348a4428f9c821a6434d8e3683971d940e542859676248213fc53b0f9216243b283d710e621d443c82b7118617bc3bb873b0d9216ba13dc089276d09b62d3826790d62c4a132c6e90ea908b63d883b282c31ef452940c19dee05847a582671dee09b467281611e9603047a287b51cf61c547a48589033630ec05c90ef071e04ec0b08f4b1d821d9c0608f45150229fc13d944f289a08b4905416182c233941368ef682c3099461d813b1dee05847a380c11e8a43bc1df8e7b0e260d6c7a48589023e02e4a04900d289a357c7908f3f0c8612bc33041619dee03047a28faf1cf62a0453f819b187602e409d926b0aae157c02d944f1b8623e4a268d5f00ae38b479081611e7e071c16d84af01d643a2132c0c11e8a066c77b40c184ca0a143e58f471dee1e840608ce5000a30ec76083670172362430c8b7b1e7e3c8413f8e2c84cb3bdc7a48f4b051e3d1c149826518750a4e0608dbb19c90a3e928828485130bac06880f8850b03046728a8114fe165463e851d039e02e2060c0c11ded09fe258890284f72a0453f85390a7a3c84a278c3a845b08b4790426d818206647a240c1818209b47a340c1818235847a540c187461ecc1338e7b032a30ec05c8f490182277430c83891c5a129c2638f21124a24a479f88370ea61a64205891d092a357c05d808729a1099e1338f4884db211405c426784ce0304716426784ce30ec05c87a9101633940cc8f4513ba13d430c84a7098e357c7908f3f05ce190434c8787229d099e0ca80b910163392132c5950a9e16dc05c84c71e7e1a64132819519c903061368c3b04ce33940cc80c084cf099c05c40c181823d12136c1950172099c67240c18f521d7c6dd8ce50172277430c84a7098e3c8479f840b0181099e34d826584ce09947a24267950229fc1338c3b0aa223e44ee42679b123cfc30c8f21081609ec49288370f521d7c2a0826d094e099a13dc7a90ebe0e243c28e7b071e41ea132c7a90ebe2a0453f8589033630ec09d8265289e51343c28f211e7e0a3c493426d891e12542b180bb0b423fcc0a38e7a84cf1df42ca81cc84cb0e5c7604261a3de069a12fced123dd03061db80c10e39097690f85630b41096634c875f0b1e19f42278b67112a243c3b84241875e25f2115c54100ca103a114c2291eca1a7472542298d364cda111c69d0cbd087e2f285d70d0d04860909115170e098c868421d8b16196210dc2b118150856300804a842322946f28dd9096a3732107c59f299907fe93b844a83e707cc0ff420b896e0f9423942098412053c0a88fde84133f0c0aa908884070b0c12a41a784be069a0c5c2531fde02a40c541a7834e080c13786528407409c132903683ff42fc89f8265220d) (q (ReplayFast.packedGroup 6 0x1e760a381ce8dc7178c6c48595039a129c34c86d70dc61acc7f68ffd01de46dc1e246e3a7aa124c7404663877205cc16982df030203cc08380d1018a38ac71d8a0f045238cc37186631c7d19861a0879d1d9e452490486608eeb2e5c5a987a912521d4c3e1835902aa0f4c5a0814727aa0474178818b0eea2cb23d4d14924121ea23e1c39727e204721dbc38f25ae0eda3cec89f0682137c75d88e71d8d198671d93d51d11147e30382010a3e1f2c3bd45258d02149228fc6070a3e1f3c2a786070b2a1e840e6879d0c321f6c2638473832a330466f8ceb08e633d2303c2010f4231743e5850c8a4b239c8d293d28a1b31842a78c170a1a14946208607124a20dc56986191b1230d44738c4a8c0f48248a48c0527aa2fca292c54f0fb62b4a286cbaf15a618643ed88ad186a3104263860718950e0612285248403080439487a10f9e04743ee8619003a0b943dc854306ce109c7d78d8916f614343ea83d710ea21dc46188ef08223c947958e2b0d020e02286ce751d023a242b18e0c884f33ac66f86810c7a12dc36d943711e61434449842707c64e7433047b98c3216b462087c30f711f7610087290f9e2b4c3b4817309363ebc08e87a10f623ebc0b9811d0b2a1e842a693e90b6e129c1b3854305ca2ddc5a08b8116a602e4a6d8713026a0e442cf84db286e4fc431c887110e621b43f384dc8fab0e441cc8e168f8736245bd8c351896158c5f947b998821fec5d747b5872e347a100c2010a8a04b43ed91690ed1080608e92510e521e8410081730d721ecc2668b7b070a40643cd80fb0e730bbc18a87388f673ebc56987b186ce2d4c5b68b4108220e44a6489088403047492887290f421ae43b4801d099a03d45d78cc119fa337c07d80bb05ca0d9c26d863d0f5e33d42cf84b1081610cc5f39443195e1a3c64f888d05d6000c15494250cb631d418d82008f5f164c9ed928b0c1a355a3d6c01d16c90a8e1518cd0819f00743168cc51996331c3af80ce8eeb09147ee4409875e2d121f9c23f01710afe15f80b916aa41ec95d834a857f02e43ba8b5507e60d2c9ea92ba847f165491c423b871e2b4c5a9877106ce1d9c17082d708122c0c5968639057e08ec11f47a996824f5459640cf819e1d520a5c75f02960e5c9e383791242321406082b71a29052e5cf814b19751e8e2c780c08f3b0654577479b8b2a073c28e88ac8f332d8c05c875f1f8a0a343aa479799a602f477f46af8d5e2e823cac58d07f11e46a1181ce8f13317c0ca8d088ef706546834775871e2b5405c836707ae21cc15b856916a91dc605c837915a60d9c1eb887106824f1c5a9476d8b2a3ec428e85b68ed32bbc0ca8ad28eab16347c447518b2a22442db474795a20654576474595e2052c57746ad8d5a2aea39ec58d0de614d468d441d883a1cca39dc73b096a12ac77447099ad60ba2353ce1b0e7a3882230c6330d4e1c020d7c6ab002606bc38443e198460d8473242b98e320ae21efc3df07c2118200ac01525451cfe37f87548e773bb42548f028e6b1e7437c45718ae249fa399cefd1df21ee477d47318ed61da49b8472d8e5a1efc3e48d748e5b35343de8d508e57166c94547278e321c7237dc6fb12ee3dc43d28f6e8df71eac3e187b71ee50abe324864d0c4e0abc17446f98df61be478987bf1edd1be63e286f88c6718cc3df87c9155518ce52c87bd14c9173e31987c70f763cda0e1c1e503c6173c00681c28e4b078c0f2801526b11c7676887968bcf179c7a64709857601aa367c6cf0bd717ac3dd87af172d1c0635193708dfb3d8c78287c11eb91bee3e482c88df31edc78a46e19a4a332236fc5ab0fd11b668078ff28d9f2d945b187a316c118c611c86311ffd1b360a4834e83bb1dac36292ed03ba07641e146cb8a524b22364c3bd28f9193e28c851b0c6e193a363c6c71ae61f046bc46c78f761f1c6ba4037806e012a361ce651c42071c6a6453386f202e2289c5330a250b76a588d4d05ba388235fcef91e160f9477646b78ae215bc1e091e10f310fd61fa8edf07223a62134c6b70d3609a235bcf610d3a391a066c0cd1865143e61e850f18610dd6674837519f502de05b8cba8d632b9405c83e515c51abe60e80bd18491ab656880bd15911a7e571863d15d91a5e5f480bd17e11a4e6768cff07ca3382271cedb09c6390a33ac16d04ad19a69c6946c8cc3337c1f28cfc8cbf1bcca224659832a157c6b08ad08beb17d467f45b1872e2b7a243c58f138d0a569a38cec827317f409c8cb7072e331a0b1c3af07463ab209cc3a3075e3a8a054c0a9052a3d3a054c67f0cfa3772052c5510b4a509c92a815f02c6121c09c85a5034e02ac9ab80a5015203e42d885810cea1b822fac5f51a1111e623c93a08acf159c23cc4790379183e2e9860e8ca719d43b646459d560074659462d9e3200746684629803a2e82312d33f198d188e634835f1945083e3b3820f12420902310c54516b914e629c834e8c3b30843798c2488ff3a9c75586f31d5911f623f847d0afa110a127c24f088509a634c8e3883f709a40fd46158cfe1a0462040cfa47e033a309cb5d16b5182e33f86811df9182634081f08c0f239c42382408c0b1a6c34c8e1c8c07348475245f9896209762a0871504b90966256825884bb1a64205825c8bef272c3bb45f59a1633b40748ce08be719f477d40498e4a) (ReplayFast.packedGroup 6 0x245c44e88ef0db6478c00e8c3f1892163c8c144238d1619fc17286190b621b5c21188ad0a36147439c94c5032a246448a891b1166230c3a9880506ce4fc41c783930722207c66c8c95194a1bcc9908520903f18f4406c4b700cd201667d8cdd177a12dc3c8c14f20151ce6060858d0b4e2454461819519d233541b386f327cd108e3b2867f05ca129c26387390b1e53140ca80671232246c32e889d0ea61e441b3863d27e233641c8938d0846041c406479199e60dd48c147398cfe0b94060858d0b4e245c47781950db633a431e8cd48daf18642fb8607108a32d40748cba8c0f065465f45f7996e0074762428f899a03ec30c817316f61e6c39c901884bb00942ca82010f421f2c2a7926507fa07343ed84c7051e16e412e87dd17bd09762fb876509f6181c0b9825d1a2e067c4878919068222cc36b8fc71be51b5e2b583271b3909762538de313d2376412e8a01039d181e0ca87d5191917de6dc8dad0ad636ba147c595039a131c253854f0fb60ff493284fb0c320b9414785f70c12198430346098eca19fc172858f298a019c48789190c720d0444e88b30c1230dc8c18c4c8c1315ac1938c2d188a2ff410e86e908dd181e6218ba50dc630e22fbc51f18310a3e33f868b094e13ec3038173033e1d0429586090eca0a3c2c685a7121e246c1a087530dae1ff43c885f71ced1e462b583271cdd1b5e437839712fa0c9c73c428f8cfe0b9434584fb018253140338917123618e447787530dae0a3c96b838f27e20d54997947a8c1305cc30487910ffa3af42b58eb28f2321bc7588ebf1ca21d7c12e46078cfe129c30387910b1a169c4878919068222740ca881f100a33dc3499182900b16342d3819512361d4c48c88b30ad60e5c66b880527e1207e676829512fa338a3c8c0c1032a33fc2b58cee8c0f06543038cc28c13182476c419f86e6051c38d8790804b08040cf84990f9e1e840128ac3157a2b443f982e50cfe05cc9248ac106b60e442ba943b27ca02e240ec12903010fce60a806f173d0096100819f09321f3c3d0802502e6492440d8b1716122c1c013871306960fca40dc67f102e1a2c35c823f0172163440985a7122a246c461875306a60d9c37985750e6e18f459a48178cfe16c405c858d10261d942d3891b0ea60d4c379938d020e053ca418317202d0d4e59f83531465204e5a88b310fdf0d9c2ba4025833e08043d0902d0fde1ae4405867f102202e42c685a7122a230c0ca8aed0d3e0d9c0124811825a159c2d847ef90161d942d6868b050a1fbc2d880b90b1a14dc2d389151186065457686f3271a533c7dd810701ca2b5c406c36f2905202e5a8806f15bd200e63d806f1b691f9e18a830f11f516c609693d7062e520a142c67d0cfe32040378dde833f08043d087cb033e13ec2a7859524ca07345ae85b10fce02e456a8ac3157a1634142870a8fcf16540e684a709f602e42c6849516362d545c182e50cfe169c48b891b11de1d4c36b869d165e4f545a185f786b20e449f844958ebe17dc3858921124a0adc41b85a70b722c44205869904ba12548e98b068e170e5c3af80e7064e25f459c93d5164917de3af8b4b16121a6433f85f7068d16c625392650b622b5455e8abb15960b9437145b189f602e42c687e7045708ac2d8902d0b4e243c0ca834112fa2b9a2d8c19515bd0eb62c685a6833f1f2c10087a1033d08ae1d185b0833f13ec39485950b5a49940e684a7075a0f340c1866115aa2b0c55e819f0ebe121c2b5839705ca2054487891b1596019c42f83410ea64fa419383d704562b1a330cc4317a63034060875f0cfe16343bb890f068245241938be927aa2fea1e6c4a70a9e2b2482782e501722b545618abb090e15ac1ca8067121e246448d8acb0c720d04459875327d2343c9f88ac70e160d54929821c875b165434584fb100605cc405867d01721ff42dc82e5066251ec1e6815506363fec7f58fbd1fa20bc413182a11fc50cc62dc82e50cfa1a2c2ca880d27d20cc41b993d529c90cc61d68b5506622d0a1d6c487075a1982406cb4716de345c1cb894c8ffb107c1f2888b200a05543fe480b900613ec060858d16f22c3c5a4875f0b4e243c1a09149064e2c8c9ea8b369007499427d85951006413c0ca87e715be121c2b580b9072e246448d8ae711661d4c9f493f115c620160a88bbc9007065457247fda2d6053c18a909c86634cc41c8905c83e339dc74981f11d150b0e59f8b3505860cc23fac897056e27323f9c55f15a11fc64dd8bda8fdf2c3c4d68ad88fd32b543f3c19515e11f960a383c48fbb2f542b58bd28fab32042b58c828f870e241ce835924491e7609580b88dc71a643c388e926c5121e33e84868cc72b040ca8adc8cc32ce42b58b368c133b2c2b580c08c0f32e42b58cb68a3f303c2b58c0c89cb06ac0d343b799424f1c65642018402499424c425b9d223a0473a86091d11080628f860704021e8412d87cb1f5e3b8474d84e507222e4c30c8d8916f63cec7b18e49081612c416f869d07ae21c444f8495244202ec7a984cd0ea1096e0b985950f4216943e783050eea18646c485e3076e198c3308ab71e7a3d5c12d83d706b21e7474f425b9eca113c205887110ea227c90d922104b6045c11482eb1af919862ca81730b4a0c143ba86191b12178c33183b70cc221c447483d706b205543718a971d12)))) (q (q (ReplayFast.packedGroup 6 0x2d92097c00f06aa00943e786130e4615642708545246a13d4097823f0a7205dc4a081488ab312642ac86b91eb60094005800f0f422b145b1867f01722d14379876528a9184e01285590c26003a30ecf5b184e306c604861d17ee30843b2863d0e261e52309c499158a16061b08b328ab300945b040fb899a03ea1a4c4430905077e0ef834886070534181835d1ccd108e0aa8fbc880330249048bf687cf1544933400f8b02003c3e580250f420f9c2008173047d10069d480050c5a1814217867d084616c21f3c581001e1f2c01287a10b2a1694005840102e62dec6c48013051e1a2c305825f83020c547d6825f07cd10060058619000a18b4322867f0eca18142ac8ccf1e1a3bbc0b684db0b1a169c48789191166000c217868b096e10045de8f05098e1e42001c619099a1ebc00180fa8ab3186400e8cc50ab2332a001cccf1dde3c1409984b1048e388c175800300ca353a302c629184916062c0800f1f5e1f2c01287a116c62d8459985b3237a02e22d9c6f10ae9160600787cb0f420094002800b0b5a2d8c5b08ac500862d143b2867f0d7220445ab8559017108de32f8754801f08dc2ca90ff001d15ce3cb8f1a884b2b845b28b63166602e445a858d0849093e3028898846f003c3e7874b004a002c2ca81cd046e49941b9837d06260c540b181850302093c3458573099a0bd4455424f9ff6463484b90d5029e08345dd423786e60f1a0b1c60b0cfe16ca007c163001e00943d087cf0b2a07340b9838f049e08da150cb63158a19fca41424f8a9e169433d868b049e178c25f8b6516c602e45ad875f0b1a1a64390423782e616540c0800b0a9e16941f3831b063e02ac01f8ff30a4614ac0a385810eae0f14a49865302d20acc15085db0c1608dc35c8656885f3bec00e8cc68087010c5b04163804a058c7578cd302da009478e85950f4207345b284c7099a3c2477f867d0b1e095c3458faa82c7003c3e783c90b2a00943d081cd02c61654005842f0b661a2c3058168885f002c27d85950cfe159c345816983020f9c21782a12269058e2ca81cd001e0f1c3e780250f4205f40b484fb0016058c61385b30c0f1a2c30594828b6713345b14163801605f433f81630d16159e25f84cd08f32b845a280b916b616341208425851a271a0b1d4831f562b1426384cd0c0d003e0b18fb10a56148c3b685b30b2a00942d287cf001605cc0c0812906360c7c0078121084a1d5a1f3c181063604820c2c185265a39aa1a6c40916c9075621283e70885058e3e784fb004a058c6698eaf0f42159c3e781d51cd60e9c78e854f00160d3433f87db0d1645920eacf1d1e2216347578595039a129c2a782d302d230a4005867f03aa169a0b1c7cf09f61f3c2a78567004a1e840b1834d0fb61a2c8b2860b00150d362ca81cd094e153c23c41638b2a0734253854f05a606141a681690a42002c0b1867f0b1a271c0eac91711de1b6c31c846f063e0c44a4183490d1613340ea424f89c2093a2b3c56709f61f3a204c40915c1181e6138c091742308460e8c1f0b1a19d20b1c16319a10d3666583af1d4d06160c2834c8acf165401287a10f9e0734005854f24ca129c23c84cd0d16182c89a9165085e520c614852198120ebc5d0447980162d8c5b28ae101722d14a6a867f0b1a0ebc3bb9165121e1a2c3c38612885f0c6ca4644238d16159c18f8478869b213465142ab977a3bba12ec4db04ad0806389925681eb0c54187834c804b08043d0802504ba1f3c24c80f50b720aa49d48385051e1fc440186e5108a0d9c31e844519090aa607a85b90932165434582a902e649245bd823f004e084c1f582ab17b50fae16f863d07d60e4c40f8ed70de603021f5cdb101d236b2155cdef1bbe19f43fe42a98b720a143f885b10dca211464081fd81d2321207ac4990c320b9433f8423099a4ea41c287af051e03d407d82ab07e607f44228ba3174e2ea421789cb0ad107f66198bad18a231240b683950b1a12c413685a717e2246c00182eb05520ab43a98bc521f207f49f842ab899a03d405d80fb0fb614bc9d4867f05ca18642ca82ab108a14843b286070b1a1bcc2b4938d1232041c459901907d613ba303c36719de3364258863d1fce510c0328c9905d631ba290ccb5197232ec21786f324b223aa155c67f05ca181c0ca8cfb19ba33cc2c684b10556169c34e8919193a224c175811718e5108e33f82e5093218640338173249236245bd823f08461a5c29087ed103e2fe42b18c2e8fdb302c0748c108a4330cc6288c490a422fc234bcc3f01822fec2b1c35b0ae9108e33f82e50846158ca62891b0ea61a5c1b3881f27e20e4c1c88e048d2f531448d8753123222cc172835107ae0d640a88e73177a3a3a2b1c2e5018216342d389151236230c3a9856306ce1bcc83f93f10726381a2b1c3511cfe0d641eb442388461a5c1b3856301d215d472745639d6a3b2c2b18e108d2f3ae476a8ecd1c2a148634e87ec8847030476287ef1ca1019e345867f05ca126430c85ad08460fcc29086d7298a243c4028067108a0d1e40f8ba280cf531448b88ef121e218c3b2867f05ca30cc5d684b702da0e548a68067068e027c68e80f5055a1a5a402c58f0eca126430c84a7098e019c8f1801d02da314462484db08011b5e61f88451749148624c8619273a4f5ca7081bd07c61ba425387731232) (ReplayFast.packedGroup 6 0x16540e684c7099a00dc345800301da03c425387cf09f6153c1fe86190f421c6c1b98093009605941e480dd018e03ee3af81a70486065430a8259121e218c28f816d071903763be92c10faa1c6c1b980930d1613ec0d382b305760374187831f069e056c0f680fb07a608aa07dc68b01f503760c092e91fae17442ec86570eae03743748c6f18d631b480881a482cb1a2c04d80b3018f06543ee40b3832a1854063409b86021f52025c03d0efa16540e684cd098e1f3c00d86190f4211cc28640378efa0e8c1cb8295197215ac6604011a03215f421680110c35006e0b9803d0b2a000c071801b0efa07340c0819f01da3fcc0a3830f0c320ee498281ed0a5614a4291803901e2178c2a78d890026169434583c509f60c5418d831f2582255c3ab86df2676192404d867102ca012c01b83d3006345ac83e917b21ee434482b8031042900de1e980370d7a434a01bc5fb01664164828901d006e40ca025c68b03a2012c0fd90a921760ca42498d9a83f717ec059901b2096411401b903083a341b485e90410ab644d20b2c173007a1654001801b0efa07340c0831b062a03b47f98147033e0f142f1868b02ca0f4c0b481fb04d640a20b2c173007a000c071801b0efa16540e680ed1fe6148c6c485a50c320ee40c09305063e14ac2a783150eae192433880390a52004c0788147033e0f1496086df01364cec18d85e30d1607b40b281d1045719fc025d049218a41d48ac915b21da00bc2ff804a83a3000c01e80e3003613ec3be8595039a03b47f9814702e6060408384a70bc6362430c87a10a1a0d6412d416583020c6c18a8169217a02cc82040e393ba03b493540818ece0e3202ac2ad05e100f63be822b0542015401dc0030b2a15443e793e90fd60f1c0df8b5d129e047c179837f0d1614a42958051030215f40bb8093007600f417880e3094a10640e88297000d00ee0b2935701020bd401d4093863a08ba01dc093234600ec821913f04de42fa117c22f0ead0156115811f04562774001805509a610fc03c8083011a107c009877d0f9e0a841e581bf078e05262a8894f06fe1a2c2dc82f50a5650c40a4875680ab08ac08f82a10efa08ac05180550792004c10fc7cf07961ae42a8859500060bc44a784fb06fe14ac0288a75043e15f40bb848304a610d40f582c70c22426c015827c858f00ec04088ab0b86001a10fc5950301028e35c87cf0aa21654001894f106613ec1bf852b078e29d43e7894f00a2047c00981810afa05dc051848308ee0b1c17a821f0cc90b1e00993cd059a0b1c332934286030b9433f913e854308ac3be89510f9d08ae115877d05421da43e7854f0b2a16dc25387a109f6413c172830116ba2b2c3718aba8603153c1e685b6845706543be82a10ed21d7c3e7854f0b2a16dc00187a109f6413c05c867f0b1a14dc115877716ba4fa448c868b0052025c35888b306fa45ac0a884f085430a842ca8003002a1df43e793e90d72107c3d084fb0b720c0430a8259121e0d04385851e860313ec2ca854d0b6e129c9f480b90b1a1252150c595000600542a685b7094e4fa435c87a116a62ddc5c087a90d3224944778509023901561d183a0809f014402a91de80371df43e7401582e6005400d924280331d040e78181062a508a00ac173248600540068019009e1b62148c34124e506f621c81bc851f0d943da42598ebe345427a420f87b21d9448a8754833f3cbc076876c82930c740f9404791b2138404b809124b60144023412f82da083a07dc67f291d0276788875f029100962c78bbd06020a442b289150eed003e6148c27183a307c12c80fa800704bc30c8595001e0d5401287a10016000c345860b013a1f2c2a7926509f607341fe84a7098e03ec150947b020e0c7c20794d5051e05240cf858d0e821ddc29589170eae23bc31c86d10db6093c16988da881f3c747878ef11e0e103c77e428fa9aa05242c685370eee243c48c82ab11660a3c31284f085573abc751860316ce3a920a4cf1101820524780428f89b6163429b85a7121e24641a092a1116613c4234817d9dfe090477a40fb9852309c60e8c1b18421a2460f409d804a002c3d0800f025e000c305868b0b2a0d542d284990f9e03ec150947b0b62041c0be831b051e0ee45bd8faf0606027458c82ab0f1a1db40778f2e855714e48f781551fc6098c7e8428f8c321914316842f26622464459825d003a0aac786425d998a333c0748cca847f163c00e816d1e1a097478240fb8c3216b43578c2502e63ebc11f861c8007002c30c8595099a1f6c98f8385275203ec0e6852f0a9e0b4c3d7828f0c0a191431680030eca19fc00e8cc9199633149c6863d02a63f9a1f3c76509b61634379875516163fd448c41638cfe11e2097c00f004a04bc0b187cb06aa0f9c7d78ac50b022d8229cc1551efd13d64e3858d0181108e5b18b45090e243c1a0914924122c849ea8b328543002c305868b084504be09780250f4216b40b187cb0085058e0978595001e00943d081cd0f9e058c9f492650d16002c305835509f62d5c5628b59054202e40be87fc82c7129c5b18b6516b62d643af81498d322794243412f825e1f2c01287a10a9e2d7435c814924ca13ec0058595039a129c5628b6301722d145b28b5716b653542c685f90b4e2ccc487814713c5052627d800b0b2a07345b181630ace)) (q (ReplayFast.packedGroup 6 0x108c570407d8b1a1e8a027ceff2412397a021c0310f9e011c00387a10b5a2d8405c80431f5e2ccc1b085b2808f000c0a680110062001c3d0800b008e1f2c2a784fb16ba058c5b24047800e002c018814d0b2a000c03087a10b4a1f3c03e8545025a4f5c9ce91fd11b207dc27b804f063a45cc42a9001008e149c3c7845b05a62d842a18b57059e2d6a03ec00716c200c4003800300c21e8435c807d094e029e5a28b57041e02e203ec07d0a8600c4003800b0b2a1e845a280b90cfe0f9a048c67f0ee501f60038003029a00445704073856a332c10e8cc48077131c8cb4031800e00ec77e80310c323bc425b854100060214005868b1e1e1aec305858b07ca465c07884c7228e3c1c227840b0efe1b0414f403b800e000c3d080310c321f6c9d484cd070a00342a7803907d218642ca81cd1de23c3c78c862d1e0e102c31e84db1f5e167c2198e688063001c5b140118b2a1ae400a4007802200ec30c80070b2a000c3d0808500621f2c2a783fd039a1f6c25380f1098e1a2c039807d012220cc08f83c7037e4ffc18089fa812330645ef8609188501f62a787db010a18640718661183218245ef407398c22adc08f93fe8063000c01d8085002218643d085ad09321f3c018868b0d7600f403986d70fe20fcc14282e5298a243c402807d108a033498a8c5080fb0d1c5d640738076004424c87cf006200f400180850f422dec7d780c717922f6c2dc802707d500f63dc8c5c80631f3c24c80030076021400886190b2a01843d085a50fb613341c28091001a1ebc28a851b0a3a14bc01c8119062a0c6c187831f0c360d0c08880f70156175c97391a3020200c43f8867f007a21146198c49178a19047f3403d81f62eb2018cbaf108a3172008c03b0c32001c2ca80030b4a065406e80110f96153c0e687db098e03b407884a709f61a2c01480310bc233b434987e280631a2c27d814d02e60ee47f98181260a148c2958147020e0c5418d831f03da1d5c99d86490ce221bc33e81f106b200c2008c0a701ba06540a6803b0c32000c3d08085022a0a1434586bb007a0d9c0398315063e45ac8be80b70de6030466c8011190900f635d88b106ea0b9401e80f1228d01ce06e81150d1600ec0ca80a700060a1430c8595030250940bb817502b203c4263801302ba01cc03e92e926ae13944ca415da92a468c32e915082b30d9c001803b010a186408a86bb01ba1a2c0ca80a7050a1f3c0a687a1115a14740ac905722d645c423580b70e7232020acc31706160c4c2da8159070601cc03e823113364d5c2ba81a7190905661b7865b234619748a8861701d60bbc1ef82a4822b000c01d8085014e03740ca814d0c3216542d287db099a0e1400685150a36147401c8119062a0c6c187831f0c360d0c05580f70222175c973865b0cba04048899055219e03ec13188b08223101423e40fb8cb61974889917720aa433c3798263190903dea1193290d99021630c85950109029e3e780030076067c3c68faf16f605cc0a68595018e0244053868b004e084c07880ed03020c5418d82df03a103760ca803b0c32001c2ca800300c21e8406e87cb0a9e3cf40e68d0b0fb6150425384c701da05cc0cf8f5703023d947f9838f020e102c09881471d3e0d640ac83fb100e1cbc44f8875110a244a06ec195029a00ec30c800300c21e843e7811d018e341c66f89bd05ca0d9c2a1863d084e13349d487af001a33d418a831b09623f9c829826f2199031e3e7803b0b2a000c2d28173033e02445bd878d0d1602ce05380f101da06047f9831b0a460982053cd89002605cc2ca88ad0ea2147428b80a702ba073a04dc6190bee1ce46ef401185ca207a006d019002215f4006861a812300ec6c48013077205cc30c8003099a40643a8879b260a0c540759498810b151409693a9085500ee01d87cb000a02143f98085007600143e5874700760014042876906ce150c01d8085000a19643e58595000601843d0904f10160b9433f876501362b94a62881f122e246c57188ef0ea615349f885b7071e0e441c984a70cc62b6c383850901222b5a04dc6b915c61a7c7f3823715ce188405c40918fce1a3ca3b404f91b203dc0278090810b1654001803b000a00542a685b7094e1ae420f8faf02e61f2c03087a1237a16e405c809b0cfe02145688563158102162c6867f05ca204c2d38917123623bc3a986db06a618fc1b393f10aea0b9c49d8af5010a05e204dc2e515a62d045a98b9316ee14dc09a83590e260e449f885bd10e221cc43a885909ba1cbc19b811102b1014693590ef09a601440708d2d0789014609d84d31fb6370408a403b80061f3c04d89dd12a220cc08f803b129e06fc1e3801300a202cc269841f011a020c21f814881671f3c04d89510076004c41983c7037e047c051821e8137026c3e7800700061e843f48595039a13ec2a78015083e1ae421f85b90cfe2b545aa8b7906620d643b28151168611bc37486850171026e0038b96809737f40378c8c807b33746748375096e1a048cb4037997e337467984eb19d1006e66f8cf519d60b9429240078efa00f41fe859500061f3c0e680f1099a1a2c00d807b023e0dfc9ff85d70bbe06b40d5827b014a001a00dc01b007a1df42ca81cd098e133401b868b000603c43e784fb0f4203741e3804b0136031c07d83130165037600d803d0efa) (q (ReplayFast.packedGroup 6 0x165400c8d8300063f346e285ad17262b4c3fd87c515de2ba43d84059838e43b2028c3c10d6e0cf48d8404f8032004400192c31b8a16546c1804f0306014402c80791df61edc2174079830601bc61f87bf013501667a988451df901466e28b5903061962027c0030b2a46c428e80191b063f3445c8dc52586004402784c70026014402c8ce9174a320465b8cc70f761ce202cc8b9098e004c2ca91b10a3a3ec41e0818b00d627a40e740519512073c675404f800600640088b7716b216548d8852f0a3a360c96180c115ca2ba47d883c1071e010e5878b75166e2c8c37987bb00770b5c2de40398e2623fa01bd29711c60bf2018cd5106ba39a2012c7a5090d006600182c10031006e22784a90edd006600c8011000616b46e2801b004a186496a92c3006219540274031806215cc7828ccf1df63aac0978f0c80631e2401b8195187e3054624812f18a100960018011003637143a38b60803716546e285a5117231f40b984a70a3a15142a683051f623fcc01f801b004a01ac4f981ce804b05cc4458b750d9e2b4458b80b9002a2dac34183e5004a053c803401b972601ac08e40198032000c00d92c30006371400885ad006218643db801d0bea052c05540318006371400885ad00721b3c01d86ac8037006400880031b8a047400d87690071006e96a80430c3216b400e82a30036342a00cc0032586014400185a50b2a31f40b983050a36147400c8c7d0a3a3ec41c78dc5017200e4367837900622b52028c05100b2010e3e2804280b3004400185a50b2a31f40b9811d0a3a14bc2a683051f623fcc01f806b00b22e5a035cc7d0a3a3fcc45c859501de1a2c27281ce80b30e3c5b180150ee20b4c11d405180063712008c0030b263dec008404f9e361e9478c40438f6e1eac78e401180064b442c98003122200445b08ac516c6164c0018319001616ec96184a70cfe2d5c31e87b7168a1d9405c80a7046e054c9c6403996c22d943678039069a4b0c3cc403998fa05cc28e8545031a0e3c3cc40118b26000c488801115a2157c0088ad115a61eec0018319158e22e463e81730a3a15140c68ac301720e3c3b2863d06f208dc56a835b00b22b02008c01100721da43dd8746807300443b4800306321d1c001847506ce01bc405869f0889004600887bf0f8a2e4a008c039000631f428e8173031a0f041c78545017214bc45c805900220c64021804f10362c5a027c3670de6206c1618b0505be16f2021cb930f66047201cc03900064b0c01dc0b9032a1d145764039800622e463e8545097e129c00885eb0eea02e42c68495172a00c61b382be801f2db45b5837916dd001e0ee864e800b0ef403540038006001c01c803b0062003c4ee80f1008601ec0028551023e253c1bf800b0d1614ac04980a4808700ec01c8003000e00c424b800f8c3216543d080430f960734263800e8087186460d8c1d0f4216b43578c25033e36241c78c1f0816010c5bd8c2704462f92021cd89183e1e84614870f108100ee0188007007600e4021804f08061f3a027c04313ba154401c80070b2a1e842d2804f00f201443f5800b0c161092028c4d302e607a4182805080f3000c003803900862774027808d010616549f4843f12a2004c03c841f1066047c1e38185029102067e292731ccd01ce7878ef11e0e104c77e404f8932010a023c073198d010e0188007158900e601880070b2a1e8401c931f0fb60e144b8851d0a9e073c30240398062001c01c803b800a2b1201cc0390306001c01887cf0a9e2d740098ac51066047c0518185078e087a01cc031000e000c01d8005007100ee0088ba08073001c00187cf15c2254400840318f42001c01c80470f96010c0278183085e186400e8eef096e00c42f98003010a1a2c32286bb1e1a08fc1f2803a809f00e402387cb00861864018800700061e84042804f04ba10ba027c04700721a2c003800b0086165400185a502e6067c5bd878d016500e602387cb00861864018800700061e849d484cd070a003401c861b089a013c00e8f0d09b616342d18183001619143b2816d259a169a027c043099a18649d48003070a003401c861b08ae15ec2ca8343061e1f6c28e851b0a2a011c3e58031000e169408c831506360c7c088819301ee175c3cd92e7199e188c07d40478f9e13ec02180310b2a0734263800301e2129c0238619000e1e8403e86bb009e002c34594d50306182c3bb890f1232218c1a082ab113a05b40be809d09b6095c7848ee90dc202041f2820b04864422027c031008e01f40218595039a131c30c80070f42002ca6a860b0eee243c44f804f198e334c66488e71989013e3d08031000e53540218595039a131c253804700fa002c3058777121e0aac1a088630d16000c07680f10f9e153c1fe86190b5a05cc0cf83b91fe606041c781310a56051c0a0815b00720c5418d831f009e0f140d3875702d24b040d0824326ae09449388815071a0e1c36e885302de06a4939832d1e223bcc2898f08815715cc0678cce808f010c2ca84cd0399010e0238003008604b49ce81bd09d1010e0188007008e002c305814d0b2a000c3d080430f96535403e8777121e203c43183410156060c0998b6501722d14212840908f2136c0b692a10e360dcc1c587850312113417b868f01764fa425286cb012d02ae00380430f961e840238b6516b2) (ReplayFast.packedGroup 6 0x4d9c0668b2728d6335a066cc9718da0e4c07f409f9ab61bb44d0818f196d011e01c806f005a00640418003008e2b7c072876506b61c4c47f867708a65042023c03900de00b400c808300061fac391813f06e22bcc03c94230aaa0ce4a088adf15b62b8c2c18393164e246c572875301fe199456b4039805a14ec2c480190106027c206801d18d200e448c89150bde22cc46185af094e011c65192330dd2212c15a4047934a047c3f5837115e615540af800d008d027e01680190106027c05ec0bd018f047c05c8941128616642a5884b01460c5c09e815f11b21baa05ecae10de6136c08f853b0b1216745a28b331282250c3b2843102da1c4c09b867707f2246445d87e106aa0d7c2f788b302be2bdc2d784ef011a199421084651dcd027e01680190106000c579807915c2021437980b8810b16245908b45075610c40b6826680cf232c46188c9056e1bcc6ad94cf194100e665994c50862019c663402d8032020c001802d02763ec408f805b1f5e0e3c04280a3013e103480694b10d222efc01c8e550b8a3b4a04fc003013e2d3a051c5990a59027e05c8765000614d4379858d1f12245446194cf1679021609d811f0006296452e806b1cca0214206900d080e04946a68eed1df23c2c1af9464810b000c5af402d8032020c001811f013e00b40378cbd19360e4c042840d18e203fc438887310c60adc58994c502d6406467340858006021204fc0030032020c016806f136a26cc65e809f081a31c41b282e100f232ac1c8871307ae0d2c4398cf9056e105ca628ce6813f000c0418085805a01bc5754079823e4d7a016c003199a000c00e8b5e8033020c03c801902e602142c4853b005a3ebc04f85c103362f8c5fa82d7073216f41eb86e90de621e460885ef025a23d42d79019181612d4606409f8032020c03c8085005a3ebc0b9819b013e126c0b980a317da2ffc1c982d70e2609fa051c7650de64ecc47f81070e2640645f08bfb072652ea04fc19b0eca05cc1ad83d317c2091404f849b17fd027e29d85890de64ecc7c481071232245c80c85ef116620f45fd85af11be1a0c2358272805b021400c817300f2020c5bd83c1005a004c7d7809f03362b0a04fc19b125a2b041ad871311fe1e72042c01902e601e40418003010a3ebc04f8c131c2639542a182d70b9216f4379849b1da5027e0018faf0c5605cc24d80398eca00e41c982d707ae21c44398863056e027c04ec5610b4d00e60018e3d00723822042c01900062dec5a78019078201e40018faf0c5605cc016801316f6254c59e812b0e260d2c05c401980f2020c0428019013a14ec2c4806f03360fcca1f867f00d2029419f8ba5174e2e8c395860d0979027600c808500f2020c04e819b07e5027629d806f033601a4052803c803301e40418003003201bc65e8bab19361d941b3839305ae09141eb887110e6218c15b838d298a15a40b58ce719f204b480c401980f2000c0378bab06ce32f43b280830fae0b9433f80a3013a32ac1c8857527e250ec67c88750dd2230c47a8018813b4acc1de947d002215fc3478cf12032027467340a3820e19a204ed4c5095a245c477850880f3020c0018079014602740b98faf017a4064083812d062a03343eb80ab018d03366048e4d1d4e1c4c1b09240818f1d949d98e1f1842398c1228361223102f604e8faf02e6028c03c853b0106000c3eb868b0c1602ac89380bd181239341b0857522fe3a9c18a890a817b09140348e1a81574c040c5852b0e390276051809d00f2020c32280ab0a76162400e8c930cfe029416c8cc9067e1154260872b198a02ce306928e815714ec00e8069198d029e40e80228147027403c853b01062dec32280a31382007466480a58b121fe425992b481472dec29d801d198e2c9ca628cc5123202fc2f7946b1991027603c8083010a2d1404e859b02e63ebc5628b330e260d8447f9239017102765a287651f5e2b145998b590e260d843418b270aea19dc5ab80b90dd2524204dcb450a7601a45ac40798106000c754809b003a01e4666409b80063aa404180fd00f305cc7d78e6507c21c4c47f8078810b000c07e408380061be203cc49b1e1501ae37486f310963c2a033c6e90b2e0ad2028c1512229013e1d58b12807b2e944e08ba6803317a46554015848a3822008c6ab0d91000e00c80110006013c00a92c305821a2c01e811d1152002c2dc80511bde19f41e882a880a316e408e92c300de07f42dc88a9023a0b049618dc515d2014401383eb042500f600192d525a60b049618019002201ac033803d1e1a3bbc6678f051e323aac00d823e807b019c0018011003201ac45c868b0582371401e86830f7e0b9404282a8807b1dec01e40678006004400c806b1172129c63e852f25aa4b4c16092c30b5a019c30580831e1e171c7788f070b160da2033c0030022006403588b90d1631f429792d30582371403c86830f76019c172808581e2457203cc03d06ce211417287c5084d01ae96a801318fa1474028818b00d500562ca8003009e006400a811d2586360c2dc80b901d22c5a00ac595009e00640018079002a4b0c7e68d8301722d5c0748b60810709743db80bc802b01e434180110d1616540018dc500324b0c45c8fcd1b0602e425380830e8e2b4457480150f7e205a041c7bb0de646bc18b917f034a0d9c563407996c6))))) (q (q (q (ReplayFast.packedGroup 6 0xbdc00485bf195d002663a8723027e0dc41a7874f02be0024029933319be0954321911280e70254033805b005a00640018aab155a391420682d71dba35d41c9824500e604ec02f926b080e513ca268e9701763d3c79b8f5f038e0a6435084c8812b019c02d802d0032000c4fc80950a761f1c102840d198201e463a8caf072216fa04ac9f9000601ce68186f90409019e016801900e6019c04a82d703362fca04ac019005a019c04a809d8336305a04ac019005a016c0398067012a3ebc3e3853b03362fcc6028393048a0d6c2de83d70dd221d443c88c30bde179431c802d0032016c0398067012a3ebc602835b02e61f1c29d80030fae02ac08992f7062a4064620406780e600b400c800318b239142a1836705ae3b741c98245032a340c7d78e9701060f5c2de887110ea1ba442c88c3040217940e386391aea1f5c0558067022501ce02d802d003201cc5bd80958f8e00740cd8bae80e7016c016801916f601ca02dc02d0032000c04e805b27be02543e394130276062c5a98b2d048a015a02dc09d00b6025400c9413005902de1df814703fe06440e2836c813b00645698095033600b204ac01900062e3a039c00318b200ee0ca8d02805b00640018f1514ca29a401d8173005a01cc08f813b24d65024203944f2612513405d8d511dfa3bc478791cd1e0d01ce00c803b005a2dec7d78e69184e0d8404180191d5a389412280030fae02ac88c82d9018e019e18a9111211a08c40a78fe480af1f5c033404380c202ec80c807280770064001802d0df218b201cc00326b900b65b180198006006401d802d02e6015c08f813b24d6028c05d80391db63b543e08b51201a4064a268eb91d8a3b3425a868309920f943fa88a0807300ec02b90ef071e49ac05d805b0276062c08f8faf02e600b400c800300860ee4206900d203251340f18095013a0dac10b80b7048a03341ab81c700720f5a066ce73164e39fa063c7d705de444205bce31164e38a204ece9509c6390c6b982ef004102563e08b010d8e173c2f386fd1d2a138c0e38021095203bc87040438076015c02d813b031649ac08f8faf02e600b400c87bf012a2cfc595824500864ff45b58b2720322dd204ac0031719019e178911080af00b400c800300ae3b6c0cd8c1480af00ec7d7802d0032015c5bd83b90106019c0cd8bf1048a0b5c601835100061f5c055867f0ff2449c487891b086a218c3a981eb070e076c1eb406786a2000c74a8c571c860d6416b83d710e221cc43182b7013a2c4a02bc02d0032000c5c6819b15a100b601d801900063c4c52f8a611d56015c033813b289e101c935944d1dde3bec05d8f050d0600b459340678076006402b8eab00063c4c612853d0106019c48c85ef0b12029403488291e0a3bec4128eee80cf3aac00187f91e2500b60018733089e3c4c2558eab0eca162477784c91142225c15b8471005a1de202bc01916c1010e02b821680770064001803b00861f048dc8199236a32fc206821705c202541198067023e26e44db87eb06e215540af8cdd00e201ec593818f19d102560218019007646e400191b5081a085c1708199197e1f0403c81a300cf32b41ab83d710e6011e15b87f8808700ec2c480190006333c755816d010646d48dd80430836388a021ca5f0b121fe448c85ef10523bbc41880bf1e1a1244782403b8032000c7898edb15522a9c680839502da020c8da91bb081a35cc170803b1d2a0d5c1eb8873056e53147a68417075a3d9a01dc11f154e2aa403c83711c86057ca29807100f6063c7a6403985b60a62016c3e3083a1ba41458f0c8033020c00c802d0a7600e409d8fb10146047c0b9805b1f5e0e3c01d840d201a513480c8043008e03040338e531c2234f475a809501fd019e59394c51e5251bc48c40478a761bcc02380670dda035c48c946f1d65019e7288d3b05c216f2023c6f30a7616242b48919122a17bc46185af299e011c593946b1cdd011e73684af1cf1010e02186f308fe02dc77540438b12000c02184311255010e29d8919122a17bc46185af1fee1cec9198e5e807700e400c813b1f620e3c7d7805b014600b429d8083008e02e43798043166200ec58f40438de614ec2c485691232245448d85ef11861d4c2d794cf127a2c7449d80ff15ea4ff433294570085011e02380c680af015c1768020808f2d1409d8ff3023e05cc02d8047123222cc8cc853b0b121bcc27780350bde16bc48788631f6200fc03393fd120d019e09d8fb1071e05cc08f82ed2032060c0a6800300ce1a9c1228387013f043440088150339019e379811f0aaa0a0418b83130d1642e2023c6f30b1210c43b9868320323a8a01cc02d0a76162400c8083023e00e40378047081a027c03380cd0b4e1034336811f122a246c4618753019e212c3748317299e1cdc9428c650c863292067cca918de0e4431d40cd9342267c5b88cba80cf01bc336853b0b121bcc03385af094e033448a88c3299e1cdc31f8c64819b356c3768773196e19ec2b89018813f0064023840d007201bc08f802d0106000c3f58723020a04fc1b88af3284614642aa815f00e201ec03c809f197626c466c818f016f2c9c060409f80f601c4037853b0b121bcc04f89190bde22cc2d784ef019e063c06680b6819f12ec4d440cd8a76162448c85ef0b5e129c48d875300f601c40378d11031e) (ReplayFast.packedGroup 6 0x417e831d063e22a452c837d05fa1c0c52e84fd1c423aa41228c231e2a035c33f9301050e01448454001805a000c0048f13006a1e8438c8a5d14b2192432686270d8a0ba400088a908c60f0c15781af06421bfc373830d034d0006001802d00123c4c01a87a10c9a296452e864905d21b14328837d03763c542d484fd1d5238840b988a908c64c0433f8245000201cc35f83ff223d00b60168035011f1ef4756402d806a000c01680438f7a4d72016c035249a00d40168003019e0c7c18e87030dfe1ba40b988a90f420df40dd871902c218cc3de8a6909fa023c12280e30eb2079c06b851d260211841438ff32032048402180dc81c729a42d486390c92194493886c505d23bc435186731e0e00040a180731df90376305947a81af0df438c87590a3a13f417483cf0e4e10d42b781a7039e0bc2067c17311521e841be81bb0b52000c17e8fe10be2058431986490c9a14543de8a691de213f436282e9011e4c04231824500e63bf41ff860b07ca447a039c59b09f219ba016c02d006b00d400480031e263c546118e6506fa13ec0058ea91e161d9429b858d019e1ba418e8431121e246448b8863116620f427984ef0216042406b8073199a0e9c0b6838d01fa054412182eb0b21035e431883f0016000c52b8a5b03da38841d2824516260e1c0b882fb0cfe0b64138860104f220643ec81c90b960a6a067c0031e2a002478984fb1e16163426d8ea90eca002c1be8a5d14b2169c487880f10c6033c66683a702da4a847be838b071a09b422680bb01fa0bdc1218e210b6a0bac06b85d103820ec40eb832325d205fc08c80ad014d035e175871906420b2c0ec86c50bda19e4345859b01e64ba411385170ead033e0018f1500123c4c27d8f0b0b1a002c75485a7122e20f448c88b3121e218c33f871906fa491c611853714ba29642d480731c420e9416c8245070e09c417b81b30646041c27886bf00f22d7a039c00316f62d7a01ac0351d5a00d460480350016006403986e9063e033c0b9809e819f14f42c48091123217bc2d7882925ee12cc75080dd168901ce2c4871906fa491c75084bb0cfe20a446488cd056e23bc3bb875d00e6383c16c93630db61a3c34e86390f3e3a943ab83c30a3a51345a2407380e6027e0cb8cb280e72dec5a24035801600641be800309f600d47348c271e1e01cc04f86e9063e4d745b1817320323bf406b8ef10116181a04fce25074a002c12284fb1e1e161429e8a6514d21c641be85a9248e3bc441482d9118e23240cb886310764744668838705ee2d8c03c860b1dfa09c490b888e80f30ee40b9859b2032041c08c81cf09e2029c28e852307c61164015834880e7000c9ae8b7b16c500d6005801909f616243b28073019e2f945fb8c210ff209141d28531121e246443185ef11660e341c385af02da01e43748c2b09de00d404f40cf801600642c4853d019e1ba437f831f086224642f781970b5e129c29e8069014a03342a980e300c603740b98cc881c7250c4a08b59054e2d6a06ed01900c63bd2067c71906fa002c92380cd8a7a16243fc89190bde065c2d78829120e216c3ad8cc5289a14a408140738b1213ec0398971184214c43fc89190bde16bc03c86ff0e060c84041c069014a30745628901183d01e638c837d248e12ec60d4073800614f40cb805d01fa017e03480a5198e2704664405d8e322dec01980a516b500262d480030e52002402f807900e622a404180cd019e1c8c1b8813f10fa0474a5880991b660d941c983d710e60adc2b48ded09c2152c02e884a819f03340418729001201cc454807900be000c348887d023a3684a5880990b921c4c1eb81c71b660d2c43888751bda2164461884b0a0e19aa066c0830e52002403c8003018f103458a4095877e051c0f081fe81071ca4004807300f2000c0418bd9032a3ebc02d408380e6000c03c862b0e5200245ec811d1b421c4c6d9834b032a37b48de805a80f3017c3948009001622a408e806f0b1201e404a8c7b18ee2b640418393081a10c404c891b0ea603fa04ac8a91f5e04ec0518095160e2c243ff80b8812b04ec05190ef071e49ac0b9811f0b1222a429d8003081a019c80c80d3013208442d788c911a60adc3a980ff1b0215a46c54079833601bc3948b99179a3ebc0138bcb0e260d2c5414067a01a0c54223405f8e520024033805f0239019e394800900f20f04001806701a243bc8118bd880f301cc1e087290012000c0cd806701a243bc55e40738e5200240054067878218d40c8857f0a56531a02fc019000600b4029805f0b1214ec033807318f6020c21889151186533c03c8c7881071ba4379884b190901ce00c80530332017a033c01900a6017c037935280bf01bc02dc003190d014e00c800a805b22a400cc0030032002478c8ee1005a014c5bd8e4905ae0914041805b081a04ec0c580c680b7000c7b7819b18b9014e004801900063dbc78c81991a0d00b600480191725002600c802d00b6019c04a80730a761f1c08f840d040a002409d805f24d643bc0b9900d289a34d405d838f203203341eb805310ea39646a185031d75033617082d71a51014e69a87c70a760f5c438887510f220fc44f88c30bde014c06682450532071c236946b1ad90336694870d1c55014e73a8e8909923a02004ccc118ea327c1c9824506ca03fc4388863070e)) (q (ReplayFast.packedGroup 6 0xba406d874309aa1d84345860b213e02e2039c00b0e321e7c31386ab08c61d0c26a87610c1643f48b8918b213e0cbc731405f8002155c38c837b0eae0cd43c6802b00ba047c02f848503b218dc29483d480bf047c93782f302461994011868b08be094433c405d8e321e4c39f832080b318c47ff879f086a3b440f940518aae076431b82390a52088201cc00112a2014a018c77900231e841324005974e1ef40524001800600c47548003006200140048f1306e6297452c8f1500020044666816d0072388416e83ab09f6002c1778f0b0cfe010c07e82450b1a219c136883d0f4209cc13884cf040e10d430687088073000c0188011199a308c52e8f1500123c4c002800100da13ec78584db0b1a14dc0248d4d00160b8c78a867f18463bb402880650c82017402c87a10d9100c60028faf00720004002800b1f5e006427d805f184e2eec9268c211742162433f82e30a6205b452580a50062306c60f8ac5075602fc5f2405f800200140058faf020a000c29e935d01fa065c4d189a50f7a01a405280cd00be331c66482ef238a01fc06440498aa60124237406d86e60ef40d887030622077c00d404986e60ef40d8864b0c8e006e1b98049093d0046002800101290016000800300a600146118011000639946668ea9074e002c6a68f150cfe0b8c00d83c31c420bbc89f824528e2441a00dc00b00060b8c27d8f0b1d520d745af8f150b1a136c09a8a5d14b2006c2a980bf1e0600a43d0806d079e1aa4352848505723f84325830b091901b632388e1062e0ae2014c5a7121e245c40792a111de3df4244848b26c5006e00582e31e2a19fc78585370b1a136c38c8eed00ca190402c87a100ba1cd41e780290af615fc156801b1e06270425284a10d161afc28c80f1086e401202ec6410d1e1aac78181170962486c47686d480533c540058f0b09b6163429b82e31dda019432080590f4219fc1e7857b0afe006c78189c101aa1a2c35f84a1228e00a47f5401b8c820194258801b07f6429477c40598cfe169c7f3890f122e3c0c95088ef0d56035422680cb0db5004600180051d52000400180051e2a002c33f801116bd014617a8d4d00160b8c78a867f18463bb40328641012e3fac7f484350b8500466a6800b05c639945bd83b905de388436181e321da0914a388020800f001c842400580a613ec005801117ee30246108531000a2e840b683a70063309c2c4924d00d202941368c1d158a307c4e08be4800b014c27d8011184214c460480011776002c6138589249a19fc1718069014a292c60e800515890046008809f00064d7400580310f7a14f4005819700d202946638ae11992166c02f84bd0c1a4a2a018c7bd0199004602980010016000c00887a11a721cb404787bd16c62dec1dc8e2505de02ac0f181f88023002c00880311aa239a475682e316c62dec1dc8e2505de078c0e383a5048a439487390f100420c4c3c99471007e004e14190a8802314f400580111c9a033403480a51cbe2ccc02e8e6109960bbc97240118a7a002c0288011002601642c48173001616a43fc867f05c6246402e85ef05de16bc8ae8fa9094e2344345859b08850166034803480a316240058d37145628b433f82e306ba292c7508553168a2dec1dc801f1c1e0bbc0f1868b00b1007e2cd81730b522dec26581cf04be148c2948a670885004e29e801100d214f40058013014a2d6402e8ef505de13149724013801614f40b9859b00ba0bbc00f80a516b6132c009401f88aa12f43c58793003d004e2cd801316b6293c07c807f018a403c0e740359a8e029457b88251a910046066800a800f0c5487240059836209460f400180020dbc001800500a6004401a8f0b1e2a16340278e21000e33340058ea902da0eac0e5826d0dd2476a027c36f0e461f441de8050808705b402740358006001c0218007006a00e604f8c08806b002c000800500a6004401a8c2718421fe42c48531123202942f78ac5183e20a40318c1a806b014c00380350071014647d851d06221d5a01ac53d0016000c07e8197019a02940318cc880231c142a4846e800f3ebc00040058002002400180070f4200447898a5914ba308c75486490ca2193417486c51dda001402880491c4233343808133048e3c0a008c001000e000c01a86490c9a01440214005800a004400940518c661e8439880a0806b0b24003c00106de002400180351e263c5452c8a5d0c9219343628007199a13ec0058ea91e1605b42c68049093e106c71040498dfe1c7a01ac6390002000c00380350ca21934039806d00160124002805080e725c40cb89a280db001c01a87430c9a1944324863900020dbc001800b00921b1438f849f00a301b40288c2717422f942c4846680db3ab47078ea10b1219fc1da4051819a4d72024c973145a03345344035801200b600191b4800f00041b78723077e051c8c0847b044a03d402481b106220c1c00389a701420fb43b5805303721934938806d07ba2954069855d03e9001e000836f23020c1c0ff83bf0362051c02487230b52000c3eb86510c9a1d245d986c524e243cc351887f0af24922000c02d006a1e8400480031e263c5452c8a5d1cca0df438c81bb1e16163400082fd0eb21ba437f870300a233344548ea902da0e9c003832103963882003c007079d0146001802d00123c4c1be80350f42) (q (ReplayFast.packedGroup 6 0x5e0f680030f7e00e4192804d032a016c4d98cf905ca19fc00d85370b1a326c2d38393048a09b44878919122e00f40b78863116620f41eb838704e609c40a8802f09e61bdc00b882c809b000c9b740398f7e000c9a8819519f232ac2c6839106b20e7a00cc765001200140008003003213ec4a88bd9189e19fc2c687bf0eee243c48d883f10c61d4c026803917dd01363df800317b20b944c0898302e60e4c12283d7016e0e1c600832905320a6c05d868f0d3a3fcc6238529028a0504021c0d9094a15b405340398012000c00c800512a22dec567401980021efc00c8173001213ec00280010006468c7d7803316f60ee4177803903c6010c33f803d08960f5a021d1a3000621f46d0809906b20ecc0e38873000e0adc0838d172032377200cc0010f7e3ebc004837d09f61d9438c8005000216a4001803316f652f401c80190cfe00f41eb835902ae05445108a231d1a48bc2c686e90b4e491c48c8e7111662ef403c8e7c807b1d94001887110e6218c15b87770ac216345898e3c8033000c00080051f5e002427d803316f600e4a5e8da106b20f5c43991d1056e345c00c403987220e4c70440338eca000c8118b3d002202e433f839106b2163482e87768033002427d8719000a16a400189ef13e237b46ee80190a6e00c62c680788033000c58a401185ca2c52006c64100ca0862004c0050012000c00c8df4800b00440008005001a00ae0cc8cc0801b00043e480050022003427d80010332066ca098cfd175e10342c2855706fe047c3f58c75250a32bc1d98cdf0e2221e2002c011001a00042c487c1000a06640cd8c7b173e0b9456f867f06fe047c206928518ce292c65a400580021f04008800d09f6066c0cc8021000a155c1bf92650fd6008e08f87c10b121fe448c891b0bde1d4c414802300560ecc56e9285194900ae56b928518d5008e206808d15c500162c4800301fa2ea43fc8531123201a400280a50bde2e942608455007a20a42cd848101662e8a010c4fb132a2e644cb8c8515b2047c4a792650a6204f403d8069031e320200dc04f0c921934362801a803f05cc1a280a68023004408e800d12a21c6400085a905ca066c7d7898d182e2b4c6028b7b07722fcc1228023178e0bbc0f181c7003e0082011c95109f6314c2c2853115a61f242ce802310524d9461a84b300c6312a011c11d048a0e4427d8c5309b62b4c4c4898713160b940c188c71192232c469883f10c620ec8e88753070e01e41eb82f906560cb419486151882222414d829904e602c4057804d0d3a06d4061401fa6024d54009d471057a004a008cfaf0002066c3e08589001a254427d87190b52008c008802b0cfe00c45fa8be3158625b44b783b900660bbc0f18bb906ae071c52590e521e243b4605874d003e1a2a019c95109f630442c48033119220a49b28c0b0966018c607403386fa254427d8c110a6225bc4b685890e3216a444b91d1056e01e43b98c0d0dd212e42f8821b139900c63e0858912a213ec2ce85a71232246c2f78753105200cc1eb8031158202e455f84db0a62029403480428063254401985890f82169c48c85ef1052246c3a9890f10c620fc27d859d006214c405280690562136c2d3891b0ea60f5c48c88b3123a010c01c8bb48087169c48b883d121e218c41f89190cfe0914136827304e20e1c0b8802f06560cb419480b50fc20a6c14c87f7009a0f6a01cc58712ce01e45f4403387220e4c5f0403197fe2fb46178391048a24741eb838717820ca4031829b0d3a3112015c19b02e6254427d85a912c62f5c5e68965157a14c403483b917a6166c80c81cf063e0c5408c81290a46348c05380df246d008e0cd87c116f600cc55e80b915862b2c29880a48023066ca1f400d8002002400c88a9001a04742c4889b162e49ac05d813b13e627d4a26840700ce379c6ef84e71ba50036000801900122642000c001001a04fc005894f0031003601c80010012000c0068f131e2a296452e8e65199a0dfc38c811f09f6002c7548f0b0eca05b41d384db0b1a00c448788632542010c1c58e2105ee00ac4a79265064614a409e86ff0e060c842808f03089e2d7c77c807b031d0036011800100a60dfc38c811f09f6002c0068a6914ca354478782e30b0a01444a7926516c604f4030928500f6063c778860b1dfa1904525801110b9014625d8b63250a3bc2006c00100a61c641bf8023007200ac3de837f023e13ec005894f0a5249942c487190aae01443ab86e9012224642f788b3105201649b288df094e0f8c220875b1492003202cceeb250a02e2028c00b0cfe0dfc08f84fb00a24994179858900b21ba437f87030e86024448c85ef1052017c02e83c3010a189c2ee827a80bf291c942894080bb0c84a1283ce80b310f419183090ba6176c307827b05ea043c05c9091228e13b48ad40518b1231a433f82e3149633149428ae0804700040018023081a2d7a018c7650cfe00c42d3402b8aae0c6c049815e804700042068941000210344a1800106f6014c38c855700724994049800b081a00ac01183c302ce0bc402c87190c921b143cf8463260207ca011c00100a6155c179811f24de048c011840d27fa241c1bd871924ca024c4a78529024e00ac001805d0eae017c37f83210f3e0144362405d86f61c642ab8a750016047c206802b0c92089c362807300ba) (ReplayFast.packedGroup 6 0x2420693fd161900265ed8abd17a22f4c4b1837900ea2f5a003c0070012066c0cc8c8d176200361bf802324c9002627d8951033631545ef8ad50a621d0403480a50a52310c0818c4c800f001c0df804b0ff20b9448d81990ea634241eb835b1961001e2c48007144e28a46d38e9d0cfe0b9419f819b1cee2d0ca278c06800f001c09d80a30e822e5495d85a10171001e0cd839118be2f7c1ad871305ca09fa002c001000a000c2bb8eaf0ebe001c2c48e4d001619fc4e3890f06820bfc65940079d5e39342c4800b0cfe271c4878341045a49cc1c78e0f25ae2d12002c0070002000c3e98577000a0f1c0c2800d0016162400487f90cfe0dfc487891923260d042f7868b1ad61a1c904897d1052199c73084bd1cb900365358a6d19a6065c614848f1e2214c40348eff16ca0bcc2cd811f24ca06040bb8d10800b000c0008577000e13ec4a8800b000a00263fc890f068248248a484011c0614f400440059e2230a40028531019a4bdc0528b651dfe20947844007801a001c00080030df632cc755801d032e02f4561400d800e000400186fb030a002c00680810027011c490400d9e361eb46694007800e000400186fb0b12002c7578eab29aa393433f87150a76271c4878919068217bc27f822d0f0220a42d78ea51c1e1a3c75084a72385001e00080030df6001c005800d17ee39ac3fc90ef121e0e3c1a08080801b002c00987f9121e24541a088c324123c6c0068d52802700142c487f91052243c1a0920918524ff4779400d8a761a52003c00100061bec29e8007001600346958e6b1cce285c066806906061c3c47f8e5f166601d4731400d801614f406680690ff200d448789150682230c90486951e35001e00080030df61f340058007078a00347358e0305261fe2006c00b02e614f42c480050b5e129c0bd818d240a14742948e231c4e2c8495580cd01161142003c00b0a7a000400186fb000e00260668069014a397c59987df1cc1001e005853d0002000c37d8589000a16bc003890716ca2d841d4879909ee026a003c53d0b1216bc2538288800b011c4644001800a001c0018009001a31649d58005000e000c0068c591d2e0004008c0111ae900060008005000e000c004800d18b21c641ab8b8f023e0dfc2ab84fb1ed22ab45559285129e499479b813d00f629d40c780a91e9e1a2c1f2916a802310345c7400d800e000c002800100763ebc0038003000a000408e82e51dba002438c8e9706b200347228245002235d417781c70026070c99a934d0e4a436c7ee820d2215004e87290df06264c040094011800e000c0028b8f00120df40038003000a000408e8edd1d2e0034722824506b20ee400885f10116194418f831d047a080c10440118006001400383b902e6002427d8aad15561c642d480110b3640640e7831f023204a428e85230eae029c6ae81d51f81004679b8f6901523d3c34583e5222a01048b5400d800a001c0018b7b171d001e0008005002200240018007001a304c65e801b80364eac72a401b803219fc3df811f000613ec7698a3d14720e6c4a79265169e04f4043808900f634fc75b818f123a3b0c0248872801b001c00080050022000c0ca8cbc800f004400480050006001c4a88c12800f3ebc00880050006006c709800909f63b4c2c685370002006433f82e50f7e28ec51b8e55026a0d642e4943b07ae1bbc37b887110e621d442c91d1056e20bc3bb8763009a34fc17781c7001a0ccc19d8eb70e2e154c3178857049a001c278934d266a07941f18414809b000400280110032000c17287bf06b2006c2e483d710e6474433f943b0dd2002427d8ed30b1a14dc51e8a390e3216a41be92471d6e2d3c03c8ec3009312dc1f287f48037000c008800516f62d3a00cc0031b65005e6f682451c79004600480050002006400b84fb0eca000c3df80112346006c1ca816d005e19fc01483732756260c6278acf178616342d3826d121e245c5f7886311de0ef4036838b00920bdc6188c630c821b6c25384b10946311a014c003003600bc0b683950f7e1d9402684db0b1a169c487886325420e342268243005228846008a23167a253c93282f300f6344409e91d7015a09b49758e088053468c3df8395000600bc2c685a712361d4c3b2816d121e218c1c68243101e136c1d980291efa2f0c57f8d6901764994179845d13a501363df84fb00062a746278e8d282235bc54f811f129e49941d9807b027a21cc0c782b71a2e0302017d1a30f7e2f644f789f101322c541bf811f129e4994942807b027a37440c78641101a377200dc7bf09f6000c5d5805b19f231c42ab87eb0b1a32ac2d38d19076500463df84fb0eca000c008802f072a05b401c804d0b1a169c136890f1236218c3a9838b07ae016400d804f00a501665f7840d1651014e600840d1679013e27d804d09b616343df85a7121e4a84226880f1efa0cb401480bb009e4f244a9895516fa199435584d6809f04dc2c684db0b46103462380630d564af44678500809b313c20694108073031c5ec402f80062eac2068aea8037000c8b689831302006a008c2e5002210345ec401780320024002800109f6005c0a6876500061efc01c91a3009a065407e805b19f231c433f858d06c61ddc48c89171236224c477875307ae0e4c64d806d0092336c32081170db633c425b89c119cd)))) (q (q (ReplayFast.packedGroup 6 0xe5c0128009078a3cbc0bd80bb223a007c01184e2804b000c5ec887d1bea1c3c1b3849c8013051c0b9801509360022011c3670f69007e1cb8c5717de1c3c1c040098cfe062c7f983970006002401e83d706ce05545c684e31fca03ac88840158006126c006ce210526003a003c4fb000600042bb87d3000a002400693d5002600cc06887410a52050400a83890f86248417291a3056e37b41be80071ab500561dc800300260e5c0b9875f1b423a345108a230cfe16344e3890f0682137c3c28e850d1e010a009c00f1cca243c1d48290801b001400180010aee13ec00487d3001a0f140bd8013297a0e5c3e1911d002a3682009c00b1c424814732400d800a000c000857709f600243e985ab028e04141b9871b1f623fcca11838f017600348a4869b1242249449491d1056e210c3a98025001e52f414e83d7048a0d8c0ab89f11bda408c6ee80310131003e00583ad1e1500367d8838f0006388443e8b290b0e19fc01e83b9289a4fc400f86b304d205440bf90a68013000c5ec8c4f184619fc2c689c7121e0d041c4914918024f545f7400580020014004800d1a16066478e400d8012000c00085770fa60014006811d001e00ac1cb811f0332504ca048c75049232bc9d5828f1a0d003e08f8cd11d5a2d8c31683cb091e0dfc7348f0f00a21c54298858525c500360048003000a4d740cd8199175d0026000800500120034630800f172d003600280010012066c78e4009800a0024006800f16a500360048005013a3ab2004c003000215dc3e98005001a04ec4a8926b21de047405180bb007e003c02a801304ea0384162802305ca457c34c80088027047c1e2837100260b9488882451659004e7878e251e3201442c282d4801f047c0b9813b000600042bb87d3000a019ca268187203208a43598f1f09a2469a006c005000600042bb800d001e004a011cf0f0d6a3c1a007c1730936003a006c0030aee1f4c009811d004607bc06982290d6644a4122800c80473fcc3f28f2e80272b4c0cd8b62801f4f5496b838f0ece003c38a9209124e17bc00985851e1e066c629401396d2004c2d793650a7a314a009c4b90966004c0cd8ef11dfa1f7c7834013986a31043ef8c4a801f39a40cd8c04801b2fcc0cd8e2480132cb40708b80800b0034002800100061f4c004813f023e0dc4082858927561fac579815f24aa1554a11800f002606640118cbf197632d4379824a804704fc87793d5071e008405c837916a1004e755847f04963a82007c371027e047c92a94230fd615542978af327561e9c2c48069002606641cb800f0ff2008c20691a30cb602648f8915722f2463c177836507763222011c533162d00861a284291a21003e1cb8199121e24641a085ef278e20a453c8f31001e33742038f228027162400587f9123217bc41485af1dce29240db8b568013041400480130332066c4b6896f173e2b0c0a383b9289a007c2cd851e80271d7c3d385890016302433f8197138e32cc5a2890f028e4f547d8944d06820e3c127878480131e9c00180210026066c00493c7004646d2004c3970f4e16244908927056e17bc3fc8d1710520022009c75f0f4e000c00587f9121e0d048a48013236a03f400e853b262e27848b78c9300d21a3c6648901027100863af87a700061c6c27d8373004206641cb819b006a452426f8d0f0f0a14143478069004603f45cd8ba712022e92011c14727aa008a01ac7a70b12248449382b70bde074c3fc88290dd209dc5e84023a292137c55f944d17d500863d3800300161fe448783412292004c07e80210a7a065c0668069014a324c66387df199100863d387f9121e0d048a4875f18422f9429085310b9a020a009d149028e4f547d8838f12fa2c84a268e1c801b001400080030fa60034010801303364eac60c401389f64eac3de819903362ec45ef8c5515aa051c2988012804316240108db91dc619fc172833f03363af437a8c1880431ef42c48199033600841b8811f027e1fac92a852f0aaa508c03485fd00461fe405289190bde20a45b78ce1289a3cb2011c9fd0096101c58d40218f7a2ec462f8bdf15aa051c29d8013a89a0294626400d8f7a16240058eaf0ff219fc48c89170bde23bc4148ef3001a3c6c38d84fb06e6154c1bb8f110eb2354c298863905c601a405286d31dfe187c784400d8b121ef43fc89190bde20a4779853b00d2029477f8b651e12007422a868d19a5001e3748d22800b0004001800526561f4c003800d002600840cc819b194225445fa40218ebe16240cd832705a2248437482b7023619fc29f8bcc802716240098d95142a284c72b867f05ca01bc19f8ca10336393c5fa944f1661004e3af85890e2a066c193839d16d2248415b811b004a19fc6d6800910062c244ec89db080d00360038001000a36e433f82e5033630640068ee312a20664661400d948a290c2c4806f067e330c75e944f16a9001e002800100064cac00381990fa6004c0cd84fb0042008c63c800d1739008e4a88bcb15822ffc3a085310a5201a40528bfb02062ff2010c397033616240cc920905a2092449086e9056e1fe404c80210a7e0df455e8d230e81004e0cc803500460edc0098c78806b0e5c011819b006a04ec05187410a662cfa01ad2af1796004c6874023872e16243b2819b0e2a48241248b6912420adc3fc8d170132) (ReplayFast.packedGroup 5 0x2e0018f170013051c6fc82e527aa3fcc5c88e4707e2112405d80d304d20a72003c003000215dc3e98007000a0024006800b0026003c0378eda802700140058007000600043e985770012003400d800f80063aa2005c005000e000c00087d30aee0024006800f0016004c6fa82051629004e0048005000e000c00085770fa60034007811f00160ebc33f806f23762a9c554840d1ae6092474a8371027e17540af8f350cb601c403d8641031e1a2c8d5400b80063c4c005806b28a219fc1468772801f00140018009029a003c0058039005d003e004837f000a001c00180010fa615dc00683af029a047c00782e52756499492a83c700520cd411a9142801f002400180010fa6123c00285772756004a006c003199a00341cb805b001e34041bc87b519f20d6c5798caa801f123c67c858d0b4e243c1a093ab0029002600280070012003400192ef0006304a006c0031979002600180010aee001c0028009001a000c016801d01f900360018ccd1a022eac011805a801300140038003000215dc004800d11ee2f62006c001000a001c0018577001213ec0068921056e003c2d381951aed00360008005000e000c3e98577001213eca59875f2292090445a87830f0a1444285868f0032003401280fd003e005a012c373032a004a00fc58d00fa24047ac40178cfe05b42d3890f101e4a840ca8189089a3c0c05d880912021afc00b400d832a003200cc67f000600042bb87d3000e00146118bef188e30049e480d5087624041b9850f002f1a2c01b919c80131d7c0018ccd1756016c1cb84fb19f2163429b85a701fa243c48c891b068222cc3a9914909be1e149f88c9b19e21a3c0a8800901aa10ec2788ce707ca336a00ad20919550026347869907dd001e003813b000a05cc4a8926b21de028c1c78019002a4f540c380e1001202e200ac005000e254409d80a321de0e3c00c926b007e05cc3d280010006005400b94bd081a5134177826909b100660018ea91da60de476d40178f4a00140018015297a015c2718379002d00262c687a50ebe000c00c8921056e002200cc7a524123a544f08e848013169c7c48df4800f000c000857702e600140038ea91826006417287c31caa002476d870f06ce12747098045169d002600c867f00063aa427d8ed30b1a271c487834101ce4f547094007800600042bb8005000e0024001801f27aa00945ec9023004e36846fa87410e7a4ab428e8fd51bd9009600182e5004a315c3e18e94804b18ac3da401f82e63c4c00f804516bd007e61185430ebe004c73283e1025a0ea49568b4d0dd223d47764009800e000c00085770fa605cc0028015297a)) (q (ReplayFast.packedGroup 3 0x261728003072e1a6c8a48245124a06544218d0323a60a72003c0050002000c0038edf0002000c0028007001215dc78b811f1bf219fc172800b1ee201bc68290ef0276028c1c78f6b0de614d4a1d85bd06aa3a64082813f1e2e37e41728577155e49ac87793d502be00fc224802100ad002e001814d12a24eac9328b91010e00a2004c001000600140038c5b0aee3c5c6fc867f05ca002c7b883670a86002474c83f50b7a15d49f886e91ed621d426188c30a8e104479c40098006065468283671bf200249ea883f07e221c49f8400b80063c5c6fc84fb1ed616342d3890f123620fc3a981951a0a002c74c83f51465) (q (ReplayFast.packedGroup 2 0x3c54004813f06e2047c08e80010aee2ab45558f73129e028c3f5815f1ede3da42aa8061278e1ed479b892306ca486c6ba83f7024601dc0c78f4e8013001c00180051e2a04740008f73072e15dc3b38c5900123a5c1ac94cb064d00260038003000a00042bb8f15023a31647b98003032a340c00493d51c89) (ReplayFast.packedGroup 1 0x600140038edd0006001400380011ee615dc78a83970012002c74b82490021002e0018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36457 : (runProg 6 (evenMask 217) (s36457,get4 s36457 0) p36457).2 = 0 := by rfl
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
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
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
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,Z6863,(R u1 Z3 1)⟩,⟨Z999,Z4376,Z999,Z999⟩,⟨Z1779,Z4997,Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z5521 u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,Z3633,Z7190,Z181⟩,⟨Z1154,Z4628,Z1154,Z1154⟩,⟨(R Z1993 u70 70),(R Z5214 u86 86),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2750 56),(R Z5685 u126 126),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z423 1),Z3860,Z7557,(R u1 Z423 1)⟩,⟨(R Z1278 u26 26),(R Z4796 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2210 43),Z5304,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u90 Z2982 90),(R Z5768 u96 96),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4102,Z7767,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1459,(R (R Z4887 u8 8) u126 126),Z1459,Z1459⟩,⟨(R u109 Z2328 109),(R (R Z5420 u86 86) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,(R Z6050 u70 70),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z6905 u70 70),(R u65 Z32 65)⟩,⟨Z1020,Z4494,Z1020,Z1020⟩,⟨Z1843,(R Z5015 u96 96),Z1843,Z1843⟩,⟨(R u49 Z2588 49),(R Z5546 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,Z7282,(R u1 Z206 1)⟩,⟨Z1176,Z4684,Z1176,Z1176⟩,⟨Z2046,(R Z5247 u93 93),Z2046,Z2046⟩,⟨Z2813,(R (R Z5708 u93 93) u96 96),Z2813,Z2813⟩⟩,⟨⟨(R u78 Z498 78),Z3882,Z7619,(R u78 Z498 78)⟩,⟨(R u90 Z1353 90),(R (R Z4816 u8 8) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2233 107),(R (R Z5325 u86 86) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z5790,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4212 u93 93),Z7836,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1581,(R Z4927 u96 96),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5449 u86 86),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3264,Z6438,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,(R Z6972 u70 70),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z4548 u93 93) u126 126),Z1041,Z1041⟩,⟨Z1884,(R Z5034 u126 126),Z1884,Z1884⟩,⟨(R u56 Z2647 56),Z5576,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z320,Z3737,Z7427,Z320⟩,⟨Z1192,(R Z4739 u8 8),Z1192,Z1192⟩,⟨Z2079,(R (R Z5266 u93 93) u126 126),Z2079,Z2079⟩,⟨(R u56 Z2847 56),(R Z5726 u93 93),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4010 u8 8) u96 96),Z7665,(R u107 Z551 107)⟩,⟨Z1394,(R (R Z4847 u8 8) u126 126),Z1394,Z1394⟩,⟨(R u43 Z2251 43),(R Z5370 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3087,(R Z5821 u126 126),Z3087,Z3087⟩⟩,⟨⟨(R u90 Z924 90),(R Z4254 u86 86),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1618,Z4946,Z1618,Z1618⟩,⟨(R u49 Z2491 49),(R (R Z5467 u86 86) u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3280,Z6742,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z141,Z3585,(R Z7036 u70 70),Z141⟩,⟨Z1099,(R Z4580 u96 96),Z1099,Z1099⟩,⟨Z1939,(R Z5056 u126 126),Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z5665 u96 96),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z346,Z3799,Z7495,Z346⟩,⟨Z1212,(R (R Z4774 u8 8) u96 96),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5284,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z5750 u93 93) u126 126),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4056,Z7687,(R Z613 u80 80)⟩,⟨Z1423,(R (R Z4865 u8 8) u96 96),Z1423,Z1423⟩,⟨(R u45 Z2301 45),Z5392,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3111 45),Z5846,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z981,(R (R Z4331 u86 86) u96 96),Z981,Z981⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4967,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z5486 u86 86) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z6812,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3434,Z6869,(R u1 Z16 1)⟩,⟨Z1003,Z4400,Z1003,Z1003⟩,⟨Z1784,(R (R Z5002 u93 93) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z5527,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z185,Z3642,Z7217,Z185⟩,⟨Z1159,(R Z4642 u126 126),Z1159,Z1159⟩,⟨Z2000,(R Z5219 u86 86),Z2000,Z2000⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z5691 u126 126),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z463,Z3864,Z7571,Z463⟩,⟨(R Z1306 u93 93),(R (R (R Z4802 u8 8) u86 86) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2216 43),Z5311,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2993 u126 126),(R Z5773 u96 96),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z750,(R Z4114 u126 126),Z7803,Z750⟩,⟨(R Z1488 u30 30),(R (R Z4892 u8 8) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2332 45),(R Z5424 u86 86),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3238,Z6229,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z6936 u70 70),(R u1 Z37 1)⟩,⟨Z1027,Z4512,Z1027,Z1027⟩,⟨Z1859,(R Z5020 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z5556,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,Z7399,(R u65 Z237 65)⟩,⟨Z1180,Z4700,Z1180,Z1180⟩,⟨Z2050,Z5252,Z2050,Z2050⟩,⟨Z2831,(R (R Z5712 u93 93) u96 96),Z2831,Z2831⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3886,Z7631,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1362,(R Z4821 u8 8),Z1362,Z1362⟩,⟨(R u107 Z2239 107),(R Z5338 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3052,Z5796,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4220,Z7844,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1585,Z4931,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3268,Z6490,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,(R Z6978 u70 70),(R u1 Z91 1)⟩,⟨Z1063,(R Z4556 u96 96),Z1063,Z1063⟩,⟨Z1888,Z5039,Z1888,Z1888⟩,⟨Z2663,(R Z5584 u126 126),Z2663,Z2663⟩⟩,⟨⟨Z330,Z3759,Z7433,Z330⟩,⟨Z1196,(R Z4743 u8 8),Z1196,Z1196⟩,⟨Z2086,(R Z5270 u96 96),Z2086,Z2086⟩,⟨(R u56 Z2852 56),(R Z5731 u93 93),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4020 u8 8),Z7672,(R u107 Z558 107)⟩,⟨Z1407,(R (R Z4851 u8 8) u93 93),Z1407,Z1407⟩,⟨(R u107 Z2271 107),(R Z5375 u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3095,(R Z5826 u126 126),Z3095,Z3095⟩⟩,⟨⟨Z953,(R Z4276 u96 96),Z953,Z953⟩,⟨(R (R Z1622 u93 93) u96 96),(R Z4952 u86 86),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u49 Z2496 49),(R (R Z5472 u86 86) u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u56 Z3284 56),Z6779,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3595,Z7095,(R Z164 u8 8)⟩,⟨Z1107,(R (R Z4584 u96 96) u126 126),Z1107,Z1107⟩,⟨Z1950,(R Z5198 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R (R Z5670 u96 96) u126 126),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z352,Z3826,Z7506,Z352⟩,⟨(R Z1222 u8 8),(R Z4778 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2155,Z5289,Z2155,Z2155⟩,⟨Z2946,(R Z5754 u96 96),Z2946,Z2946⟩⟩,⟨⟨(R Z617 u80 80),Z4068,Z7748,(R Z617 u80 80)⟩,⟨Z1433,(R Z4871 u8 8),Z1433,Z1433⟩,⟨(R u45 Z2312 45),Z5398,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),(R Z5855 u126 126),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z986,(R Z4338 u86 86),Z986,Z986⟩,⟨Z1745,Z4971,Z1745,Z1745⟩,⟨(R u113 Z2519 113),(R (R Z5492 u86 86) u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3326,Z6824,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,Z6873,(R u65 Z22 65)⟩,⟨Z1007,(R Z4416 u126 126),Z1007,Z1007⟩,⟨Z1807,(R Z5006 u93 93),Z1807,Z1807⟩,⟨(R u113 Z2556 113),(R Z5536 u93 93),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z189,Z3656,Z7234,Z189⟩,⟨Z1164,Z4652,Z1164,Z1164⟩,⟨Z2018,(R Z5224 u93 93),Z2018,Z2018⟩,⟨(R u56 Z2790 56),(R Z5696 u126 126),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3874,Z7577,(R (R Z484 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R Z4806 u8 8) u86 86),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u43 Z2224 43),(R (R Z5316 u86 86) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3007 43),(R Z5778 u96 96),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z775 u80 80),Z4190,Z7812,(R Z775 u80 80)⟩,⟨Z1573,(R Z4897 u8 8),Z1573,Z1573⟩,⟨(R u109 Z2356 109),(R (R Z5429 u86 86) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3244,Z6406,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R Z6947 u70 70),(R u1 Z42 1)⟩,⟨Z1032,(R Z4524 u93 93),Z1032,Z1032⟩,⟨Z1866,Z5024,Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z5563,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z266,Z3712,Z7411,Z266⟩,⟨Z1184,Z4708,Z1184,Z1184⟩,⟨(R u56 Z2055 56),Z5257,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z2836 u120 120),(R Z5717 u93 93),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z512,(R Z3976 u8 8),Z7644,Z512⟩,⟨Z1371,(R (R Z4838 u8 8) u93 93),Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z5358,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3067,Z5804,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4232,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1589,Z4936,Z1589,Z1589⟩,⟨Z2475,(R (R Z5458 u86 86) u93 93),Z2475,Z2475⟩,⟨(R u56 Z3272 56),Z6568,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R Z6994 u70 70),(R u65 Z116 65)⟩,⟨Z1084,(R Z4564 u96 96),Z1084,Z1084⟩,⟨(R u45 Z1898 45),Z5044,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2674,(R Z5655 u93 93),Z2674,Z2674⟩⟩,⟨⟨Z334,Z3763,Z7449,Z334⟩,⟨Z1200,(R Z4748 u8 8),Z1200,Z1200⟩,⟨(R Z2096 u120 120),(R (R Z5275 u96 96) u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2861 56),(R Z5737 u93 93),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4028 u8 8),Z7678,(R u16 Z577 16)⟩,⟨Z1411,(R (R Z4856 u8 8) u93 93),Z1411,Z1411⟩,⟨(R u107 Z2275 107),(R (R Z5380 u96 96) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3099,Z5831,Z3099,Z3099⟩⟩,⟨⟨Z960,Z4294,Z960,Z960⟩,⟨(R u16 Z1633 16),(R Z4957 u86 86),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2507 113),(R Z5476 u86 86),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3313 u96 96) u126 126),Z6789,(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z172,Z3614,Z7111,Z172⟩,⟨(R Z1117 u30 30),Z4596,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1964,Z5203,Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z5675,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,Z3830,Z7511,Z398⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),(R Z4783 u8 8),(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨Z2177,Z5293,Z2177,Z2177⟩,⟨Z2957,(R (R Z5759 u96 96) u126 126),Z2957,Z2957⟩⟩,⟨⟨(R u45 Z638 45),(R Z4082 u96 96),Z7755,(R u45 Z638 45)⟩,⟨(R u90 Z1442 90),(R Z4877 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2317 109),Z5405,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3179,Z5867,Z3179,Z3179⟩⟩,⟨⟨Z991,(R Z4352 u86 86),Z991,Z991⟩,⟨Z1756,Z4976,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R (R Z5497 u86 86) u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,Z6842,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z6880,(R u65 Z26 65)⟩,⟨Z1014,(R Z4476 u96 96),Z1014,Z1014⟩,⟨(R u107 Z1827 107),(R Z5011 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R Z5542 u96 96),Z2575,Z2575⟩⟩,⟨⟨Z193,Z3674,Z7269,Z193⟩,⟨Z1169,(R Z4668 u126 126),Z1169,Z1169⟩,⟨Z2032,Z5229,Z2032,Z2032⟩,⟨(R u56 Z2795 56),Z5701,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3878,Z7596,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1349 90),(R (R (R Z4811 u8 8) u86 86) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),(R Z5320 u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3031 107),(R (R Z5786 u96 96) u126 126),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u16 Z787 16),Z4200,Z7823,(R u16 Z787 16)⟩,⟨Z1577,(R Z4922 u86 86),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5445 u86 86),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3260,Z6426,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R Z6961 u70 70),(R u65 Z63 65)⟩,⟨Z1037,(R Z4534 u93 93),Z1037,Z1037⟩,⟨Z1876,Z5029,Z1876,Z1876⟩,⟨Z2628,Z5567,Z2628,Z2628⟩⟩,⟨⟨(R Z272 u14 14),Z3721,Z7421,(R Z272 u14 14)⟩,⟨Z1188,(R Z4732 u126 126),Z1188,Z1188⟩,⟨(R u56 Z2063 56),(R Z5261 u93 93),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2842 56),(R Z5722 u93 93),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z3996 u8 8),Z7651,(R u107 Z542 107)⟩,⟨Z1384,(R Z4842 u8 8),Z1384,Z1384⟩,⟨(R u43 Z2247 43),(R Z5364 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3075,Z5810,Z3075,Z3075⟩⟩,⟨⟨Z906,Z4244,Z906,Z906⟩,⟨Z1594,(R Z4941 u93 93),Z1594,Z1594⟩,⟨(R Z2484 u80 80),(R (R Z5463 u86 86) u93 93),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3276,Z6697,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R Z6998 u70 70),(R u65 Z127 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4570 u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u109 Z1925 109),(R Z5049 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,(R (R Z5661 u93 93) u126 126),Z2678,Z2678⟩⟩,⟨⟨Z341,Z3771,Z7474,Z341⟩,⟨(R u56 Z1205 56),(R (R Z4769 u8 8) u86 86),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2102,Z5279,Z2102,Z2102⟩,⟨(R u56 Z2865 56),(R Z5742 u93 93),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z589,(R Z4040 u8 8),Z7682,Z589⟩,⟨Z1419,(R (R Z4860 u8 8) u96 96),Z1419,Z1419⟩,⟨Z2294,Z5384,Z2294,Z2294⟩,⟨Z3103,Z5838,Z3103,Z3103⟩⟩,⟨⟨Z969,(R (R Z4326 u86 86) u93 93),Z969,Z969⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4961 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5481 u86 86),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,Z6801,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z176,Z3618,Z7116,Z176⟩,⟨Z1150,Z4612,Z1150,Z1150⟩,⟨Z1981,(R Z5210 u86 86),Z1981,Z1981⟩,⟨Z2731,Z5680,Z2731,Z2731⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3848,Z7540,(R (R Z403 u70 70) u80 80)⟩,⟨Z1266,(R Z4790 u8 8),Z1266,Z1266⟩,⟨Z2203,Z5298,Z2203,Z2203⟩,⟨(R Z2968 u26 26),(R Z5763 u96 96),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 Z657 109),Z4091,Z7762,(R u109 Z657 109)⟩,⟨Z1449,(R Z4882 u8 8),Z1449,Z1449⟩,⟨(R u109 Z2324 109),(R Z5415 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3183 u30 30),Z5978,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z995,(R (R Z4364 u86 86) u126 126),Z995,Z995⟩,⟨Z1772,Z4993,Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R Z5502 u86 86),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z6857,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z6864,(R u1 Z5 1)⟩,⟨Z1000,(R Z4384 u96 96),Z1000,Z1000⟩,⟨Z1780,Z4999,Z1780,Z1780⟩,⟨(R u113 Z2549 113),(R Z5522 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z3635,Z7195,Z182⟩,⟨Z1155,Z4630,Z1155,Z1155⟩,⟨(R Z1994 u70 70),(R Z5215 u86 86),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2754,Z5686,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z3861,Z7558,(R u65 Z440 65)⟩,⟨(R Z1279 u26 26),(R (R Z4797 u8 8) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2212 43),(R Z5305 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2987 90),(R Z5769 u96 96),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z724,Z4104,Z7768,Z724⟩,⟨(R Z1464 u96 96),(R Z4888 u8 8),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨Z2329,(R (R Z5421 u86 86) u96 96),Z2329,Z2329⟩,⟨Z3234,Z6118,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z6910 u70 70),(R u65 Z34 65)⟩,⟨Z1021,Z4496,Z1021,Z1021⟩,⟨Z1853,(R Z5016 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R Z5548 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3683,Z7286,(R u65 Z231 65)⟩,⟨Z1177,(R Z4688 u126 126),Z1177,Z1177⟩,⟨Z2047,(R Z5248 u96 96),Z2047,Z2047⟩,⟨Z2827,(R (R Z5709 u93 93) u96 96),Z2827,Z2827⟩⟩,⟨⟨(R u90 Z499 90),Z3883,Z7624,(R u90 Z499 90)⟩,⟨(R u90 Z1357 90),(R Z4818 u8 8),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2234 107),(R Z5326 u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z5793,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4214 u96 96),Z7838,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1582,Z4928,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5451 u86 86),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3265,Z6442,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3540,(R Z6974 u70 70),(R Z87 u70 70)⟩,⟨Z1042,(R Z4550 u93 93),Z1042,Z1042⟩,⟨Z1885,Z5035,Z1885,Z1885⟩,⟨Z2648,Z5578,Z2648,Z2648⟩⟩,⟨⟨(R Z322 u8 8),Z3739,Z7429,(R Z322 u8 8)⟩,⟨Z1193,(R (R Z4740 u8 8) u93 93),Z1193,Z1193⟩,⟨Z2080,(R Z5267 u93 93),Z2080,Z2080⟩,⟨(R u56 Z2848 56),(R Z5727 u93 93),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4012 u8 8) u96 96),Z7666,(R u107 Z554 107)⟩,⟨Z1397,(R Z4848 u8 8),Z1397,Z1397⟩,⟨(R u43 Z2252 43),(R (R Z5371 u93 93) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3089,Z5822,Z3089,Z3089⟩⟩,⟨⟨(R Z932 u86 86),(R Z4256 u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1619 u93 93) u96 96),Z4947,(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u49 Z2492 49),(R (R Z5468 u86 86) u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u56 Z3281 56),Z6751,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z156,Z3589,Z7041,Z156⟩,⟨Z1101,(R (R Z4581 u96 96) u126 126),Z1101,Z1101⟩,⟨Z1943,(R Z5193 u86 86),Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z5666 u96 96),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z347,Z3800,Z7500,Z347⟩,⟨(R u56 Z1214 56),(R Z4775 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5285,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z5751 u93 93),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4062 u86 86),Z7723,(R Z614 u80 80)⟩,⟨Z1430,(R (R (R Z4866 u8 8) u96 96) u126 126),Z1430,Z1430⟩,⟨(R u45 Z2306 45),Z5394,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3113 45),(R Z5850 u126 126),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z983,(R (R Z4332 u86 86) u96 96),Z983,Z983⟩,⟨Z1731,(R Z4968 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z5487 u86 86),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,Z6814,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z6870,(R u1 Z18 1)⟩,⟨Z1004,Z4404,Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R Z5003 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z5529,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z186,Z3652,Z7223,Z186⟩,⟨Z1160,(R Z4644 u126 126),Z1160,Z1160⟩,⟨Z2012,(R (R Z5220 u86 86) u126 126),Z2012,Z2012⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z5692,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z474,Z3866,Z7573,Z474⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R (R Z4803 u8 8) u86 86) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u43 Z2217 43),(R Z5312 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,(R Z5774 u96 96),Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),(R Z4115 u126 126),Z7804,(R Z772 u80 80)⟩,⟨(R Z1489 u30 30),(R Z4893 u8 8),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),(R Z5425 u86 86),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3239,Z6298,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,(R Z6938 u70 70),(R u1 Z38 1)⟩,⟨Z1028,(R (R Z4514 u93 93) u96 96),Z1028,Z1028⟩,⟨Z1861,Z5021,Z1861,Z1861⟩,⟨(R u113 Z2604 113),(R Z5557 u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,Z7401,(R u65 Z239 65)⟩,⟨Z1181,(R Z4702 u126 126),Z1181,Z1181⟩,⟨Z2051,Z5253,Z2051,Z2051⟩,⟨Z2833,(R (R Z5714 u93 93) u96 96),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z503 78),(R Z3973 u8 8),Z7632,(R u78 Z503 78)⟩,⟨Z1363,(R Z4823 u8 8),Z1363,Z1363⟩,⟨(R u107 Z2240 107),(R Z5353 u96 96),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3056,(R Z5800 u126 126),Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4224,Z7845,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1586,Z4932,Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5455 u86 86) u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u56 Z3269 56),Z6553,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R Z6979 u70 70),(R u1 Z100 1)⟩,⟨Z1064,(R Z4558 u96 96),Z1064,Z1064⟩,⟨Z1889,(R Z5040 u126 126),Z1889,Z1889⟩,⟨Z2668,(R Z5586 u126 126),Z2668,Z2668⟩⟩,⟨⟨Z331,Z3760,Z7446,Z331⟩,⟨Z1197,(R Z4744 u8 8),Z1197,Z1197⟩,⟨Z2088,(R Z5271 u96 96),Z2088,Z2088⟩,⟨(R u56 Z2853 56),(R Z5732 u93 93),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z559,(R Z4022 u8 8),Z7673,Z559⟩,⟨Z1408,(R (R Z4852 u8 8) u93 93),Z1408,Z1408⟩,⟨(R u107 Z2272 107),(R Z5376 u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3096,Z5827,Z3096,Z3096⟩⟩,⟨⟨Z957,Z4277,Z957,Z957⟩,⟨Z1630,(R Z4954 u86 86),Z1630,Z1630⟩,⟨(R u49 Z2500 49),(R Z5473 u86 86),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3296,Z6781,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z165,Z3596,Z7107,Z165⟩,⟨Z1108,(R Z4586 u96 96),Z1108,Z1108⟩,⟨Z1956,Z5199,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z5671 u96 96),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z3827,Z7507,Z385⟩,⟨Z1233,(R Z4779 u8 8),Z1233,Z1233⟩,⟨Z2169,(R Z5290 u126 126),Z2169,Z2169⟩,⟨Z2947,(R Z5755 u96 96),Z2947,Z2947⟩⟩,⟨⟨Z618,Z4076,Z7750,Z618⟩,⟨(R Z1434 u26 26),(R Z4873 u8 8),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2314 109),Z5400,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3145 109),Z5856,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z988,(R Z4340 u86 86),Z988,Z988⟩,⟨Z1746,Z4972,Z1746,Z1746⟩,⟨(R u113 Z2520 113),(R Z5493 u86 86),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3328,Z6825,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z6875,(R u65 Z23 65)⟩,⟨Z1008,(R Z4470 u93 93),Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R Z5007 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R Z5537 u93 93),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z190,Z3658,Z7237,Z190⟩,⟨Z1165,Z4656,Z1165,Z1165⟩,⟨Z2020,(R Z5225 u96 96),Z2020,Z2020⟩,⟨(R u56 Z2791 56),Z5697,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3875,Z7592,(R (R Z485 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R Z4807 u8 8) u86 86),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u43 Z2225 43),(R (R Z5317 u86 86) u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R Z5780 u96 96),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z776,Z4192,Z7814,Z776⟩,⟨Z1574,(R (R Z4901 u8 8) u126 126),Z1574,Z1574⟩,⟨(R u109 Z2357 109),(R Z5430 u86 86),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3246,Z6410,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R Z6949 u70 70),(R u1 Z43 1)⟩,⟨Z1033,(R Z4528 u93 93),Z1033,Z1033⟩,⟨Z1867,Z5026,Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z5564 u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3713,Z7413,(R (R Z268 u8 8) u14 14)⟩,⟨Z1185,(R Z4724 u126 126),Z1185,Z1185⟩,⟨(R u56 Z2057 56),(R (R Z5258 u93 93) u96 96),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2837 u120 120),(R Z5718 u93 93),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R Z3984 u8 8),Z7647,(R u43 Z519 43)⟩,⟨Z1381,(R (R Z4839 u8 8) u96 96),Z1381,Z1381⟩,⟨(R u43 Z2244 43),Z5360,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3068,(R Z5805 u126 126),Z3068,Z3068⟩⟩,⟨⟨Z883,Z4234,Z883,Z883⟩,⟨Z1590,(R Z4937 u86 86),Z1590,Z1590⟩,⟨Z2478,(R (R Z5459 u86 86) u93 93),Z2478,Z2478⟩,⟨(R u56 Z3273 56),Z6609,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,(R Z6995 u70 70),(R u65 Z117 65)⟩,⟨(R (R Z1089 u86 86) u93 93),(R Z4566 u96 96),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨(R u45 Z1899 45),(R Z5045 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2675 u120 120),(R Z5657 u93 93),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z335,Z3764,Z7450,Z335⟩,⟨Z1201,(R (R Z4749 u8 8) u126 126),Z1201,Z1201⟩,⟨(R Z2098 u120 120),(R Z5276 u96 96),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u56 Z2862 56),(R Z5738 u93 93),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z579,(R Z4030 u8 8),Z7679,Z579⟩,⟨Z1412,(R (R (R Z4857 u8 8) u93 93) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2276 107),(R Z5381 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3100,(R Z5835 u126 126),Z3100,Z3100⟩⟩,⟨⟨Z962,Z4296,Z962,Z962⟩,⟨(R u16 Z1642 16),(R Z4958 u86 86),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2508 113),(R Z5478 u86 86),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),Z6794,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z173,Z3615,Z7113,Z173⟩,⟨(R Z1119 u30 30),Z4600,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1966,Z5205,Z1966,Z1966⟩,⟨(R u113 Z2720 113),Z5677,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3831,Z7524,(R (R Z400 u70 70) u80 80)⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R Z4784 u8 8) u86 86),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2178,Z5295,Z2178,Z2178⟩,⟨Z2958,(R Z5760 u96 96),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4084 u96 96),Z7758,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1443 90),(R Z4878 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2321 109),Z5409,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3180 u30 30),(R Z5868 u126 126),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z992,(R Z4358 u86 86),Z992,Z992⟩,⟨Z1768,(R Z4977 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z5498 u86 86),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z6843,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R Z6889 u70 70),(R u65 Z27 65)⟩,⟨Z1016,Z4478,Z1016,Z1016⟩,⟨(R u107 Z1828 107),(R Z5012 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R Z5543 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3675,Z7272,Z194⟩,⟨Z1170,Z4672,Z1170,Z1170⟩,⟨Z2041,Z5230,Z2041,Z2041⟩,⟨(R u56 Z2796 56),(R Z5705 u126 126),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u78 Z492 78),Z3879,Z7608,(R u78 Z492 78)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R Z4812 u8 8) u86 86),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u107 Z2229 107),(R Z5321 u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),(R Z5787 u96 96),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u16 Z796 16),Z4206,Z7826,(R u16 Z796 16)⟩,⟨Z1578,Z4923,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5446 u86 86),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3261,Z6429,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R Z6963 u70 70),(R u65 Z64 65)⟩,⟨Z1038,(R Z4535 u93 93),Z1038,Z1038⟩,⟨Z1877,Z5030,Z1877,Z1877⟩,⟨(R u56 Z2639 56),(R Z5570 u126 126),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z300,Z3722,Z7423,Z300⟩,⟨Z1189,(R Z4734 u8 8),Z1189,Z1189⟩,⟨(R u56 Z2066 56),(R Z5262 u93 93),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2843 56),(R (R Z5723 u93 93) u126 126),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4002 u8 8),Z7660,(R u107 Z545 107)⟩,⟨Z1385,(R Z4843 u8 8),Z1385,Z1385⟩,⟨(R u43 Z2248 43),(R Z5365 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3077,(R Z5814 u126 126),Z3077,Z3077⟩⟩,⟨⟨(R Z907 u26 26),(R Z4246 u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1615,(R Z4942 u96 96),Z1615,Z1615⟩,⟨(R Z2485 u80 80),(R (R Z5464 u86 86) u96 96),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3277,(R Z6725 u70 70),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3574,(R Z7012 u70 70),(R u65 Z128 65)⟩,⟨(R Z1094 u93 93),(R Z4571 u96 96),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u109 Z1930 109),Z5050,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2679 u120 120),(R Z5662 u93 93),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z342,Z3773,Z7484,Z342⟩,⟨Z1206,(R Z4770 u8 8),Z1206,Z1206⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5280,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u56 Z2866 56),(R Z5744 u93 93),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z593,(R (R Z4042 u8 8) u126 126),Z7683,Z593⟩,⟨Z1420,(R (R Z4861 u8 8) u96 96),Z1420,Z1420⟩,⟨(R u45 Z2298 45),Z5385,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3104,Z5842,Z3104,Z3104⟩⟩,⟨⟨Z970,(R (R Z4328 u86 86) u93 93),Z970,Z970⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4963 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5482 u86 86),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,Z6805,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z178,Z3619,Z7130,Z178⟩,⟨Z1151,(R Z4616 u126 126),Z1151,Z1151⟩,⟨Z1990,(R (R Z5211 u86 86) u93 93),Z1990,Z1990⟩,⟨Z2734,Z5681,Z2734,Z2734⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3854,Z7552,(R (R Z405 u70 70) u80 80)⟩,⟨Z1267,(R Z4791 u8 8),Z1267,Z1267⟩,⟨Z2204,Z5300,Z2204,Z2204⟩,⟨(R Z2970 u26 26),(R Z5765 u96 96),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 Z659 109),Z4092,Z7763,(R u109 Z659 109)⟩,⟨(R u90 Z1453 90),(R Z4883 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2325 109),Z5416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3184 u30 30),Z6006,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z996,(R Z4366 u86 86),Z996,Z996⟩,⟨Z1774,Z4994,Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R (R Z5506 u86 86) u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3376,Z6859,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z6865,(R u1 Z8 1)⟩,⟨Z1001,Z4388,Z1001,Z1001⟩,⟨Z1781,(R Z5000 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z5523,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z183,Z3637,Z7203,Z183⟩,⟨Z1156,Z4632,Z1156,Z1156⟩,⟨(R Z1995 u70 70),(R Z5216 u86 86),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2781 u120 120) u126 126),Z5688,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z455,Z3862,Z7568,Z455⟩,⟨(R u90 Z1283 90),(R (R Z4799 u8 8) u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2213 43),Z5306,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2988 90),(R Z5771 u96 96),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 Z729 16),Z4112,Z7799,(R u16 Z729 16)⟩,⟨Z1477,(R Z4889 u8 8),Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R Z5422 u86 86),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3235,Z6122,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z6933 u70 70),Z35⟩,⟨Z1022,(R Z4508 u126 126),Z1022,Z1022⟩,⟨Z1856,(R Z5018 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R (R Z5549 u96 96) u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z7289,(R u65 Z232 65)⟩,⟨Z1178,Z4692,Z1178,Z1178⟩,⟨Z2048,Z5249,Z2048,Z2048⟩,⟨Z2828,(R (R Z5710 u93 93) u96 96),Z2828,Z2828⟩⟩,⟨⟨Z500,Z3884,Z7628,Z500⟩,⟨Z1360,(R Z4819 u8 8),Z1360,Z1360⟩,⟨(R u107 Z2237 107),Z5335,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),(R Z5794 u126 126),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4216 u96 96),Z7839,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1583,Z4929,Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5452 u86 86) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u56 Z3266 56),Z6446,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z88,Z3543,(R Z6975 u70 70),Z88⟩,⟨Z1044,(R Z4552 u93 93),Z1044,Z1044⟩,⟨Z1886,Z5036,Z1886,Z1886⟩,⟨Z2652,(R Z5579 u126 126),Z2652,Z2652⟩⟩,⟨⟨Z328,Z3756,Z7430,Z328⟩,⟨Z1194,(R (R Z4741 u8 8) u96 96),Z1194,Z1194⟩,⟨Z2082,(R Z5268 u96 96),Z2082,Z2082⟩,⟨(R u56 Z2849 56),(R Z5729 u93 93),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4014 u8 8),Z7668,(R u107 Z556 107)⟩,⟨Z1400,(R (R (R Z4849 u8 8) u93 93) u96 96),Z1400,Z1400⟩,⟨(R u107 Z2269 107),(R Z5373 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3091,Z5823,Z3091,Z3091⟩⟩,⟨⟨Z936,Z4260,Z936,Z936⟩,⟨(R (R Z1620 u93 93) u96 96),Z4949,(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u49 Z2493 49),(R (R Z5470 u86 86) u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u56 Z3282 56),Z6758,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z161,Z3591,Z7070,Z161⟩,⟨Z1102,(R (R Z4582 u96 96) u126 126),Z1102,Z1102⟩,⟨Z1944,Z5196,Z1944,Z1944⟩,⟨(R u49 Z2700 49),(R Z5667 u96 96),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z348,Z3823,Z7502,Z348⟩,⟨(R u56 Z1216 56),(R Z4776 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5286,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z5752 u93 93) u126 126),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z615,(R Z4064 u86 86),Z7744,Z615⟩,⟨Z1431,(R (R Z4867 u8 8) u96 96),Z1431,Z1431⟩,⟨(R u45 Z2309 45),(R Z5395 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3115 45),(R Z5852 u126 126),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z984,(R Z4334 u86 86),Z984,Z984⟩,⟨Z1742,(R Z4969 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z5489 u86 86),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z6871,(R u65 Z19 65)⟩,⟨Z1005,Z4412,Z1005,Z1005⟩,⟨(R u43 Z1792 43),(R Z5004 u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),(R Z5530 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,Z3653,Z7226,Z187⟩,⟨Z1161,Z4646,Z1161,Z1161⟩,⟨Z2015,(R Z5221 u86 86),Z2015,Z2015⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z5693,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3868,Z7574,(R (R Z480 u14 14) u26 26)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R Z4804 u8 8) u86 86),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z2222 43),(R Z5313 u86 86),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3002 43),(R Z5776 u96 96),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4116 u126 126),Z7808,(R Z773 u80 80)⟩,⟨(R Z1490 u30 30),(R Z4895 u8 8),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2335 45),(R Z5426 u86 86),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3241,Z6350,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R Z6939 u70 70),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z4516 u93 93) u96 96),Z1030,Z1030⟩,⟨Z1862,Z5022,Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z5560,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3708,Z7405,(R Z244 u70 70)⟩,⟨Z1182,(R Z4704 u126 126),Z1182,Z1182⟩,⟨(R u56 Z2052 56),Z5255,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),(R (R (R Z5715 u93 93) u96 96) u126 126),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z3974 u8 8),Z7638,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1364,(R (R Z4824 u8 8) u126 126),Z1364,Z1364⟩,⟨(R u107 Z2241 107),Z5355,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3063,Z5801,Z3063,Z3063⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4226,Z7848,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1587,Z4934,Z1587,Z1587⟩,⟨Z2435,(R (R Z5456 u86 86) u93 93),Z2435,Z2435⟩,⟨Z3270,Z6554,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3551,(R Z6980 u70 70),(R u1 Z101 1)⟩,⟨Z1065,(R Z4560 u96 96),Z1065,Z1065⟩,⟨Z1890,Z5041,Z1890,Z1890⟩,⟨Z2669,(R (R Z5653 u93 93) u96 96),Z2669,Z2669⟩⟩,⟨⟨Z332,Z3761,Z7447,Z332⟩,⟨Z1198,(R Z4745 u8 8),Z1198,Z1198⟩,⟨Z2090,(R Z5272 u96 96),Z2090,Z2090⟩,⟨(R u56 Z2858 56),(R Z5735 u93 93),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z565,(R Z4024 u8 8),Z7674,Z565⟩,⟨Z1409,(R (R Z4853 u8 8) u93 93),Z1409,Z1409⟩,⟨(R u107 Z2273 107),(R Z5377 u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3097,Z5829,Z3097,Z3097⟩⟩,⟨⟨Z958,Z4279,Z958,Z958⟩,⟨(R u16 Z1631 16),(R (R Z4955 u86 86) u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(R Z5474 u86 86),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3311 u120 120) u126 126),Z6787,(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3608,Z7108,(R Z166 u8 8)⟩,⟨Z1111,(R Z4588 u96 96),Z1111,Z1111⟩,⟨Z1961,Z5200,Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z5672,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z3828,Z7508,Z386⟩,⟨(R (R Z1248 u86 86) u96 96),(R Z4781 u8 8),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2175,Z5291,Z2175,Z2175⟩,⟨Z2949,(R Z5756 u96 96),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z634 45),(R Z4078 u93 93),Z7753,(R u45 Z634 45)⟩,⟨(R Z1437 u26 26),(R (R Z4874 u8 8) u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2315 109),(R Z5401 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z5860 u126 126),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z989,(R Z4348 u86 86),Z989,Z989⟩,⟨Z1754,Z4973,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z5494 u86 86),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3335,Z6826,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,Z6877,(R u65 Z24 65)⟩,⟨Z1009,(R Z4472 u93 93),Z1009,Z1009⟩,⟨(R u107 Z1818 107),(R Z5009 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z5539 u93 93),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,Z3671,Z7253,Z191⟩,⟨Z1166,Z4664,Z1166,Z1166⟩,⟨Z2021,Z5226,Z2021,Z2021⟩,⟨(R u56 Z2793 56),Z5699,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u78 Z486 78),Z3876,Z7593,(R u78 Z486 78)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R Z4808 u8 8) u86 86),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u107 Z2226 107),(R Z5318 u86 86),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),(R (R Z5781 u96 96) u126 126),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4194 u86 86),Z7818,(R u16 Z783 16)⟩,⟨Z1575,(R Z4902 u8 8),Z1575,Z1575⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z5443 u86 86) u93 93),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3250,Z6418,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z6955 u70 70),(R u1 Z44 1)⟩,⟨Z1034,(R Z4532 u93 93),Z1034,Z1034⟩,⟨Z1870,(R Z5027 u126 126),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z5565,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3716,Z7415,(R (R Z269 u8 8) u14 14)⟩,⟨Z1186,Z4728,Z1186,Z1186⟩,⟨Z2060,(R Z5259 u93 93),Z2060,Z2060⟩,⟨(R Z2838 u120 120),(R Z5719 u93 93),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z3990 u8 8) u86 86),Z7648,(R u43 Z522 43)⟩,⟨Z1382,(R Z4840 u8 8),Z1382,Z1382⟩,⟨(R u43 Z2245 43),(R Z5361 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3073,Z5808,Z3073,Z3073⟩⟩,⟨⟨(R Z904 u26 26),Z4236,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1591,Z4938,Z1591,Z1591⟩,⟨Z2482,(R (R Z5461 u86 86) u93 93),Z2482,Z2482⟩,⟨Z3274,Z6625,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R Z6996 u70 70),(R u65 Z118 65)⟩,⟨(R (R Z1090 u86 86) u93 93),(R Z4568 u96 96),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨(R u109 Z1918 109),Z5046,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2676 u120 120),(R Z5658 u93 93),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z336,Z3765,Z7464,Z336⟩,⟨Z1202,(R Z4750 u8 8),Z1202,Z1202⟩,⟨(R Z2100 u120 120),Z5277,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u56 Z2863 56),(R Z5740 u93 93),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4032 u8 8),Z7680,(R u16 Z582 16)⟩,⟨Z1413,(R (R Z4858 u8 8) u93 93),Z1413,Z1413⟩,⟨(R u107 Z2277 107),Z5382,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3101,Z5836,Z3101,Z3101⟩⟩,⟨⟨Z967,Z4302,Z967,Z967⟩,⟨Z1643,(R Z4959 u86 86),Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R (R Z5479 u86 86) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3315 u96 96) u120 120),Z6796,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z174,Z3616,Z7114,Z174⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨Z1967,(R Z5206 u126 126),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z5678 u126 126),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3842,Z7526,(R (R Z401 u70 70) u80 80)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R Z4787 u8 8),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2201,(R Z5296 u126 126),Z2201,Z2201⟩,⟨Z2960,(R Z5761 u96 96),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4088,Z7759,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1447,(R Z4880 u8 8),Z1447,Z1447⟩,⟨(R u109 Z2322 109),(R Z5410 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3181 u30 30),(R Z5872 u126 126),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z993,(R Z4360 u86 86),Z993,Z993⟩,⟨Z1769,(R Z4991 u93 93),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z5500 u86 86),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,Z6844,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R Z6891 u70 70),(R u65 Z28 65)⟩,⟨Z1018,Z4480,Z1018,Z1018⟩,⟨Z1833,(R Z5013 u96 96),Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z5544 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3677,Z7274,(R u1 Z195 1)⟩,⟨Z1172,Z4674,Z1172,Z1172⟩,⟨Z2043,Z5232,Z2043,Z2043⟩,⟨(R u56 Z2797 56),Z5706,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 Z496 78),Z3880,Z7611,(R u78 Z496 78)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z4814 u8 8),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u107 Z2230 107),(R Z5322 u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R (R Z5788 u96 96) u126 126),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4208,Z7829,(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1579,Z4925,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5447 u86 86),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3262,Z6430,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R Z6967 u70 70),(R u65 Z65 65)⟩,⟨Z1039,(R Z4536 u93 93),Z1039,Z1039⟩,⟨Z1879,Z5031,Z1879,Z1879⟩,⟨(R u56 Z2645 56),Z5572,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z315,Z3733,Z7424,Z315⟩,⟨Z1190,(R (R Z4736 u8 8) u86 86),Z1190,Z1190⟩,⟨Z2076,(R Z5263 u93 93),Z2076,Z2076⟩,⟨(R u56 Z2844 56),(R Z5724 u93 93),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4004 u8 8),Z7662,(R u107 Z547 107)⟩,⟨Z1387,(R Z4844 u8 8),Z1387,Z1387⟩,⟨(R u43 Z2249 43),(R Z5367 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3078,(R Z5816 u126 126),Z3078,Z3078⟩⟩,⟨⟨(R Z908 u26 26),(R Z4248 u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1616,Z4943,Z1616,Z1616⟩,⟨(R Z2486 u80 80),(R (R Z5465 u86 86) u96 96),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u56 Z3278 56),(R Z6727 u70 70),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R Z7015 u70 70),(R u65 Z130 65)⟩,⟨Z1096,(R Z4572 u96 96),Z1096,Z1096⟩,⟨(R u109 Z1931 109),(R Z5054 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u120 120),(R Z5663 u96 96),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z343,Z3774,Z7488,Z343⟩,⟨(R u56 Z1208 56),(R Z4772 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5282,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2893,(R (R Z5745 u93 93) u126 126),Z2893,Z2893⟩⟩,⟨⟨Z599,(R (R Z4044 u8 8) u126 126),Z7684,Z599⟩,⟨Z1421,(R (R Z4862 u8 8) u96 96),Z1421,Z1421⟩,⟨(R u45 Z2299 45),Z5387,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z5844,Z3105,Z3105⟩⟩,⟨⟨Z971,(R (R Z4329 u86 86) u96 96),Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4964 u86 86) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5483 u86 86),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,Z6806,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z179,Z3620,Z7133,Z179⟩,⟨Z1152,Z4624,Z1152,Z1152⟩,⟨(R Z1991 u70 70),(R (R Z5212 u86 86) u96 96),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2748 56),Z5682,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3858,Z7553,(R u1 Z414 1)⟩,⟨(R Z1275 u26 26),(R Z4793 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2205,(R Z5301 u126 126),Z2205,Z2205⟩,⟨(R Z2971 u26 26),(R (R Z5766 u96 96) u126 126),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4096,Z7764,(R u94 (R u78 Z703 78) 94)⟩,⟨(R u90 Z1454 90),(R Z4884 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2326 109),(R Z5417 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,Z6008,Z3211,Z3211⟩⟩,⟨⟨Z997,(R Z4368 u86 86),Z997,Z997⟩,⟨Z1775,Z4995,Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z5507 u86 86),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3384,Z6860,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,Z6868,(R u1 Z9 1)⟩,⟨Z1002,Z4392,Z1002,Z1002⟩,⟨Z1782,Z5001,Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z5524,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z184,Z3639,Z7215,Z184⟩,⟨Z1157,Z4640,Z1157,Z1157⟩,⟨Z1996,(R Z5217 u86 86),Z1996,Z1996⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z5690,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z459,Z3863,Z7570,Z459⟩,⟨(R u90 Z1284 90),(R (R Z4801 u8 8) u86 86),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2214 43),(R Z5310 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2992 90),(R (R Z5772 u96 96) u126 126),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4113 u126 126),Z7800,(R u16 Z732 16)⟩,⟨(R Z1487 u30 30),(R Z4891 u8 8),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2331 45),(R Z5423 u86 86),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3236,Z6182,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z6934 u70 70),(R u1 Z36 1)⟩,⟨Z1025,Z4510,Z1025,Z1025⟩,⟨Z1858,(R (R Z5019 u96 96) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z5550 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z7291,(R u65 Z233 65)⟩,⟨Z1179,Z4698,Z1179,Z1179⟩,⟨Z2049,Z5250,Z2049,Z2049⟩,⟨Z2830,(R (R Z5711 u93 93) u96 96),Z2830,Z2830⟩⟩,⟨⟨(R u90 Z501 90),Z3885,Z7629,(R u90 Z501 90)⟩,⟨Z1361,(R Z4820 u8 8),Z1361,Z1361⟩,⟨(R u107 Z2238 107),Z5337,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3047,Z5795,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4218,Z7841,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1584,Z4930,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5453 u86 86),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3267,Z6482,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R Z6977 u70 70),(R u1 Z89 1)⟩,⟨Z1051,(R Z4554 u96 96),Z1051,Z1051⟩,⟨Z1887,Z5037,Z1887,Z1887⟩,⟨Z2662,Z5580,Z2662,Z2662⟩⟩,⟨⟨Z329,Z3758,Z7432,Z329⟩,⟨Z1195,(R Z4742 u8 8),Z1195,Z1195⟩,⟨Z2084,(R Z5269 u96 96),Z2084,Z2084⟩,⟨(R u56 Z2851 56),(R (R Z5730 u93 93) u126 126),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4016 u8 8),Z7669,(R u107 Z557 107)⟩,⟨Z1401,(R (R Z4850 u8 8) u93 93),Z1401,Z1401⟩,⟨(R u107 Z2270 107),(R Z5374 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3093,Z5825,Z3093,Z3093⟩⟩,⟨⟨Z941,(R Z4274 u96 96),Z941,Z941⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z4950 u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u49 Z2495 49),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3283,Z6760,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3594,Z7083,(R Z162 u8 8)⟩,⟨Z1105,(R (R Z4583 u96 96) u126 126),Z1105,Z1105⟩,⟨Z1949,(R Z5197 u93 93),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z5669 u96 96),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z349,Z3825,Z7504,Z349⟩,⟨(R u56 Z1219 56),(R Z4777 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5287,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z5753 u96 96),Z2942,Z2942⟩⟩,⟨⟨(R Z616 u80 80),Z4066,Z7747,(R Z616 u80 80)⟩,⟨Z1432,(R Z4870 u8 8),Z1432,Z1432⟩,⟨(R u45 Z2311 45),Z5396,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3121 45),Z5854,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z985,(R Z4336 u86 86),Z985,Z985⟩,⟨Z1743,Z4970,Z1743,Z1743⟩,⟨(R u113 Z2518 113),(R Z5491 u86 86),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,Z6823,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z6872,(R u65 Z20 65)⟩,⟨Z1006,(R Z4414 u126 126),Z1006,Z1006⟩,⟨(R u43 Z1793 43),(R Z5005 u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),(R (R Z5532 u93 93) u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z188,Z3654,Z7233,Z188⟩,⟨Z1162,Z4648,Z1162,Z1162⟩,⟨Z2017,Z5223,Z2017,Z2017⟩,⟨Z2787,Z5695,Z2787,Z2787⟩⟩,⟨⟨(R Z483 u26 26),Z3873,Z7576,(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z4805 u8 8) u86 86),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u43 Z2223 43),(R Z5315 u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),(R (R Z5777 u96 96) u126 126),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z774 u80 80),Z4120,Z7811,(R Z774 u80 80)⟩,⟨Z1572,(R (R Z4896 u8 8) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R Z5428 u86 86),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,Z6402,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R Z6942 u70 70),(R u1 Z41 1)⟩,⟨Z1031,(R Z4520 u93 93),Z1031,Z1031⟩,⟨Z1863,Z5023,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z5561,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z257,Z3710,Z7406,Z257⟩,⟨Z1183,Z4706,Z1183,Z1183⟩,⟨Z2054,(R Z5256 u126 126),Z2054,Z2054⟩,⟨(R Z2835 u120 120),(R (R Z5716 u93 93) u96 96),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u90 Z505 90),(R Z3975 u8 8),Z7639,(R u90 Z505 90)⟩,⟨Z1365,(R Z4825 u8 8),Z1365,Z1365⟩,⟨Z2242,Z5357,Z2242,Z2242⟩,⟨Z3065,Z5802,Z3065,Z3065⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4228,Z7851,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1588,(R Z4935 u126 126),Z1588,Z1588⟩,⟨Z2456,(R (R Z5457 u86 86) u93 93),Z2456,Z2456⟩,⟨Z3271,Z6566,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R Z6981 u70 70),(R u65 Z115 65)⟩,⟨Z1068,(R Z4562 u96 96),Z1068,Z1068⟩,⟨(R u45 Z1892 45),Z5042,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,(R Z5654 u93 93),Z2670,Z2670⟩⟩,⟨⟨Z333,Z3762,Z7448,Z333⟩,⟨Z1199,(R Z4746 u8 8),Z1199,Z1199⟩,⟨Z2093,(R Z5274 u96 96),Z2093,Z2093⟩,⟨(R u56 Z2859 56),(R (R Z5736 u93 93) u126 126),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4026 u8 8),Z7675,(R u16 Z576 16)⟩,⟨Z1410,(R (R Z4854 u8 8) u93 93),Z1410,Z1410⟩,⟨(R u107 Z2274 107),(R Z5379 u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3098,(R Z5830 u126 126),Z3098,Z3098⟩⟩,⟨⟨Z959,Z4284,Z959,Z959⟩,⟨Z1632,(R (R Z4956 u86 86) u96 96),Z1632,Z1632⟩,⟨(R u113 Z2506 113),(R Z5475 u86 86),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),Z6788,(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3613,Z7110,(R Z167 u8 8)⟩,⟨Z1114,Z4592,Z1114,Z1114⟩,⟨Z1962,Z5202,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z5673,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z389,Z3829,Z7509,Z389⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R Z4782 u8 8) u126 126),(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨Z2176,Z5292,Z2176,Z2176⟩,⟨Z2952,(R Z5758 u96 96),Z2952,Z2952⟩⟩,⟨⟨(R u45 Z637 45),(R Z4080 u93 93),Z7754,(R u45 Z637 45)⟩,⟨(R u90 Z1441 90),(R Z4875 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2316 109),Z5403,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3169,(R Z5866 u126 126),Z3169,Z3169⟩⟩,⟨⟨Z990,(R Z4350 u86 86),Z990,Z990⟩,⟨Z1755,Z4974,Z1755,Z1755⟩,⟨Z2522,(R Z5496 u86 86),Z2522,Z2522⟩,⟨Z3337,Z6833,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,Z6879,(R u65 Z25 65)⟩,⟨Z1010,(R Z4474 u96 96),Z1010,Z1010⟩,⟨(R u107 Z1819 107),(R (R Z5010 u93 93) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R (R Z5540 u93 93) u126 126),Z2574,Z2574⟩⟩,⟨⟨Z192,Z3672,Z7268,Z192⟩,⟨Z1167,(R Z4666 u126 126),Z1167,Z1167⟩,⟨Z2029,Z5227,Z2029,Z2029⟩,⟨(R u56 Z2794 56),(R Z5700 u126 126),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u90 Z488 90),Z3877,Z7595,(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R (R Z4810 u8 8) u86 86),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2227 107),(R Z5319 u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3019 43),(R Z5782 u96 96),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4196 u86 86),Z7819,(R u16 Z784 16)⟩,⟨Z1576,(R (R Z4903 u8 8) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2360 109),(R (R Z5444 u86 86) u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3258,Z6422,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R Z6959 u70 70),(R u1 Z45 1)⟩,⟨Z1036,(R Z4533 u93 93),Z1036,Z1036⟩,⟨Z1875,Z5028,Z1875,Z1875⟩,⟨Z2626,Z5566,Z2626,Z2626⟩⟩,⟨⟨(R Z270 u8 8),Z3719,Z7419,(R Z270 u8 8)⟩,⟨Z1187,(R Z4730 u126 126),Z1187,Z1187⟩,⟨(R u56 Z2061 56),(R Z5260 u93 93),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2841 56),(R Z5720 u93 93),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z3992 u8 8) u86 86),Z7649,(R u43 Z531 43)⟩,⟨Z1383,(R Z4841 u8 8),Z1383,Z1383⟩,⟨(R u43 Z2246 43),(R (R Z5363 u93 93) u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3074,(R Z5809 u126 126),Z3074,Z3074⟩⟩,⟨⟨(R Z905 u26 26),Z4242,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1592,Z4940,Z1592,Z1592⟩,⟨(R Z2483 u80 80),(R (R (R Z5462 u86 86) u93 93) u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u56 Z3275 56),Z6677,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,(R Z6997 u70 70),(R u65 Z126 65)⟩,⟨(R Z1091 u86 86),(R Z4569 u96 96),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z1924 109),Z5048,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u120 120),(R Z5660 u93 93),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z340,Z3769,Z7467,Z340⟩,⟨Z1203,(R Z4768 u8 8),Z1203,Z1203⟩,⟨(R Z2101 u120 120),Z5278,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u56 Z2864 56),(R (R Z5741 u93 93) u126 126),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4038 u8 8),Z7681,(R u16 Z584 16)⟩,⟨Z1418,(R (R Z4859 u8 8) u96 96),Z1418,Z1418⟩,⟨(R u107 Z2278 107),Z5383,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3102,(R Z5837 u126 126),Z3102,Z3102⟩⟩,⟨⟨Z968,Z4304,Z968,Z968⟩,⟨(R Z1647 u30 30),(R Z4960 u86 86),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2510 113),(R Z5480 u86 86),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),Z6800,(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z175,Z3617,Z7115,Z175⟩,⟨Z1149,Z4604,Z1149,Z1149⟩,⟨Z1969,(R Z5208 u86 86),Z1969,Z1969⟩,⟨(R u113 Z2726 113),Z5679,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3847,Z7527,(R Z402 u70 70)⟩,⟨Z1254,(R (R Z4789 u8 8) u96 96),Z1254,Z1254⟩,⟨Z2202,Z5297,Z2202,Z2202⟩,⟨Z2963,(R Z5762 u96 96),Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4089,Z7761,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1448,(R (R Z4881 u8 8) u126 126),Z1448,Z1448⟩,⟨(R u109 Z2323 109),Z5411,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3182 u30 30),Z5903,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z994,(R (R Z4362 u86 86) u126 126),Z994,Z994⟩,⟨Z1770,(R Z4992 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R (R Z5501 u86 86) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,Z6847,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3493,(R Z6902 u70 70),(R u65 Z30 65)⟩,⟨Z1019,Z4488,Z1019,Z1019⟩,⟨Z1837,(R Z5014 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R Z5545 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7279,(R u1 Z200 1)⟩,⟨Z1175,Z4676,Z1175,Z1175⟩,⟨Z2044,(R Z5233 u126 126),Z2044,Z2044⟩,⟨Z2807,(R Z5707 u126 126),Z2807,Z2807⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3881,Z7614,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z4815 u8 8) u93 93),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u107 Z2232 107),(R Z5324 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z5789,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4210 u93 93),Z7834,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1580,(R Z4926 u93 93),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5448 u86 86),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,Z6434,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R Z6971 u70 70),(R u65 Z70 65)⟩,⟨Z1040,(R Z4544 u93 93),Z1040,Z1040⟩,⟨Z1882,Z5033,Z1882,Z1882⟩,⟨(R u56 Z2646 56),(R Z5575 u126 126),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z318,Z3735,Z7426,Z318⟩,⟨Z1191,(R Z4737 u8 8),Z1191,Z1191⟩,⟨Z2077,(R Z5265 u93 93),Z2077,Z2077⟩,⟨(R u56 Z2846 56),(R Z5725 u93 93),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4008 u8 8) u93 93),Z7663,(R u107 Z548 107)⟩,⟨Z1393,(R Z4846 u8 8),Z1393,Z1393⟩,⟨(R u43 Z2250 43),(R Z5368 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3083,Z5817,Z3083,Z3083⟩⟩,⟨⟨(R u90 Z923 90),Z4252,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1617,Z4944,Z1617,Z1617⟩,⟨(R u49 Z2490 49),(R (R Z5466 u86 86) u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u56 Z3279 56),Z6736,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z139,Z3583,(R Z7031 u70 70),Z139⟩,⟨Z1098,(R Z4578 u96 96),Z1098,Z1098⟩,⟨(R u109 Z1936 109),Z5055,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R Z5664 u96 96),Z2681,Z2681⟩⟩,⟨⟨Z344,Z3794,Z7489,Z344⟩,⟨(R u56 Z1210 56),(R (R Z4773 u8 8) u93 93),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5283 u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2902 49),(R Z5746 u93 93),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4048 u8 8),Z7686,(R Z612 u80 80)⟩,⟨Z1422,(R (R Z4863 u8 8) u96 96),Z1422,Z1422⟩,⟨(R u45 Z2300 45),Z5391,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3108 45),(R Z5845 u126 126),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z980,(R (R Z4330 u86 86) u96 96),Z980,Z980⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4965 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5485 u86 86),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,Z6808,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z180,Z3632,Z7158,Z180⟩,⟨Z1153,Z4626,Z1153,Z1153⟩,⟨(R Z1992 u70 70),(R Z5213 u86 86),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2749 56),Z5684,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z420 1),Z3859,Z7556,(R u1 Z420 1)⟩,⟨(R Z1276 u26 26),(R Z4794 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2206,Z5302,Z2206,Z2206⟩,⟨(R u90 Z2976 90),(R Z5767 u96 96),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4100,Z7765,(R u94 (R u78 Z716 78) 94)⟩,⟨(R u90 Z1455 90),(R Z4886 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2327 109),(R Z5419 u86 86),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3220,Z6014,Z3220,Z3220⟩⟩,⟨⟨Z998,Z4374,Z998,Z998⟩,⟨Z1778,Z4996,Z1778,Z1778⟩,⟨(R u49 Z2531 49),(R (R Z5508 u86 86) u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3412,Z6862,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36457 ok36457)
