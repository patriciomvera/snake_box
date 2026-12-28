import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s26193 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13425302336536) (lf 3589) (lf 3589)) (node (lf 8468586023) (lf 7261198164197422) (lf 8468586023) (lf 8468586023)) (node (lf 25469517) (lf 32807643196) (lf 25469517) (lf 25469517)) (node (lf 67478193) (lf 17624163474492) (lf 67478193) (lf 67478193))) (node (node (lf 53288587) (lf 15420862808142) (lf 53288587) (lf 53288587)) (node (lf 8527424342803602) (lf 17068231530560) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 59093705) (lf 17610473240584) (lf 59093705) (lf 59093705)) (lf 66451131)) (node (node (lf 14955017) (lf 7895063669542936) (lf 14955017) (lf 14955017)) (node (lf 8471211551) (lf 16247762769928) (lf 8471211551) (lf 8471211551)) (node (lf 124645) (lf 12116655366180) (lf 124645) (lf 124645)) (lf 202005)) (node (node (lf 31050256007) (lf 26876612638) (lf 31050256007) (lf 31050256007)) (node (lf 54365831) (lf 16247770634278) (lf 54365831) (lf 54365831)) (node (lf 65393353) (lf 8600952555753514) (lf 65393353) (lf 65393353)) (lf 210263))) (node (node (node (lf 99979) (lf 26222821406) (lf 99979) (lf 99979)) (node (lf 23802500775) (lf 17065817206830) (lf 23802500775) (lf 23802500775)) (node (lf 6128983214411523140) (lf 16247781644368) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 16808995413)) (node (node (lf 14179603649670) (lf 33874050172) (lf 14179603649670) (lf 14179603649670)) (node (lf 5588619561984085014) (lf 17343111034944) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114379) (lf 10189557213198) (lf 114379) (lf 114379)) (lf 34023009005)) (node (node (lf 49100427) (lf 11980286482462) (lf 49100427) (lf 49100427)) (node (lf 25819966638) (lf 15349981936654) (lf 25819966638) (lf 25819966638)) (node (lf 27576901) (lf 7331840444631076) (lf 27576901) (lf 27576901)) (lf 200999)) (node (node (lf 31184735368) (lf 17350626701342) (lf 31184735368) (lf 31184735368)) (node (lf 31327621769) (lf 15352405205034) (lf 31327621769) (lf 31327621769)) (node (lf 61707947) (lf 16791205083184) (lf 61707947) (lf 61707947)) (lf 200035))) (node (node (node (lf 100997) (lf 26217610284) (lf 100997) (lf 100997)) (node (lf 25681546895) (lf 8741141899952182) (lf 25681546895) (lf 25681546895)) (node (lf 36375) (lf 5992631513925640) (lf 36375) (lf 36375)) (lf 8883537143515348)) (node (node (lf 7400970914441363) (lf 7048714587756568) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8471737883) (lf 33855961164) (lf 8471737883) (lf 8471737883)) (node (lf 32815693) (lf 19074674702) (lf 32815693) (lf 32815693)) (lf 6885977045520137278)) (node (node (lf 18979) (lf 14179586563102) (lf 18979) (lf 18979)) (node (lf 33849917) (lf 15352399437844) (lf 33849917) (lf 33849917)) (node (lf 64342693) (lf 17614499772454) (lf 64342693) (lf 64342693)) (lf 197939)) (node (node (lf 8245948290520738) (lf 8879679023906860) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 11687544482993220) (lf 15349990849584) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 17074802255) (lf 17616110385202) (lf 17074802255) (lf 17074802255)) (lf 218023))) (node (node (node (lf 27017941639) (lf 15418975371328) (lf 27017941639) (lf 27017941639)) (node (lf 50684591) (lf 17067426224186) (lf 50684591) (lf 50684591)) (node (lf 8670640303869078) (lf 6697143594672136) (lf 8670640303869078) (lf 8670640303869078)) (lf 16267915833)) (node (node (lf 109205) (lf 12527378918424) (lf 109205) (lf 109205)) (node (lf 16793237037) (lf 28364553770) (lf 16793237037) (lf 16793237037)) (node (lf 6345578553394901072) (lf 12114507882516) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 34560393921)) (node (node (lf 117413) (lf 15418152481822) (lf 117413) (lf 117413)) (node (lf 11428729413) (lf 15352403632164) (lf 11428729413) (lf 11428729413)) (node (lf 16267921993) (lf 16790399774762) (lf 16267921993) (lf 16267921993)) (lf 211273)) (node (node (lf 10562741395018788) (lf 8741140557774892) (lf 10562741395018788) (lf 10562741395018788)) (node (lf 32132404879) (lf 29980392504) (lf 32132404879) (lf 32132404879)) (node (lf 62773937) (lf 14319978842172) (lf 62773937) (lf 62773937)) (lf 212349)))) (node (node (node (node (lf 9735) (lf 15415080173592) (lf 9735) (lf 9735)) (node (lf 14914708015) (lf 8879679292342318) (lf 14914708015) (lf 14914708015)) (node (lf 59089615) (lf 34418262076) (lf 59089615) (lf 59089615)) (node (lf 17624191836336) (lf 9020693807138878) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 45159556) (lf 15421659725908) (lf 45159556) (lf 45159556)) (node (lf 64309909) (lf 7895481355115584) (lf 64309909) (lf 64309909)) (node (lf 56988313) (lf 7331836686534664) (lf 56988313) (lf 56988313)) (lf 129661)) (node (node (lf 14863981684872) (lf 17062862821400) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062196767) (lf 14519711049742) (lf 17062196767) (lf 17062196767)) (node (lf 124647) (lf 8315628480913444) (lf 124647) (lf 124647)) (lf 218393)) (node (node (lf 61165221) (lf 33855412254) (lf 61165221) (lf 61165221)) (node (lf 14114132549) (lf 14523476500522) (lf 14114132549) (lf 14114132549)) (node (lf 120427) (lf 9023989657692202) (lf 120427) (lf 120427)) (lf 212315))) (node (node (node (lf 5509637) (lf 28505319454) (lf 5509637) (lf 5509637)) (node (lf 25682075303) (lf 8738530559816758) (lf 25682075303) (lf 25682075303)) (node (lf 32939281045) (lf 16798749354088) (lf 32939281045) (lf 32939281045)) (lf 34022484723)) (node (node (lf 25103) (lf 12802238987288) (lf 25103) (lf 25103)) (node (lf 16930540709014) (lf 7895894745720904) (lf 16930540709014) (lf 16930540709014)) (node (lf 128723) (lf 11426507803662) (lf 128723) (lf 128723)) (lf 17626208790764)) (node (node (lf 16530959) (lf 13766999693342) (lf 16530959) (lf 16530959)) (node (lf 8740698673) (lf 16246153730062) (lf 8740698673) (lf 8740698673)) (node (lf 28625445) (lf 8319476771639332) (lf 28625445) (lf 28625445)) (lf 208167)) (node (node (lf 5370334616419582986) (lf 6767379732257836) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177644761352328) (lf 16247771682858) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 14657821229) (lf 8316592164207664) (lf 14657821229) (lf 14657821229)) (lf 201065))) (node (node (node (lf 10228231) (lf 17340704815150) (lf 10228231) (lf 10228231)) (node (lf 8386960926004390) (lf 7050093540704314) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 111303) (lf 7329637663262728) (lf 111303) (lf 111303)) (lf 65400563)) (node (node (lf 18977855382532) (lf 8737564460603416) (lf 18977855382532) (lf 18977855382532)) (node (lf 5660817894048289818) (lf 15420844720206) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 66435797) (lf 16236883769358) (lf 66435797) (lf 66435797)) (lf 17347443265)) (node (node (lf 84643) (lf 17340694551582) (lf 84643) (lf 84643)) (node (lf 33849905) (lf 17620544847892) (lf 33849905) (lf 33849905)) (node (lf 31248999) (lf 12117460672554) (lf 31248999) (lf 31248999)) (lf 214327)) (node (node (lf 88621) (lf 8739491290320940) (lf 88621) (lf 88621)) (node (lf 106063) (lf 15972895346736) (lf 106063) (lf 106063)) (node (lf 12885122300288046) (lf 31165806648) (lf 12885122300288046) (lf 12885122300288046)) (lf 199029))) (node (node (node (lf 52769417) (lf 17343530989632) (lf 52769417) (lf 52769417)) (node (lf 90797) (lf 8881879926227002) (lf 90797) (lf 90797)) (node (lf 31765077) (lf 8315624722817032) (lf 31765077) (lf 31765077)) (lf 9024343486091480)) (node (node (lf 5009904806540354566) (lf 7894101596861464) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 21732014455340) (lf 15346490689544) (lf 21732014455340) (lf 21732014455340)) (node (lf 17622443342040) (lf 17612083853332) (lf 17622443342040) (lf 17622443342040)) (lf 67486401)) (node (node (lf 10347922430116870) (lf 13769684058142) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 28641168005) (lf 16797525927972) (lf 28641168005) (lf 28641168005)) (node (lf 24755145329736) (lf 14316489177130) (lf 24755145329736) (lf 24755145329736)) (lf 211277)) (node (node (lf 31855040165) (lf 17065548771372) (lf 31855040165) (lf 31855040165)) (node (lf 8389164252632206) (lf 28371355708) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 67493585) (lf 17618526308412) (lf 67493585) (lf 67493585)) (lf 219517)))) (node (node (node (node (lf 75397) (lf 26217568286) (lf 75397) (lf 75397)) (node (lf 14910510631) (lf 8739903875619886) (lf 14910510631) (lf 14910510631)) (node (lf 43603) (lf 16247776925758) (lf 43603) (lf 43603)) (node (lf 30729779) (lf 9023443391535172) (lf 30729779) (lf 30729779))) (node (node (lf 20733455) (lf 17072546181216) (lf 20733455) (lf 20733455)) (node (lf 64047252) (lf 8740318608402496) (lf 64047252) (lf 64047252)) (node (lf 42571) (lf 8388192490790920) (lf 42571) (lf 42571)) (lf 17346914877)) (node (node (lf 29031213192) (lf 7895888303269912) (lf 29031213192) (lf 29031213192)) (node (lf 17062190623) (lf 14522663851022) (lf 17062190623) (lf 17062190623)) (node (lf 120515) (lf 13078728570916) (lf 120515) (lf 120515)) (lf 218399)) (node (node (lf 46484105) (lf 17344989535262) (lf 46484105) (lf 46484105)) (node (lf 5911824443228325896) (lf 29975146538) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62773995) (lf 16241447170096) (lf 62773995) (lf 62773995)) (lf 207763))) (node (node (node (lf 18098693) (lf 33865660446) (lf 18098693) (lf 18098693)) (node (lf 32128197295) (lf 7472305472045110) (lf 32128197295) (lf 32128197295)) (node (lf 8599858840176788) (lf 17623919951980) (lf 8599858840176788) (lf 8599858840176788)) (lf 34022484709)) (node (node (lf 41481) (lf 14176633764888) (lf 41481) (lf 41481)) (node (lf 16255315481) (lf 8883531072729160) (lf 16255315481) (lf 16255315481)) (node (lf 128667) (lf 8174475721856014) (lf 128667) (lf 128667)) (lf 17626207213788)) (node (node (lf 25443865) (lf 15416273426462) (lf 25443865) (lf 25443865)) (node (lf 17071673) (lf 17620543275022) (lf 17071673) (lf 17071673)) (node (lf 62247653) (lf 12116923801638) (lf 62247653) (lf 62247653)) (lf 204075)) (node (node (lf 5372024291182003210) (lf 8738254339730476) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20748875) (lf 16797527500842) (lf 20748875) (lf 20748875)) (node (lf 12814616116631596) (lf 8317004481071152) (lf 12814616116631596) (lf 12814616116631596)) (lf 209257))) (node (node (node (lf 43848327) (lf 15419383005238) (lf 43848327) (lf 43848327)) (node (lf 90673) (lf 8738943413551162) (lf 90673) (lf 90673)) (node (lf 126675) (lf 7329775102217224) (lf 126675) (lf 126675)) (lf 64868023)) (node (node (lf 76435) (lf 11977609993240) (lf 76435) (lf 76435)) (node (lf 33738815147) (lf 15421650026580) (lf 33738815147) (lf 33738815147)) (node (lf 49759) (lf 6909212706765838) (lf 49759) (lf 49759)) (lf 17346916961)) (node (node (lf 84517) (lf 24447577118) (lf 84517) (lf 84517)) (node (lf 67207870) (lf 14523474927652) (lf 67207870) (lf 67207870)) (node (lf 29150759) (lf 8315629286219818) (lf 29150759) (lf 29150759)) (lf 220475)) (node (node (lf 8199099941) (lf 17065547175980) (lf 8199099941) (lf 8199099941)) (node (lf 6020685853485732934) (lf 16797529073712) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62772911) (lf 34393323576) (lf 62772911) (lf 62772911)) (lf 211321))) (node (node (node (lf 11286027) (lf 26894728264) (lf 11286027) (lf 11286027)) (node (lf 10770410849977362) (lf 13769685110848) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 25473561) (lf 14311925772296) (lf 25473561) (lf 25473561)) (lf 17625670865112)) (node (node (lf 48049811) (lf 13214560583704) (lf 48049811) (lf 48049811)) (node (lf 8740697631) (lf 15348101308424) (lf 8740697631) (lf 8740697631)) (node (lf 54885) (lf 11704338502692) (lf 54885) (lf 54885)) (lf 203659)) (node (node (lf 5299825684776764422) (lf 15418957791262) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8036632260609156) (lf 15348109172774) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119527) (lf 16790399776810) (lf 119527) (lf 119527)) (lf 210255)) (node (node (lf 62218925) (lf 12530331708462) (lf 62218925) (lf 62218925)) (node (lf 10892384841) (lf 31197024316) (lf 10892384841) (lf 10892384841)) (node (lf 62247633) (lf 17620136927292) (lf 62247633) (lf 62247633)) (lf 213375)))) (node (node (node (node (lf 75399) (lf 26220194846) (lf 75399) (lf 75399)) (node (lf 8468057615) (lf 8741140826210350) (lf 8468057615) (lf 8468057615)) (node (lf 124627) (lf 16247778498628) (lf 124627) (lf 124627)) (node (lf 64349875) (lf 9023994757965904) (lf 64349875) (lf 64349875))) (node (node (lf 27686409350) (lf 30115953760) (lf 27686409350) (lf 27686409350)) (node (lf 8470687271) (lf 8881880731533376) (lf 8470687271) (lf 8470687271)) (node (lf 113363) (lf 9023435338471432) (lf 113363) (lf 113363)) (lf 6849983639570135100)) (node (node (lf 79507) (lf 15413596962840) (lf 79507) (lf 79507)) (node (lf 25684700847) (lf 15348371317774) (lf 25684700847) (lf 25684700847)) (node (lf 8530729332999330) (lf 16239836559396) (lf 8530729332999330) (lf 8530729332999330)) (lf 204069)) (node (node (lf 23665920136) (lf 28487231518) (lf 23665920136) (lf 23665920136)) (node (lf 27030030985) (lf 15349989276714) (lf 27030030985) (lf 27030030985)) (node (lf 65920747) (lf 14317294483504) (lf 65920747) (lf 65920747)) (lf 217441))) (node (node (node (lf 43324037) (lf 15419380383788) (lf 43324037) (lf 43324037)) (node (lf 32123999911) (lf 13218600222774) (lf 32123999911) (lf 32123999911)) (node (lf 61017) (lf 6694807132445704) (lf 61017) (lf 61017)) (lf 65399509)) (node (node (lf 75283) (lf 17337741753368) (lf 75283) (lf 75283)) (node (lf 21456599675416) (lf 17072526508108) (lf 21456599675416) (lf 21456599675416)) (node (lf 25475661) (lf 12113702576142) (lf 25475661) (lf 25475661)) (lf 6886012574028586078)) (node (node (lf 33305) (lf 12530312829982) (lf 33305) (lf 33305)) (node (lf 17070649) (lf 15347299144724) (lf 17070649) (lf 17070649)) (node (lf 64346853) (lf 14315952306214) (lf 64346853) (lf 64346853)) (lf 198961)) (node (node (lf 25144153739) (lf 13217244938284) (lf 25144153739) (lf 25144153739)) (node (lf 14649955909) (lf 28366106672) (lf 14649955909) (lf 14649955909)) (node (lf 62245549) (lf 8319478382252080) (lf 62245549) (lf 62245549)) (lf 197999))) (node (node (node (lf 70153) (lf 13770118172736) (lf 70153) (lf 70153)) (node (lf 20899323730988) (lf 7895068232945722) (lf 20899323730988) (lf 20899323730988)) (node (lf 114327) (lf 7330049980126216) (lf 114327) (lf 114327)) (lf 17345866345)) (node (node (lf 55915157) (lf 6767926803721240) (lf 55915157) (lf 55915157)) (node (lf 17205419660442) (lf 8883534293954656) (lf 17205419660442) (lf 17205419660442)) (node (lf 115423) (lf 8599299530203150) (lf 115423) (lf 115423)) (lf 67500793)) (node (node (lf 20079518696452) (lf 24460684318) (lf 20079518696452) (lf 20079518696452)) (node (lf 101059) (lf 28362962980) (lf 101059) (lf 101059)) (node (lf 62770855) (lf 9019454172193834) (lf 62770855) (lf 62770855)) (lf 222127)) (node (node (lf 14642600485) (lf 8739903607184428) (lf 14642600485) (lf 14642600485)) (node (lf 6020685853350202382) (lf 16246163167282) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16455422287022) (lf 17623895038008) (lf 16455422287022) (lf 16455422287022)) (lf 219513))) (node (node (node (lf 87691) (lf 30115938380) (lf 87691) (lf 87691)) (node (lf 49114803) (lf 8880231464079424) (lf 49114803) (lf 49114803)) (node (lf 59093717) (lf 15961199507464) (lf 59093717) (lf 59093717)) (lf 32831035)) (node (node (lf 14955031) (lf 8738938850148376) (lf 14955031) (lf 14955031)) (node (lf 8740691487) (lf 14527762571272) (lf 8740691487) (lf 8740691487)) (node (lf 58987) (lf 8315216164049956) (lf 58987) (lf 58987)) (lf 206089)) (node (node (lf 48057991) (lf 26863505438) (lf 48057991) (lf 48057991)) (node (lf 54366919) (lf 15349988228134) (lf 54366919) (lf 54366919)) (node (lf 65393381) (lf 8177090820087850) (lf 65393381) (lf 65393381)) (lf 211285)) (node (node (lf 6589011495) (lf 8738529486074926) (lf 6589011495) (lf 6589011495)) (node (lf 21274185) (lf 31733897276) (lf 21274185) (lf 21274185)) (node (lf 62235313) (lf 17623358165052) (lf 62235313) (lf 62235313)) (lf 20410285080))))) (node (node (node (node (node (lf 5637) (lf 13426107645976) (lf 5637) (lf 5637)) (node (lf 6589009423) (lf 7472304398303278) (lf 6589009423) (lf 6589009423)) (node (lf 25469513) (lf 34393335356) (lf 25469513) (lf 25469513)) (node (lf 17624191848656) (lf 17624968783932) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 53302923) (lf 17070130262094) (lf 53302923) (lf 53302923)) (node (lf 47008405) (lf 17343110486080) (lf 47008405) (lf 47008405)) (node (lf 65389273) (lf 6909211901459464) (lf 65389273) (lf 65389273)) (lf 65922747)) (node (node (lf 23360025) (lf 8739488605966360) (lf 23360025) (lf 23360025)) (node (lf 17062196791) (lf 16385201724424) (lf 17062196791) (lf 17062196791)) (node (lf 117443) (lf 6697147352768548) (lf 117443) (lf 117443)) (lf 205077)) (node (node (lf 8104935922943110) (lf 28476217374) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 60657287) (lf 16385209588774) (lf 60657287) (lf 60657287)) (node (lf 127721) (lf 9023165023965226) (lf 127721) (lf 127721)) (lf 213335))) (node (node (node (lf 99987) (lf 26894700574) (lf 99987) (lf 99987)) (node (lf 25682075307) (lf 17340695115822) (lf 25682075307) (lf 25682075307)) (node (lf 6128138514200037396) (lf 16248990390376) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 13097123769017444)) (node (node (lf 7689) (lf 11840162642968) (lf 7689) (lf 7689)) (node (lf 25683650215) (lf 15420031539272) (lf 25683650215) (lf 25683650215)) (node (lf 128735) (lf 5992632319232014) (lf 128735) (lf 128735)) (lf 34560404205)) (node (node (lf 79509) (lf 12530044393502) (lf 79509) (lf 79509)) (node (lf 25684438190) (lf 15350787246094) (lf 25684438190) (lf 25684438190)) (node (lf 27576869) (lf 8176265381054500) (lf 27576869) (lf 27576869)) (lf 202023)) (node (node (lf 31184734344) (lf 33319088158) (lf 31184734344) (lf 31184734344)) (node (lf 8177645701663940) (lf 15971283161130) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8812479994762410) (lf 17615841949744) (lf 8812479994762410) (lf 8812479994762410)) (lf 202083))) (node (node (node (lf 51718789) (lf 13217536180270) (lf 51718789) (lf 51718789)) (node (lf 32128196263) (lf 8881879389356086) (lf 32128196263) (lf 32128196263)) (node (lf 6165082517612825622) (lf 6203737748031496) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33354359)) (node (node (lf 76309) (lf 11840171038744) (lf 76309) (lf 76309)) (node (lf 16525326907) (lf 7895895551027278) (lf 16525326907) (lf 16525326907)) (node (lf 59095765) (lf 13488094214158) (lf 59095765) (lf 59095765)) (lf 131713)) (node (node (lf 20003) (lf 14591904996382) (lf 20003) (lf 20003)) (node (lf 17068593) (lf 15972888006676) (lf 17068593) (lf 17068593)) (node (lf 60132005) (lf 9020690585913382) (lf 60132005) (lf 60132005)) (lf 199987)) (node (node (lf 8245123388097674) (lf 13217258045484) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 11688643994620996) (lf 14526162438192) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 17074789935) (lf 8316592432643122) (lf 17074789935) (lf 17074789935)) (lf 212339))) (node (node (node (lf 52761223) (lf 15419385626688) (lf 52761223) (lf 52761223)) (node (lf 90799) (lf 8739905486232634) (lf 90799) (lf 90799)) (node (lf 111193) (lf 6908249828777992) (lf 111193) (lf 111193)) (lf 6777925770117435480)) (node (node (lf 55913093) (lf 6768201681630232) (lf 55913093) (lf 55913093)) (node (lf 16794286637) (lf 29976733232) (lf 16794286637) (lf 16794286637)) (node (lf 34553051857) (lf 8315626333429780) (lf 34553051857) (lf 34553051857)) (lf 67498721)) (node (node (lf 45435525) (lf 17067426214942) (lf 45435525) (lf 45435525)) (node (lf 5840188786643076100) (lf 15972892200996) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 24755145329764) (lf 17615036641322) (lf 24755145329764) (lf 24755145329764)) (lf 213321)) (node (node (lf 23801976485) (lf 8881878047178796) (lf 23801976485) (lf 23801976485)) (node (lf 32132402831) (lf 31730751544) (lf 32132402831) (lf 32132402831)) (node (lf 67493609) (lf 15969252575292) (lf 67493609) (lf 67493609)) (lf 213919)))) (node (node (node (node (lf 9739) (lf 15419375140888) (lf 9739) (lf 9739)) (node (lf 14911036943) (lf 13217526480942) (lf 14911036943) (lf 14911036943)) (node (lf 59089609) (lf 14526166108222) (lf 59089609) (lf 59089609)) (node (lf 17624190787760) (lf 8177093504442430) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 73231) (lf 15421668114516) (lf 73231) (lf 73231)) (node (lf 46745748) (lf 8880643780942912) (lf 46745748) (lf 46745748)) (node (lf 65385113) (lf 9020686559381512) (lf 65385113) (lf 65385113)) (lf 17346917949)) (node (node (lf 29031214228) (lf 17337741776920) (lf 29031214228) (lf 29031214228)) (node (lf 8470158879) (lf 14521858541582) (lf 8470158879) (lf 8470158879)) (node (lf 118467) (lf 9019315927932964) (lf 118467) (lf 118467)) (lf 213279)) (node (node (lf 46485129) (lf 33069086) (lf 46485129) (lf 46485129)) (node (lf 10890807817) (lf 15348110221354) (lf 10890807817) (lf 10890807817)) (node (lf 29153899) (lf 12255704933424) (lf 29153899) (lf 29153899)) (lf 215387))) (node (node (node (lf 9703941) (lf 30107549726) (lf 9703941) (lf 9703941)) (node (lf 23802498703) (lf 8879268049220662) (lf 23802498703) (lf 23802498703)) (node (lf 8600134121530564) (lf 16799283079276) (lf 8600134121530564) (lf 8600134121530564)) (lf 65399539)) (node (node (lf 41487) (lf 13214557420568) (lf 41487) (lf 41487)) (node (lf 16929599868054) (lf 8741144315871304) (lf 16929599868054) (lf 16929599868054)) (node (lf 108187) (lf 11701385712654) (lf 108187) (lf 108187)) (lf 17626208790748)) (node (node (lf 5155429569463331854) (lf 23105394718) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17071677) (lf 16247764342798) (lf 17071677) (lf 17071677)) (node (lf 30722629) (lf 8601226628356132) (lf 30722629) (lf 30722629)) (lf 197931)) (node (node (lf 5372024291182269986) (lf 7893279647489068) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8177645701663880) (lf 16383600024618) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16805841485) (lf 8386960908909616) (lf 16805841485) (lf 16805841485)) (lf 202089))) (node (node (node (lf 10231303) (lf 17343526271022) (lf 10231303) (lf 10231303)) (node (lf 8385998717799566) (lf 7261199774810170) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 126681) (lf 8174062599686152) (lf 126681) (lf 126681)) (lf 65400551)) (node (node (lf 18977856170500) (lf 8878301950007320) (lf 18977856170500) (lf 18977856170500)) (node (lf 25684698795) (lf 8883531878035534) (lf 25684698795) (lf 25684698795)) (node (lf 113365) (lf 16374323247118) (lf 113365) (lf 113365)) (lf 17347441249)) (node (node (lf 85667) (lf 23386938398) (lf 85667) (lf 85667)) (node (lf 34544647857) (lf 15346766466084) (lf 34544647857) (lf 34544647857)) (node (lf 27577927) (lf 6697148158074922) (lf 27577927) (lf 27577927)) (lf 198969)) (node (node (lf 6588487205) (lf 8880228779724844) (lf 6588487205) (lf 6588487205)) (node (lf 14919441935) (lf 16246162642992) (lf 14919441935) (lf 14919441935)) (node (lf 12886153764576302) (lf 31703726136) (lf 12886153764576302) (lf 12886153764576302)) (lf 200053))) (node (node (node (lf 13764332424324) (lf 25812597824) (lf 13764332424324) (lf 13764332424324)) (node (lf 50684589) (lf 15418160365626) (lf 50684589) (lf 50684589)) (node (lf 23374361) (lf 8597099701624840) (lf 23374361) (lf 23374361)) (lf 17625670871272)) (node (node (lf 40185491) (lf 8738526533284888) (lf 40185491) (lf 40185491)) (node (lf 97855) (lf 15346759126024) (lf 97855) (lf 97855)) (node (lf 17622443342032) (lf 11429460593700) (lf 17622443342032) (lf 17622443342032)) (lf 17694793515200)) (node (node (lf 10351222040579618) (lf 25789759518) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 15696547384002) (lf 17622159654948) (lf 15696547384002) (lf 15696547384002)) (node (lf 24755145328712) (lf 15965762910250) (lf 24755145328712) (lf 24755145328712)) (lf 212301)) (node (node (lf 62216875) (lf 17340426680364) (lf 62216875) (lf 62216875)) (node (lf 8389164252630158) (lf 29981968444) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 67493553) (lf 15970863194172) (lf 67493553) (lf 67493553)) (lf 221565)))) (node (node (node (node (lf 83589) (lf 26218093598) (lf 83589) (lf 83589)) (node (lf 8468059663) (lf 8880641365023790) (lf 8468059663) (lf 8468059663)) (node (lf 58963) (lf 16385215880254) (lf 58963) (lf 58963)) (node (lf 31254067) (lf 9023993147353156) (lf 31254067) (lf 31254067))) (node (node (lf 27829018251) (lf 17347415701600) (lf 27829018251) (lf 27829018251)) (node (lf 93751) (lf 8881056097806400) (lf 93751) (lf 93751)) (node (lf 63051) (lf 8599298724896776) (lf 63051) (lf 63051)) (lf 17346910781)) (node (node (lf 79387) (lf 8740313239693336) (lf 79387) (lf 79387)) (node (lf 25954186935) (lf 15347297571854) (lf 25954186935) (lf 25954186935)) (node (lf 120483) (lf 13491047004196) (lf 120483) (lf 120483)) (lf 198949)) (node (node (lf 61170341) (lf 27681922078) (lf 61170341) (lf 61170341)) (node (lf 5912387943877872648) (lf 28364535850) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65919723) (lf 17615841947696) (lf 65919723) (lf 65919723)) (lf 211297))) (node (node (node (lf 18106885) (lf 33874049054) (lf 18106885) (lf 18106885)) (node (lf 32124526223) (lf 7894517940256822) (lf 32124526223) (lf 32124526223)) (node (lf 8600133718083732) (lf 17624990548084) (lf 8600133718083732) (lf 8600133718083732)) (lf 66450165)) (node (node (lf 21258761) (lf 14588952198168) (lf 21258761) (lf 21258761)) (node (lf 16257413657) (lf 17344184776776) (lf 16257413657) (lf 16257413657)) (node (lf 8811378329097370) (lf 8315213211259918) (lf 8811378329097370) (lf 8811378329097370)) (lf 17347436095)) (node (node (lf 33311) (lf 17065547159582) (lf 33311) (lf 33311)) (node (lf 17071665) (lf 17622153887758) (lf 17071665) (lf 17071665)) (node (lf 64344805) (lf 22295900198) (lf 64344805) (lf 64344805)) (lf 208171)) (node (node (lf 25144679083) (lf 6768204365984812) (lf 25144679083) (lf 25144679083)) (node (lf 61710027) (lf 17620550615082) (lf 61710027) (lf 61710027)) (node (lf 66444011) (lf 9020691928090672) (lf 66444011) (lf 66444011)) (lf 200045))) (node (node (node (lf 39657095) (lf 13426116558906) (lf 39657095) (lf 39657095)) (node (lf 12869165) (lf 8879680902955066) (lf 12869165) (lf 12869165)) (node (lf 108183) (lf 9018624975064072) (lf 108183) (lf 108183)) (lf 127609)) (node (node (lf 55913107) (lf 7259958260816920) (lf 55913107) (lf 55913107)) (node (lf 13081846043802) (lf 8883532683341908) (lf 13081846043802) (lf 13081846043802)) (node (lf 48719) (lf 8316587600804878) (lf 48719) (lf 48719)) (lf 17346916929)) (node (node (lf 20072002503684) (lf 14180660309022) (lf 20072002503684) (lf 20072002503684)) (node (lf 34410429616) (lf 15348108648484) (lf 34410429616) (lf 34410429616)) (node (lf 62771943) (lf 8597104265027626) (lf 62771943) (lf 62771943)) (lf 203069)) (node (node (lf 14641550885) (lf 17340426131500) (lf 14641550885) (lf 14641550885)) (node (lf 6020121941324106766) (lf 17622162800688) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62770895) (lf 17618526308408) (lf 62770895) (lf 62770895)) (lf 213369))) (node (node (node (lf 19682827) (lf 27700010060) (lf 19682827) (lf 19682827)) (node (lf 10774259678340642) (lf 7472856570040384) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 31765065) (lf 13074970474504) (lf 31765065) (lf 31765065)) (lf 17625670340824)) (node (node (lf 48049799) (lf 7261195211407384) (lf 48049799) (lf 48049799)) (node (lf 17062723131) (lf 28355622920) (lf 17062723131) (lf 17062723131)) (node (lf 58981) (lf 6696735035905060) (lf 58981) (lf 58981)) (lf 205711)) (node (node (lf 48062119) (lf 17068231524382) (lf 48062119) (lf 48062119)) (node (lf 15696546595972) (lf 15348377609254) (lf 15696546595972) (lf 15696546595972)) (node (lf 33481412297) (lf 17615036643370) (lf 33481412297) (lf 33481412297)) (lf 213327)) (node (node (lf 62216869) (lf 6768204634420270) (lf 62216869) (lf 62216869)) (node (lf 13040393805) (lf 31703737916) (lf 13040393805) (lf 13040393805)) (node (lf 62247601) (lf 16248963387452) (lf 62247601) (lf 62247601)) (lf 215423)))) (node (node (node (node (lf 99975) (lf 24982090782) (lf 99975) (lf 99975)) (node (lf 14914706983) (lf 8881878315614254) (lf 14914706983) (lf 14914706983)) (node (lf 108179) (lf 16797534316612) (lf 108179) (lf 108179)) (node (lf 65922739) (lf 8601235755161704) (lf 65922739) (lf 65922739))) (node (node (lf 14179603649670) (lf 17350645315704) (lf 14179603649670) (lf 14179603649670)) (node (lf 8470687255) (lf 15418965672000) (lf 8470687255) (lf 8470687255)) (node (lf 113355) (lf 9023985094289416) (lf 113355) (lf 113355)) (lf 6849983639568037948)) (node (node (lf 79499) (lf 8883524630278168) (lf 79499) (lf 79499)) (node (lf 13219823971502) (lf 29967806478) (lf 13219823971502) (lf 13219823971502)) (node (lf 117349) (lf 16377276037156) (lf 117349) (lf 117349)) (lf 207141)) (node (node (lf 31184735396) (lf 17072526508062) (lf 31184735396) (lf 31184735396)) (node (lf 31327621829) (lf 14526160865322) (lf 31327621829) (lf 31327621829)) (node (lf 62772939) (lf 15966568216624) (lf 62772939) (lf 62772939)) (lf 218465))) (node (node (node (lf 51712645) (lf 17065558470700) (lf 51712645) (lf 51712645)) (node (lf 25681548943) (lf 14180672904246) (lf 25681548943) (lf 25681548943)) (node (lf 45591) (lf 7328125834763272) (lf 45591) (lf 45591)) (lf 66448101)) (node (node (lf 6040083) (lf 20434140184) (lf 6040083) (lf 6040083)) (node (lf 95803) (lf 17347405463628) (lf 95803) (lf 95803)) (node (lf 32817757) (lf 6908250634084366) (lf 32817757) (lf 32817757)) (lf 6886012574028577854)) (node (node (lf 49689) (lf 12805191785502) (lf 49689) (lf 49689)) (node (lf 17331157561) (lf 15348104454164) (lf 17331157561) (lf 17331157561)) (node (lf 62245573) (lf 15965226039334) (lf 62245573) (lf 62245573)) (lf 201009)) (node (node (lf 25144678027) (lf 7261197895761964) (lf 25144678027) (lf 25144678027)) (node (lf 14651005509) (lf 29976719408) (lf 14651005509) (lf 14651005509)) (node (lf 66443949) (lf 8601228238968880) (lf 66443949) (lf 66443949)) (lf 203119))) (node (node (node (lf 19149321) (lf 26222827584) (lf 19149321) (lf 19149321)) (node (lf 46489261) (lf 8739493169369146) (lf 46489261) (lf 46489261)) (node (lf 126663) (lf 8315212405953544) (lf 126663) (lf 126663)) (lf 17345866297)) (node (node (lf 40184453) (lf 7049401782529048) (lf 40184453) (lf 40184453)) (node (lf 17205014647962) (lf 17072528093280) (lf 17205014647962) (lf 17205014647962)) (node (lf 114383) (lf 8319473818849294) (lf 114383) (lf 114383)) (lf 34560406241)) (node (node (lf 10280714512909316) (lf 13219120837662) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 102083) (lf 29973575716) (lf 102083) (lf 102083)) (node (lf 64868007) (lf 22832771114) (lf 64868007) (lf 64868007)) (lf 200005)) (node (node (lf 14645748269) (lf 14179330726956) (lf 14645748269) (lf 14645748269)) (node (lf 28105870991) (lf 16385212734514) (lf 28105870991) (lf 28105870991)) (node (lf 62773993) (lf 13494536666172) (lf 62773993) (lf 62773993)) (lf 199555))) (node (node (node (lf 104075) (lf 33874049100) (lf 104075) (lf 104075)) (node (lf 48064147) (lf 13769698218048) (lf 48064147) (lf 48064147)) (node (lf 56994505) (lf 16236078462984) (lf 56994505) (lf 56994505)) (lf 33355323)) (node (node (lf 6564361) (lf 8879676339552280) (lf 6564361) (lf 6564361)) (node (lf 17062723119) (lf 15352396292104) (lf 17062723119) (lf 17062723119)) (node (lf 6381115388755739682) (lf 8596691142857764) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 208137)) (node (node (lf 60649127) (lf 15420031537182) (lf 60649127) (lf 60649127)) (node (lf 60658375) (lf 15350793537574) (lf 60658375) (lf 60658375)) (node (lf 119525) (lf 8317828309491754) (lf 119525) (lf 119525)) (lf 212309)) (node (node (lf 8468586027) (lf 12805209617454) (lf 8468586027) (lf 8468586027)) (node (lf 25469519) (lf 31999188028) (lf 25469519) (lf 25469519)) (node (lf 67490513) (lf 16386939738172) (lf 67490513) (lf 67490513)) (lf 21917350936))))) (node (node (node (node (node (lf 9733) (lf 26212341784) (lf 9733) (lf 9733)) (node (lf 14911036967) (lf 7894516866514990) (lf 14911036967) (lf 14911036967)) (node (lf 30253883081) (lf 34415116348) (lf 30253883081) (lf 30253883081)) (node (lf 17624191848624) (lf 7331843934292030) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 88715) (lf 17345008171086) (lf 88715) (lf 88715)) (node (lf 64317093) (lf 25802872896) (lf 64317093) (lf 64317093)) (node (lf 59093657) (lf 7331424369671176) (lf 59093657) (lf 59093657)) (lf 65918651)) (node (node (lf 5047131659050690568) (lf 14588952221720) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8471207455) (lf 16797518587912) (lf 8471207455) (lf 8471207455)) (node (lf 117411) (lf 7330466055086116) (lf 117411) (lf 117411)) (lf 205079)) (node (node (lf 46485157) (lf 30089975838) (lf 46485157) (lf 46485157)) (node (lf 102985) (lf 16797526452262) (lf 102985) (lf 102985)) (node (lf 119497) (lf 8601227433662506) (lf 119497) (lf 119497)) (lf 214359))) (node (node (node (lf 6836920372497540) (lf 51157022) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23802500751) (lf 6768205708162102) (lf 23802500751) (lf 23802500751)) (node (lf 6128983214411523092) (lf 16248993536104) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 13097123365570644)) (node (node (lf 12852745) (lf 11977602120728) (lf 12852745) (lf 12852745)) (node (lf 13081309170838) (lf 7895482428857416) (lf 13081309170838) (lf 13081309170838)) (node (lf 114331) (lf 11289068849166) (lf 114331) (lf 114331)) (lf 34021432029)) (node (node (lf 113301) (lf 12804923349022) (lf 113301) (lf 113301)) (node (lf 98881) (lf 15352397864974) (lf 98881) (lf 98881)) (node (lf 30726757) (lf 8177090014781476) (lf 30726757) (lf 30726757)) (lf 204071)) (node (node (lf 87595) (lf 33855961118) (lf 87595) (lf 87595)) (node (lf 7614145052117128) (lf 15972893773866) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 121453) (lf 6909217270168624) (lf 121453) (lf 121453)) (lf 209251))) (node (node (node (lf 51726981) (lf 15416559452206) (lf 51726981) (lf 51726981)) (node (lf 32123997839) (lf 15417623494710) (lf 32123997839) (lf 32123997839)) (node (lf 111315) (lf 11288263542792) (lf 111315) (lf 111315)) (lf 31780407)) (node (node (lf 18969802318852) (lf 7259820821862424) (lf 18969802318852) (lf 18969802318852)) (node (lf 8202774059) (lf 8741145121177678) (lf 8202774059) (lf 8202774059)) (node (lf 66437853) (lf 14312731080718) (lf 66437853) (lf 66437853)) (lf 17347443321)) (node (node (lf 22051) (lf 15416541862942) (lf 22051) (lf 22051)) (node (lf 17331155505) (lf 16246155302932) (lf 17331155505) (lf 17331155505)) (node (lf 118375) (lf 9023164487094310) (lf 118375) (lf 118375)) (lf 202035)) (node (node (lf 8245948021818506) (lf 13767000756268) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 11688645606021706) (lf 15350796159024) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 12886153764588622) (lf 25517652024) (lf 12886153764588622) (lf 12886153764588622)) (lf 214387))) (node (node (node (lf 40178309) (lf 17068653080640) (lf 40178309) (lf 40178309)) (node (lf 50684591) (lf 7895892866672698) (lf 50684591) (lf 50684591)) (node (lf 25473621) (lf 7330462296989704) (lf 25473621) (lf 25473621)) (lf 6777925770117427256)) (node (node (lf 14430743) (lf 7049676660438040) (lf 14430743) (lf 14430743)) (node (lf 21723960603692) (lf 15343537888264) (lf 21723960603692) (lf 21723960603692)) (node (lf 9022690991124688) (lf 16237689075732) (lf 9022690991124688) (lf 9022690991124688)) (lf 67498689)) (node (node (lf 60119717) (lf 17342305170462) (lf 60119717) (lf 60119717)) (node (lf 5840189336398889988) (lf 16247770109988) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 24753131276360) (lf 13079533877290) (lf 24753131276360) (lf 24753131276360)) (lf 214345)) (node (node (lf 46488235) (lf 15416281317420) (lf 46488235) (lf 46488235)) (node (lf 8389164252632262) (lf 34418262072) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62771921) (lf 16244131530812) (lf 62771921) (lf 62771921)) (lf 215421)))) (node (node (node (node (lf 69253) (lf 17068642594840) (lf 69253) (lf 69253)) (node (lf 8468059687) (lf 15416541878318) (lf 8468059687) (lf 8468059687)) (node (lf 30119664840) (lf 15350799829054) (lf 30119664840) (lf 30119664840)) (node (lf 17623922352304) (lf 8317831799152708) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 12336655) (lf 28505341012) (lf 12336655) (lf 12336655)) (node (lf 64054436) (lf 14182015081536) (lf 64054436) (lf 64054436)) (node (lf 47691) (lf 8177086256685064) (lf 47691) (lf 47691)) (lf 16809519725)) (node (node (lf 14863981684872) (lf 20434163736) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062194735) (lf 15346492262414) (lf 17062194735) (lf 17062194735)) (node (lf 118435) (lf 22027464740) (lf 118435) (lf 118435)) (lf 215327)) (node (node (lf 61170343) (lf 15420836846622) (lf 61170343) (lf 61170343)) (node (lf 14112033289) (lf 14523744937002) (lf 14112033289) (lf 14112033289)) (node (lf 28628523) (lf 23638077488) (lf 28628523) (lf 28628523)) (lf 217435))) (node (node (node (lf 18092549) (lf 30115938334) (lf 18092549) (lf 18092549)) (node (lf 32124526247) (lf 12806283359286) (lf 32124526247) (lf 32124526247)) (node (lf 7755433910044820) (lf 16799286225004) (lf 7755433910044820) (lf 7755433910044820)) (lf 66448115)) (node (node (lf 21258767) (lf 13764315331608) (lf 21258767) (lf 21258767)) (node (lf 16930540702870) (lf 8881881805275208) (lf 16930540702870) (lf 16930540702870)) (node (lf 128715) (lf 6696732083115022) (lf 128715) (lf 128715)) (lf 17626208786652)) (node (node (lf 15897) (lf 14179318126622) (lf 15897) (lf 15897)) (node (lf 17331158589) (lf 16383592684558) (lf 17331158589) (lf 17331158589)) (node (lf 30722597) (lf 9023439096567844) (lf 30722597) (lf 30722597)) (lf 199979)) (node (node (lf 5372023466279846922) (lf 6767929488075820) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177645701662856) (lf 16385210637354) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16805829165) (lf 7331842055243824) (lf 16805829165) (lf 16805829165)) (lf 204137))) (node (node (node (lf 18632199) (lf 23396678702) (lf 18632199) (lf 18632199)) (node (lf 8386960926004366) (lf 7472306008916026) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 111255) (lf 8314800089090056) (lf 111255) (lf 111255)) (lf 65400503)) (node (node (lf 40184467) (lf 11840184145944) (lf 40184467) (lf 40184467)) (node (lf 33738815155) (lf 8741145926484052) (lf 33738815155) (lf 33738815155)) (node (lf 129757) (lf 16786641680398) (lf 129757) (lf 129757)) (lf 17347441217)) (node (node (lf 87715) (lf 12806265531422) (lf 87715) (lf 87715)) (node (lf 50691248) (lf 14522669618212) (lf 50691248) (lf 50691248)) (node (lf 27577895) (lf 7330466860392490) (lf 27577895) (lf 27577895)) (lf 205113)) (node (node (lf 8200149547) (lf 13767013863468) (lf 8200149547) (lf 8200149547)) (node (lf 14918915599) (lf 16247773255728) (lf 14918915599) (lf 14918915599)) (node (lf 12886153763527726) (lf 31972685880) (lf 12886153763527726) (lf 12886153763527726)) (lf 205173))) (node (node (node (lf 71179) (lf 26222853184) (lf 71179) (lf 71179)) (node (lf 98993) (lf 8883529193680954) (lf 98993) (lf 98993)) (node (lf 25473609) (lf 7330599735944200) (lf 25473609) (lf 25473609)) (lf 17625670871256)) (node (node (lf 40185479) (lf 8879264022688792) (lf 40185479) (lf 40185479)) (node (lf 8740697655) (lf 14522662278152) (lf 8740697655) (lf 8740697655)) (node (lf 17622443339984) (lf 6204153822991396) (lf 17622443339984) (lf 17622443339984)) (lf 199555)) (node (node (lf 10351220965000198) (lf 14182002491422) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 14595424355460) (lf 14522670142502) (lf 14595424355460) (lf 14595424355460)) (node (lf 65393383) (lf 16240641865770) (lf 65393383) (lf 65393383)) (lf 216397)) (node (node (lf 46488229) (lf 6556823522405422) (lf 46488229) (lf 46488229)) (node (lf 8389164117101710) (lf 29985120316) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62759601) (lf 16245742149692) (lf 62759601) (lf 62759601)) (lf 210303)))) (node (node (node (node (lf 99973) (lf 24470383646) (lf 99973) (lf 99973)) (node (lf 14914706987) (lf 14179599162414) (lf 14914706987) (lf 14914706987)) (node (lf 109267) (lf 17622166470718) (lf 109267) (lf 109267)) (node (lf 6669628066400871474) (lf 8319482677219408) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 27829018247) (lf 17347424090208) (lf 27829018247) (lf 27829018247)) (node (lf 8470687283) (lf 14594331945024) (lf 8470687283) (lf 8470687283)) (node (lf 6237280849675981850) (lf 9021511193108488) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 16807942717)) (node (node (lf 8140307) (lf 8741137873420312) (lf 8140307) (lf 8140307)) (node (lf 25954186927) (lf 14523469160462) (lf 25954186927) (lf 25954186927)) (node (lf 124611) (lf 14315683870756) (lf 124611) (lf 124611)) (lf 199973)) (node (node (lf 61164169) (lf 15421642156062) (lf 61164169) (lf 61164169)) (node (lf 5912387943877871624) (lf 29975148586) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248651) (lf 13080339183664) (lf 62248651) (lf 62248651)) (lf 213345))) (node (node (node (lf 70277) (lf 51182622) (lf 70277) (lf 70277)) (node (lf 25681548967) (lf 8738942876680246) (lf 25681548967) (lf 25681548967)) (node (lf 45651) (lf 17624993693812) (lf 45651) (lf 45651)) (lf 33484557013)) (node (node (lf 41521) (lf 15413589064728) (lf 41521) (lf 41521)) (node (lf 21449081646104) (lf 15420836846668) (lf 21449081646104) (lf 21449081646104)) (node (lf 113245) (lf 8596688190067726) (lf 113245) (lf 113245)) (lf 17077952063)) (node (node (lf 49695) (lf 17340426115102) (lf 49695) (lf 49695)) (node (lf 17331158577) (lf 15346762271764) (lf 17331158577) (lf 17331158577)) (node (lf 61196997) (lf 13078997006374) (lf 61196997) (lf 61196997)) (lf 211245)) (node (node (lf 23533541003) (lf 7894104281216044) (lf 23533541003) (lf 23533541003)) (node (lf 54367883) (lf 17622161227818) (lf 54367883) (lf 54367883)) (node (lf 62248621) (lf 8177091625394224) (lf 62248621) (lf 62248621)) (lf 203117))) (node (node (node (lf 43851399) (lf 15418170064954) (lf 43851399) (lf 43851399)) (node (lf 17064495) (lf 13219137093690) (lf 17064495) (lf 17064495)) (node (lf 114375) (lf 6204150064894984) (lf 114375) (lf 114375)) (lf 16271600233)) (node (node (lf 40184453) (lf 7893276963134488) (lf 40184453) (lf 40184453)) (node (lf 17205419664554) (lf 17070917480532) (lf 17205419664554) (lf 17205419664554)) (node (lf 65119) (lf 7331837491841038) (lf 65119) (lf 65119)) (lf 17346904641)) (node (node (lf 20079520533026) (lf 14592978742302) (lf 20079520533026) (lf 20079520533026)) (node (lf 67207856) (lf 15348377084964) (lf 67207856) (lf 67207856)) (node (lf 61197991) (lf 9019316733239338) (lf 61197991) (lf 61197991)) (lf 205117)) (node (node (lf 14645746219) (lf 23118518316) (lf 14645746219) (lf 14645746219)) (node (lf 6020685853485732878) (lf 28366633010) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62770863) (lf 16248963387448) (lf 62770863) (lf 62770863)) (lf 214393))) (node (node (node (lf 73355) (lf 28496930892) (lf 73355) (lf 73355)) (node (lf 10774259140674578) (lf 7895069038252096) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 23368217) (lf 13487288907784) (lf 23368217) (lf 23368217)) (lf 128635)) (node (node (lf 78361) (lf 7472301445513240) (lf 78361) (lf 78361)) (node (lf 8740695583) (lf 29966235656) (lf 8740695583) (lf 8740695583)) (node (lf 54887) (lf 7330053738222628) (lf 54887) (lf 54887)) (lf 209815)) (node (node (lf 45960839) (lf 17343110479902) (lf 45960839) (lf 45960839)) (node (lf 101959) (lf 28363487270) (lf 101959) (lf 101959)) (node (lf 65393383) (lf 8316591358901290) (lf 65393383) (lf 65393383)) (lf 215375)) (node (node (lf 16241464267940) (lf 7260785847333934) (lf 16241464267940) (lf 16241464267940)) (node (lf 21274189) (lf 31730751548) (lf 21274189) (lf 21274189)) (node (lf 67492561) (lf 16386402865212) (lf 67492561) (lf 67492561)) (lf 217471)))) (node (node (node (node (lf 75403) (lf 26221245470) (lf 75403) (lf 75403)) (node (lf 14910508559) (lf 15416549752878) (lf 14910508559) (lf 14910508559)) (node (lf 109141) (lf 17620557430852) (lf 109141) (lf 109141)) (node (lf 125557) (lf 9023448223373416) (lf 125557) (lf 125557))) (node (node (lf 27694538378) (lf 33337179256) (lf 27694538378) (lf 27694538378)) (node (lf 8470160935) (lf 8883529998987328) (lf 8470160935) (lf 8470160935)) (node (lf 128733) (lf 5991532807596046) (lf 128733) (lf 128733)) (lf 34560407285)) (node (node (lf 95899) (lf 17062864416792) (lf 95899) (lf 95899)) (node (lf 25819968694) (lf 28357195790) (lf 25819968694) (lf 25819968694)) (node (lf 28627557) (lf 17614231336996) (lf 28627557) (lf 28627557)) (lf 208165)) (node (node (lf 15966584522888) (lf 17347405463582) (lf 15966584522888) (lf 15966584522888)) (node (lf 28104297097) (lf 15350794586154) (lf 28104297097) (lf 28104297097)) (node (lf 62772907) (lf 16241447172144) (lf 62772907) (lf 62772907)) (lf 220075))) (node (node (node (lf 76421) (lf 17068647837740) (lf 76421) (lf 76421)) (node (lf 32128196267) (lf 7895892329801782) (lf 32128196267) (lf 32128196267)) (node (lf 42567) (lf 8594763239398408) (lf 42567) (lf 42567)) (lf 66448085)) (node (node (lf 13380115) (lf 6133920906631192) (lf 13380115) (lf 13380115)) (node (lf 8471737907) (lf 30097850444) (lf 8471737907) (lf 8471737907)) (node (lf 24422989) (lf 8174888038719502) (lf 24422989) (lf 24422989)) (lf 6886012574026480702)) (node (node (lf 25461273) (lf 13217510218782) (lf 25461273) (lf 25461273)) (node (lf 17070641) (lf 28358768660) (lf 17070641) (lf 17070641)) (node (lf 62245541) (lf 16240104994854) (lf 62245541) (lf 62245541)) (lf 203057)) (node (node (lf 31590276779) (lf 7472304129867820) (lf 31590276779) (lf 31590276779)) (node (lf 14654151237) (lf 28366108720) (lf 14654151237) (lf 14654151237)) (node (lf 17349179197612) (lf 9023440707180592) (lf 17349179197612) (lf 17349179197612)) (lf 205711))) (node (node (node (lf 9293625257364484) (lf 14182435036224) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 25950510765) (lf 14181197191226) (lf 25950510765) (lf 25950510765)) (node (lf 102039) (lf 9018899852973064) (lf 102039) (lf 102039)) (lf 16271069753)) (node (node (lf 76421) (lf 12527365811224) (lf 76421) (lf 76421)) (node (lf 8740173357) (lf 17347406002272) (lf 8740173357) (lf 8740173357)) (node (lf 115297) (lf 6203739358644244) (lf 115297) (lf 115297)) (lf 67500769)) (node (node (lf 88741) (lf 24984450078) (lf 88741) (lf 88741)) (node (lf 104131) (lf 15349987703844) (lf 104131) (lf 104131)) (node (lf 8671741968485542) (lf 15965762908202) (lf 8671741968485542) (lf 8671741968485542)) (lf 206149)) (node (node (lf 14645746213) (lf 7895890987624492) (lf 14645746213) (lf 14645746213)) (node (lf 32132931215) (lf 55343160) (lf 32132931215) (lf 32132931215)) (node (lf 67493613) (lf 16243326221372) (lf 67493613) (lf 67493613)) (lf 201607))) (node (node (node (lf 40705675) (lf 51182668) (lf 40705675) (lf 40705675)) (node (lf 49112723) (lf 14182002497600) (lf 49112723) (lf 49112723)) (node (lf 65385173) (lf 16373517940744) (lf 65385173) (lf 65385173)) (lf 66451187)) (node (node (lf 14955029) (lf 13214573690904) (lf 14955029) (lf 14955029)) (node (lf 17062723103) (lf 15972884860936) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 9018903611069476) (lf 118501) (lf 118501)) (lf 211217)) (node (node (lf 24607805063) (lf 17069305270302) (lf 24607805063) (lf 24607805063)) (node (lf 52792967) (lf 15352404156454) (lf 52792967) (lf 52792967)) (node (lf 65393381) (lf 9021515756511274) (lf 65393381) (lf 65393381)) (lf 217429)) (node (node (lf 6589011471) (lf 7050091930091566) (lf 6589011471) (lf 6589011471)) (node (lf 13040392777) (lf 32002333756) (lf 13040392777) (lf 13040392777)) (node (lf 67490481) (lf 16799258171452) (lf 67490481) (lf 67490481)) (lf 20418673688))))) (node (node (node (node (node (lf 5639) (lf 14182424550424) (lf 5639) (lf 5639)) (node (lf 8468585999) (lf 8738941802938414) (lf 8468585999) (lf 8468585999)) (node (lf 54894281) (lf 34393341500) (lf 54894281) (lf 54894281)) (node (lf 16386971771056) (lf 8176268870715454) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 88709) (lf 27700034638) (lf 88709) (lf 88709)) (node (lf 64317077) (lf 7473268886903872) (lf 64317077) (lf 64317077)) (node (lf 65385161) (lf 8175849306094600) (lf 65385161) (lf 65385161)) (lf 17351060346042)) (node (node (lf 20574709896) (lf 15413589088280) (lf 20574709896) (lf 20574709896)) (node (lf 17062196783) (lf 17622152314888) (lf 17062196783) (lf 17062196783)) (node (lf 120551) (lf 8174890991509540) (lf 120551) (lf 120551)) (lf 214297)) (node (node (lf 43862665) (lf 33317492766) (lf 43862665) (lf 43862665)) (node (lf 14112034373) (lf 17622160179238) (lf 14112034373) (lf 14112034373)) (node (lf 65393353) (lf 9023439901874218) (lf 65393353) (lf 65393353)) (lf 210267))) (node (node (node (lf 68101) (lf 27700010014) (lf 68101) (lf 68101)) (node (lf 32124526251) (lf 7894105623393334) (lf 32124526251) (lf 32124526251)) (node (lf 32940337861) (lf 16386432490600) (lf 32940337861) (lf 32940337861)) (lf 13097123769010260)) (node (node (lf 21241353) (lf 12527360031768) (lf 21241353) (lf 21241353)) (node (lf 16930540709030) (lf 14183088823368) (lf 16930540709030) (lf 16930540709030)) (node (lf 108235) (lf 8314800894396430) (lf 108235) (lf 108235)) (lf 9024618900871388)) (node (node (lf 57750676) (lf 13217241782302) (lf 57750676) (lf 57750676)) (node (lf 8740698681) (lf 15972886433806) (lf 8740698681) (lf 8740698681)) (node (lf 28625477) (lf 8317827504185380) (lf 28625477) (lf 28625477)) (lf 207143)) (node (node (lf 7931189803) (lf 6415536008748076) (lf 7931189803) (lf 7931189803)) (node (lf 8177095005538440) (lf 16246161070122) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16805844557) (lf 8175854674803760) (lf 16805844557) (lf 16805844557)) (lf 199017))) (node (node (node (lf 69127) (lf 15419380908078) (lf 69127) (lf 69127)) (node (lf 32128196239) (lf 17341768857654) (lf 32128196239) (lf 32128196239)) (node (lf 114393) (lf 6907425195051016) (lf 114393) (lf 114393)) (lf 33353271)) (node (node (lf 9716662359303172) (lf 7893139524179992) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8471209515) (lf 8881882610581582) (lf 8471209515) (lf 8471209515)) (node (lf 115421) (lf 15962004813838) (lf 115421) (lf 115421)) (lf 17347443297)) (node (node (lf 26147) (lf 17065815596062) (lf 26147) (lf 26147)) (node (lf 33849913) (lf 16247765915668) (lf 33849913) (lf 33849913)) (node (lf 29151847) (lf 12117459623978) (lf 29151847) (lf 29151847)) (lf 205107)) (node (node (lf 8245948290253962) (lf 7895066353897516) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 11688645606021700) (lf 15352406777904) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 12886153764588590) (lf 26324531256) (lf 12886153764588590) (lf 12886153764588590)) (lf 219507))) (node (node (node (lf 27017941637) (lf 17343120734272) (lf 27017941637) (lf 27017941637)) (node (lf 50684589) (lf 8741142436823098) (lf 50684589) (lf 50684589)) (node (lf 23374409) (lf 8174887233413128) (lf 23374409) (lf 23374409)) (lf 6777925770114281528)) (node (node (lf 14433815) (lf 12802243720216) (lf 14433815) (lf 14433815)) (node (lf 11126791401141292) (lf 15344343197704) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 15491736383696) (lf 16375128553492) (lf 15491736383696) (lf 15491736383696)) (lf 34559345345)) (node (node (lf 85543) (lf 24997557278) (lf 85543) (lf 85543)) (node (lf 30791799493) (lf 16385209064484) (lf 30791799493) (lf 30791799493)) (node (lf 12674634408839240) (lf 13491852310570) (lf 12674634408839240) (lf 12674634408839240)) (lf 216393)) (node (node (lf 45438629) (lf 8883527314632748) (lf 45438629) (lf 45438629)) (node (lf 7825252091006094) (lf 29980392508) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62771889) (lf 16381571008572) (lf 62771889) (lf 62771889)) (lf 217469)))) (node (node (node (node (lf 71301) (lf 26212367384) (lf 71301) (lf 71301)) (node (lf 6319525391) (lf 7895478939196462) (lf 6319525391) (lf 6319525391)) (node (lf 108115) (lf 15972899016766) (lf 108115) (lf 108115)) (node (lf 124531) (lf 9021519246172228) (lf 124531) (lf 124531))) (node (node (lf 20725263) (lf 17072537792608) (lf 20725263) (lf 20725263)) (node (lf 64054420) (lf 7895893671979072) (lf 64054420) (lf 64054420)) (node (lf 63069) (lf 8317823746088968) (lf 63069) (lf 63069)) (lf 17346914925)) (node (node (lf 29031214216) (lf 7895475986406424) (lf 29031214216) (lf 29031214216)) (node (lf 17062194719) (lf 15346760698894) (lf 17062194719) (lf 17062194719)) (node (lf 124651) (lf 16239836557348) (lf 124651) (lf 124651)) (lf 217375)) (node (node (lf 61165193) (lf 17070110579742) (lf 61165193) (lf 61165193)) (node (lf 14114132489) (lf 28364533802) (lf 14114132489) (lf 14114132489)) (node (lf 29152811) (lf 13080339181616) (lf 29152811) (lf 29152811)) (lf 218459))) (node (node (node (lf 9710085) (lf 33337176094) (lf 9710085) (lf 9710085)) (node (lf 25682075279) (lf 7261199237939254) (lf 25682075279) (lf 25682075279)) (node (lf 8600134121530516) (lf 17623916806252) (lf 8600134121530516) (lf 8600134121530516)) (lf 64349909)) (node (node (lf 25097) (lf 20421032984) (lf 25097) (lf 25097)) (node (lf 16257413687) (lf 15420039413832) (lf 16257413687) (lf 16257413687)) (node (lf 104091) (lf 6907838317220878) (lf 104091) (lf 104091)) (lf 17419646130396)) (node (node (lf 17055257) (lf 14591636559902) (lf 17055257) (lf 17055257)) (node (lf 8740696625) (lf 16385203297294) (lf 8740696625) (lf 8740696625)) (node (lf 26511909) (lf 11704606938150) (lf 26511909) (lf 26511909)) (lf 203051)) (node (node (lf 5372024290913567754) (lf 7893829403307052) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 104011) (lf 16795916888106) (lf 104011) (lf 104011)) (node (lf 12815647313020972) (lf 8176266991667248) (lf 12815647313020972) (lf 12815647313020972)) (lf 207209))) (node (node (node (lf 37556871) (lf 13426115510326) (lf 37556871) (lf 37556871)) (node (lf 8386960926002318) (lf 7894518477127738) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 108231) (lf 11425702497288) (lf 108231) (lf 108231)) (lf 64874167)) (node (node (lf 40184467) (lf 6767377047903256) (lf 40184467) (lf 40184467)) (node (lf 25684694683) (lf 8881883415887956) (lf 25684694683) (lf 25684694683)) (node (lf 114271) (lf 17611278546958) (lf 114271) (lf 114271)) (lf 17347428929)) (node (node (lf 91811) (lf 13218583964702) (lf 91811) (lf 91811)) (node (lf 34410429616) (lf 15347303339044) (lf 34410429616) (lf 34410429616)) (node (lf 29150791) (lf 8174891796815914) (lf 29150791) (lf 29150791)) (lf 212283)) (node (node (lf 14642600491) (lf 15416273442860) (lf 14642600491) (lf 14642600491)) (node (lf 14918913551) (lf 16385212210224) (lf 14918913551) (lf 14918913551)) (node (lf 62772943) (lf 32779565112) (lf 62772943) (lf 62772943)) (lf 203659))) (node (node (node (lf 11279883) (lf 15420057501768) (lf 11279883) (lf 11279883)) (node (lf 91699) (lf 17067427819578) (lf 91699) (lf 91699)) (node (lf 31769177) (lf 18269368328) (lf 31769177) (lf 31769177)) (lf 17144231350488)) (node (node (lf 48050839) (lf 7050088977301528) (lf 48050839) (lf 48050839)) (node (lf 8740697647) (lf 15347295998984) (lf 8740697647) (lf 8740697647)) (node (lf 52837) (lf 11704337454116) (lf 52837) (lf 52837)) (lf 201607)) (node (node (lf 10351222038742022) (lf 14594320924702) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 15694935983236) (lf 15347303863334) (lf 15694935983236) (lf 15694935983236)) (node (lf 61198025) (lf 16378081343530) (lf 61198025) (lf 61198025)) (lf 218445)) (node (node (lf 31856089765) (lf 6767929756511278) (lf 31856089765) (lf 31856089765)) (node (lf 107089) (lf 31193878588) (lf 107089) (lf 107089)) (node (lf 67492585) (lf 16383181627452) (lf 67492585) (lf 67492585)) (lf 211867)))) (node (node (node (node (lf 71303) (lf 24445217822) (lf 71303) (lf 71303)) (node (lf 14910510607) (lf 7895891256059950) (lf 14910510607) (lf 14910510607)) (node (lf 108227) (lf 16246167885892) (lf 108227) (lf 108227)) (node (lf 65923827) (lf 9023445002147920) (lf 65923827) (lf 65923827))) (node (node (lf 23391442054) (lf 30107565152) (lf 23391442054) (lf 23391442054)) (node (lf 7664854567) (lf 8741143242129472) (lf 7664854567) (lf 7664854567)) (node (lf 114397) (lf 8601222870259720) (lf 114397) (lf 114397)) (lf 6849983639570143324)) (node (node (lf 15482395) (lf 8881875362824216) (lf 15482395) (lf 15482395)) (node (lf 25954184879) (lf 15348102881294) (lf 25954184879) (lf 25954184879)) (node (lf 124579) (lf 15964957603876) (lf 124579) (lf 124579)) (lf 202021)) (node (node (lf 61170313) (lf 17070915889182) (lf 61170313) (lf 61170313)) (node (lf 28104298181) (lf 14525355555882) (lf 28104298181) (lf 28104298181)) (node (lf 62248619) (lf 13492657616944) (lf 62248619) (lf 62248619)) (lf 215393))) (node (node (node (lf 39129733) (lf 15416291016748) (lf 39129733) (lf 39129733)) (node (lf 23533014671) (lf 8879680366084150) (lf 23533014671) (lf 23533014671)) (node (lf 45639) (lf 9776435043336) (lf 45639) (lf 45639)) (lf 65399525)) (node (node (lf 18702447680520) (lf 17062862797848) (lf 18702447680520) (lf 18702447680520)) (node (lf 21456599675446) (lf 15421642156108) (lf 21456599675446) (lf 21456599675446)) (node (lf 25475669) (lf 12113701527566) (lf 25475669) (lf 25475669)) (lf 17076903487)) (node (node (lf 25461279) (lf 23118501918) (lf 25461279) (lf 25461279)) (node (lf 8740172337) (lf 14522665423892) (lf 8740172337) (lf 8740172337)) (node (lf 61196965) (lf 13491315439654) (lf 61196965) (lf 61196965)) (lf 216365)) (node (node (lf 31587130027) (lf 12804941181996) (lf 31587130027) (lf 31587130027)) (node (lf 16108059722890) (lf 15348380230704) (lf 16108059722890) (lf 16108059722890)) (node (lf 66444005) (lf 8317829114798128) (lf 66444005) (lf 66444005)) (lf 209261))) (node (node (node (lf 6977933276680327) (lf 15419384053818) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 17064493) (lf 13768879804474) (lf 17064493) (lf 17064493)) (node (lf 126687) (lf 11700580406280) (lf 126687) (lf 126687)) (lf 16271594041)) (node (node (lf 78485) (lf 8737701899557912) (lf 78485) (lf 78485)) (node (lf 17205419664538) (lf 17345795389524) (lf 17205419664538) (lf 17205419664538)) (node (lf 48671) (lf 8598474896476174) (lf 48671) (lf 48671)) (lf 17345856065)) (node (node (lf 10280714512909316) (lf 15417615608862) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 35395) (lf 29973573668) (lf 35395) (lf 35395)) (node (lf 64872167) (lf 8315766725174314) (lf 64872167) (lf 64872167)) (lf 209815)) (node (node (lf 8200149541) (lf 7895478670761004) (lf 8200149541) (lf 8200149541)) (node (lf 6020685853485730830) (lf 15350796683314) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62758575) (lf 16799258171448) (lf 62758575) (lf 62758575)) (lf 215971))) (node (node (node (lf 79499) (lf 28505319500) (lf 79499) (lf 79499)) (node (lf 10774259677545490) (lf 8739493974675520) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 31765017) (lf 14311925774344) (lf 31765017) (lf 31765017)) (lf 33356411)) (node (node (lf 7656975893) (lf 7894513913724952) (lf 7656975893) (lf 7656975893)) (node (lf 17062723127) (lf 15349980363784) (lf 17062723127) (lf 17062723127)) (node (lf 58983) (lf 8174478674646052) (lf 58983) (lf 58983)) (lf 198921)) (node (node (lf 60645031) (lf 25802866718) (lf 60645031) (lf 60645031)) (node (lf 20746823) (lf 29974100006) (lf 20746823) (lf 20746823)) (node (lf 61198025) (lf 7331841249937450) (lf 61198025) (lf 61198025)) (lf 216399)) (node (node (lf 89647) (lf 7894104549651502) (lf 89647) (lf 89647)) (node (lf 13040393801) (lf 31703744060) (lf 13040393801) (lf 13040393801)) (node (lf 67492529) (lf 16798721298492) (lf 67492529) (lf 67492529)) (lf 219519)))) (node (node (node (node (lf 83595) (lf 25812566046) (lf 83595) (lf 83595)) (node (lf 14914706959) (lf 8883527583068206) (lf 14914706959) (lf 14914706959)) (node (lf 15725791765) (lf 16246171031632) (lf 15725791765) (lf 15725791765)) (node (lf 16271074901) (lf 9023998516062316) (lf 16271074901) (lf 16271074901))) (node (node (lf 27694538374) (lf 33865661564) (lf 27694538374) (lf 27694538374)) (node (lf 5588619561984091158) (lf 17068233125952) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113307) (lf 6202639041701902) (lf 113307) (lf 113307)) (lf 34560407277)) (node (node (lf 49100435) (lf 17337742325784) (lf 49100435) (lf 49100435)) (node (lf 25819968686) (lf 29967808526) (lf 25819968686) (lf 25819968686)) (node (lf 30724709) (lf 8316590553594916) (lf 30724709) (lf 30724709)) (lf 197927)) (node (node (lf 31182112904) (lf 30097850398) (lf 31182112904) (lf 31182112904)) (node (lf 31325522569) (lf 14527771484202) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 16378886649904) (lf 65918635) (lf 65918635)) (lf 197987))) (node (node (node (lf 84613) (lf 23128243244) (lf 84613) (lf 84613)) (node (lf 32123999887) (lf 14592989767734) (lf 32123999887) (lf 32123999887)) (node (lf 60999) (lf 7328538151626760) (lf 60999) (lf 60999)) (lf 64342741)) (node (node (lf 47000211) (lf 6767239608948760) (lf 47000211) (lf 47000211)) (node (lf 8471737899) (lf 17350626701388) (lf 8471737899) (lf 8471737899)) (node (lf 32815701) (lf 8597100506931214) (lf 32815701) (lf 32815701)) (lf 6886012573489609790)) (node (node (lf 49729) (lf 23373831198) (lf 49729) (lf 49729)) (node (lf 17331157553) (lf 15350788818964) (lf 17331157553) (lf 17331157553)) (node (lf 64342725) (lf 16377544472614) (lf 64342725) (lf 64342725)) (lf 208177)) (node (node (lf 6556273527833738) (lf 7894516598079532) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5984586550283113540) (lf 29976721456) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 122479) (lf 16241715607602) (lf 122479) (lf 122479)) (lf 209263))) (node (node (node (lf 40178311) (lf 14594751899712) (lf 40178311) (lf 40178311)) (node (lf 46489261) (lf 15418152491066) (lf 46489261) (lf 46489261)) (node (lf 126615) (lf 12112897269768) (lf 126615) (lf 126615)) (lf 17345860153)) (node (node (lf 55913093) (lf 7893826718952472) (lf 55913093) (lf 55913093)) (node (lf 16794286651) (lf 17350627227768) (lf 16794286651) (lf 16794286651)) (node (lf 33866321) (lf 9018901463585812) (lf 33866321) (lf 33866321)) (lf 67500737)) (node (node (lf 84613) (lf 14181197181982) (lf 84613) (lf 84613)) (node (lf 100933) (lf 15350793013284) (lf 100933) (lf 100933)) (node (lf 119401) (lf 16240641863722) (lf 119401) (lf 119401)) (lf 209221)) (node (node (lf 10562741395806762) (lf 8740315924047916) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 27836386959) (lf 58488888) (lf 27836386959) (lf 27836386959)) (node (lf 62773969) (lf 17617720998972) (lf 62773969) (lf 62773969)) (lf 211325))) (node (node (node (lf 44899979) (lf 14596229081166) (lf 44899979) (lf 44899979)) (node (lf 63796915) (lf 15418957797440) (lf 63796915) (lf 63796915)) (node (lf 56994457) (lf 16785836374024) (lf 56994457) (lf 56994457)) (lf 66451179)) (node (node (lf 7656974857) (lf 13764316401688) (lf 7656974857) (lf 7656974857)) (node (lf 8471211567) (lf 16246152157192) (lf 8471211567) (lf 8471211567)) (node (lf 120549) (lf 12116654317604) (lf 120549) (lf 120549)) (lf 198933)) (node (node (lf 31052357287) (lf 17344184225822) (lf 31052357287) (lf 31052357287)) (node (lf 60661447) (lf 15972892725286) (lf 60661447) (lf 60661447)) (node (lf 61197001) (lf 8319477576945706) (lf 61197001) (lf 61197001)) (lf 218453)) (node (node (lf 14911036971) (lf 13217513373742) (lf 14911036971) (lf 14911036971)) (node (lf 21273161) (lf 32804497468) (lf 21273161) (lf 21273161)) (node (lf 61186737) (lf 17623895038012) (lf 61186737) (lf 61186737)) (lf 26212318232))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d4861a4e1536764284d2638829e63b864e76482a63898fb638f84da4d9857e62c9d2e4d4860a4935def3ed8e260a95deb2ac9876779c0aa0c15d931d69d926245de32c79ccd777d92261d9d532c7842e037835961fc30602a82a638c8f7a3818e263ed8e562848a160bd8ab26488b1e754829e1d698920a0850215d835e0368016012807a61f42a71d698920a082a5776c096107828277682da27789ea0aa9db27755ddb0a08e3e3908fb63ee8e2639682aa2789dd50a9c2aa75c82a629499261b9991d3aacf7a3aa5dd7037841e0d65ccf1089ccd754c17205f987d733caa2754587f1d6989261f805e7335dd30a082a5773c9862175dcb2438b0e3375d2f11084466289d2e6425daf03f9dad771c99a3555dc33ed8e260ac5dbf1d698920e88282711835264880de119987576ec9ea0b85db70ee98ed76ccdda3894ebb3c88eb976bc44a0e15dab7458e25769c75a62482820fb84627518355768c99a2595d9f1bd8755766c99a0935d930e883ba62c991e03c8b2e7645d9702582e1764c3ca0e25d8f1be8049762cb1e761dd820d55d5f0fe80de7575d833978f9e38b82a975fc29e2838a1e0c180321405c472c79c4575ece2a74684b1756c29e0fb9d5a75dc02e00e83062848501756c3ee0a79d760c1803202a850261d8a1e0fe9d5975dc3ee2838ab20e399220ff98b11b9ca721d698920138066017991261f86b221486e575cc28229682a975bc75a6249d6b0eb98ed759ce5638f83560d489ea00382d9758ce2e3e78ea61725d5f0a083960d45d5b0e398b1755c8f62305c9f0a08a460ad4ce70219c9d335ccd62258ce53d5cf9e3d54243090823e012475b0ae875a7385d530a28e3e39582da0038359753d9221239875752ce5e378813d751cb1e648475b03a98761d681526325d4310484b174fc5761725d3b0a1852e1394e033809d373e78ea574cc2860fb82d60b6853a025990a11d987574bc3ee0a185320b582d22a88096648847e61d5d2b2cf8965749c15261d4e833ed8e81354cd5224e8d61748c6b21b94f9b3de8f99747cb5e12c8f66746cfba39d4f6f648987603f9c6537acdea3db5d173ed8e3d378cde23914f4b27d8dea3d25d132c68355740cb262ca8965739d8b26329cae0fd85466425cd738f8fb639c4e973908ddf3ee8e591d6c30a1d698ed313c17a1384a4b1068dde62c475b1d6990a3139926292857a7404a4b3a58a4a62c4de73798e8d377c3ee10d84327354a4b62883da638875a642853231399260a18a4a61f829203c8326142991a6368a9a05e84e23a18dde39082d60fb84360e18b3a6484e97638875a64298a214c8c4e6498286292987e106857e0c9850a64698da2a6817a0b59cfe138475b31399263a598ee647875a62c83aa2c698a20a18a4a61f98e214298da05e852e16284e23a28de23979ce60d7475b31399266288a4a0f698e20a4844601f8326142991a636852e03c987e636817a2a6828657c95f60e1837e2888b422ce857616799221388e863778e420b5875a10e808e61d804a06088ba1f281413a5ce9663b5ccf71381893a5cc4e6498a820f698e20a495f257d8be62fb991a64a9cce32f8e9662c8b2e11183820e1859e16881062598d4a2de4e9731399266288286292987e638850a636817a14b858a138856e3a08fb63a55d0314298d9313d8a231383266464c4f63b8c4e34a8d22740991d313d8e232e8a3e2a68c4e2b15d0f1ac808a2a186dd742c6b20228a861b84c4f6388cba28f8a4a61f8f523778f96313883a20f9912741c6b20228a861b94ddb3ed8e55292ca4a6478326141851264698ee636992628f8dda3489d032fb992973fce4273ecfba3a14a4b141851263b98da6498d2a2928ddb308828e638830a0c998a2646852e32e8c463e48dda38f8e821d6801213a5cf7244875573cc8f673bc9962175ceb111837d739c3da0369ce301f81113dacf6a737cf9e38b5cdb2d081060e24f473788f4627d5cd761d992203f8b3a0e15cd326188f2273413f0a2809610782d904ec13a00b813d733d8ee64a86766385ccb0248a9a0b65cc70b19cc306e852172fc1062595cbb30c8a663205cb72e98a3172ccab22c88bb13b3cf823b35caf62898ca0fc98b171cc9b22418dc6274578b26d9c715e1d78a5e188c172ac5961408a1e0e35ca719096b9728c5b6341cd0a3418a311d6ca9a0b7474f1d688921d35c9f1ac885229f86e5726c6b22a181c21b95c930fb811a7244b372cd8b322595c972448219724d14a0489161723c23208d8049722c9120875c873ca8ad73f18ef52b4cad62778ad1720c7621e05c7f1da87d971ecd0271dc36616c5c731bc87d571bc6f226c880a1f35c6b3408d5d719cb3a0e345ab245821d088c37e0e1823a2cf8b42259420f088889a08345a716a89621695c632c68b5d717ca8e2c78b91716c8b622580d21d45c5723b85623325c53714827e0999335714d2e609a952d713d87e07e98e1712c0ee03d8965711c28a10a857e0d55c430a082ad) (ReplayFast.packedGroup 6 0x3188a311b9cf3a388453b2628db62744467364845b33b8d310adc9b273442af01982ad0acc8f626588590a9c75a62482b26329d6a0a98a4a64282b263298ee19482b6758435f3ce8e110b8c9de2788b8d0adca4a642835e4d998d90acca4a64283ee0d798da1d698920a082b66498a5a308845a16398b2112844211398766289922025853a2a882e238f8e423ed8fba3898e8613a800a0ac445b0d798da0ad9926308875a6248a4a64283ee0a086e662c84666288456116987603783623978f9e3a284e614a98e1119c6e662c835e63682b66498c221d69892292990a0fb828214e84e63a38f7a3928e62391987611999222c78aa238b4e47037809676e83611b9c35e63682b66498c221d69892292990a0fb828211284421139876628992214e80962a884e673f82e10adc75a62486e60ad8a52291991e2f999191b9ca4a64283ee0d798da1d698920a089ea11698a214e86e6648844e11998b261d858e02582e23908fba3969dbe63b46e70d798da292990a4d983ee1d698920a0845a62889ea0d798da292990a14e8b1e62c844a61d80960b88e423ee8e8627c84e5116c4421169d4662c42b7292990a0d798da0ad86e614e98a211699222a3831a64646e7292990a0fb835e636875a62482821b99922113845a11998b26289876163809603783623978f9e39182d11b9c9ee292990a0fb835e636875a62482822a898a2110845662c987616380de0d88e5e3e78e8a13942b71b9991e292990a0fb835e636875a624934e3ee8e2a3968e864d498b20ad936715e98ed0adc75a6249db60d798da292990a11098a214e875a6248282138800a0ad53530a0858e0e99d114d3ce421b9991e6388a4a64283ee0d798da1d698920a09d2e62c858e0e99d827444e570a082b11b9c6e6292990a0fb835e636875a624828263b8e560e898b2112844261d98a2025853a4d982e1395c35e636875a6248a4a642857a0fb82820ad8e263ed8e3e39583564d498b2628844a14e9d9661d4e2f0b8800e0d84a4b1d698920a08a4a628845211a848612098ca62c992261d839638b9d51292d8ee4d398b21d698920e8934e29298b14d3c35e636875a624844611e98ca6488aa274c8e3e3ed8e2675a82a5292c2a63898fb61d698927789dda753435f0d7875a29283310fdc07a012435f0d7934e0a98e2a3ee8f523898fb63958a4a632829e1d698920a083f664285467569ce675f9d7672b838e61d98b20379d520d6987e6485ce70fd990a4d382a63898fb6395875a624828211a84861209dde62c5caf72b83454d3ca4a75b98c90fdd8e229298ca197835e1d698920a782820fd83ee4d398b2733991e29483b212c8f6e0aa5ccf2cb80f20f583894d3c3f629298ca1d698920e582a63898fb6395934e1229d254d3d8ca1d698920e5992271198ed104c0aa04b43f729298ca10498b20fd98e2197875a62483964d344136388a4a632865e10480f20d78a4a632829e0df83924d3dd7a0a94f6f7468e29104c35e29298ca0a784121038f6d0d7d8e21d6989229298ca15d835e642865e63b83ae4d35caf2aa9de538bce5e3e78e2e0a9435f15d875a6248a4a632828216598b20e582a63898fb6395835e64883fe2c783550d7c75a6248a4a63298b20e582a63898fb60a0835e0fb848675998a10d7c75a6248a4a63298b20e582a638a8fba3d48e263ed8e560d7987f27889ea2c6991e6388bba2ed992a6468cbe2b1435f29298ca1d6989262c83960a782820d783560379cae7399de9292c29e7628a4a76498ed292ca4a0a784d27629c4e62c987e63b5c4f03c9ce961fc2a63898fb63958a4a61f84627519dc161fdc4e64782a63898fb6292829e7618bc26488b1e73398a215180aa61f5d87713991e0a98e263ed8e561d698920a098767549d8575dc29e75d5c4f0a98e263ed8e56292829e1d698920a08b1a7709c4e00b80da03a9dee0d65dc31d698920a083ee117835a0379875713c4d2638811201e9c4e0838672136917d769c01a0445d8b29284d21d698920a0857616598b263b83a20a98e263ed8e567699d8a6478b1a770835d762ca4a16598b21d6989263b83a215d82a63898fb63959da613482827628352770c0da0379dc261d5d8b292859662c84d20a783ee762802e03a9def61d842e10799226288ab21518305762c3ee7709d8a61d5dc3044801a04b5d8b10b9d872f09921292ca4a1d6989263b83a262c8a4a13498e20a7875a624828203c98ee04483ba013808264799122cb8a5e0e19d2e4d9ddc238f53530fb844276f98b1292ca4a192936615d935174ddd3638b535363b934f75882a5292d36615d990a134829e1d698920a09df262c934e6288a4a77b9d654d3ddf262c936615d875a62482820c6991a291934e0fb845a76299214d3c75a624991a2919df262c936613484f215d990a0a7875a62482824d383062ac99222c7842a761534f64280aa61d84264d4934e17a924177cd36664284d263898ee19382a638984f23ed935a38f9d2e)) (q (ReplayFast.packedGroup 6 0x7bdc0760355ef302780d578acc3a78a5eef2d2878d7baccee35c5ee71d49ee322d8ce17b7dc4a0444f8b23c8f897b6ca327b5c7662e787c97b4ceee1ea5ecf33b8c8635c5e8b2848c81078c1e27a25ecb01a811200b80d57b1ccf63218d9635d47c32cd87c21db4ccf1588ccd7b0c6f21f35ebf1bb87a57aec0761b65eb72418dc62764f870798f857acc90637189c97abccee34b5c8772188417aaced61e25ea776587a17a8ceda3be5e9f2118ad63ca89a13c3cf0e3fb5e9b0708c817a5cc867a4ccee35d5e8f2218fe63605e8b13d81817a1ca7e1b75e8326389cd79fc23a0935e6325b8da231089a27218849775c866743852172dccf635d5cab29a86dd726c2e61565c4f3688c427154fdf1d887a13f1c5060c485553eec4f21524fb70b985493ebcb0e1d34fab29a86d53e5cc9a3374f8f01b80762164f8b26189c93e1c1e20124f833b88ed13dfc9167984f7b2c89cb5088c29a0884f7301f9c993cec29e72a42af29782ad3acc3ca7134c4f0a19dd5270c28e31342d30a182d113ac28e13a44e70a384e513bc28e13b44e30a384e10b6c2860b642d70a182d50d6c28a0d643530a283510d5c28a0d543630a283611b1c6ae1b146cb1ab86c90aac2820aa47a726987a5212c82221248432088841268c9a22704d7726a8d75095c9ae0954d7b26a8d7935cc9aa35c4d8326a8d811ecc9a61ec47af26987ad1e8c9a61e847ab26987a93a8ceb23a84f0f3ce8f0d3c5cfba3c54f673ee8f953adcfba3ad4e2b3ee8e293d8cfba3d94edb3e08ed939bcf8239b4c2b3eb8c29221cfae2214f433eb8fa93c6cfc63c64f073f18f053b5cfc63b54f0b3f78f093abceae3df4f233ab8f613afceae3af4df33c88df1074cf7a0744e9b3de8e99381cf7a38149f73ed89f53cfcfb63dc4c2b3e28c293c7cf8e30a4f1b3e18c2927dcf3e27d4f173d089f524acf1a24a4f133c589293c3cf1e24a4f0b3c389293c1cf1224a48873c28885382cf0622141d338281d178eca9a0b7c2860b74d7f26a8d7d715cc8a7155daf2459e390acc82a0ac5d8b26c9d89754c28a7545c7f0a69dad719c9b671f58930a69c651b5c6b21b546e31ac86e1060c83606043070a583050dfc29a0df49d726c89d5273c9b227349cb26c89c9219c82a219485b20a8859218c82a218476f1ae876d1b6c6b21b646df1ac86dd1f3c9b61f349db26c89d90e3c29a0e343830a683810e2c29a0e243870a683851f4c9b61f447cb26d87c91f5c9b61f547db26d87d91d6c75a62445030a78501733c29a7335cdb0a69cd979ec98e76f5e773618e45274c9b224189d179cc98e26c890220589cd77dc01e04c4af33368cd677d8c922bc485f23e899620a81c231c885d79bde321c84cd32438db22c08cd179addce3325e0b265882a0709e09358cb6e31d8d61799c8be0855e63085820e22f80b23378abe1ca5e5f3f48edf3ce8edd796cefe3f44e231bb9c821c88e223b55e570778219794c54e34c5e4f3e98cc5792ccfe33e8a31791c9623574ecb3eb8ec9790cb6e7905e1b2629e19790cb6628c5d8726c898a36e89d13f6cfde26a8fda35d4f9f26c9d853a2cf9e3a25e3f33d89aa1818c8e35d5e3b3268ce1333cc8a3335e372d28d59264c8fe2645e333b88ec1211c8222115e2f26c89d1264cc7a2645e2b20881862125e2722e82113bfcf3a3bf5e2326c890a2744ee33f78ee1787cd0273458a30a698a1786cdba76f5df73258ada3345d1b31d8d5d264c82a2649d195e2c80e5e24c5f3178a313f0ccca153c54e3f05d4777d8cc90fdc1a20fd41c70719d45770c82a26581c2770454f3f18fa5152c54a22f854d785c1b207788fe0855e1324e893e16b5e0f2088c422125e0b31e885d781c90a780c1de7585dff1ee813977ec4f21475df72b58fa577ccc861195cf320a9cf13a7cfc63a75def20886c22104e8733b8e8577ac06a0444e8f2658e8d779c1ae778c23a7665ddf0688049773d3663e84f033f78f022215cef20a9ced770c8fe2175dbf26c881624089c976ec1860935db706b9d99765cfea3bbcf823bb5d9331e89923555d8b3709d8726289d1760c6261a65d7b06b820d75bc8322595d6b7128049759c91633688be758c1ae0854e4726c89063914af32bc8a32353cb6633f8d4d756c82a7734e933eb8e91383cfae3835d4f3258c9228c5d47069804974cc99a3408d5574bc42e6cf5d2720a885d215c82a2154f373ce8f35746c1b22175d133158c6e28c5cff13c85a573accf216f8d31739c99a3565cd313c85ad72bc91608559272458c51648c98e09358e32438ef72c08ce136dcdb63bd58db07581da0124dcf26c890637358a32cb838561fcf264d9cfde3f6535313c85514d3c9aa32385ee35d4ec706b824d3a3c1b20934e8726a8c8e1878d75398cc8e17b8465396c1aa066804914ec9b214e4e4726389d138fc6f21d54e2f3f18fc1373c98e37389d1388cfc63b1446726a8cee364846635d8e133f08db73f18fe114ec90614e4c530778215292cc52) (ReplayFast.packedGroup 6 0x850604f0f289b684c81525a94f770ae83ca5a983d65b280f226da04e3dda10a586a13e5b3a1432ce8ab22ec613f26d841684ed29650ac11e50a4f775a996960cda1365b38b161028f7584dc9b62ce8aa62ec613304e9619813c2ba0f296a60f596ca03c88ae22ca13281396ce11e84725ae969615696ae14c92b1813c9b64c983ee5ad83922c58f765a5846a11b96ba58686521e584b24bb96c239ca04e2fd8f3e5b18a8e2e361330fb96ca03ca13284d96cd3ddc9b63dd613311e847e84c613726d8b1684d96963ddcaa22e38f7637882da023809604c961984dc46a11ba1335ae8252586612f03f9891849c94a251a12584acce23368ada744612713c85b5848c2da847caca846cf2239461170278131844c94a24b824d843c512093610b26d80fe02a8141841c9163386103146885214560ff03f846e0e160fb0159c4183dc73a74360f311f838583bc9de27a8b6183acb8635e60e72428215838cba61bf87c97a5cd8a7a5535b1cf8a6a01d86e121bc8ce4d647a33fa8fee3bb8f361e8886e26860df03c838d836c07629a873e1b75dcf3219dcd835c44e0e160d306c8859833ca7629f8d51683da0e6b59a2e0e59b35683da0e0e683ae67b5a0f68383a26a760cb2ce9fa9831c52205f8501830c1f602e5a076a59a060e89b2968fe0c28319a3e0ed9a21831c3ae0ec9bb9830da066d483ba6ca600f803a06709da06582fc0ca02f804982ec98623c9e2d722cb0a7225cb73219cb582dc97226860b3206a0af30687ba3025eab7aa8f2982ac8f672260a72659e7d828cae22ea8c15248ce1e3bb8e1a26b811e1bb888624887a5827c93a24f85b1826c2ee2ae60973628cee773ccca7738d71824c76a012608f2ca876d822c8f61d55f6b01e9f697a9cb861bb87627a98d81821ca620ce608333c8d3181fc0ea04d607b395a0772b2a0733c88e3981bccf63f6606b22688ba1d4606709a9151818c26a200915d817cdf23d747ab1d887a9816cd9645d60572dd8d59814c366169470f1c38841813c4ce1a9604b4b2825a476535b25e86c24d6604709d9171810cb5a34d603f3228c86523603b181861e4b160374fb8d964fd60330e583b20eb9ad94f6c3a20e99b3917fc5fe4f6862218392994f6d27218493d917fc5fe181861e49d45ff18585fe18692cd80bd232096933d807c8de8076007322a00580ac08674860272038c157a3c6ee7a3602335f987f61f89a1807c8d223b9221806c97a212522780687cd238d2262389599806c48e1f26007321a0064ac5fbf2999fbd0a2c28a0e582ad74dc3a20eb9aa9174c2aa74d85d1805cb760444fdb3f689a1804d1be09692ad803d2c209691d161ad86234a9869211c6c2211600b7968459801c25a4705e6b33b9e6a35d547f3218c8a51f51c33218c8a47060033218c8a5225fff7fe916e09a92297fec27609693357fdd22e7fcc25a4ce5fef1b08f0d7fac0de0fe83517f9c81227558a30f598a17f8d2360969341751c8d2310897e7515fdf258824d722c6f220387550acc0d20779c8906fc6d206f82b17f6c7d67f5c8922725fa37e887457f4cc763544f7b3558d522568cfa3de4fdb3f68f253decf7a1f25fcf15892457f2cc423325fc703f80497f0cc663355fbf2988d517eecbf22725fb72048bae3055fb324d89c97ebccf61838d757eac0f20e15fa720088064e25fa301d9d217e7c6ba2595f9b2a08c814f4cd8e4f45f97136869d7e4c5d61a75f8f132862a1a75f8b22487c97e1c6c26f05f830be80494d4c89a22586264d45f7f1898afd787c2e60cd4aff08e9e1d2bbcaee2bf8a317dec2ea0cc5f6f29c9f232c88a31130c4c21a75ebf0de85b14dfdc4245fcebe38e42274df8226361917e7a8c90a493538729d86dd089d17e08981b2089937e45f8986242885a4e0dd2629f93827db86dd4e0c986242885a0ad873a083422745f937e2428226493c98e78b42274df8dba089924d4dec06a7c142277c882254ddcfbe34b53730479ebd089c2264e0535b2109ea21e34f0f25e9c827a88841089d37a4dc917e4df890a26389ce08988124dd42271d8897a208917e4df898e78182264d68f0e4e15f773c28ed13f5ccf23c24f0f26b8cee3c38e85089c2260934ea33a88fd57dcc8fe06c89962169d2629f820e03286dd7dbc9967dac0822165f6722d87557d8c6f21f25f5f2668c3a3555f5b02086d92bcc9162bc5f570209f5329f86e17d3c6ee3f75f4b2459f472c18ce17a7c96e23287fa1b09e9d7d0cb063354af336c8af1791c99a7919d997cfdc8e0935e272249e257a4cc8e7a44afb2be8a317cac916086537f7ca937d7cec9320935f371459cba1484f333bb8f317ccc75629a9f2f0209d217cac26a4935f2724987897c8c1ae45f5f1f02883357c6c8f27825d4775188497c5c07a7b7517f45f825a4934c7f23c81c2749885a31f9f0d7c4c1c22165f0f02086dd7c2de5a34b5ed37b48fe97c1c0ea0445ec32039ec17c0c87e3b287217bfc78a2498d2d7bec2f63288ab9))) (q (q (ReplayFast.packedGroup 6 0x138b1e75483560d680e6038819114dc09e04d419326788aa22381921f784ef2c28745064c78a3b48ee23c28cf62e58b8e2a787a5013d72a12c866e5c8401713b8b1e5ce4007002808229d9d221b7870a00589e2001400b774800a0aa400717f8a7602086de0138b1e7488e2638c8dda381835a00181920708581005c70a278804e2c780560059db2774404f5d2853601349e32918a8e81d82a9005c70a17f80567748e3238e8e063c88016291879f2a38ac917fc9b60fb83fe10284165b79626161c0aa81f4017005974a14dc7360599741005c83a005816607096861cd968113bc9b65ce97d60ff9d520d69c4659180da003981a5b196f602a848205041930209d221b7883a01383fe005404f577873e5d240170d68016064400b2968a4629789e62788a360138006002805601785360ff835a3978e8a16197d659f983614397ae16284ed161c6de1608ce6614a0da5824583573873e5a145530a0839239e8e727378dda0ab9dd20aa8006015805e28d89e22918a5a29482d20f585360ff835914dd73a59c9762214a0290b4cc5e61242530b483ca094445f025843a5b142530b484be11482d21178e3a37a8e2637682520e489b614d97325f383e26088a521549826754813a59045532f59c62349982914dc4d614a441b2c5841914ad6ae19042d309484520ae839226d97820b483ea5c58f563899d16376852a14d979e754962e03a814202a808e5b884225b1453726d9cb25b89dda04e962d14ac52a5e7848612396e2776962d14ac3ee2c79d520d6962e00384825b196e10b4c2525e084520e483d65e68a520aa8e2674582d20fb847611a847a58b96e25e780965b144f70288555106cd262d742d35e68a520aa8e323aa97825df82d21498642191864a74f42d35df82d20d4c6725dd42d35e68a520aa8e323aa8e9a5df9d3e83789fe287977615a856e32985d23448d2a5e881fa32081c259d425311482ba0e4894a25185d6094857616c85ae0d984f20f2977e0f5979a29482aa38c8eaa0b483524f8927217e869a4f743535df835217a85c90d4c5d64a585ee1a692790b4c2d25dd85325b8a10a84c962e10f979d0b4c9b60b492a64ac8b865e7a13684c83350b4c5f217242530d483ca0d484520e4977e0f5979a29482aa3898e327458e9a10682525b882d214c97750b4c3ee0b582d22a880965e7847e58b42535df83920f5979a29482aa3899d1638c8e9a1068e3a37a828226d847211b979e58b82e613d825214a932618192a514ac9b6184860251d42531e68252571977e175839214a92b2176869a4bb452b161857a1608b16267860635b8b8240b89f62d88b5e2608d2a30a8f1113dcb1629482aa38c8eaa38995c60a089b626782524b390364af929a35b8d6a35985ee2e087961e797a617392b627d978e2fd8d2a372979280e9776330852a14d8f1a382441b03c829a0e398922838a1e288979e10696e2842962e10f84f600c82f214085fe5db857a4fd44f717588ae22c830614985525dd84f6193856a012806a01e95e207f9675106c9b62a884360b6808e025814258b435311482ba0e489b626c84d25df83ea5c5857e3d58e2638e9d163768f22711979e2ed8b225e48a460d49cb22ec8bba5b88a8a2b197a6106a0350d4c3ee0d5835227a800e03782da58b848a5b84f570a088aa22b88b222382ae7749d725e1805e5e88ce659d445f0a083920ab9dd20aa80560178a462968a5211783e2317d6025a3985a60c88524d6445f0f89849114c2ba3178f564fa84525b395d22ed84a20fa44534fa845211795d312d96a5117cb7e26d84a2126849203a80aa04c44534fa969e0e484525a9845e1208152586445f0e4969e4fa84525a98b7e26d849603a8132027815e5744453114845e2a896954fad6c25b493ea2f396cd4fad6b65a789b604e96be58696aa10ba12618f93ea15f96b95b4c4ce5b0c9b65a983ea04e961a0568be25b056c72a882d95afd69e26d813a5868f7610996ba72996af849863d3ddc9b684e4f570ae8c5e3d58f755aac94a2519ca619085b217f4f775b1969e252894622b89b224b888e09396aa3dd85b54fac9b649d811e4fa56ab5ad96c625288ae26c892e223824e803858a5aa8f7714396ae5b48cde32e9ffd3d5c1ae8444e9703a8131117c452118845e5a596ce586813e3a59d51317c2ba0e483d60f296b65b296a63dda04e0db8c5e19e83d65b296c628e83ca5a983ee0e489b626c84b239e8f5637896be5b38c0e2a3a1415afc3ee11f847258696960258a9a0b64c5f0fb829a851969611c846a11b8aaa5b396ba5868b161948d6612c96d639c8f3e3178b921e58bf65b04c5f12c8e763d889de83b9d1e34a96d22998bf65b087765af86b20208c5e74861470fba14a586a14e5b3847a5ae86522f1a1465b589de27a8d26747614f2a8a145852c3ee03c89b611d847e5ae96ce1948aa212c8e7a37882da0238131851c0960b6815a74596c239c8bf612c867e5b561432b2a13f1c2881984cc9b6) (ReplayFast.packedGroup 6 0x16b899e2fe824e1438191267c352252894626c892e356824e06b850e26795324ba826247d465326d811a154c1224c8440f00189b622a88b224b840e0c8830a04e80ae19486461549e7d194c40e574829a1898eb1103c40e573840e0a6800626d88aa22b88b2223869604e8eb2194859633885160cb80ae154440f22b888e0c6840e1a58ce2194c29a001894624b80f23ac98a20e1859635689fe28785167a68519103c3161038006194960a14585530a680f201e83862889ddd0d4c00619295e258c835215495de131864214a84f240d82f203c83861458a220fd55df57795e957ec5b251dc0f2628455357e835219285522fb9475154c3520c295e2192850a1318551582c8aa22c80ae58282f21905633252894658bc29e0a685b5587d61e5ca83a65fc561f0e883ba5d4561b0a19cc9582c8aa22c82ea02b560713c8641580c3965ad55e319295e218f84c60d455fb57e868219c97c957ed7be1a3981157dd7f25df83b25ad55ef604976a0ea986157ad7ce19897bd578c64a22b88b257797ce0509c9a14d55df19586725f055d703c837d574c4460c295cf40d8641571d3c636793d5064c94622b89b224b888e3578191552cac681c8e554aec5fa17992b951dc94624b8d5e22b89b22238dd62fe8cdd516c5d61a6544b18b8699285ca160c080490d4d44a19e8351512d77e1a197bd4fac0a202784954f8c36a7e053df4b786c24b4453717693de14d82524bb53df176929e51c92bf18494494acc9e613a52a72c683594a6c3ce16d503722b88b21568556194852935bd53209a92e9114c3e235641430388d6e050845140bc9b25119436365943d3c2cf0a10e84225894f0b587842e5b74d6f3c280e30388d6d3c2c4524ad8b8318894a9114d4161148b823c24f5704794013c6cb162d84f0b3a2927a17b92713a2c5fa18793dd35bcd6e4fd85fa49d4d6f17885e64a54d6b36a8d9250e4c5f26c8c5e50e8da25104c5f3638c2b36294312e0c94a2519cd12a7d40a3639415278d6d65ad8d265b2499f26798026048d1e5fc499f61a8d26348985919bddaa1174653165863d17fca5a3088c45176c5da17e85ee1799299176c5da51685e24ac45db17685ea4b345830d985b5154c94a25188ae22c85ae155864114dc61e18192b5114d3e649e8612505440f11ba1090b4c0925b1425318094a9064ccde3754143182860e4bb40e714c82d5038c5f617c85de4b34007094815e00140db02482dd002cdae36995b9001c00609484a211482ba26d800a0fa80da0fb80e603a80e205095de02a83f257540e70fb89b60399cb206496260fc961d064c3fa10196dd039d75a0fe965d036c392036975a5fe96060e480e25979dda5c1831e6138a460aa8e2638a8dda39d9d5e15d858a15f97b6609854603940e326d8191036c9b62ed80da5d295fa038819259340e32ed97e226d9dda5bf9cb212180e26078e7215f8dda75740db26d8a460aa8e2638a8dda39d80da57795ea0b495ca7769d5e575857e72c848657b42d326d84b219495ee1238139036c9b62ef80da064c0ea84540db29182aa38a8e7603640e326d9cb21228bbe036c0e212c400b0f5800609484520e480f20648e2638c8e3a38a9d163a08eaa37a8e7600283ee036840e58182d2054965d103c3ee03c89b684c840e575840604e95c9103c3ee62485762ce89b62ec8a8a84c82d214d961e5c0840e29496f216596e615489c2139966a27c8c222d88b5e5c28d26339970e5bd8bd21dd96f9154c3ee149864219285c914dc5761018402590859658c85360b78012138453714b96350b4c9b614d40db0fb89b65fe95ea84c96ee101853658f400b0e484b20e489b61928666002867a5fc97fa5f38a522cea1322ec86420aa96ee2a285263899d160b5400b199867a5fe847a5f3400709484520e489b615480060f580f205780da12c800a04e813211d809e57b865257a400b1148252154839200183d605780da12c800a0d982d219985825bb846a5f3458305485810b4c2d276a8191160d61e11a84b219496410b4cb7e12882ce2a882d61278526039c63a19284b1002c392114825215480060f5815e036800a12c867a03941930a082ae77482aa75c805e2918a520b440e75fc963e294845e76a82a9038c67a58f815a5f6400b0e48452094855200183d605780da12c8252001815200240db03c829a252892e0fb840a105800a00595ca595963e587806a29480a20aa8e323aa85ca15da0de288804a013c1a2093401726d8139002c00a58f866e58d400b842867a5bb4007114825212882ba0e483ea0028e2638d9d163768f3e3ae8006005804e17f89b6039814a059964a03a813202380aa5b196f9013c0b222a888e1d28be21d440170e480160198a5e2d28552013839203886c60e480e217f89b626c80e603687f22019569039c9b626c8819036c9b603640e317f89b626c881a03689b626c88021fa87fe55240db5d095f62c79d520d6964a036a115013c0161c286ca1b1882225e85fe)) (q (ReplayFast.packedGroup 6 0x5d258331fe86c272189a160ac8fe7dc8e8e5c29c8d609c996608d82274947731dc8d2d608c8f6775581f38b8ed62608b5a7bf581b7438865600c29214557fb06b9db6083823208da0bd5f8d70201f97db01a83455f5c8f678257cf26681c231e9dd55f2c61281b57c30439f3d006c01a007812d38fc9022028e3d160c23a3408581247c91e7c957bf6848f1e6a857b76c29bfa0e89a555ebcc8a32194715bfc1ae5bf57a74ba825a47d57a308e9c755e7d99265383a2659579b0ae8331163c25a410457f15f9aea6e1858a6ee457f15f9ada15e9aad15fc58e15f9b7d5e4dabe32e9b095e3c11e4b75787471825a4ad56fb58088fe7a196f95ddc4fa5dd426f445826e414578322288a6084577707581815dbc88a22982155dac89679957630a7829615546876cb9b4220f99c119ec67a19c86866d1467b6c9867a6e846635d8867219886866ca57635d89b1e19e9b895d8c6661959b195d6c7561d28a6a748572308d823206b820e01a97215d4c2320a7850228a9c8d5d2c82225e8f055d0cbae7d8573b35f973376587a93f5c22e3f5528323492815c8c1120ae9717148851630c850140cc126719502b40a9032012570f4189066012570b07680c2084570708e8ec55c0c3760d981115bfc0d208356fb06c9ced5bddeee79156df17985be5b743f70fd9d995bcc9965bbc23a5b9c1c209356e3778807a5b556df321897a31084655b5cd0271e85b20dd81112bfc6322bf56d330e96cb26396c95b3c26645c56cb23c81c274956c30999145312ca3e2a6820a5868e423948f663c88c4a2b2897a21156bf099827e45a53db321a095040c9360404a170a58a153a2c6223a24f1f0e593d9238e01e2384ccf23b8ccd209c8263c756b736696b54d3c96e4d3485329f88512beccee2be42af2cea0d50a0c2820ab509723c90955aec90a76256b733d85e65abcc8635d56ab1f587d21c0a091507c4f20b082be50747c320a9d55040c1021f04fc33218fc211656a7148851630c8c8144dd13636a8da243251374348dae44d569f37286a95a5c62a1a6568f06b99255a1cfe238b8d2d580c996580568318b849d261c8f2261885559fc6b259dc8f22619f1159cc6b2580566b0ae8521599cd0e25952833109281597cdbe5895657321a06d593c26a0969015592c96235656471368b060d056432589dc5167c59e259563f1ff886d2d1cb461a9563783783e958ccd02356562713686a9583c4d61aa560b26686ba20b823a3408965580c8fe834513b5808dae3679139580d0ca36590d957dcb7635455ef23e899621655eb23e8859578c26a41a55d3245882e1ad8c9a07788c1573cb4616d55cb0ae84ce0d1511b405825a41650fb42d86c242f50e343e90e21b09119507c54a0bc82f60908d0616b534f23289a14a0c97e7c28849425c986216485321486e12becd924d34aeb2ba8af9424caa62cc8a3140bc8de798452b03f8b3a83c401722c888e758801614a4f7736186a914ac52a00189b23d6c26a096918d14ac00626c914609d9261005c0160d4852a3ac8f0b2d186993acceb23c2972a0eb969d3c2c39a5804eb35df96a60e897152d1c0f2628862a733492f006802e044452b57d852a0eb83ba5e6452b5a983b65b243530d4894a24b8ec614a49e302089bf29d9d21267d4fe194c7fe53a452b26c852a4b88276455452b09a825a47b41932ea8ba228c40171318015050c27645d40172528946064801617585b21368141005c192194852a005962514ac652001899e14a801659989e22d1964a26f8eb22f0965e0cb966658d89b622b89b2223964e3388cbe50c95b62e195893acd66658f894626c892e35696560ea8d264f14b47005966658d963e25188ae24b888e2fc8bfe35696565938ce20ea8d2632f93cd278c016599963658f88b222395ca087820227889be592966658d963e25188ae24b888e2fc8bfe35696565938ce23498cbe7f849e326d89b280b918e46a921e0ea8b865958bc2597499f0059641194d5ce045819222b888e2788b46194899e10b8f0a5c8976a0c2969e3ac831a3384eb30d489b20c6974a2a38cbe2918ac63d68e9a317dffa15c46532788b465738192251892e2f0961e35695ee317972a5d48d261944c5f1078c5e0ea96ee0c296b5317cbc25c0830a5b2499f5d697fa10783a22674b47064852a5cc8bd63ac452b064869614a49e3573819231795d22788b461e58bee30098425d083aa5f64b4726d894a26c892e4a0941e0988ec646949e306495ce27898125da83a25b58322051960d278c192317894625088ae26c888e40b8cda3388ada2998c663158be65878b463dd90922788d8e0a4908e28c5093424909628c55df5029416365940d40bc9b626c8f7640b8d964a2811e507502f26d9422047928d317c94622b892e2238bc22f58bce35695ee3388c5e40b55d306498261368529573c0060d4903713682253acc42e609499f5b3830a5c141931368191103c27645241931038006252894624b80f2628837e) (ReplayFast.packedGroup 6 0x353ccf233b94d5333d6867a5488f223896514fca7229d8865082c64a0828dd2589440f26b8fd50dcc8d22399551082c40e061853e0828972237837209d917236f899a333823a6188d0230e8d5a2d288022688f2a3b58ad61e2a01a1d78762459916220a89b62594ccf45c8dbe237897245488022688f264d991763218cf67eb8fda45285d61304c4b1d887e62e187a235f4c3f2e181221ea491f1be8755169cc3a80645432cb83810dcc276061880240b81c2459435f23d9c89082c18645a88ee0dc856207285a64ce8dbe266933e15098623408c3a3569c562d28fa23e98fb24d98ed60d7901208285d6058891e5ab454306188ee3228562169933a4cf899a36f81ca4b0860678f8fe23f981c22b58f423838e924caa01a333854230f8c4a0fb8d4d169c562322818675181c24ca437345a92ae0dc933a26685a61899011169d33e36f88ee06192c233d81c24ca8ffa25e85d618b96ae3f88ad62128c3a57d84da60943734ab905a415818635886264cf8cee07081a206e84f24ca85a615292822d692620dc82f1358c9824ab916a23b81864b08cf207081ba4ca9e0e31092823bc8ad62d693663e99262135933e3219fae331928a2af9b1e711453f09a853d211c7e682d453f358840e46f825a48b8dbe266853e08e98623408d5a14395ce16b453f07389ae06191d2180822e48c8cf678f8fe23fb81c22b586e68079222095897a5d2811e04688461d7921e14f91a946fc186260825a48c8e863f88ad6070a01e7839221358c26a358501308e8dbe34096e257e4f7b03c8111358c40e09691be48c818635891d208e862607084f27dfa01e48885ae169922e25e9e0e33a8ef24a093662d69e9646386220d991a9358d01240589ae061822e1848cf65ab8fe22b581c2807922225e87725d2a01a211922e1d88c3a4808dbe2668d62487880e1bc8f79380c22e33c9cc921ac86a18486224fb486b535860a50e440f103886a380916a6959c867789339721d16a4cf89826959e7e829893a4ca8c427158fa23e9936638b9e9665385d618692625e89289695d2c24cf81ca78f86061378fe5380c86a1039a56096923272181ce1878e863f88fee2b58e2e1b98e0246a96971329695380c98215d811a095a0a608aa01e4888c426539e0e210845a018c5ca0188e01606c99673c9819726ca723205c87778922d695da56096922e2668dbe474822e18081ce48c9e3e3fb9d9a1b9895e25882567219dc6356811a055811e4888c3a2d291aa21b921e14fd74248044df1588c8a3d08e92715853e30e84de1475aaf6b99aaa0eb99f9695c25a474923233c822e1809012405898207389ae3a18fe23fb8e2e1dc86e671e9222095918e26581165f0824e257811a04791aa4878bae3d1c7021f6486b103886a4ab9a563d1933a36f899a3fe862e13698262dd82ba3569aa30fa8cfe83758274a292c26ab9261353d28a4b08cca30e95f635392620e0834e6b14ffb36f9f953d1d2c245a88ee344898233c8ffa175933e3219c2e3f88fe638b8f426a8926213598263318abe7268f45609cc3a31098264ca4ffb3fe97cf13586993fed33e32192c2260926271e8fbe4d99fae6c9928921dc996259486b103825a46f886a597922d21ada56474923233c822e26089ae32186127a58fe23f98fee38b87723d086e66a89222463899660884d630e886a3318876726869921dcabe3d1486b26b887621a88e60958f064808116047875e7b0921d3a8c22e50e860a33c89824f28ea250e4ff333b9e962d696853a9cc4221b42f30bc8049209c12a012440f103882609a88de09d915a25c87fa2688f264d98ea645c8dbe5f3916645d98327d79e3e34091513a9cc8a3cb8f423ca8ea66078cc64518abe1358f470439c453a9cc3a31091662659dd52d5ced61e04b4f2658865209c40e09a8276237897220089a23c98f2a4d98ed6209917236f899a45d9e3e4548d023568b4a24784da7e496ad209cf2e3d08f2a38b8f264d98f363fe8ff23229ce26078cc645182ba14584de45d9e3e33b845a1728d7234b88263a98a8e2d58b4e3d15ce330e8c4273c9165628d8a20d15cd30b98491732c7723f89e9572cc5d67a54ea371e85c20d38ea1729c60e3f65c9b2c282ba14585460cd5c8736f9d9171eccf26a85c772da8a31711d5ca0ae98a37c780d5078c23207855fb57e8d59103c40e62857935e49afd3a8cea21645c2f5ab9e9633d92c96e1c276459440f200840d6c9c4ca1a6440f69588de25c89a23c9936609a8142321a06633d9fae5ab85d61a684ca103414309a81414f8c49e4f884996a8c5c28105a571899aa21899a556c7cb0a6bec2ba7875aaf0d384a65759aa96a8c4f216983ce1455a5713c85a614580f273859676f89afa0ea9c2d653cc422d69ead628c26a09d914d61acb5a1e2586336f9d315d0c80e5d0585b01f98530ae8111613c8023f64e033808189612ccee3f658435f589e21d358371a68316156582b06b98291dcce2e2b589822348c422108772)))) (q (q (q (ReplayFast.packedGroup 6 0x35d94922d5949535dc9ae08b8cf635d8fe2404974a1d89515358d5423108d61546d6fe31f52bf18792bd358c81620494f654686c24dc8d6221056f71b08841507c7623a940630998061210c8d225e88413e3c1ae77e4e870f38f791dcc3927b742bf0af822b0ae9edd018cc7e5bf806231f9de6082949e53a8c7e018899254786c225e81ae1ff88e654d85e233d96ae3f88ed62b596f62104063082941e51995322608c7e07a89ae54d8cee3a18fe22b58e2e3e3951e2348c4208a8772554884265380613e3c20a31f8f8e43190c206fc1be60a541f31f82b23e3422b08a90123f84f8f08295322608c7e53a88e63e394667dc951e1b08c422108ef24d98e8654d4f8f0828c7e06b94ea239953226090c64308f8e54786c231088423bc936666b949e13c95361459e96175941d66bc20a08a95313e3c99623f81b25be8f8e795596f26085c681053ef2609ce931fc20a31f93ed469c11a4694c7731d8c5a28c4c7f0998c7d469c11e4694c7f0968c7e66b91e665b91ea2d59e1a4774b5725e87ea1d886c24dc8b563b959af0968c7e7868dba20491de3e287fe47a86c27d69c1d65ec2e60ce596f7c68c7d648c98e5dbcdba7f954cb240880a2724c7f0998c7d46ccb421db519f1fa9c8131fde7231f4ea71fa87a531fc25a47d8c7e471898247788e646791fa3218cee3a9836612f96e247a86c231088423bc93667a58e8635c85d646c8b7e7344ea709691de1ff82262d696e23a991e94dcc7fe1d89371467c25a46791fa09691de1ff88e62608c8633b86227a98d764798fe22048ad60ad94ca47a4c7f79c825a47e825a26386127a58fe24048c7e47a574323c9d591d2c9021bc880a1d257231ad9d8d5c2cdba8154aff340823a2bf84f251d85b55b8c1c2599c98e23c9f6a5b8560720286f22409fa238f4f870428f8557dcbae303558f12d9af9444c4b644454cb3109ded52ccf06385547b0e59a3950bdcbe0884ccb322855e33253ef096820a5af91ed4a6c7625d252232609c7917ac5fa17a9489444c2e65e650ab1488a725a950333108d313fcc5fa17c943908ac22a7a595353ecc2ea0ce4edb16d960616c4ea3519861e54d4d633bb8ef924aceee24a45e308a949e17e94d508ac5e21849535082c20a08a89272639e0606b97065c89921185cab20d0445328a8a221ae966508ac20a08a81ae36f86aa266820e093976e01a894a25884527b7422b589820a06b9d7a01a80b2711822a56788d2185852225e96fe0ae955a04486c21ff80ea03d8e2256386ea1e0c89222e9d611bac7da2f487cd185c22a56e820a711959e30e86151b9c0ea3f5461725e88d213696fe1a6955a1ff85d61b088423bc8efa4d98eda5ab89261e044f7522861650e422b08281ae75e9c4632984f63ec85d61a5862a18986ea14886e63584063116822a0184d6301a832a04480ea3588c4250b93ba04684a665e8cba65b4d6335880d27418ea22d693564e3811a1b099ad3a8c982333963e5574d6326095a23fc93b91bac1ae3ec970624e823a32986ea358850a4a64d635a985162dc95f51b9c0be0ae96a67cd86e51bacca606b8fb2189862a5c1893a08e9d7a01a81123de802e16d84fe1429cba32086e727e93ed13dc20a06b898271184f614886e617586ea31095a25329e963f88e2e71e82ba4ee46eb08281ae75e806a13d85221b99c460ae86e91b9c4da1a644f708281ae75e806a2609c463298c3a46f84da1a685d61ba810a3588b4a13d88d21b986463a88ad621086c240490ae42a94b2244970a08581d6012501326b822e33c87713a8e0023e98ea11b9c1ae042869a078901113dc69a1758c3a444911656894ca3219e9608b8fe63fb8f421b984f6191947a0738256045811e5618bae3a8978a0dc4ea33318abe0ae83ea380c46a0cd44f706b810a75e806a5da81de0789222012850a13d4d632608cce56894d620888d233c8d6234b875e1d88fd25648efe21086c255789125c2974204b9ec11bac5d626b81121ba8b5a4da93ca38093b91bac5d626089ae33395a25358822234822e33c8ea2358877218b8762800948a56481ce2eb90321ba8e093f5c09e04b4fb31a6820e3ec8fd5711c20a06ca0a6265967223f96027119f720825c4706f970a3a39e1660a97520a4a1011b5c6da1b59d0e01d8a6a0d15b1f37486a93c4c8863c45a5783386d5618cdc21aa56f730e96f5609c0f20e257638318519219c0ea04b453f265886673c853e7c356e323c9d5a7a190955a1c24625955fb29f9f0d246c1060e3478f0eb9a591e1c786246878d513d44e1848602522544f535861e513489b225889a15555f716583e9573c73672a55532349e0d4fbc3060cd537712e94494a0cdd258352231a683ea18b838d0bcc89a22585565d882f1487cc2e343520304787a5474c98e09382360444ccf33b8ccd46fc9fe2878c8146ac1fa672501361696a67cd85160cd8a0215185013fec25a4884fd78279e7d3ecc06a3a4c3ca3de4e0f29f9f2d358ccf21039375) (ReplayFast.packedGroup 6 0x786925141cde763d6506f112837d3d6d3d23d6906e41c8c6641d907a5fe50734f48d865908f5941bd07241b93d25fe8f594e3dcbe4e353d34f48d863d695c67c482252b6cc962b68ce1725cc963249f6d716c8be71680d23399c957dbcc1a7db8c153d6e11e3d6a119847cf5a498611b09d9145844c25a498508306b980141fda6265c841e6a4507b4208d9641e507741f9075842c80e7d8610301e824d388c6c238860f31f7a0ed4f5c25a49953d34f493d64f28d8a4f153d73688d964f553d34f093d24f3507f41b8d9641f60ef26389d5571d5c636a8d924f260e309c919903ec0fa835dd6e04e60d31f38bb1833ca6a7c360c707f805202e561b2a38aca3d39d16108961904fca9a2b2a11a04f60a715d8501825d76a8415f9f2a6871a293a11e5864e6705e8e65525ca9a025a121296c73a7e780d527bca5a1c6949638c8e3a3e68f2231189ee2b35cf302086de73c9d215ebd7ae3d460932a69fe181cc0764e1605f2b3a05e02e581b0709819819ca1e2de605b1c280d5815c2664c556332dd9631814c4561045ee72439ee53bdc90e3268ef545fca5e1b2917e0a0604f01a80d51e1cb5a1e147af1bb87f21eb586b1d89869810c0ea80547b32e186ee1d887b179acc423219e6980ecb0e7fe4d832e18d817fbc8e63109fed80dc6c25d2602b1b09b59806c60e2e18cf63605ffb2438755152c29e0a585497fdc9ee0b7400f2a88b1e108800d7f8c2da8468ac56bbd8761c699a962cdaee1c698b177cc71a6905caf25f8c4277c419f075819e72b5fd33199f417f2c2664175faf410903e723476f1db89657e8c0fa04c5f9f7dc86d9525ca5a525562f0a5829a1255357075962d45ed17a4d55d5b08e85a250b517b75691797e6cdc67a85d5b242898e78b8dd275682253c7df9a80c8f1e6a45f9b6809a320e799e160dc1de7809d7a22598357c4c91606b9f125da8ce17e5c1b28298645758c9127585f9301894196fbdf9232f8cb66fb5f937018cba6fc5f834df86c57d7c8be7b85f4f2db9fd17cfcb9e7d84eb70148a3e1c6883e1b28eb62b35f271028b917c7cee24d98fde21f8d717c6c30a1a65f1375e832e1aa5f0b2639c717bfc7de27558db7b8810e04298d97bbc90a7a05ee306b9cad7b0dbfe68e83a66b95d4b31b8a623354c4f7528c4d7abca6a1b85ea71dd87161b14f6b24289d9106c05e29483ba1068f6a710513744d90c644a8da64485e677999ea650c8da65025ea736a8da25035e6750f943636b941119bc66e3955e63798a02e3629ff5798c26a09da059791ca5a0178e55762ca463954e6714b9d890d6ce52399800f0b6800e0d64d373648d35787c9022725e0f3749fe5782c09e81f5dfb06ca0a5777c2725b05ddb05e81895afd6be455826a47b5dd7640871a6f45db31bd875100fc04200a8111009c03e0098111765c7661f65d9300c803a04d44bb18a84b9763c3460cd80a20c15d8b7458e8203689ee13a437f03f837d75fc22e073860209557af29797ad45ed17a09692412cfcb3e0e25d7709a92cd75cc9062765d6f1f287d21c0812d336c9163365d6b02584060b643832cf8381757c99a58c44bb12e86991eccd7e76587b1624c5966245d5b09992410e1cb420e15d1b3409d19721dc861475d5708783161a656435909db5738dce23678daa56b5ce35498d8e54a55675598d8e36a94f556fdce236a95bd5d4c23a5d4410325781010dcc8de0dc491b2d0891974fc54611a859675d9d7e0e35d271f89ea5388c7e23885d1f2249ee1508c11e0469421559d4f2367956556fd53a36795bd2b9cae63385d1b50b85b134dccee34d5cef3199d3135eccee35e5ceb36391f5738d53e3639539734c03601086b604b87cd72fc0d22c29cbd14fc99a0708c7a14f9c6926fc08226f5ccb01f8e8572fc91281a821972ac2ba1455c8b20b9f9d721df9a1455c836fe9ae20e79b41600c29e6005bb36e89bb20ea9ac5209c2ee0cd412704988253adceb63d45c7b0529981078c1a207844c318b84c171bc9b68388a323419d6d711cc7a070853e3545afb2b7874d164c5923f8562f22981da75a4c4b25c8c493a7c62250245933a78591169c29e0a48516146818616949bf74889be74652bf08e962d094d2be0949471214c0562948e55021c08621459af3ab8e51653c1de18e423f067823d5ebce2a39551ff01891fd358c4f2358578f0719cf15dde0ce748574b1bb87e21c855530ae83660fa460b1829415546cfe63d08cc536dde9636d8b55545c09e012550f2349fc90d8c42e0d854970158e5508fc23e5dd40cb03281b6083549324d9c6d509c11e50953830ae9635404c98e5c14d772639e7d358c632814476f712876d31fc7e27d34b5725f9551248c97e73a420b3ab8e39018cc7e018820a24281b2580898e4e0420b0828b560998c7e018898e5c1949a08b9e0651886020738c8a24289ce5bf94e623987de204950e5e389220954b5731f8062242898e2739ea20828266781970654697ae2048dba35892be)) (q (ReplayFast.packedGroup 6 0x13244ef11484ca09a919643c8062362910d132c45209886b213b960241488d2465905a41a8c8636587f61328dbe1809065132c6b25809052465905a25b88d2132501f3749e21180d06a1ac9602414897e33c802a011804200d87f63f685d6180983640a44cb33d8c863658fda175860e1a984ca409472306181c240b905113bc45242384ee3ff98621c844ef41a8ffe114887a00a8a2a28180364198d8a09d905a13b967e37490460359052320901d423c4da1144ea76b49a9a0eb99e91c8c27641644531c884523a99e72425500b31090b91c8c4524028721407c0b63109935402c87a4028d8636e967e7f289ba00a8046010803640790f6018970d407c266412906a5b79051405c2663ff500b21e82727a889ba402901a4078d9a0188ffd3bac25a4174d373848d351c8c4521c8827e4374ec36b99b460e79bfd1c8c7223a9c27e1144b4f0708b4d1c8c72243c472709c90151c8c87a44882621bb84521ac87e220687261c8871a3a98122052908e1319b593a9c2621d8887a44893a63a94723098887a448881a1f887261ac802a01080361c880d60a9908e04d81226bb47231f887621bb872248090591c8c8e61ac8eea3b287221b090e51c9c7e223986ee4f187263b0936643e53c702c80b675e90154e9ceee3fa90fb5ad9131425c2664164987425851226150bb34c8e2e7934f0f09d90c5114c87a4328576098802a20b803642e89b213b898e42c88e61fc93a67eb803e1148b767618dba42d8d5223c8c3a42f90fa3c353a74e98d860969ea240153a726e911b01890b542ed0ca43690c644e88de1fd8c8642d89725f2904113bc6b21ad890220584ed122c48a04d50a309a906521ec87a42e90a241e82764015117232983121ed0a221e9119443d65e44a50a3428910e06b85760118a2a1498502083832a145510f445910d180c6021819069445cdca7d7a105443c87a42e9105442c26a43150a321e90ba4289107431826a41050a321e90a2440cc9a44150a3428802a011804200d9101441cdca7d2510309a9029427cf3682d4e1f36390d921ed0ba0989102373904221e853a434487b26c95d2427811e75f8e1e3bb8e1608b8cf242d87621fa898221e510342e91023739041440d0ba373825a40150ff0969009439d60244550bb099827e41682727e68ffd21ec9a63c1887a480507326c898e08e9c89413c6c2645477f34a877d098c26242e82664134263098965e442500f26c9609098c26244093c6441897636888de439910e33b8c8600f8802135945a3f6426334482624f191061ac8a2a281898e79f910e0619e9a26190fe1a8cdb617586a1098d04e4f1804628a9072140965e4f3900e4e9826244053cf1ac8a2a58081ae72153a7597910a4f1910626e910e362806243950734e99e061ac900e59d90fe597910a41c86a337486a141cd3c644188ee175910e362907236d53c737393a7440826a41353a32cba0fd2e6c93e5924b972e589ea2e6400b00295be56d400b002954236895354e6cb7271d539726289c949ad8be496c15261b518303a9da681f47a71bb86c21d8974a78c87a541ecdca589507741d8d96368944541dd442363943d3d2cd8a79a4dc30a18aa23d24c7f1868c491eccfea3bb8c7d130c882130890a76144c322084c27778226370853a460a0ba3e7870a3d6825a41e925e7d692561b09ba5130c88213090761ec822541dde0683847b35ae919a096926d130c8821ec9e0649684c249a9076089526b7819ddd130d25a09784c1496de062628f9e45188ea76188f2497976e4969256462c0b6388c97a38844c30898dc213047b3220926a1ec918a5ae853a0898266499518b14e91911ecc7b208996ba460d07645147b336e89ba45e85f67a88c862628f5a78691825db918a46181221ec526b09c88820898dc2589524f3269f45220d26a220826a4f148834e988824f389ba3d6806249a51972428dd249348833738226099926916ac0d216a425722082553e7d1965bf8f9d4e4c26649b538b20582b5465d1964e489ba3d6938a0189251465cdce08982664944f9f79c8f9d41dc9ba3d6918637380624644f9f3e7918141cc1fa79a4f9f09692513d6cd863d690723e791964e58d9a08996ba79e918209690754e5cf5a465898a3e78d8676f9399465cf9e3d68d864659e7a4e6519741c8f9e3d68d863629e7a4e54f9f3e78f5a3619ea226389d64659fe60969259465cf5a20491893e7d0723d689ba3619ea226395c64e88f9e4668d8a3668c8646582264f498621a884ca2fc85d645e8d5a33a9d25571cf5a2638d867bf53a309680b61bb907223993a23ba8eca1c88f5a361a0ba49793b31b092554e8d0723d689ba49b8d8a366926a0899862132925645e8b8631f4f9f4618f5a24290723618f9e4ea8d8a4e9507341c8f5a36192664e8a0ba4ef53a30998f5a36182267a8898e493919279e9e0e27588c64e493b21f793a202d86ee4dc86c279b54b308b94b275f53d33d68d86275507b4999fce4515077) (ReplayFast.packedGroup 6 0x53b44e75cf848a139456f5c990fe134822515ac56a5d18a8e29180125b6882a0c595da0159d8a38e8f222b18aca32e870a1c6975e7d5973515ac0120c696d914cc0ea81444e70519621081c15e57641f34428152588409b1c2871a7d69735004c82a14c84e638d8df215e9736019809a14b971a0a7801244295da02481f2080816202e973e1c68bfe5d141f3026852e5c6829e004910a576815e5c4401307c84e615e9736019962219b9756004809a149972638c8e9a2288932222867205497120cb9746081976678b8ce232f8c5d081c4621a5864107cd62205195d9026d726139857a5cd806638c8e9a3899d1619c884615b856a59b8ca607a820208181f201e95da16997120eb85d21b1809a5d146c734482a220c86c65d7851a34a829e5d3910a2988e8258846c72999e99169c09a0cb9745026ce363ae8e2674595c22079e3a32b808e02680960358e0a588870a2b5910a1b185a61b2484719c88453a0c83220b809619b82de5d58a8a7c849df34a888115ece3a3c88e3637c882a020857a5d1935a7ab95da1c28056024820202e457b20a80822a68aca2b1870a32e9f525d744e720a84e620a8531004c82a00485332978a525cd89e25d340130048e4238a882a139ce560aa80665cd89e243f9725004d72e14c882a0048e8238984e678e82de5d189de395806601597364d695d9139c82a00080923959d8a5768a5e5d1935a5cd40130049725138d10a57640135cb853222888a60b3855a255895220c883616c85025c6857a13884e60049ff5442c06a20b883603a951543fc3ba0e8974d43ed67a07f95e5223c88a22350f72a8845e2e4d9ae2e450f33998ded403ca8e015871e4034877815950904bc82a21d400b329800900dc036010812d002c00a4368d963629531439c8ce77b50df1b095a51efc9b622787be25950db0028d9e3668d9256c50bb03f812d42bc59e2d345a33268641167c5a216750a70469425428c976237987e411509731096f5423c71a64745cf15b85ce149a0a5122c0ea1ee80aa1224fdf0198fdd31fc98231f5073019917d41aca4e7a9505325c911534cc39e34c504b1d99f3d411cd8a7b3504311e989140ec6ba40e41032538101041c10646c43870418385137d62e4f841cb07284dd333cd8a333503b734804540ac98a5c250273258aaa84150230bf8559406c66a750500f81d9dd1400c1fe02e4fff2659d213f7ca5e7e04fa702089e282293853ccca527104d330fe80de4a94c8b294a0f931fc7ea61a421324480ce0844b4f11fa12d211c1fa15a46a34ca933a3109335132d2ea4b78c424b944bf12d9551114c2ba7cd40471328046211964e11488461a8804612f8ca62819dfa00a804206b81125a983da1aa8d8609a89d301890f1211d19601184be26e802a0108846018811221fcd86583484743f8045132c6a201184be132884643490da3629119215cb7675747232628d025c246a301182661a8804659791091a8d00e114c04611486a22158dd21c8485711490a6211c26601146a301184521a8872309a90ad1a8c0461149ea20969001132c26a011427b31093d909bc8561448859098cb8617d8d7d011d06a12f804600a8036010827a40a8c8a132905a237845240e8262365826e1a8906625d8cee1c8902618687f63f64723114903a12f84ca011802a00d804209e902a5a5826d1a8c04600a8036010902a36f904a31f9f8e409426f410826e4198352582426f17b855e4168d962379e6a5bc826d09ec27a114903a12f8f8e1a8960a7df83511a8cca628a8a067858c8109ec4be132845240e8262011802a00d80424168ffe09e90661a8902a1fd88461c89e7d211c97636888de2688f264d984f27849cb241a46a325d8da223787f62688f2e3d086b27139c564148c3a2d3427b416827a1f9904909ecffe41686a236f827a41046a341a905a2378d967578b4a412876225c9eaa21144cb114903a132900e41944cb59f84be1329042114903a0989052310897e2348d1228a8ca62818c82369802a011804200d907233a906a32186a25439dce79a8fa62e185ee38b902640a8d321718d6240846a300a80460108036157856640a8f8e3ff44cb26c845240e84be59f898e582905279f906606186a241a44bf12f898e12f84ca37184ca27484bf12f887e431907a132487f12f909521cc7e625c887221f89a23cc8fdd12fc4ca1148262010803604c904612f8b7e09887f609a904a419906a3638cee41744bf42895e209a8cee36387f6412903a4178b86409803e12f9019417c9721d887a27c78d723c98872268501b0d9849a18a9019411c45209a903a36c9ced406c27e4104eeb2438751387c0b680d487b21e8d9e36a914121ece1e43444cb1328eea40644cb4179046417826646590c9114c4ca21e905e132887a114904709a9121114c45246584ca21e901a132887a3ba44ef32184ed180c6063f644ef2378cf63659ca5132c452132802a0109b1e1358111132c4ca59384ee114919644c826a))) (q (q (ReplayFast.packedGroup 5 0x5b6857232e8e423d98c45026c28e004969a15a971e144975e57685ce5d185a632e809a06b820248145cf2548932004969a15a85121738d562f786c5173c0125a6856a144975e1b1971e1738cba32d85fe5d145cf0a386965c98206170856a5c781ae08092350a3d7261a5820617080125a6856a144975e20a86c6278973629586ae141971a308828e0a4883220b88a22228ca63378aea31183121388b123e496da5d58aa227d420715e971208180125a6856a0ca830e17346c7004969a15a85125d7972615e971225489325d38d5e0ed89dd1a5c696004969a15a85125d785065c68c225c7895225585b615e97120a488a222989321b1832a0c48fc657696da14b9d3a5158de63578e4a13884e65d546c7004969a15a971e144975e228888a1b14697004969a15a971e144975e228888a1a586c75d18cde32e80125a6856a5c78952255850616d971a22888a606b91d608095da0c396da155852e5144697004969a15a85125d7972634a974e34885ff2f79765173d7465b6971e004969a22888a62228512141975e337971a1558cba14b9361087c8a6222821d169c82a227888a741875115ec57a57680125a685a6144966e014830a0c996da5c797460248a9a17397361c6900237b9d160b7852e1429719173c092004969a144966e014882a742870a142900243c9719169c57a004969a20a975e169830a0c996da5c7974628f8cba74197462a695da02480125a697361c68ace3d39d160b7852e1419719169d71e15e95da59b8052004969a20a81fe0c283265b697460248a9a28f8cba3ad9736742870a817457b00483225a64013004971d15cca9a75a456f2918a9a2b2456b2559f39139c40a0b444e32a98569026c82a026400b00290da56f952d07cc9322228bee7ee401300496da13984e207c456b20c882e2989f21138d7120a5856a588815e138456b052831e57641f3139971200496da0a5856a07c95d915ac4e60a880b20d144e700496da0a5883220b856a5d58ab20c595da015856e19284e62c88a3228d8a6229c8e565d1975e38c8cba3a6820215c44e700496da0c680125b68316576805615b972643f9dd238c8f9a3aa8e9a5d3864a20c88365d184e65cd857a5d78cba34a85fe173971915ec82a38344e700496da15a97560c595da015972643f9dd238d8eba5d3906a139456f5c9867200496da15a97560c595da2ac829620c882e22788a2222856e2c88a322988a7229d97465d78cde5cd875232e871a) (ReplayFast.packedGroup 3 0x1b1c0962a684067f84697107842e69f45ff29ea085173d3925a385ce17f826649145ff30e84c24048c7209985fe497897e39845ff16f9249173c1ae17382666499245173c1ae09997421308f5a49b925e17b9e927bb8fe63e787de3b288ce4ec8f7d0dfc4760df45a71488d4642a42071028205100c402611457b5a2985620f982d100d85632e97c50a3c40a0a340e710080e50b5ca8e28f8cba2b1428f14b82072a882d5026c52e0b54013004969a0ae80125a6856a144975e141971a308971e5c9857a5c4829220a86961b189e25cd8a5608185c2026910a0ca830e5889746)) (ReplayFast.packedGroup 0 0x82f238a01e23288d648a481f0fa8f1e3d646cb63f990234798f5))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,114349),(2,17350652952705),(3,10505161318356519),(4,55399466),(5,114340),(6,45686405),(9,88227),(13,51207311),(15,100012),(17,105667),(19,57750675),(24,8812358572575),(33,32935873173),(38,10351222444547111),(50,78469),(54,20217230544393),(56,25010143807),(57,10351223251427879),(62,8388201365976719),(64,32136337039),(65,54105771),(73,3735818307338051204),(75,17209721459866),(78,54090895),(79,3701240691969551),(80,39910497),(96,12252775786643),(100,8531072653024930),(103,65352339),(111,14664277247129),(113,7507624615810182),(114,7589277871910710809),(116,7189647026187674630),(120,93843),(124,31868692145),(129,20218438509095),(130,188197),(131,40183944),(132,13833189533829),(135,55390856),(136,4006951485453719178),(137,25814925356),(138,8811378329078404),(143,49099411),(144,6838640511356036),(148,6768205708164639),(149,10067617829893134),(152,6886012573481468463),(155,15147331848357),(158,2292234987059063352),(160,39209687077),(162,20075361097253),(163,10351840919839271),(169,14317174956040),(170,39217813541),(171,16447756654218),(172,52784793),(173,59091664),(175,17209723298981),(180,20218436406793),(181,24754744250937),(182,20217228447238),(183,20217230544390),(184,25168269068846),(188,3915962844336166020),(193,15829952974470),(212,114368),(213,10492234943715371),(214,7317582353863300647),(215,28642742920),(216,5372203513187933706),(220,15421669438041),(223,13150429730447),(224,17273598859435),(225,27291900075),(226,16105367230090),(227,16105367754378),(253,8914999500674182),(256,8601235780072044),(259,7444350964144305695),(260,23397736074),(262,4546426507119125),(276,8883535525010068),(278,6849983777411741756),(279,39489129999),(281,1173624208233972661308),(290,32132910735),(302,25953132205),(303,31724494509),(304,30244141100),(306,4548368742997065758),(311,576366584977766626628279428),(312,16455825729186),(313,20218437193225),(314,21043474884114),(315,2292092597885236783),(317,4041640795969715743),(320,16655125669522),(330,32123213455),(332,46485135),(333,25818655807),(334,66450145),(335,66431675),(336,16311526185131),(338,49901219),(339,195449),(340,8880634633927695),(346,108180),(347,24753123380773),(348,20217631886863),(350,4403831274281687125),(351,8316592448919611),(352,17411173080749),(353,27694550671),(355,26222821401),(356,6903811391202546714),(359,4006951489216804523),(360,17144351915694),(361,9059457922320532),(362,33472983702),(371,8776393657975340),(372,4369742692636709),(374,25012240959),(376,7894518477127199),(378,7893819194637855),(383,16317298068616),(384,310085877745176252185081399),(386,3464895261824546335),(389,16455154098312),(404,4042275347587439168),(408,49897537),(411,3912342493732356),(414,34405941313),(417,4402421487757457456),(421,8385296055686671),(424,4548369570315157534),(433,4229353630354959),(434,4620287241299982344),(437,28506688176),(438,28506688132),(439,30654171780),(440,15696547383940),(441,45686409),(442,17688741645454),(451,3138039863450818351687),(456,34016163501),(457,15419375140929),(466,15489718126728),(467,15970888681608),(470,14311925762056),(475,4511848055746174106),(476,8811378329061421),(479,1568980704744424811825213),(480,102041),(481,11689812225722413),(483,2365440418530687476269),(487,24753937369160),(488,3534861210083680886346),(489,813190783305485917192),(490,11759150178277902),(491,22967089926670),(492,26334344288841),(495,8811239142405263),(496,8670639898856598),(498,16383207118022),(499,14321487285390),(500,16383207117966),(501,16383207115918),(502,16383071587470),(519,8315629300941372),(521,15973969125028),(523,17072550654041),(528,11971017158466116),(530,11970670340647444),(532,39220169225),(533,34426156717),(534,15147331848340),(535,127701),(536,16796599290004),(537,45686406),(538,7894104549654047),(539,4088820295309897),(540,4511792034520653),(541,50396236),(542,17343530992225),(543,50682497),(544,33868019756),(545,7588219999861902358),(547,17209454072986),(550,29173310630),(582,27295046827),(583,8177645701632135),(584,6849983638756688443),(585,115353),(586,6039122466071680026),(587,88199),(609,30254925989),(612,66431641),(615,7895069038256704),(616,12393708111573072),(623,17419639826629),(624,21035958691349),(626,17622442815696),(627,30256771280),(628,7894716857499679),(629,34418833616),(630,34418831568),(632,62236869),(635,2238015594116172297),(645,8139638313653380),(658,4566420599288202402),(662,14388847512708),(679,4041992640100859950),(692,48349893192),(693,213845),(694,34425130712),(697,9024343482675401),(698,8777570231616674),(699,8530729728574626),(700,4566420528680223897),(702,26267918565943),(703,34019309239),(717,8425243860378778),(719,17273598334602),(721,17624046330027),(723,32126883471),(725,23381431069204),(736,3465313213546520095),(740,10387031881980974),(741,25168269057070),(742,34426181787),(778,2291437621368742789166),(783,11760318409382447),(786,1182883607760434658351),(787,3736558744915471),(788,29039080084),(797,8918513877615778),(799,22831664241197),(802,20080728492553),(818,6777925769841639991),(819,2292234987869616190),(820,17419512441033),(821,34425137384),(822,17625670871193),(825,64326293),(833,8847113526539938),(844,20493046666767),(845,6903991648841138748),(851,15418160117344),(852,34426185964),(856,25146777261),(858,7893273883738670),(859,17347423303744),(860,13449243308649582),(861,59078292),(862,13449243309431870),(863,13449243307596862),(864,6885977045511994415),(877,4477021452532756),(880,7335878853892539431),(883,65389249),(886,199467),(887,201515),(888,203559),(890,208749),(892,207625),(896,8175923412948644),(897,204565),(899,64334021),(900,196477),(903,5911824787632853529),(904,3102076522762760),(906,201509),(907,213885),(911,15973171958408),(913,67236577),(917,39217809924),(918,6836921314907270),(920,2292234641039718455),(921,13690644608068105),(923,217901),(929,44911236),(930,6767929773030943),(931,55915673),(932,46487172),(933,54075014),(935,2069500231590309035551),(936,4041993185411497503),(937,3753199043803634218),(938,204605),(939,208751),(940,15348110280749),(943,208709),(944,4620001647718856749),(945,57750681),(946,215881),(947,217929),(949,213837),(950,8809312306156698),(951,219981),(952,211791),(954,8776878598490248),(955,217935),(957,34425115319),(959,219989),(960,7444104811786046486),(961,7516303143849202714),(962,31860285611),(963,15419385610265),(964,295536007888346133676176406),(965,7083676930625537058),(966,12814753958238252),(967,8315629300906029),(968,208745),(972,20080728492548),(973,220001),(974,3447165995216348298),(975,199535),(976,215929),(977,16383071558791),(978,2292234984105475128),(981,3717733458185305615),(982,45154860),(984,201581),(986,34418827417),(987,156453),(988,51726997),(989,50684033),(990,45176452),(992,171853),(993,6838367111687812),(994,34418830032),(995,32798240409),(997,17143959761079),(999,30244114476),(1001,8354667072948872),(1002,31328407749),(1003,17139119786120),(1004,8174892483678343),(1005,25549431983),(1006,25550483110),(1008,605636534121101682309176),(1013,23391442057),(1014,605636479971047367548990),(1015,5232362018853),(1020,7893269438823967),(1022,7895888303269919),(1023,30659676804),(1026,310076433066993405409667644),(1027,2003299476452690441),(1028,59078297),(1029,26212336152),(1030,10704928842211884),(1031,30256759449),(1032,8671255282409110),(1033,17625666899609),(1034,34022736557),(1035,4406374609231892),(1036,3507191623460580272700),(1037,23801659436),(1038,54625966),(1040,16449637537418),(1041,26267918594670),(1042,31595798217),(1043,2364718857424806908424),(1044,4511584128113225),(1047,1182883749393692925517),(1050,11407237869474308),(1051,12805624387215),(1052,5782117832741),(1053,8883527584367150),(1054,127681),(1055,3176526907431739439),(1056,83609),(1059,2180467588098120782405),(1060,4530145099213014178),(1061,11971292707461705),(1063,15102904761360461),(1064,2310320030672798288),(1065,8880641364999695),(1067,2208392868297508214415),(1070,23398784646),(1079,2328764791741979333189),(1080,14595423796293),(1081,11970670339856969),(1085,3912760047455759),(1086,7434091262669337),(1088,33470901913),(1089,30115987520),(1090,28362481289),(1092,24607808136),(1101,8883534312603777),(1102,17068653085281),(1118,11980299590700),(1120,27694553231),(1122,3102076522762777),(1125,59081369),(1127,22827235056196),(1129,7259958248484879),(1130,8313696806793753),(1135,17350658479828),(1136,12527377640984),(1140,30244153476),(1151,1847417107871984270872),(1159,17351061132474),(1160,13378874284209709),(1161,7332601490144943),(1171,34425122999),(1174,9776435061256),(1178,12113722505224),(1184,59081389),(1190,7516303142908893722),(1196,21041730053650),(1198,12798888280639),(1199,65631907),(1235,24206461151824),(1236,29175936695),(1237,2309849959598020439684),(1238,31328406153),(1241,211839),(1244,22962928652831),(1245,25952083629),(1246,45162121),(1247,22347263265284),(1248,8319617181244589),(1249,31862131332),(1250,59091657),(1251,2069572220609296896044),(1253,17626202222800),(1254,8530935482505890),(1256,16309646347919),(1269,17065547159577),(1271,3826102562920366110),(1274,8385998717784711),(1275,6849983638754591291),(1287,22962928651278),(1288,8739903875595791),(1290,7259954762759695),(1291,2309849960699147671194),(1298,25952084143),(1299,7894105623395871),(1302,50683967),(1309,62217387),(1310,4617465059608910379),(1311,14592988474964),(1316,15491598750350),(1317,3701240692755983),(1324,576997368096435623181838),(1330,17622442811081),(1347,6777926045398510136),(1350,6904026559683809368),(1362,4229353912158724),(1369,8880231465402952),(1379,31186575021),(1394,31189195400),(1395,31327619716),(1396,17140997254809),(1397,25010198699),(1399,4475465347226697774),(1402,17140733544596),(1403,33476151444),(1405,8319482703208623),(1406,64327877),(1408,55937177),(1409,8178472619974345),(1411,67207853),(1414,2003299475244469769),(1415,16247771650597),(1417,131265),(1420,17626200897197),(1421,4259643996797229732),(1423,7985977137737),(1425,33470893192),(1429,605636461217432907840571),(1431,129729),(1433,30254928020),(1434,64051860),(1436,29583836825),(1439,59091651),(1440,4294230028402379918),(1441,8811378329097365),(1443,65367705),(1447,65372848),(1449,8883534853916820),(1450,2198916836179791387780),(1451,13449243308651070),(1453,26267917517371),(1455,30115180568),(1456,11840168155160),(1457,20218436406790),(1458,64078549),(1459,17337741771288),(1460,59091573),(1461,8914727983723652),(1463,2292234983700726331),(1464,59091656),(1465,57780890),(1467,57780923),(1468,109243),(1470,28640883332),(1471,103065),(1472,25144678020),(1473,57767577),(1477,12806293366930),(1480,7085755747341444),(1484,13483184410630670),(1486,605636407630808374082574),(1492,12531010440324),(1494,3898583485611839620),(1496,16800081865892),(1498,64828052),(1501,17626198805124),(1504,28360124552),(1505,13219143909434),(1506,31998186126),(1507,4403021346264126598),(1508,4403832713893959722),(1510,23667756168),(1511,4257390680574286350),(1512,17205419663021),(1513,17343117850688),(1515,48470706692),(1517,4403828452479785005),(1519,4257602202076471341),(1520,7753916700240006),(1523,50691245),(1525,66431689),(1526,31184734341),(1528,15968063545003),(1536,83604),(1542,64072357),(1543,7516516383606217261),(1544,32806906516),(1545,31455795371),(1546,14663329329796),(1549,25953922713),(1552,8917963847602824),(1554,605636534014242895994942),(1555,605636479971047367547454),(1556,43324548),(1558,84618),(1576,8176541885345924),(1580,1921998196476869644842),(1590,17137233380505),(1592,34425138377),(1608,66437839),(1609,33468265108),(1619,13219823956631),(1625,4620003846742122541),(1627,6849983639559897645),(1630,8175373657131144),(1643,188199),(1665,3428939870628241453),(1667,8174891812573229),(1679,8316592178887725),(1685,17626198806725),(1704,2338043055667441916580),(1707,4617890172271352362),(1726,15902169204872),(1737,50691247),(1761,14588955633694),(1772,9023439901847597),(1787,9023997977327673),(1803,3527874299609292766238),(1808,20079520532996),(1809,67238613),(1810,17209723298955),(1812,33344815224),(1814,17006655017625),(1815,12885122159762475),(1816,12815647311419435),(1817,16383070510219),(1818,17418838718651),(1819,566856016033880803338175642),(1820,65389276),(1822,9766233465353),(1823,16104159270543),(1824,4403828865601927213),(1825,8883536732972180),(1827,13353362459780),(1828,14176625635343),(1829,1211226897444379904532642),(1830,8883537143519956),(1831,20080191621636),(1832,2125489689979423114394),(1834,46750356),(1835,2292234983697579068),(1837,13449243308358715),(1838,8883537141147827),(1839,27029222036),(1840,64047237),(1841,64051845),(1842,87717),(1843,62223531),(1845,156455),(1846,27295045803),(1847,203557),(1848,8881056099123796),(1849,34426189036),(1850,2327753874707665158168),(1852,32808995476),(1853,8177095005516424),(1854,201523),(1855,25550483114),(1856,8354875116201114),(1857,55675557),(1858,28506688165),(1859,52529829),(1860,8777776389260450),(1861,199463),(1862,1196810279327674068981914),(1863,34425131207),(1864,30657317508),(1866,4241209726855632538),(1867,4293623424367744527),(1868,34426185915),(1869,4617890167421950501),(1871,25682597543),(1873,2310249386641485844),(1874,34425133797),(1875,8777913827689634),(1876,20493313791503),(1877,7613112775422614),(1878,2051559161722549393579),(1879,34426181819),(1880,52769430),(1881,34425137305),(1882,20217229233679),(1883,8388202044415114),(1884,34425127632),(1885,24997577274),(1886,78472),(1887,19661703626254),(1888,25953136304),(1889,66437848),(1890,39219120644),(1891,8178604278111396),(1892,27694540431),(1893,16386830994574),(1894,66401428),(1895,8178677569393288),(1896,8918855859147930),(1898,151333),(1899,17625667169945),(1900,8178677567555720),(1901,66401433),(1902,57750549),(1903,34418833609),(1904,64072345),(1905,34426189044),(1906,33484826825),(1908,39203129860),(1909,4618591518413066812),(1910,18973426985476),(1911,23125328428),(1912,66418324),(1913,66418329),(1914,45159561),(1916,1921997983236976035849),(1917,27686407301),(1918,55932569),(1919,32132914319),(1920,56716953),(1921,59076249),(1922,27694538377),(1923,30256766657),(1925,55930521),(1926,66437833),(1927,17622442811593),(1929,26749511816),(1930,11979542804607061),(1931,34418833624),(1933,17626208778349),(1935,26268053304887),(1936,8918308121838754),(1937,39222266389),(1938,8918925657080994),(1940,6795940444041689148),(1941,14868009003144),(1942,195413),(1943,195405),(1944,17347412820601),(1945,4548369567645762094),(1948,115401),(1950,67224265),(1951,57767572),(1952,59093200),(1953,32935873156),(1954,8883537140631764),(1955,157513921144741622433232223254),(1956,13449243309407287),(1957,26267918594622),(1958,8883537143515285),(1959,4510276845343252),(1960,67224217),(1964,33479309520),(1965,65389264),(1966,28506688137),(1967,8812267649719962),(1968,4620001234596689965),(1969,13449173777284155),(1970,26888712329),(1972,13483184410629134),(1973,31595798214),(1974,2236207380934359090338),(1975,8811378329081988),(1976,65352342),(1977,9024341595752584),(1978,13449243309436014),(1979,59089049),(1980,13764333998724),(1981,13770376155782),(1982,16386434632887),(1984,7588254770841028616),(1985,45162116),(1986,127713),(1987,59871429),(1988,34425111193),(1989,8811378329082005),(1990,25953914533),(1993,6597182617747481127),(1994,17131724417160),(1995,59877573),(1996,3898583485611870856),(2000,67236596),(2001,34425138392),(2002,34425138329),(2003,67238629),(2005,32939020485),(2006,55677125),(2008,16383207118025),(2009,8706511870202504),(2010,29584632453),(2012,55939225),(2013,6003093669052716058),(2014,12118159069319),(2017,3753896878814827068),(2018,16384415342282),(2020,4041356159225977887),(2021,14662931930265),(2023,3842321375841801),(2024,27689557638),(2025,13767006265900),(2026,31452649643),(2028,17622441763019),(2029,9023172426686639),(2031,34426180325),(2032,34426188520),(2033,3500820990655270020),(2036,67238649),(2037,17622442811591),(2038,4620075390449327758),(2039,65910932),(2041,34418833615),(2042,10488935200347663),(2043,2256062974621686345),(2044,17347405463577),(2046,8776879538801800),(2047,33344794744),(2048,15417622195808),(2049,24467534455),(2050,6147422235541944380),(2051,30113607738),(2052,15417630310454),(2053,34019284100),(2054,13449173369910831),(2056,605636407631978352910398),(2057,9023585683083952),(2058,1921998404075052634672),(2059,30104681568),(2060,16240626391589),(2062,17139119787144),(2063,17341768331895),(2064,34019286660),(2065,17337741787678),(2066,17342312544314),(2067,26883461766),(2069,33069121),(2070,10463783487561),(2072,20426564120),(2073,17349985290412),(2074,15969947823752),(2075,605636407174237379394619),(2076,31862131337),(2078,3701381896620548),(2079,27694538374),(2080,6849983638758520891),(2083,31863707274),(2084,4229353629568518),(2085,17625667154580),(2086,8671741968485551),(2087,29712021162),(2088,17623244955823),(2090,15971561345672),(2091,9023448244117647),(2092,2365442817678651777167),(2094,67224277),(2095,6836921314120841),(2096,9293624854711300),(2097,9293629689696774),(2098,32123738283),(2099,61182149),(2100,2208609392785905769614),(2101,8388201365970570),(2102,61180553),(2103,31455796395),(2105,30239173780),(2106,6886012574018337839),(2107,67224272),(2108,67224145),(2109,28103232137),(2112,57750661),(2114,31998186697),(2115,32941099674),(2116,15416273426457),(2117,27686409353),(2118,11840176543774),(2119,15416288133164),(2122,4620463863532455074),(2127,30119664713)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26193,get4 s26193 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26193 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e803e3a38b7a3409d3225985ae30c81067908ae27ed4e8f1318af65f84aff0ec9a3a01f97010d5c98e08e980a6049d0215d859e0d58a7a2de917e74c43576b99b460fb9a3a43984c23448b7a29d9bd20a08e263769fea0d5459f11d847a16788127f649076408112052867b03a999d123c98e602981212386d619e86aa3a3822620489ca22489067b595c62bf8b7a2bd8a7a305a0ca4394aff3b0852a304490708e980a6049d5a3b090e61909d0229e8afe2de467b1b5848e19e46d72639dbe1b5960e241448f13694a50d5d99e0d5848e2c79c01241dea2263a0ba78b9f5a24193de6f44e9f1b585a13a3c13a3d5999d215d1fe45646d779e920919edb4612b84aa45e45a31688251176c5726a045a31688ff231785da5c49f427d293627dc86d66f4867a3a845a33fc8c5e16885da6d1930a4b8933e12b9262215933a2608e8e39892ae18c93cd3a3cc3a7d09dc21a845a31769b463fc8c5e3a7941a3a385a27d24e8f5c784aa3a3541b4a284aa4b84ff317686a93a3d41a0189431176c4c61368e9e1758c5e08e980a6048e8e3fc85da714970a4b8933e4ca9cae4ce899a3409de258c9f153fcc4da1908e9d3a8d4fe54786c253a45eb17a8ea13a7dbbe5d08ff23a795355d0cff24b8573f0579b455cecc6e74857370549b455ccc392044572f7759bf1481c1e20124253589825147fd1fe481572745787fe4564f575c9811a3d557274b6812249e572355e806256d571f53f806254b425309494a72639ea279ca0ba71c9f5a6f4920a4f7d71e4f7520b82e9f5a6f49ea209982725bd42535298252176d20a317425317682524b854a75c494a64b884c619e425318e82526ef571f09697194f6d30e4f6932d5c6d1e201891f15c5c3166a05713714970b01897095c3c06a7b7570b09994fd5bdd15e45986c245656db09691e15afc15266756bb2469d29529c63e21a9bbd402cc8633b90094f7d3de4b5549b52694a231094a55aac39271a8d5e2cf8f1d408c06a6284a03280a065328cca2408569f1869e9150ac11a50a569b02d99195a5ccee33c94dd59dc60e545566f36f960d593cb861fa81225ce564b20482b5590c4d65a74ff33fc94564cf562f2dd9c69588cb1e0248aa210882da66b8b8d582ccba6cd55e33708e51417c1920bb84951f9c7e641755db2a89f25428d0da5aa4da336890a13d2c8d23d255cf0159c9d41ac05a41a504b02095cd250c80e41241032508101571c23a746535701797ad22cc8b24d55497291949503ec95e03e47e31f89fed570c55e159914d22dcca222d4c9f5c8875522dc8b63279ed956fc796508c43a43d47b3508928e048931d098cb861ec82611ebcb861eb48c336794dd1edc7b6230529b1ad86ba4a655a36e69ab610b9981218cc7223e9f0e218559f3678daa4d245db18e85da6ef556f7449f41532d4ca7388d92567555336c9fd1550c5f6545cb861eca0e9532dce256854ab837881d524c7ce01147a723387e21e9548f2dd902a1349aa1509d426146548b1a29b89521cd924ce547b753a129515c5f617e92890b1c5f60b1545317b85fa4ab53632c19c5949cc4d24d8523348c8d92367948548cd48e36a94893a2d23e36a92310b1c64a17b8e8a49c41b706d82c6148544f52494c9509de2a14553e383a8f923f8484b80288494f6c6c24be53d327e8af676353cf6ef865e6e853c765c9d2e6a453b3344872213053a72e187ea5cc90454e4d59a36695a11ebc1221eb45a716983e94d8cb060ae9d8d43bd0ee71a5353256895e16b4e9b1898e99336cc9a336520b2c19dad43ad20a43a8d96548530729b8a8233752a751d90e54a6c7da011520b36790e943bc50a0fa50eb54a8dae56a49c74c189c609a956d271d306096920a7a892a64a689c6096920a43b90ea06ba0e607697c14a9c25a48281ae474dd7a01a91d14a6c25a7bb9209167c106167426f743826d292ca4a35452036ad841e66051d747e9cea47b51b3738951d43fd0fe36b8d9e51050ff50e8d9a50c50f352a949e36594a124fc93e16d4ea73a990fe0e890f143fd0fe68a517f340850a16d514362f83a262a511b22488962ae51176b78416655510f064849143fcea60e69a0943cdad20e59b31439daae439947a6d150e774d839a68550db1ad86ba1f280453c7cf1e43690e60e683b667c50e768483aa67650db3c7a0320ee97bd42adcce2cf8d59400d44e4ab92c2181933d3f1c7ca14ac52a2eb83861f34f9b25e90e53d9cf666869ab60e59b193d9cf666a383ae6774f670e8839a67f41932eb8046064486b3d9886a4a2860e4cf4f9326992993dfcae279244071019a5d3d9c86a4b04ebb27e9e893adc21607597153a6d3520779d563ee4e83145971609380325d44e0b7859f9537bcc424144de782f820d32bc97e33b8d921598c863109e525434c5f5af8c5e09d825a4b84c5f09c96bd311dac26b18cb26ae4acf2669c6928fcc767929dc528dc8a22cd9d4d27dc8127ad49df03f8135238c8fa23048477e289cd) (ReplayFast.packedGroup 6 0x3de806a62283b263d400300082ae05499490abc00268c8b160de988a0e4805a207828a6758aa2102842a11d9a22359901a2e38eae39f40030e4805a0de80020ab8c090b8c15266442af41282ae0b8835a6649bca105c45e76a82810d6c40a2a8904a29485a20a0815266142e369b99520a0841638a8e761a484b10abd04a0c798ea61b82821058e2a39d84b21a298dd000c392016837a207800263d82ae69e840a10a84766ee8d664068e7a39c9cde3788f3e5b182e20d6442b03c8fd5000ca520e4805a0de881e302904a0a2877a0fb847610a8aa216882823cc9bb6000901a73596c5168cb163898e3a38a8f3e37a8e76168442b69b842a69a477b412839220780f22a582821de8e3a37a8a912a5cfd663a477b2948b160e482821de8e2638e8e2a7458f3e37a8e762d78d1e2a58aa2102820612c8e622e34a9720780f23f5989d241c9066cc4a932948f19290c70a1b741670599bd927ac7766cb490705399711e5c16605299891b5c172062467b6fd83b268d437b0de82ce02c833119bcaa22e482d1176c29a3418b3d168cb5e2e38d9212c459f051997115bc1fe776444f7929ce510ac2823db9019104db3a6cf9b422c58d1e2d7437b0de815e698437b0de814605799710dec05a0abc81e0a2c0f211b8411094c44e2ce817508dc06619b420b1c7961905dc3ca7ea413f2a08191016c252016813e0f8817601a811203a8e926b9820a2f09be26679c021e58b1e10b90f65c5420b2fc813f05d820a0f9832a6fc830e6a09b4601a89ba3a181126b980ea0fc999e15c8e523ab813e0569be104fc32a6fca0f62ef9bd27008a42717813e1e4a13d082c1760829be26d1806a08d811203a859d08dc1760829be268e9b4601a83920f5810a6b982366fc82ae1c2828a6f486b22788a763ff837a10a9a810dec3f20de442b0a580a272381c6093437b2918a9a15b8f4e3d49d1638a82da0d6c00271042af81c9bd21c4828908dc3d66b983928369bd208d8bb6700428b2008fdd08dc28a3899d16376800e08d420b68e9b4601a89ba0ab8f7a08242af26e83d6082dae60ab8be26fc8a46082870a1ce879e6f48f5238a8289082c3fe2f89bf2206a0721e49bd2717820a0a2417705d83576f8816264041772fc817601f83e62419b4505dd9026d1837a6409a3a0158be26fc8a4605d870a3958a4638e8f221e782af2ef9c0105dda3a29199026d18bbe700848e6f49dd61e78f4e3d49d1638a82820528392439999e4e884e66a0405b094805a05d832268e9bfe01a8e926b983a60ab835a01a8e926b983a629483563d48e2a0aa435b6f884d27e942af01a8e926b983a62c68bfe6fc8bda7008a8e01a8e926b983161349a820448c4e19e4177016825205d89ba0ab832a30642af6d1806a3a18ec20ab870a1d0835a5af42af01a8e866b99b466ff881a168999e0ca8d326fc8e5e378830e17641776ff9b4668e805a09482ae05d8429167c15a667442b6d1816a6f841771c283b2294980660387de1ce87426f49bf2019828241c8e3238e88ca4d38e0637a8f223c98f2e2b28ad23d089ea2a48a962d78f0240b950e07b817606242af6ff9b4668e83b20ab9be2306a0da6f487762018fdd0abc9ba2069bfe6d19a3a1e482ae82c973666742af0eca0da2f29bd270082822c58e263cf95da08dc31e6a0405b0ab805a6409bfe0c99bf20f6807e3a481126b980ea667830a6a0841e7e79bd22a1807e3ff811208d8f72093405b0ab825201f805a0e48f7a3b0405b6d1990226e805a0de9b46640859e1c2842a0d6dbfe6fc8a3a6d1807e03a81120f39ae62c6835a6a0848a302435b0fc8a9a2b28f220d6459f6d1859e640405b6d199026ff837a6d189ba64086d61c2904a6f4805a2f29c022d080921398e4e37c8afd1b5c81a2f287927008b161b58b430c49a811b5c4e666b95d90abd90209482ae5cf459f206a0ae10ac14a667437b0599be10abdbfe68e842a0e99ae603c83920ab9c0229499020de870a1679be23a4807a02099d26f48bfe6fc93561e7459f0e99ae60e487de167814e667459f03c82ae71f844a2d09f62460437b6ff8a520de9be23a4807a02099d26f493561b5437b03c82ae0de9bd20208e910dec37a6ff87de41a8ebe3018df63a48b6201e99d110ada3a29499021679be23228e9e3898e3a41280823cf8dea3c89bf23a49ae610a870a3a3442b2c69be226e9e862069c062f687927189c0225d8d1a2a3879e7178ac62e288da10a8caa3f64e9f6f49be229499020a08e3a3c886d53a3c79e2f69c012d8c31a6a09ba2024a0c52bfc27602e46d72ff8bda6fc9c021c6879d167da3a1b59bd20208a526408c8a38e8dea2008e921678b611b5da3a2949902015937e41a45a30caa0ad167cb1a6b9448f29d9f0d0dec71e1c59bf28339bd10d5c70a0cb83166fc856e6a04253168898e094823a602981212384c61aa86d63a782260de8ec24399d020d5807e29e96d62de437b1319b461aa82262bf9bfe604980a263859e0de829a)) (q (ReplayFast.packedGroup 6 0x43d9a6d21ec26e1b094c9207c87a206890e207875121ec7da207de2631747a77538aba1bd86fe206469316c8c0605d83ca24b8e9201a800a02086920cf869728383067b9924e206889276546930f2892e219466b03fa0d511cc47269f9a5e10b995116ccb06023447311c8696108999511cdade10e99550b6da260e99acd08adad20e99a29023c4da002406767583a669740030b6808e08a805a0198001113c71a52540672628d5a2619b367868d020199ea219a406701986910b6c08e2639c72023898e1138c1a205822a6cd9b3a000805a16c80667439b2e82e84726d0977a5df82d911cccb2347887a437957d0b6c07e04f82ba30b9edd019c3ee7a89b3a28e881e680847211fa0ba7d69a6265c9b2e2a6809652580660b6871a39098be38a9eca0e49c4116cc81220585b21e9487b32c8d1e55845b36cea0ba2d3997216c9b4246f8eba2ec47a76ce881e6808b3a82e9f5a2ec9b2e3ae9b4232c8d1e16c89ee1e5d57e55895a61e99595113c002261808f023805a000844e2eb80462e887960ab408f016800208a844e27a808d1a2d566556408f21e848a6ce9b3628e8c1a329868a0239dfe288408f3299b361c28ad23d78df23bd8ab20c3830662f9b1a7d09ee60238ce683199c11a2db3a6cd8a3a3068ca682c9972288830e1a24a2365c9a6241f809682449eb2c1844d21ec81e21e8472698847e65c809611e83ee6ce9a022948b3a32987962ea8bae0118a4a8249b361a98bca2c09b320ffa0ce27a487b2c183f11a2c14662f43f30fc8ef62a545b332c8d1e50f8122565444f000805a16c86aa2eb80462ea87960028d521139fbe2a08c1a20784721a2833916cc6aa016800216c80091e5c2920a6881d1a4c81e2ce94a908ac002016822a2668d5a33e8d5216c869204fc29204f469316c8bae0118baa2668d5a2cc8d52207829a31d468b20680d2317466b3548a820a4899a3568cfa0ae803e7b2844e424861516ccd522668d5a2cc9d5e52a8b9a288451f43f95dd101cd0e4878c3614742af2ea956d09bca9e1b091b108ac6aa08a800201684060ab8c1a2c0805a75c83fe29b9f0e09b86920ded1b22a787fe7e142af00082ae2eb80462e88baa016822a101829255b42af000805a08a840601f848a16c8816203890e0ae8f5a044837a0ab80ee2b68bb227f8b360928ffe72f8c5d16cc22a7c2805a000822a2068ba62e783fa10182927449d6631743fb21e913244a8d920fe448b0f3a0c9101c48a101881e11c8bca0cd4407101848b2c18c19101c81e2ce8406638880e2ab8bb1101cbca0fc43fb21e90c50fcca4e76b8a950b9c2e665583f2654437b5fc839e5ca422b1aa82290b9c3fa10142af5fa839e004422b1e5805a002898e76f80022cf8c1a204822a0029ea22639dbe16c8b3e16882ae1a283410abc30e0b984860ab837a19a8cbe54e94a254f946a2d08606639422b016800a82e9ea2000868a01f800a26389b21228956258822916cc00a2639dbe732a0ba7a8823a2cf8c1a20480461a28b5e2ea82920d0848616c82c23414b5f08e800a26384892d3c2ba460468b0ae9ec9122c00a26c83422ac848a2ec837a2cd91be1a29bee5fa97fe34795392cfc9860024a932d38b3a246a0d11e5c05a00086aa2a4415b1e581592a5c3362ac9d8d2a4c00a2639dbe7a88986293d0220d149872f2a0ed0a1dd7a31740030a180010ffca962a442872c18c09000c6aa00083fe0168c122cf881620480467a89b1a3028a6e6ce82922b8832a0c4844e62f9b3e6988aa20a180927439b2e29386ae2c5807e3a19a9258884220b68e423d88f163078b427188392261811232080ea6d0849632d943d2d0cd9236294ee02d91f12cfcc0a29b82922b8800a1138b1b44e91324318d9a4484aff00280592a7d56653a4a972a5957a36495752a5cdaa36795812a4d5065428d8e53f426f23e899609b48d7235918919ac66a52243ff30283fe0ca8001288c512766477b2c595bd0ffc3fe000805a0d08a6e168929a0a48ae2113807e3a18c124128b062c285a20de868a0d684961de88121aa94024ff93fa50394121f88986501477b2c186aa799474341d943a30a943519ec0ea61445a303a985910ad7fe5f4883e59e400f376800d0bec2fa48144172a794110ffc3fe000441305792590ffc312302437b71e98dd0d6d1160ff83fa66542af63c814a663415b61b815a63b4003016837a00098be0ab839201a8f7a20742af304837a00098be6cf9a020ab9972302904a0c79b2e1059a610abc37a00098be027805a01a9b3a6cf9a022948b162969b2e0a08e3a37a84122d78d12000837a62f805a01a809e2078a5a6cb86ae6809b3a2949b3e2c58c0a0a287422999a627bc8b0637096fa3078c81000cc1200082ae05499950abc37a00098fa027805a20780f201a867a68d829a302904a1d09bce7bc8b06019828207a9ea26e686aa38c8e2a1a28e0639d84b20fb82ae288804a396817206299cd0abc38e7578009000c05a0de881e0008f5a) (ReplayFast.packedGroup 6 0x1ddc4122f0800110bd55203e805a0009476104831a2f0830a136851e2618ad210b95a2291805632f87762a295491ddc0022dd803e2d98b6e016829628f40fb13180f90bfc2fe24145ab2dda0163d680f603b8eb21dd9da103ec5aa03e84871aa800911aca7a0f98b7903ec05a0bb85aa0a58002104830e2db8b763d680fa1a78b1a7909e4a20c806a2078eb211c40fb2dd8f5a2db8296121846a4a68eb21dd80f916aca62016829600084120c39d4a74786aa21e929a305868a22f9d4e765881a16a8c5d1a2df4a1a2487b33582ea0a58bbe10c9c967d298e2813426f21e826d298c05a000831a0c78be20564a532838b7910bda36652842e6784a4b6f3998610b9acd28dd4760d6490718e849921dc7ea2009511218c3d620747a76009d110abdbd663b871a6f0405b0ab80020168bc21aa42af00082ae0f988610abc2ae4de80020168bc22ed83410abc0020168bc21e982ae21d84150abc7a6016800200288620a48b222ef84320ab47a71e980020168bb62f09fc2147887751d82e51e9c862000805a2ef84322ea87a60004863000805a2ed8bc20cd444f36390cd10cc6b61ae949103ede4a266970d016c0fa73280590f4c44e21d8d9a367957103ec3d203e83350f4c0020168b2e0dec4c605d40fb01680020de8be24368b2e29883d22de829a03e437b000805a0de8b462c18432000800a2dd805a207c0f277a44330cc837b2f98001016c05a0de83221aa84310dec432591837910cc05a218890610c800228d8072207486310c88620d04a370b9849610549070de88627f048e301f881d218cb060de443301680020c888622fc84c610c8415218c37a01683267f0481f0f99f050dec37a20786a91e9ca7a0a48b6628f437b000805a002881e0de807e81044732669edd0dec2e6125851d016c05a1aa805a11c87a601680022dd8b6e0de8f5a009892e00f801e03a8eb21dd899a7b782e63508afe792851e2bc833a3258cd203547a701686aa016849603a837a11cc00a2c183350dec05a0008b662dd8b6e805802600f806a0ce80fb2b88a3d016c81e11c80ea0008bf22f984c613484da21880fa1e9837a0ff81122cf808201a89963eb805a09b887a1c79bc5218c0ea105801a805481f11c80ea13480022fc84c6136851e0de816277a80591e9e01601e9d9911cc4c61368472147847255484151ddd6b25de8396004443310c83791a5c3ce575435b0d693c51a3caaa2ad90261a2d8e2293415b056890662f46370029ffa09b459f76b90260c1441349a841216745b328e809632f843a82442e70b9907d113d50a53f8d9654044330588059109d0fa5ee441f6ad9b960e99a190deda726b484226f742f7747a03909bc68a2a7405b62b88e263e400300084da01640670199bc61c798e9019c7121c598f1016c066000830a016806600083da01f82f609484322f38bda0c884c604480ea0029f427478a82144a03a2189d0e0ff84160de868e4809a65019c002136805a00082f610c8bce09484d21318f5a24b80660c58ab20c1800a4938ef623e826d0b6ca526f940671348f5a09480662f6822a009892e00f84c610c8bce00283fe105844e01a81127238cd603a85b2109841e5879ada1dd82da57e8a7e6388ffe28d444f105800a3d6822a11380ea46081121f1807a020a03a207444f01985b2107814e62b44332e68d52266a10e136843110fd88a63d83a662b44332668d5a2cc8d52134803e00984322ac8c7510cc4d213182522668d5a2cc8b9a1a58f5a009803e7578d5210c851e3189d4e7d28c5d10cc06616c843218f8aad109d9e2675841e65242f7000805a11382f6136832630183da0c284c61e942f700084da0bd422b08a9bd90bdc44e2668d5a33f9d5e3548b9a000805a13484c60e0803e0098afe30187a631984d23d6802600f84c626682f61a585b10bdc51e1098aae18d82f631d442710f84266b747a7009803e2668d5a757838233f8b9a2cf851e29287a63258aba1bf91812cfc4721a5c0ea1a54aff7ef8f7d1e9cd52318929a11c87a6426908a36790852b4dbea6b5842e6634aaf6b29a220e99bb91e9c7a629249eb53291b1113c002136844e01f80020f6811203a8e92016830a13189e9113c002131844d019c06669e4a5368b83a66b5426f7d6826d113c002136844d27bd0a64a44697840811116cca22664444f016800216c89ee24b802600f8f5a1138afe294841611c86962438ef62b683051a5c41611c9f420c58c0657e869609b88fa31a9d4e3384a5316c8c063d680ea4608112203807a01a8082207d5ee09bc3fe2079be663d9bca1c6826e1a2d5661a28d92557481f0b68b5a2074a2365283a665549ef134800127ac472105498762b98fa10b986d105c41635a94363679445238c422627481f21e86891a4c82a238444f016800213685b23018e92020806a01e83ca1a483ee11284422079be668c98f66f299921139a79207c3fe0028f5a2d48b5a207893604195ea5e283fe20687921a2887a6619bce))) (q (q (ReplayFast.packedGroup 6 0x53794c24fc94b6531969654540370ae81ae2e2400759b928200180360729342419933a41898da81141cb00d8006072933637284b9072c4d63dd964225d81ca00d80064d1930e33b88027ff9e1660d81ae75e8c524cb85d602c88c6244934e3f692fa4f69f023cb44bb07284d63268b060ae86890bec54a043810a12e82fa15644bb0438f8500dc25a590826a00181ca447912248a81e206b810a379400721f81ca4dd800635a84d61a69d8217580367858dda09a93124d292922d392c900dcca609d8dc1001c1ca4dd8ca6001803613586aa7608dea21a8d823219e963f88fe62b58f4212e8c9223b825a4bd928a4c28a36425810e2ed931a4ca86de26581c2608885a0938c3a224895e33186ea2af86e657244bb07280364dd84d6760886a3298dea7a58fe22b5800678584ba4bd930a425932912ec03632981ca1359d82360937621a8dea7a58fe27858fea3bb8cee26a86aa0018742018822e55189c62bf87ae75e87821d7956a0428fd61ba403700181ca4dd89765f385d6189803678584cd00dc976237826a00d8cee3218fda079c80220192f100dd3324c08dee4c54007072937632997ce175862613586aa00d84ba37a82b2324825a415928a4c289822d880062ed931a20386f225088b613d899607087c207997c113dcca61a88cce2d2938112ec1ca5f386264dd897612e84cf09a827645791764528b4e45444bb0ac81c9114c61a59341cb4a096422e4845279884ce114a01213384ba13d85624cf933a07285d65f341cb7a58fe607081c9158c25a13dcc62133c87e09d84ba1148c6a25d826a45d8cee5bc860245444bb21f8b92133845280484ce1148c9213d85620968caa12e900113dc56213d825a32a4c631148c91133c4ce2e4c4527ff44cf09d845231a91c220b8c62135945a25d8cee8188fd9114c10e4208452265967260a445313381ae1a686aa0ae84522e445a709a93490e3d6ba0e344530ae85a61148e01388d86660e883e5a4491f3108ccd031c0c624746b71bf9c6500dc6b61ae804600d86e9386c52205f85192b9cc962438ae513dc4f6186861e4a244f713d933d37dcc86310951a7a54deb5c8933d376c97225b89c5370d23e48d91da48b92163218d962378cf63704b032c0a025370c97261346032379176457914e47088021804d8353392c201894bd35ad33a0189575359cd6609d9ff1359cc6a48b4d3709a92c934ccb526fc4d1f2d49b81346cd2664b427b2348279342c0624684ce73218d8a7514a532949239334c9025d64cab4cd933e4ce8f4a4ca4c9348a916a018920d1d0d4321d09f91322d33a55d806256c4c6b09a9171318c26a45d4c4f09a931530ac4f21898fba7c694250a7c29e0a4851928bc29e282829228b8c821464c1f323861a3604c133639471113c44e4354bb727f82ca2dc96352e8dbee6e84b934f496a5296c07629647231c8948d167cd8a167458728e879d115c4561614b8b79f8e812dbcc523ad44df4a684dd2d8c1224e94b5f3429ebd0bdcb0e0bd40030009b452d4cd86000426332182611e6c26649841cf23381ce323882226a879a7a347f71fd94f92d3c80213b4ab32ac8c15221c7de1fd88067b5954d183c5e6183479b073882208b88ce1bb88863c48e1a1e69d7d2d1c27609f91f52d0c26a4924b3f6719b6220f9b752ccc26a4ad4b1b09c922d2bfc82225f8f052bcc80620094e115bc7ea15b4ad309692d51eac272456456f31f8f821ea4053014856d2adc8ce3884aaf30e8f992a7c81283b49072418fd12a2cc9a077855529eca7a48e8da648f4a7b3668d9248d454f310897e543854e820468f25f868d292ca4a48d4a6309792111c3cd362be405b208897e0168c4216783fa40281ee3ef8fd23c08efe1c34a5345d80624864a4b45c80624854a3733d9675183c612183927914cc53254f459333d859127ed6da4b549875b49165241cede1e148e3099915d22fc272454487b0999151212d2227978c7d1ddc2664be46a737183f11a7c27245c468f26089c518dc27245845ab09c9165167c8d2310897e21245334bb806254244875c69155120c27245d443309c96cd0fec97e40c43f309c826645b408f02387d50abd4ee1ff9501023c7d22248936273405b25f8c422348fc1000c08e0008532016426f09b83fd019c0660ab4003016800202380fb02a8865000c08e016829600084820bb80fa0c7830e1a7806a03a83f280580090fcc68a8058c920fe939a04440fb01682ee03e83f2002805a0a580022db8b662c68a3d0fcc3f22c183450fcc08e238800103ec05a02384821a9408f016808e0c5843203e83f216786aa799835a51d80010fcc432121805a023831e03e830e0fc4433016808e0c5859e03e800210c86aa28d851d10cc0022db808e016830e0a58ab22ef84327928b76207806a16a459f016808e02880fa0c7859e0c3868e2938ef60c1442f27e8a51023c42e104808e10484da0008bf2016831a747877610b80fa105863651d8fa62618ad21c68a49) (ReplayFast.packedGroup 6 0x89c2fa0894007001822510bc39210b4e7b0e49f052edcbb6089492f0e4892d11cc39211c481f0e4881d176c3921764e7758b8225398dcaa0894e5b58c822538ad27208947231c8822506dc1b60894e1f43b822514ac39214a4e030e48fc537bd66a0894de70e495d5376c39241b437f0e4837d28aca2a0894dcf0e491810e1c3920e140270e4802512fc4be0894d633588225370d02a0894da34448225341d58e0894cab0e4942d150c3921504c930e48f79137c4de08945831608225320d79a089496f25b822531dc3927b24c6b0e49cd9318dcc608943e70f982250f7c3de08943cf0f382250f6c3da08943e30f882250f5c3d6089410f04382250f1c3c608943cb0f282250dbc36e089436b0da82250aec2ba0894b6b2da8225134c4d20894b7b0e48b790e2c3920e24b732dc82250b2c2ca08942230e4822112dc4b608943670d982251e2c75e2569e361e24c2b2d49ba100addc2580802a57e4b930048b920e683965ac4b935de83a25a84b8b566826a4cb4b836e58cba6f94b770ea9a952dbcb762db9b712ddc39a0ed9afd189c6262dd83aa720960a6c64b776a99a8e32e9a9d2dbc3aa6a7400f745800d2d3cb526ff4b4309296852bfdbda68a83b26cc459308b859106fcb3a216402b00a81bd0bec02a0be412700a81251e9c02a1e945db00a85d92bbc02a51e4aeb00a956d28fc02a28f4a3300a9d4d28ac02a4e64a0700a9e41274c02a31d497f00a978d22cc02a22c497700a9c6d0bcc02a0bc41c700a81c50fdc02a0fd496f00a97c1247c02a2ba424300a824123bc02a2bb48cf00a9e49232c02a74448b700a8e59220c02a723487f00a8d0521ac02a728485b00a8a31012c02a01247af25f891d1e6c39a5e446276dc86266c847271c99a520e89afd1c9c3ba0ea99ed1aec39a62046b34ca806256644cf00184ce089468b1658699182c60e18292ed180c916337458f80385c2359454b2dd82250fac3ea3c782250e0cd024af410b0428225044d7a2089404700a829a7f1403f340838100ac03e00a86b2580967e044402b011802a20490da2eb903900ac54a00a80461ae803e44d858e18090d243290be42d8c4241490b28428dd62df86891b7c5f67a5468b163802a152803e44d8a2a2818c8201186b2709868a70c8da220390e11a2c802163c02a152803e44d858d189ccba6dd454b189992201141130448549163c02a44889d2416402b163802a00f9016401458f00f827216346571c4990d152cf0e401411309f8725010c3ba685403f001803d00dc54a3b09aaa0ea9b7900ac04626d95d200a804204486262638035189c04200a81120019106180c26609f905917cc6822d4445311492764fd85fa4f9445311485f22e044534b385f64ad4227089845209a926d173dd063838521158c9965b942271148276114826a08944c32379655089d14608985621148f5a7859dfa09a92464929e3e3fb8f3649584523d6897220089a2237885e49942b372b86723d242270ac822609f84510acc4c218085ce49484520aca119180c45209a86563c9936618086263d6868a2209e925a785d66c992411a2c23a1149db684646573d684524d3865611446271898602114896e2328c8e3d6860681b8657200826a49546272d08451180c45209a9245173c45209d85ce114826a45145cf130845225b8f5a23288062688f264d985ce4919e3e492823a323864a40d9db61a688821758741173c45225b8f5a23288062688f2a2b58f264d98c2a114924a44092667b185d660d44c309a845311484c21738226195868a18081861898db617590361a6462711486561a284c218081862d58efa3b3862617382263e7898e4659e0e46693aa38793b5180c4521738226263901e1b7845217382263e7914602d86021a2870a3d68dd27d69eca41392551b7c6563d68062114898e09380ee044806a0969d7a461465711485ce0898dce195919247484521738226373865606b9191195c452173822637393d5189c45217382263e78dce23388e623a85621899191173c266777845219585ce499465719586de097926d195c6de1598452130868a32b86563d246df11486de40496c11b7c452130868a3108f5a0998f9e1b7a0564db909679693ed1b7d24a13085e616f86dd114e11e49893ca75e8f5a114935e5a387ad114c4524da8f5a78f8fe21e687af4f080624e7479b2b580ca06b976a2458b6e4c1832a1eb8cdd114cf5a844918e1e69262216935e21a862a45e93ca3239d7a1e097064e786e624d806211493c24eb86ea7c4486b5c180ca3dea09d216e1124638e9a1e6c79a08947af30e885e158939e7488f9a4e34593184859272d474325d98491b7c4c272b868b1808561189c1b23e7870a59946033e7870a5b8456315882664974563089925e15893ba37393be3d68062271456309a925d156c3b60e79ad66b88cba6ad454b3b0839a0ed9b0d13ddec213d9a5a0ea99f913dc3a20ee9b0d135c3aa65144cf5758f1d12ed16e36d9165072d4da)) (q (ReplayFast.packedGroup 6 0x22b8be633849af29c80062de8b262cb907a46f882a2659626193807e093894a1dc493f22288a27d1464f24f87be37288be351864e001493f13680061ef88be3518b923ac893e29c8006261cb7a2659d0124fc4da1ef8bde03b80065f6973122fcdbe13680062e48eb21ef869a166c006148851a09282460e49d021668d0d215cd3653447bf13683e91dfcbd61f447774d285c24b3474306b85211c9da4a0ee9c291b7c8a622788362aa44d75e78a220ee84d508ac22a1b783aa0ee99e91b7daf60e89a4d1a9d8820ea9899135c4d65e7469f50a9326048929500fc98a00f46635ed83aa0ee99f50b6c7260b6464f0be9c99192cba26fb9b9232c9b9d008c03a0089731150c3ae67944cf0018542133403f00f8d590b1ca0e0b146370648c090efcd560ef8d510b1ca1e0b14107041a08e0fa461f01e8c91130cd9613045f7363874117bcd8a37d45ab83783e906fc29a06f459f01f97320f941cf18781cd11cc472152456726b94b1157c6c23b48ef21df8f9914ac15e2ad44af1b0897a46744672e98f110efccfa281425f0978d9a0989ea27c283f1097c2622639dbe7a882661ea826282e82660989ea22639dbe09c97263fd915e097864a69596f66f49c1e20491620ef8d0233f915217985ba28d9c12452863a7d38a3e2b88d050efcdc235684ae2fc9b650b1ca062338d59097c25e0989ea210c425f2639c720989ea20fc8d9234482622639dbe7a889ba0b180625b889c61578c8209742c70b18d9234482622639dbe7a889ba09c885614a915e1b78b623f886362b588124258f8a45942c70989ea20fc826632182627a882c60ef8272454915e17996de26084650efc2627a885be22f42c70989ea22639dbe36482c60d982721dd96e245942c717184ae1319b45098cd8617d85aa0b1834a0988cee159836665b85c62d68fce39b84ae0ef4567099826233b82c609e8dc617d8d86159931e19395424a3456709882c609e8dc636e85aa17d86a626e8b62404827214a42630b1827a3718dba16a85f63619e7208e898e093807a5c082664d092924c882624bf42c716a901226e8d8617d86620188dba1a78566198859e17d89ba36180620b185aa17b87be0708d751efc9ce4aa459f19885aa08e898e76e859d1ddc9ce57087be45346a740486350b1c5aa40482c6159466316a90121a942c71759cfe0b14467261846516ac66217d8dc636189ba0fc806215985e622f456736e89ba36185f637183f2018869e79c85aa5b8856619c9cae45945ab17d8dba3718d8626e83f279c80625b8869e3d285a9198c64a7bb8c02781863a19845fb24e893d17dc9262ec89c636e8dc617e930e4c4915e1598cae3d285c617d85ee4ae877635892a117ecbb22718dba3718d8626e8a621578c82292825f17e825e72b85be473455f17e8a4a0978f4a15791b9320c5fa26e84f23208a4b0978a49320c59e72b81861718e61298cdc62984bb34e296e11ddc9ba14a825e49f464f79c898e1939ea271c83f1193cdc61dd459f36d859e1938ce5185c6162ec4c6b450988527bc01227b839a0ea979527bd77a0e797e923acf0e631405b3628c8633b89aa23a8059154c9ee42985512acdc9246991492aac0ae0124a932aa8ab1107c41e2a499de0ee9abd2a4c3a20ea9a1d29eca7a5e985ba8124a7b17185c25e149cf18c9cfd1b2c6ca2738d1a64d49cf3488d2a64c491b54287fe53d490b27187fe539484754187fe53c427b09e80fe04a881226c898e2118fd60a28c8209e89b2204812a03f898e21183c90d8c36251047cb3be87c9211c386088889e38044bb204808d09ec27a22488127a0427b20487ce24d827a27343634a58062815427b20487ce24d9eb21f58b7e04a836226e88f224284ba14a827a0fc44bb2048846361890a23c87ce24d9eb204a891a0d889ba79f818612e8a5309c8a5112ec5f6099843209c84b9211c8123c187cd09ec56609792964a4827a4a1452b45291ae29e8d090d8c12a2048dba4e583622248ba62a4852a4ec47bf17b8f4904ac8122eb812a02344ff13f9b6d068c1ba0688049176c5da1ef8f3262147bf0ec83b662245db634989a0eb98f513fc3ba682412b2eb812a2638f3e204847603f829a2b88af617688461ef87ca7b58c6a13f9351211c98e25788453cfc44a04a9cca11b8f193ccc3ba62f4f1f2048bde83b4f1b20783393c5c3ae6914f0f0eb988d25bc3ae690412b04a898e0a6810e3c3896d3c4c6fe2b89ef93c3c1a20114f0724d9fe53bec8927a044ff13f88590d8c7d61f488927ec40df2c780de0d84eef09085b52a9d0ea54741bf2a981bd3b7c4f23984ecf13c85153b0cc9a1804d0f30d8d0d3afc9c620087ea5614c1351b8c125194eb74b88d8e4bb4ea31828451194c8021944e9f1ac89c53a6dd0229d8b792ddce9a2dd9b520e69ae92ddc3b62dd4e9b6ee9aca0e79b293a3caba21646172b886153a1cb526024e835ee839a5dc43930e49f1539fc39242a4a030e4982500fc39200f42fb0e48a01) (ReplayFast.packedGroup 6 0x72850a3ae8869072c8c620f41431938b8903dcdca37481427ff9d7a3728dd20509ffe02c81ae136803a0fa8dbe0738dca37481427ff88a600a9d06077800601f973203d87961a6862e1758d86085889224486ea20681c9050c4da00e80060fa807e5cc80ee0738dbe372869a1758dd236185620798c3a1428512093896a050879a0c39d79050e00e1638d668208cf23ef93665ab8141079c0060fa855a0ca9d7a16386a272041cf36f8dca136869a1758dd200e83ea01f8006361973203b81ce7ffa00e1638d6615881f9073c1ae00184da00e83ea3728dbe229802a741807e5cc80ee1e5869a19185d63748d86093820e25a832a0c380d21258b7e2f48bae0fe8c3a073837211681e675d88563218cce8088b5a1dd94ad079c37215385a6130826a079454f36185c233ca0823ef8fd24d98f365ab89a21898b5a313445b3228d828008dea170845a3849ee9073cb8a153826a32295b65208d82555958a35381cd153d2c64c39342212931d0fec55a2e2864e05481561a18b3e0ea9a9907ee00607e868a33c83fa3ef826a4d996ae80b41fb33c87ee15383fa3ef8fd24d98efe5ab8b5607e91751a8cd667ff8c421a2916609d86a1226c39a62d479b2268c51189c16a6ce455b18988c6156879a2e0483f720883e6dd48c772083b60e69b0920fc3aa6a947ef6e193291a2c26a3fe464f193868a0e687ed1a2d97e65d883e64f464f657996a20f9939133c4da193869a136800603c868a30c859674f837e41084ce5a088c51a2c03a1a248c700885011a2c4da0fa868a13683ea00184ce2808a1e51297611edc9b61ed48bf22788323a3487721d94fd22bd9264ab463709f9339183c4c618d45df2458ad90d8c45218285de1838361229c2920a683e913fcafe13f83b60eb9a4d223c1263d18049221c24e7da888120bcdba35447fb2cc949d1fbd99a661883e65047af04990a11e5c07e39e47771fb87fa52e46af1ab83d11a9c16208a443f10f86a60ee83a262d46df28f8b791aecb526ff8d326f49a827e799011abc7ea20088765628d9a564465320087fe1949556366955d16bc9e21d1459b2d49a2a3009a39162c9162bb456b2669d5e39f45572bc899d13cc4da54e44e366d998e0ea9961111c64a10983aa3119b0232d9b05109c4266ec9bae32c9ba9109c42670f8cba70e442732f8cb670d44032ce8b220fa43df02780490d3c1de7ca84f23b3830e2a2421f361a0ed07fd0ea4e48aa507cc95220a893235681f2549952a362952107cc25e56b8da656a40af15a80ae255895214181f216d8b2e11141f30c8821e22883260c283de0a48832227803a2f081f22ae8a0507cc1f22fb8a7a3a140af02b850615a40af07f83da01f8292255895220d889e22985b60c280f2012832239e80ad07fc3da0c9882a0c49d0a228888a138801207f851233784020ea97d25f797fe109834e0c895e67e7830a5ba44270f684e200483aa5ee83265f78cba20a831274297d252d871a0c895e5100c8a22228326337895224c8d5e13880120f6882a5ec84025fa985616294da17184da52641ff13880120c9882a0c49d0a0c89782155982e5f1968a5ec984657f871a07f842616291c9155c3da0ea8425138c3da01f82920c280f237683221b744270c9882a0c49d0a22888a65ee97d25ea97de0c8830a5e095e610985565ba871a14b91b5111c95625485b616b844605d43130c4882a74143130ae83121389cca27b44e3227888a1384313227888a0c484e30c983221d4431315a8506144829220c859a5f497fe5de97aa1ab8a5630886ba0ca84e223b831257997f62c496ea57884e51aec56a16697ba14497fe2289dca0a4894e227888a1d487465f7910a0c38bbe32e963a1f69cca12587b1166c03a0a4894e227888a2c287521d1910a0c38bbe1f69cca00484960e68e8219c8f5658a439704280490d6ca262de434331a83ae1ae9885092c39662b403b1368f0a001892e5898dbe0be842e3748bea3728bba2f784da36188ae2d2869a175859a11a981a741888e01f8b2a25a824a5cc8e7a1f49c8600e893e125834202c882e5bf87822219d8231488c6072879609a81e62688f264d99c2e1dd835a4a5479735a8dea1eb8e9d072c1ca1ec879622f8cf250c958a55c8dea5459555221c8861ec88be56295723a78ab655548bf09a93da07999a9221c886322a03e09a92924d293123129321221c37222f87ae3108dea1a7888666c48bf51f8ebe3a7826a17d933120bc82e3599ffe0509e961eb8fee2718ebe4278e9d050c14237a488f5898dbe22b84da1a6859a11a8b26001892e22f824e14185b6223459b0018eb22e4859922fc29e255894a220807e166488f001892e5898bea2f78dbe13688ae093807a5cc80f622f83360d0846a6069d063b18b26813888e1d1889e22a839122fc006093807a39e96261368dbe37488ae22f830e3b1858e104493f151830618a850122bd65e29c80060be8b7a2ca8b2626b807a091824a7a6888e372893e1dc86aa)))) (q (q (q (ReplayFast.packedGroup 6 0x382ba0038796011808600380960c39a79025d9926ce9ada0038b7e0b38aa275a84963908e520ca8dde3c89be60379b9615d82d66fe850a18f857d021c00e0f3834a00380466ce832a6f98a8e0c39b9669e808666480966fe82d63d39d16039828e6ee9b7e165837d025c00e0d2832a6f99b960c39a7a021999203f809e1028a8e14499ca1429b7e026852e42ea1163908e5211d879273e8eae6ee8fb62e589c219786124a740871028a8e00382a25f997ee15c80963908e4a3949cfa3c88eae0b59bfa14499ca1429b7e14b817a27084ea27989f230986c61e794222e38cbe33086ee16480863c08e6a0f0408707b81d1011c00e01f804663d814666480ea5cc83d9011c322003c23602e800e03e9a79003c0ba021823600386e663d400f0039b3a0119a321399daa0a040bb021800e0fa9b3a08d83ee11b847669e9bba19980ba7458e7212c40bb6ce8aa20399b95021c00e0fa9b3a207806f05798f5003c00e01182363008bfe2d3833e2048455003c37a08d800e03a806a5cc400f68c8a460aa8e260c59a7a0038385017c6266f6404708d80ba63d9b960279a3201b99ca600805e021816605f9e463959bfa2979bca1cf935a01d9ef62138046075821505fc0ba63d823668c99ca0178e3238191aa0f786d667241670219a3201b99ca017823602e98f60279bda6f98a462a39d8a38c8e3a1488e063c88aca1c287126f2807629f86e27bd804620e81ea05c818d021da3201b99ca017980208d80ba63d9bda01a83de05c829e6f98a462a39d8a38c8e3a1488e063c88aca1c287127bc9bca07a8a7e1b8883a063406f6e580ba63d80866f98202389829e02e98f601b8236027831e0119a7a05c817e6df852e0cb9b3a0818e420599cfa4ac42030219be602e98f6745831e69e9b9608d82021439b7e0a3832e6ce429f0cb83e9080c29e38683dd021c23602e98f66f69a322af8a462a3816638e8f222b18aca2e080866fe416701b9a3239e82a9021c70a1c480866f240bb68c80ba0599bda6f98a46403416702e81666ce9a320c69a7a08083870f29ad9080c0560038e2677440bb6f681666ce84f202e82361128b7e03f838683540bb68c831a69e80566b680ba0809b9502ec4220b48e4e37c8b1e02480ba1fc866d13cda320159bda6f98a462a3871e81e428357382826f9904a6f2423708d82e26ce423766484fe63d82360f29ada7548e5e378831613c437b0cb9be508dc4fe63d999208d83166f69a7a56f8b122c7837a6b6423713f98f66649a320cb9be60c58a4669e892e29682366f244ff02c999205198f513cc45e69e442b83b8b4d107dd0e741854e1f0403b00e86a9005ca7214480160e4807a10a86461078d4211c441f10a8a26107442b29c8512005839210a8eb213c85123ac8a7200583922168c2e01e84722de442b01e80f280584290e4c8322e4829a2cb8859005c42e3528d4201e851229c801613f8bbe2f883922868a0e22888362e488be03c8a1651d44ff13f8a921448ae20cd44ff1448a72351842a3ac8b922de84f32c98b2a2d0442b2cb841f29c8b79106da060e685410bfc4c62ea82fe12542870028dd64394263111842632f83aa31140533998dfe01441f31a681f23a48e7a1358262300815608a41f31a6826230084c601a81f237986a610f41f31a7826207c868a2b38dd5098c69a098881e1a781f20a142631a78d5207c868a13d8b521988d22098843e058822a2ff82da32c95b209f9539098c32e10782da19d8cbe13c41f3098a0f2263826276fa0ba7d6892e20b89b21a7868a1a684c6106886607c89c610a822a20486e910ac0f2324822201e842a3888d2615e441b26389b2131841a08a89ca03c888a088441b24b84c6219898e26c88122f6855213580f2324822201e961258e96525969616106966107cc98e0989dbe82e9f5a1a7892e26c868a2d684fe2048e961a684c61ba80f2324822201e857a07c985d1bac4d613d8f5636987b11a6c69a0fa42631a7892620b89ba1a28d8609884861dd874209692ea1ba8b5a1c280b613f8c7630085d913fc98e26c84fe08a983e13180f208847771a78ad11d0c69e1a289ba361826224984861ff825a1bade724b442632498d8626e826229446a3504940e36294151a7c7be1a6dcc2324468b7d08dc6372874231746572d18b1a54c464f01e9731191c292005462f23f9f6a22c462b0488b8615b45fb13483450f7c06a03a83dd169d1d63a28d92367922d163c19228ca09a216455b48c8c11153c8967d944cf67199c20ee99b9130c082324445b097869d0fecbf22fb8f890dcddf21d641fb269941e1d88929079d59e521933d073c1ce6429c0a1c69c15073c1ce641871e70341cf1c5865500ec03a001861e07384ce14541cf001803a072c07e32441431589d0503dc5fa79f403b00184da00e83ea03d8dd23728dbe07281ce1a6862a382823a3b181ae75e878224d832a1b99d061ba855a1ec8141073c23a14285fa3b141cb08e83ea22982c25bc86a2) (ReplayFast.packedGroup 6 0x79c820500fc70a00f827a016892627d82ee13f403f00f80a60d288120fa8302134405b1c2803e20483021c2808e07a803e029834a20489ba134810e0fa80d67bc834e0ad812a1c08b7e1c887ce1d78102090821e329853201883e2102868e01690464d9855d090c1ea19d410307a82ad023cca620489ba249821e121403f029834a20489b226e82be09e812a0238b9e0bf892626389f609081020aa84860cc8d8613c803e1c842ab0818ac202d82aa0abc7fe19d42ab1d6991e63b83ba0aa85d238c8d263aa992a1728bd615d85a9040c2060ab84fe11183b210a80b6046862257c9876642810242b42430af89f624982fe081964a09e881209085a20ab84fe15080b61b0991a3ea9911090c2be04a89f60bf8206592834a20489ba0d0824236e9d5e69581cd090c34227d89260bf820659282be04a827a20489ba09086625a684f1090c206239833202d991a19687fe19785fe09084550d0c08e2048bc683b43331218d8a13942ff59288121bc89027cc8749023c8120af812a0d48766029808e05d828a0cc42ef09684290afc8120ad88120af9f5a02086f233442bf029834a0fa88121d282062a78dc62fe8bd60bb874a08180a60d283ea131881226e810a75b81ce256895e18e40a726380a5090c62217b40a70a4834a20489b226e9eb20af82420bf83420f68c0e2e781021f188661b980a638f841e08181ce08e82ca25d434313195f50bfc796090c2be20482920d283420d88c0e2e782ba01f892e5cc82421da82c225d403b00e82fd155c03a155467700e89f9011c03a011428700e8285156c03a156466f00e994d19ac03a1ab465300e8651199c03a1fe41ff00e81fd198c03a211465f00e8919196c03a242465700e97a5192c03a3ad460b00e8609114c03a114444f00e844d0abc03a0ab453300e8531121c03a121426f00e826d0f4c03a0f4464700e8f55105c03a105451f00e851d17ac03a17a44cb00e84c90ffc03a0ff464300e90f118fc03a27a45a700e85a5002c03a002463b00e8ed9178c03a178453700e8535189c03a40f461300e90c117fc03a4b545a300e9501165c03a53f459300e91e515fc03a4b6457b00e945d15cc03a544455300e91e9153c03a518454700e951d150c03a548451b00e9531143c03a47844ff00e91f113cc03a47d44eb00e91ed139c03a47e44db00e91c512ec03a52744b300e8dd511bc03a18f445700e93fd112c03a502444700e940d10ac03a4b9442700e92e1108c03a4a7440b00e92dd101c03a4ad43e700e92790f8c03a4ba43cb00e92ed0f1c03a45543c300e86410edc03a18e43b300e953d0e5c03a51a438700e952d0dfc03a54d437b00e94650d8c34220484c60d8837a0f1803a08e8ed90dec03a2048342131836202b89b208e8caa3b6436325687ce1df9fd50d0c34220484ba2f589d50d0c2be0d288123038bae3068d867ac86960ae803a26e836218f8b750afc9b21688342253895a0af434320487d21f38bc67f5424b31a834209298890d2cf1e0d2435b0ca85222c1832a72e8515073c03a019863e0d681cd0d2c8120d2a0ed0d6c3621968ea10d4c66a1f4434b36e8bba2fb834a38f881212383520d6820211a8b2a1f2435b04a94750d4c34a2fb83e60d1434b204806a0d28bba0d489260d343530d28bba0d48b7220482b65814353204806a0c08e7a5e2434b2048f8a0d4834a58183020f943532048a0a2dc80220f7944e0c0434f0359ef21c087d50d2c8123e296060c083e23da88123e29606293432f00e86a2097944636994410c0deee31d42fb31e8d510bbc43e08a871e0b642e300e89462548dd60028c066598b36487840600e81ae19581621b242d700e83510b3cb525cb4203080874e08142a300e853618e8b750a7cd861528b990a3c03a76d8c5d0a0c0d2081423727483bd032c2ba0d140bf3b19d7a03280be220420708d8266081423700e828208d826a4b4428300e92d2249825a477426306b834d08dc03a53a82664bd42170438395081c20609f92f5081c9261ea42033a99a0e1c78342019406f0be8a722619c99005c06e151801507bca020fa41d71c183022ae41d36a2871a6a141ab08e8869066c03a21d88021fd418f1b09b2d05fca0a0d6417b6d398c21c69b49059c03a714412700b973103fc03a31740fb00e8d6d039c1aa066810a0498f4622d405f24e9fdd005c016146404301780fa01080e668e4043010878d03ec0020109b7902eccd63388c96232409b1928262109809a02e8cba11140e70ec800500ec4da00e40df037889a63440df0ea83b662a40bb0ea9b11026c2626ec40430ed8041025dd3208e917d021dbd66bc83a2692406f1518515017d0e62cb829a03c92a601782ee0ba86de29c81a2148405f017a0a22cb829a21885fe1b7405f2f88f19011c8ce375400f31d84d1001c00e6ce82e201180066fd87ba0039b3a03aa11601b4047017800f0019bf62f68bd610a400700198f6011815e6ce40070119b3a0b8800e02187960014087)) (q (ReplayFast.packedGroup 6 0x1318c161f7813e284860e2d2800a0538a32075858a1698b52217863e04389e2638820609b80d621b80b634898c619f8519053ca1e2da860d050c2ca2dc83e904fd1261848d9244b412f34885f2146407304f8d8601c812e2cb829a2ba800904fc42e04bc12e01ccd8600284c601c88a60fa82c22c19f42315860d01ccd86002813e01c9f4104fc4c60028d86005817e10b8ae904dcb0600240730028b06361800a315813e2d2813631c863e30e84c630587de0508b260ff9d0601c886e08140737478c5604f850a0a48c6e1318ef63ba80720c393ea4438eee0ed41430028c6e2de41370028c6e04b8b2e2de412f13180da00282c22c18292361800a7d09d1e315858e2cb860d008c64a0f840172838a2628783ea28a83ea2c989fe28383922ca8eb22d0812e0058a1e0088502145412f2898a0e27f81aa13e84020fa8b2a2c9823a0508eb204b89e20538bea2f7820201a8ea604d898e28987ae0f7819a05586723d9414f05083ea2d9823a04d898e0a18b2627f8a0e0e48b2a3ac8b4203f8b0682541432da83e904dc3ea2c98b2a28389fe0e48eb2259401704d83ea1008a262da80163a9802205883de09241370fa84022da8be20058e7a01a9979005c3ea125801612640e30fa836e036c0e20369d79038c0c603f40db20783e9031c92e0fa80f222981a2263892626e824e79f888201a8002176815e13381f603196aa15a8c66361848616e8879031c21e17196cd024c23a16d406762c83aa019407b1d382061c980660ee8371019d08e706405b038860a114405707498a5001db5a1c69b69000c00200180560c980660c2809201688166379b8e0679b91001c0c6000800611081763798a0e324892e01e8ece0c140c7000805603680660018136000805601980f2131814203186ba26c898e20582220698205036c0020c682ed001c1420538056000800610f83a60369ae630080060e98002015843e0369ae62fe8065036cd862d480da07c81ea08140db2d480da060c81608140db2ff80d9053c18206280026228bfe2fe9a2a13d814e2d4815a652418b0159a26060988a00080660b687de1c682062058599060c056689988a060806668b871a081a06a051892e6528e7a01e82123a5880a03f41830588be268a414301580022fc8be601940930c283260318091015c082009892e220814201540930168c29015c08239e8c92015843e05184d5015c0020158bf22f98fa5015c9e212380021be86f21cb84c62fb83fa81f8b526679be20539901000c2ae0158092000848d05cc752081409302482ad056c0ea00f892e04c40930158be201581920568206000cbea2058001015c182176815e0fa80560a28411015c3ea130820a081815a1769a6203c861e08180b6670809268080560fa80062148e2638c9d163818196776818a1a19b1605c8a6630c81be6cf8aa20b482de0fb84361498f3a68f420b1769a62024800668080560fa80f21c2973201e99c22148e3637ca0c107cdace1c59ad1069d5e65f4871a5f74193064803e24b8e9610441932d4806605799022fa8006176839e01f8c9262b414b1b08551000cb520009902010814a1e5999d04dc3ee04d803e20582fe37382060c0986d04dc3ee300892e2fc8bda2d482ce6a09c0213d820610e80f2203813666741831e58411031c0c6300833a0318c0201f867a104415b62f82be6cd40db6b5871a6b340c70318066056808203a80da16782922a18c0e7439d0682a88f61d58c9e22e86fa08c81a6764818225f8c3206440db0ce80c701984d2031808274393867a181f1031c06613480c674189e238381f1031c8f61d588aa0319d9e01986d21b3882a13480263a497323ff8882712887e2338e9a79c84d221782e1016c4c60bb805a036806609e8bd62fb8006134833e7419d0e0d788f61c280c60cc8dce0aa820a05399950ccd8ee69c9bde6f5858628e8f4e5869d166b4845e277998909ecb520d540db0168b520bb8c022fc8bda34c99026a0800670080922a6833e09e85863d38f5e7458df2036a0c614b99d21418d1d09ec70a74382cd016c27a01642ff00f845a191420b05399526638a3a08280823a499550aad89e63e98ee1de986d09ec27a0bb8c02019870a0aa427b00f82ee249898e76f820609e82ab743833d09ec4c604e82ee019972e09e8bf22f680060aa82fe02d8ab20c0d98e1c699850bfd8f216c986d0bbc4c62f98bfe2f382ee001803e0bf989e63e98ee2c595be04e986d0bfcbe62fe8bfe3e284c613483262c281f20819f5602d803e2498ab204e998a1c599850bbcbfa2d499022fe8b522ff81626f842b70ad88c253342b73668dae535416b227882a16b415705a81550abc2ae0ad42bf1c69b2d0addb3205898bd0abc16a05798ed055c15665c42ab63e9bce1c69be909ed89e69b871a69d40671d3806608142432b88859087c4f217084d907ac90227641db0ad9d05067c71a081412b2668e75040dee206781da08540a71bc8205023de1e081403f00f805b) (ReplayFast.packedGroup 6 0x33e8a0207b80362a08072002860e302803e1854013004800600380d9004c2d60b0800607280120038002037807e36e8db2229899a00e8d5e33f8cfa01180722db87965cc805201582061d386f62f49efa0a840571c2871e0198bd21ad881900ec00e00181ca27b807e2668d3a1dc40132668d0271a850a0244007003800603e80422f78bea0039842123805651d8201001c03a2fa8d3e0b5807a000800e01f9cca11c8052004839a001403b01e82922668086281892e01f9cca1e5805222080960a380020039e1a081803a0bf805a11b817a0e6995901ec2922668079021ca1231683bd01ecb662f78ae208d40430028041001c74e081807a021800663240871c4871e631407b1d3807a08140571d38206000808601580ae1c598ce0eb989502bcf166d740871d38206000808602b871e25b800502bc8ea00040871c4871a0a9407b6da98ce1c59b5d01cca6e090405769283ae6da400f00380f2015856a20780020349732732808201c8bfa01e407300380f20158c0215a405700380f201c9ccd003c05624989b2003899a02f8be602b808601a8c765cc890205a9c4a34f89d9021cbe600380d20219e1a123408700080861d3820662c83a20dc40af2f9853a26c89ba26680ae0c8807e04587720819d0e34084c607340bf00380d208a812e04d8322045820674380670198001015c99a00980be03f400f2fc800d014cf722a19d0631e9cf1003c4c63008bda2ff9d5e35480520029e1a05689260bf820657e805a11b800e61c84e21c699a1014c99a3568cfe35484f60a483220c2807e14285122a082fa2749bb24469d220009db2081805601483aa04f9c39014d9be62e80526ac413f64c871a70841376bc9c2a0ea9bd504bc32608a40d303482061ff880603e8556048c2664c241170c9874e5f59d05034de1a1f780fe2c280d273d88ba75840170db801503ec92603e825e120826603ec11603e9e7276188f2081892600f812204b825a164412f4dc8ee63b5825a12b8551048c2060f1840a235857d045c92619d825e81540fb79c96e279c82067c2892600f80fa048811645c916245b87e245941170998115048c8e219d4117081850e195855216487e213f40fb79c82067c2803e03dc25a09c842a17f83e215f87e210240bb03e826618d401b006815e051997d006d87a05498d5002c01a5548009006c00a361801a34083d22669d320e09d5e08e8e5a30e8a722d28b6614f86de07f963e0818ade0b58b6626f80ba203876e222831276c88622fc8b9102ecade1bd9afa1d1806a222847101cc64e778401b04880f6045801a15c800a3618072190899a7d386120b18a3e28483860df8c8628083d219a80ba14784c6417412303d8116006807218480ea002892e7e883f5006c00a36180f6190899a7d3811618482c628f837e33d89aa71181fe2088ba61bf83d225e842608b812203a800a01c80f6190899a3619c4607f8822045837e26a8cf67d386120b18a3e2e986fe0f4897a109822e0488e7a002807203d86422668d867d3811618482c671181fe208837e26a8cf628f8ba61bf83d225e842608b81221e5800a01c80f6190899a3619c4607f8822045837e26a8cf67d386120b18a3e2e986fe0f4897a109822e048838a00641230028d865e287da194875e7dd8789006c11603d8426178800a36180722d4899a7d386120b18a3e00684c610684660ed411703d8166365826a0f240f701c8b5216e82b5038c4d20ae85a9035c4c615282ba2b880e227440bb1d88b8680681227b44073002829e0a340232448205002c5f20028d8601c855a32698e20028d8601c855a49388fa18f82062d480221468d22349814101cc02201c841617c80ba15c812203d40bb00280222d485f214680ba36180d618f8d2234983fe58f820620382f503dcb5203d84d200885f2146807204b84162e1856e0ff40bb0028d8603d84d200885f204f807210583220c5814e02e813615c9e0a048825213540bb03d831605380b22d484d200885f2146800a3618b0674780d618f8d223458d2604b84a204f80721058c0602e87de0ff815604581227658571055c86e05b820637e89424d98c1e15c414f361800a2c18b5203d84d200885f21469d1e04b813e01c84162f08bf202e9ed60ff862a15c40bb2c180ba4468ae904bc37e17195b903dc52601c84160028d8603d84a62c18e2a0ae85de2b98a4d03dc02203d85f20df40f704b8072105861a14980220028b5236186822c19f4203d814e15c8b860f09b5503dc51a2a582ba142851217084ba12280f5053cd860028b52008851a34980d618f8b02081814358f83fd04dcb9e2e98ae904bc02204b8b51035c85e002402309a81e60084073361800a01c813603581560538142169414f2458cd605380b9055c44e3678daa44f414f31b814d050c276035c13601c8d8613180d605083d6302414303580720db813e361800a2ea8ae9035c13e04d8072361800a13181420538aea1318072050807236181362ea83fe))) (q (q (ReplayFast.packedGroup 6 0x6b801207882260f78896795405709a8032580840a00085fe200934e3c993663ca803e012804e10a8ad64258022780404f00083ca78f84223268225012c03e000826a17f880200c9602102934e3cb8eca3c9936618985d601295520f883ca06a809635e8b7e06b81e27ca80b2059804e0da8071013c4c64fa8215012c5d600f800209a85fe2008032580840a4d38f264d9842a7b183c900fc00209a85fe2008032580840a4d38f264d984c605a83ca00f85d602784227a483e2037899a015812d00fc26a1898112256803e2eb80e6017403f0448cea05a826a0f285fe131800215f87e62df803e124403317f880225c800200c806615f8b7e1d888721e883ca35c8d7e33a8cf6175811100fc49a02a810a04c403b3b58802000981e1e18c7e30e86be770819215e854e1b08c42016839500ccbae019402f03e818209f826a0f1401f14aa029006c1de02989b6011805a0348c9a3e580761a49739005c6be00880cd002c4d202480c9000c0021348016000800a2638d86023a0ba036801a00780de2298085007c00a263810a361a0ee023892600f82ba007808a04c8fb23688be20fa812611d819a6ca815e639401f0028d86391a0ba263808e249803e007998603d8162052850d007c00a3618e4682e898e023803e002892603d8162054850e0638551006c002043800a263810a3619e2e2228e4682e808e249803e26c82ba041813e0078d86002898e0238926005803e04e841200082ba04f810e81680a20429e2e2228e4682e81a200682e60cb401b002898e26c81b609196a5005c0020028d860068016037803a02f88a633f80860384017002803e0068002043898e0428d8678b888a391a0ba023892626c82ba0418016007c0ba2598a2e0078af62b88141005c0020ae8016006810e002898e0428d8678b888a391a0ba83b808e24989b2068801e5a98be209181b60fa401700680020028d8683b80162ef8bca0ae8d06049817a061819a020847e3499b5205499a5005c0020ae80020068016002803e263810a041810e3619e2e391a0ba83b808e2498a2e0078af62b88be221683ea05a802e7de8882013804900bc88a249803e26c808a816831e0d680321278b420258c360bc401f0d18336028a059006c4d2000c00a2638d8678b888a83b808e249803e26c806a000801a2ff8bf2131802e007807e08880b500bc00a249806a00080063618e4682e898e5cc80ee03c824e02d851202680f61a084fd006cd86002898e0238e4678b80060708172222892634885c202e824e06e973200b80ea816801a01b8512031417305c8009070c0060028d86391816300289260fc8da60204063109800a0188595016c05a05840630188385051c25a10940e315d80e104ac12a05141bf098814506dc5760e341ab15d866d069cede05141a315d8bb5067cb5e051419b15d8535015c05605141977798145064cf8e051418b15d85e104bc12e051417f08f8145044c112051414321f814503fcd0205140bb08e814502bc57611b409f18c8145025c5760ed408b0279df6816408302e892603f406712d8066020849202b81420f58c0d020c08202b818a7cb408301980ae062810a020817e836809630383d612593ea04c92262578561020c06602b818a02280820ce414302b818a020c17e0244067020810a0a580ae0629d2201982ea071406702b818a748817e01982960ba8141062ca7629a8c0d05ec46211e83e902fdd5e05140af05e80ae02280be17e41871318bbe0fa418345a826613a417b03689965bb84d205ea13e022810a05f89fe2828b7216a80822eb85622578232223417f0208a41036c082036417b02080da2908a7e5b240ff10c8655022dd06022829200a408b2a1808a29080fe06081da03f41775da860105cc926195416f0dd8145045de2605c407301c816d032c28203240d712d82ba0058dee31587a62478825021c98a36e80de04580867d380d6183416f01e804905ac366051412712f814502dc4c6023803e04e84d62ac80b610f806b01a8126816406f00182d601b415b2eb87ad055c7fe2018595023c1820234147051815610141470968145055c272051c1560568926051414f06180b2053416723689ba00290521b08c3a1ca8abe3b0416301180cd056c9ba09f8665055d15209984d9053c91679540cf03080a603341474b0826612e40d301680a603440d700180d504ac00604a4143265888504fc0061c841370018ded04bc006160411720b80df0018549036c70a1b640d31d58205033c74608140c3203820502fc73608140af1ce8205025c73208140932c2820501ec0c208140730338205019c8f6081405b2438205015c006387405300286b1011cb0e081403b0018dc1009c7ea30f401313181de001849a328836e27483ce06d8e1a137400f00381ae003899a093896226489bd003c05201d800e7a19eba0708521003c0765f5977636e80fd001c026001806a24b888203e828d001c00e266800622980123568d5233f8d02) (ReplayFast.packedGroup 5 0x1800a420801606f80124c2933e4ab8cee2be8fe238b996e0404017217868e06b800e005826600385be03e930a4cf8b5a1c388ad005d08206b800e03e826600584aa0359289005c00e03e933e17985be00580ae1349b29005c00e17985be1319b2a6498095002c00600380fa048800e09980fa415801603e9336344800e000883a2348c42006800a46f81924ab8cca3e893662be933d006c0fa4cd8c42234800e00089223f48fca3bf8f423e68cca0089e024ab400b03e9336003933e0ac800e03e94525158032006400703e80124cf930a4ce95524cd819626480fa554805200396b63f88ad600181ae04d8aae002401f00b827e003401b06b81a5005c02a0144013099800f03e800e109806200485ea0de801a03e80020df95521469e923f88e2e00585462b5801e30e81ae14881760ca820d007c1ae20880fa0df95521468cee165898224586120008f9a34b80460168b5a045857201e8762047856605f8215006c01606b85cd005c0fa1848029004c0fa003806221780fa00380620df95521468cee1658982109854620881be08b818a004844a005801a15c811e3e481fa3858255005c4c606f80fa1519552146861216581561b08026036801615ca13e00740270008906488401720889820058ef23e68c3a3368ec231881e22fd8159005cbae103875e0399925004c0fa003842601881be062822e1518c9a077837e554851a33b891616580020fb811a4f880ae15c801a05586c20369c0a66898161ed400f09a8012000862617f83e601089722008f263ca8f2e3b88ad63d080360f8899a55483ca10a802613b8c86237857e04a80fe30e8cc62af8016102960206c88fe18b800e08640170008842414801500dc62600a80360108f2a2b585fe102803a10a9096002403b0108f2e3b28f264d98ee217f880200483e600083ca009969e15f84220069e9e0538165006c916030801900dc0423ca85fe200800200183e26078c3a77080361324013000826a17f801200183e200f80423ca8e2e4888039010c5fe2008626000934e00a840900fc0360f28c8e00183e217f880210a88de17d860602e8032175819d00dc0060f885fe2008002217840a4d38f2a3b5878631f86be1b0805a15f403300184c603e800212c804201f846a5cc816e00d401309a85fe200800200c9602102934e3c9936600f80121089e3e0f2401309a8032580840a00085fe200934e3c9936600f804a013842a18980560f883ca33d8c8635c8b7e)) (ReplayFast.packedGroup 1 0x180fa0028146000400b09d8001001c272000c0fa000802e003801e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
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
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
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
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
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
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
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
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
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
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  intro h8 h16 h70 h78 h79 h84 h90 h92 h94 h102 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26193 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1153,(zp true [22,31,38] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u8 Z2064 8),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2886 120),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [38,47] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1306,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1306,Z1306⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u16 Z582 16),(zp true [11,35,47] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1584,(zp false [3,53] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 9 2 (by decide))⟩,⟨⟨Z981,(R (R (zp true [14,35,62] [] 0 0 (by decide)) u79 79) u127 127),Z981,Z981⟩,⟨bk107.1.1.2.2.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2671 120),(zp false [20,51,57] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1175,(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),Z1175,Z1175⟩,⟨Z2176,(zp false [39,53] [46] 0 1 (by decide)),Z2176,Z2176⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z352 u79 79),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1385,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),Z1385,Z1385⟩,⟨bk109.2.1.1.2.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [14,21,22] [] 0 0 (by decide)) u79 79),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1623 u79 79) u127 127),(zp false [6,30] [46] 0 1 (by decide)),(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1882,(zp false [20,39] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1191,(zp true [26,47,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z455,(zp true [11,21,35] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1469,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u102 102) u127 127),Z1469,Z1469⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [14,22,38] [] 0 0 (by decide)) u79 79),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1641 16),(zp false [9,39] [46] 0 1 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨Z1090,(zp true [21,31,61] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨(R Z1965 u6 6),(zp false [23,30] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2804,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z2804,Z2804⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [31,47] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R u84 Z1232 84),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u107 Z2241 107),(zp false [3,23,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 0 [51,43,27] (by decide))⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1528,(zp false [20] [40,46] 1 0 (by decide)),Z1528,Z1528⟩,⟨Z2456,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2456,Z2456⟩,(zu 63 1 [61,47,31] (by decide))⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (zp true [14,28,47] [] 0 0 (by decide)) u79 79),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1742,(zp false [17,39] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨Z2642,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2642,Z2642⟩,(zb 35 0 (by decide))⟩,⟨⟨(R Z1120 u6 6),(zp true [21,47,59] [] 0 0 (by decide)),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z2038,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2038,Z2038⟩,⟨(R u120 Z2870 120),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [11,47] [16] 1 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1157,(zp true [22,31,61] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u120 Z2083 120),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2890 120),(zp false [30,33,63] [] 0 0 (by decide)),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(zp true [41,47] [16] 1 0 (by decide)),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u90 Z1353 90),(zp true [31,38,47] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R Z613 u80 80),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1588,(zp false [6,9] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u84 Z1019 84),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1849,(zp false [20,23] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨Z2681,(zp false [20,57,63] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1179,(zp true [26,28,59] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z2201,(zp false [51,57] [46] 0 1 (by decide)),Z2201,Z2201⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (zp true [11,14,28] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1409 u92 92),(zp true [35,41,47] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.2.1.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z732 16),(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1627,(zp false [6,53] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1063,(zp true [21,22,31] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1887,(zp false [20,53] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2744,(zp false [23,30,53] [] 0 0 (by decide)),Z2744,Z2744⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [22,61] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1196,(zp true [28,31,35] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1490,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z1490,Z1490⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 63 0 [62,61,31] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [14,22,61] [] 0 0 (by decide)) u79 79),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u16 Z1645 16),(zp false [9,63] [40] 1 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1095,(zp true [21,35,59] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1996,(zp false [23,51] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R Z2810 u56 56),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z187 84),(zp true [31,61] [32] 0 1 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u120 (R u84 Z1240 84) 120),(zp true [28,47,61] [] 0 0 (by decide)),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z533,(zp true [11,28,47] [] 0 0 (by decide)),Z533,Z533⟩,⟨(R (R Z1545 u14 14) u26 26),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R Z2484 u80 80),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u120 (zu 63 1 [55,47,31] (by decide)) 120)⟩,⟨⟨(R Z957 u20 20),(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1772,(zp false [17,57] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨(R (R Z2653 u20 20) u56 56),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,(zb 37 0 (by decide))⟩,⟨⟨Z1128,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1128,Z1128⟩,⟨Z2046,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2046,Z2046⟩,⟨(R u120 Z2874 120),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(zb 61 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [14,21] [32] 0 1 (by decide)) u79 79),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1161,(zp true [22,38,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [30,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk49.2.2.2.1.1,(zp false [33,53,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u8 Z310 8),(zp true [47,59] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [31,41,59] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk45.1.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,41,47] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1592,(zp false [6,20] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u84 Z1027 84),(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1859,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1859,Z1859⟩,⟨bk113.2.2.1.2.1,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [14,61] [16] 1 0 (by decide)) u79 79),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1183,(zp true [26,31,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2205,(zp false [53,63] [46] 0 1 (by decide)),Z2205,Z2205⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1423,(zp true [35,59,61] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.2.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z784 16),(R (zp true [14,21,47] [] 0 0 (by decide)) u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1631 16),(zp false [6,63] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.2.1.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 20 3 (by decide))⟩,⟨⟨Z1068,(zp true [21,26,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk45.1.1.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2757 u56 56),(zp false [23,33,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1201,(zp true [28,31,59] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1507,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,30,33] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 63 0 [61,59,47] (by decide))⟩,⟨⟨Z883,(R (R (zp true [14,26,37] [] 0 0 (by decide)) u79 79) u102 102),Z883,Z883⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp false [17,23] [40] 1 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,23,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨Z1100,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1100,Z1100⟩,⟨Z2017,(zp false [23,57] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨(R u120 Z2817 120),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.2.2.2,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R Z1275 u26 26),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1575,(zp false [3,23] [46] 0 1 (by decide)),Z1575,Z1575⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z962,(R (zp true [14,31,47] [] 0 0 (by decide)) u79 79),Z962,Z962⟩,⟨Z1781,(zp false [18,23] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u70 Z1137 70),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2050,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2050,Z2050⟩,⟨(R u120 Z2878 120),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1165,(zp true [22,47,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [33,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.1.2.1,(zp false [39,57,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1365,(zp true [31,47,61] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1609,(zp false [6,24] [46] 0 1 (by decide)),Z1609,Z1609⟩,⟨(R u113 Z2521 113),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R (R (zp true [14,41,62] [] 0 0 (by decide)) u79 79) u127 127),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1867,(zp false [20,30] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [21,47] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1187,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1187,Z1187⟩,⟨bk43.2.1.1.1.1,(zp false [3,6,30] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨Z406,(R (zp true [11,14,61] [] 0 0 (by decide)) u79 79),Z406,Z406⟩,⟨(R (R Z1439 u20 20) u26 26),(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1637 16),(zp false [9,20] [46] 0 1 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1076,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1076,Z1076⟩,⟨Z1949,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z1949,Z1949⟩,⟨(R u120 Z2773 120),(zp false [23,51,53] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [31,35] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R (R Z1223 u20 20) u56 56),(zp true [28,35,47] [] 0 0 (by decide)),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R u78 Z498 78),(zp true [11,26,31] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1516 u94 94),(zp true [47,59,61] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,39,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(R u120 (zu 63 1 [61,59,55] (by decide)) 120)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (zp true [14,26,62] [] 0 0 (by decide)) u79 79) u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,24,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1108,(zp true [21,38,59] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2022,(zp false [24,53] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R Z2839 u127 127),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),(R Z2839 u127 127),(R Z2839 u127 127)⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u90 Z1281 90),(zp true [31,35,61] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z571 16),(zp true [11,31,59] [] 0 0 (by decide)),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1580,(zp false [3,39] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u84 Z970 84),(R (R (zp true [14,35,37] [] 0 0 (by decide)) u79 79) u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2665 120),(zp false [20,39,51] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 41 0 (by decide))⟩,⟨⟨Z1149,(zp true [22,28,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u8 Z2056 8),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2882 120),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R (zp true [11,14] [16] 0 0 (by decide)) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1154,(zp true [22,31,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u8 Z2067 8),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u120 Z2887 120),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [38,59] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u90 Z1341 90),(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u16 Z584 16),(zp true [11,35,59] [] 0 0 (by decide)),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1585,(zp false [3,54] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z988,(R (R (zp true [14,37,41] [] 0 0 (by decide)) u79 79) u102 102),Z988,Z988⟩,⟨bk107.1.2.1.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u120 (R u84 Z2672 84) 120),(zp false [20,51,63] [] 0 0 (by decide)),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1176,(R (zp true [22,61,62] [] 0 0 (by decide)) u127 127),Z1176,Z1176⟩,⟨Z2177,(zp false [51,53] [40] 1 0 (by decide)),Z2177,Z2177⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (zp true [11,14,21] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1397,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1397,Z1397⟩,⟨bk109.2.1.1.2.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1624 u79 79) u127 127),(zp false [6,33] [46] 0 1 (by decide)),(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨bk49.1.2.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R (R (zp true [14,59,62] [] 0 0 (by decide)) u79 79) u127 127),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1884,(zp false [20,51] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2731,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [22,31] [16] 1 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1192,(zp true [26,47,61] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨(R u43 Z2225 43),(zp false [3,17,23] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z459,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z459,Z459⟩,⟨Z1470,(zp true [38,41,47] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk109.2.2.1.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,22,41] [] 0 0 (by decide)) u79 79),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u16 Z1642 16),(zp false [9,51] [46] 0 1 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.1.2.1,(zp false [18,33,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 24 1 (by decide))⟩,⟨⟨Z1091,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1091,Z1091⟩,⟨(R Z1966 u6 6),(zp false [23,33] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2807,(zp false [24,30,53] [] 0 0 (by decide)),Z2807,Z2807⟩,(zb 56 1 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(zp true [31,47] [32] 0 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u120 (R u84 Z1234 84) 120),(zp true [28,38,59] [] 0 0 (by decide)),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2242,(zp false [3,23,33] [] 0 0 (by decide)),Z2242,Z2242⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u90 Z505 90),(zp true [11,28,31] [] 0 0 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1534,(zp false [23] [40,46] 0 1 (by decide)),Z1534,Z1534⟩,⟨Z2475,(zp false [9,23,53] [] 0 0 (by decide)),Z2475,Z2475⟩,(R u120 (zu 63 1 [59,55,47] (by decide)) 120)⟩,⟨⟨(R u90 Z926 90),(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1754,(zp false [17,51] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,(zb 35 1 (by decide))⟩,⟨⟨Z1122,(zp true [21,47,61] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z2041,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2041,Z2041⟩,⟨(R u120 Z2871 120),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1158,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1158,Z1158⟩,⟨(R u120 Z2092 120),(zp false [30,33] [40] 1 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2891 120),(zp false [30,39,51] [] 0 0 (by decide)),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z300,(zp true [41,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(zp true [31,38,61] [] 0 0 (by decide)),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.2.2.1.1.1,(zp false [3,33,63] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 61 0 [60,63,29] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [11,37,61] [] 0 0 (by decide)) u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1589,(zp false [6,17] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u84 Z1021 84),(R (R (R (zp true [14,37,62] [] 0 0 (by decide)) u79 79) u102 102) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1850,(zp false [20,23] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [14,47] [16] 1 0 (by decide)) u79 79),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1180,(zp true [26,28,61] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z2202,(zp false [53,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1410 u92 92),(zp true [35,47,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨Z750,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u79 79) u102 102),Z750,Z750⟩,⟨(R u16 Z1628 16),(zp false [6,53] [46] 0 1 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1064,(zp true [21,22,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1888,(zp false [20,54] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2751,(zp false [23,30,54] [] 0 0 (by decide)),Z2751,Z2751⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [22,61] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1197,(zp true [28,31,38] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,21,61] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1503,(zp true [38,59,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u127 127),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1660,(zp false [17,18] [46] 0 1 (by decide)),Z1660,Z1660⟩,⟨bk49.2.1.2.1.1,(zp false [20,23,30] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 27 0 (by decide))⟩,⟨⟨Z1096,(zp true [21,35,61] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z2006,(zp false [23,53] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2811 u56 56),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩,(zb 57 1 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u120 Z1242 120),(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨bk43.2.1.2.1.1,(zp false [3,23,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,28,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1572,(zp false [3,18] [46] 0 1 (by decide)),Z1572,Z1572⟩,⟨(R Z2485 u80 80),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u127 127)⟩,⟨⟨(R Z958 u20 20),(R (R (zp true [14,31,37] [] 0 0 (by decide)) u79 79) u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1778 u102 102),(zp false [17,63] [46] 0 1 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R (R Z2654 u20 20) u56 56),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u70 Z1131 70),(R (zp true [21,61,62] [] 0 0 (by decide)) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2047,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2047,Z2047⟩,⟨(R u120 Z2875 120),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩,(zb 61 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [14,22] [32] 0 1 (by decide)) u79 79),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1162,(zp true [22,38,61] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [30,54] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk49.2.2.2.2.1,(zp false [33,57,63] [] 0 0 (by decide)),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨Z342,(zp true [47,61] [16] 1 0 (by decide)),Z342,Z342⟩,⟨Z1360,(zp true [31,41,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨Z618,(zp true [11,41,59] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1599,(zp false [6,20] [46] 0 1 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u84 Z1028 84),(R (R (zp true [14,38,62] [] 0 0 (by decide)) u79 79) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1862,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [14,61] [32] 0 1 (by decide)) u79 79),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1184,(zp true [26,31,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2206,(zp false [57,63] [40] 1 0 (by decide)),Z2206,Z2206⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨(R u8 Z372 8),(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1432,(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),Z1432,Z1432⟩,⟨(R u109 Z2328 109),(zp false [6,20,53] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u16 Z1633 16),(zp false [6,63] [46] 0 1 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨Z1070,(zp true [21,28,31] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,63] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2762 120),(zp false [23,33,63] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u8 Z1204 8),(zp true [28,31,61] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨bk107.1.2.2.1.1,(zp false [3,18,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u78 Z492 78),(zp true [11,22,38] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1513 u94 94),(zp true [41,59,61] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,30,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 63 0 [61,59,31] (by decide))⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (zp true [14,26,38] [] 0 0 (by decide)) u79 79),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [17,23] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 29 2 (by decide))⟩,⟨⟨Z1102,(R (zp true [21,37,61] [] 0 0 (by decide)) u102 102),Z1102,Z1102⟩,⟨Z2018,(zp false [23,63] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2819 120),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.1,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1276 u26 26),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,31,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1576,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1576,Z1576⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u84 Z967 84),(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1782 u102 102),(zp false [18,24] [46] 0 1 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2662,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩,(zb 38 1 (by decide))⟩,⟨⟨(R u70 Z1140 70),(zp true [22,28,31] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2051,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z2051,Z2051⟩,⟨(R u120 Z2879 120),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [14,28] [32] 0 0 (by decide)) u79 79),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1166,(zp true [22,47,61] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [33,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [51,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z349 u72 72),(zp true [59,61] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1366,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1366,Z1366⟩,⟨bk109.1.2.2.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [11,59,61] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1620 u127 127),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨Z2522,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 17 4 (by decide))⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (zp true [14,47,59] [] 0 0 (by decide)) u79 79),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1875,(zp false [20,33] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [21,59] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1188,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1188,Z1188⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u79 79) u127 127),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1466,(R (zp true [37,47,61] [] 0 0 (by decide)) u102 102),Z1466,Z1466⟩,⟨bk45.2.2.1.1.2.2,(zp false [6,23,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (zp true [14,22,28] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1638,(zp false [9,23] [46] 0 1 (by decide)),Z1638,Z1638⟩,⟨bk113.1.2.2.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1082,(zp true [21,31,38] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1955,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z1955,Z1955⟩,⟨(R u120 Z2775 120),(zp false [23,53,57] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1228 84),(zp true [28,35,59] [] 0 0 (by decide)),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R u90 Z499 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1517 u94 94),(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,51,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 63 1 [61,59,47] (by decide))⟩,⟨⟨(R Z908 u26 26),(R (zp true [14,28,31] [] 0 0 (by decide)) u79 79),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1110,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),Z1110,Z1110⟩,⟨Z2029,(zp false [24,54] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨(R u120 Z2867 120),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [37,61] [32] 0 1 (by decide)) u102 102),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u90 Z1283 90),(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z576 16),(zp true [11,31,61] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1581,(zp false [3,39] [46] 0 1 (by decide)),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(zp false [17,20,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u84 Z971 84),(R (zp true [14,35,47] [] 0 0 (by decide)) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨bk107.1.1.2.2.1.2,(zp false [18,33] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 (R u84 Z2667 84) 120),(zp false [20,39,53] [] 0 0 (by decide)),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩,(zb 41 1 (by decide))⟩,⟨⟨Z1150,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1150,Z1150⟩,⟨(R u8 Z2058 8),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2883 120),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R (zp true [11,14] [16] 1 0 (by decide)) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1155,(zp true [22,31,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2080,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨(R u120 Z2888 120),(zp false [30,33,39] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [38,61] [32] 0 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1342 90),(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,30,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,bk109.2.2.1.2.1⟩,⟨⟨Z589,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z589,Z589⟩,⟨Z1586,(zp false [3,57] [46] 0 1 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 10 3 (by decide))⟩,⟨⟨(R u84 Z1016 84),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1837,(zp false [18,57] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R u120 (R u84 Z2673 84) 120),(zp false [20,53,57] [] 0 0 (by decide)),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [14,37] [32] 0 1 (by decide)) u79 79) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,(zp true [26,28,31] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2178,(zp false [51,53] [46] 0 1 (by decide)),Z2178,Z2178⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R u8 Z359 8),(R (zp true [11,14,22] [] 0 0 (by decide)) u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1407 u92 92),(zp true [35,38,47] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [14,21,28] [] 0 0 (by decide)) u79 79),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1625,(zp false [6,39] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 18 3 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u127 127),Z1042,Z1042⟩,⟨Z1885,(zp false [20,51] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2734,(zp false [23,30,33] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [22,47] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1193,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1193,Z1193⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1471,(zp true [38,47,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.2.1.1.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zu 63 0 [62,61,59] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,22,47] [] 0 0 (by decide)) u79 79),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1643,(zp false [9,53] [40] 1 0 (by decide)),Z1643,Z1643⟩,⟨Z2575,(zp false [18,51,63] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 24 2 (by decide))⟩,⟨⟨Z1093,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1093,Z1093⟩,⟨(R Z1967 u6 6),(zp false [23,33] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2808 u56 56),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩,(zb 56 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(zp true [31,59] [32] 0 1 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u120 Z1236 120),(zp true [28,41,47] [] 0 0 (by decide)),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,28,35] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1540 u14 14) u26 26),(zp false [3,6] [46] 0 1 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨Z2482,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2482,Z2482⟩,(R u120 (zu 63 1 [59,55,31] (by decide)) 120)⟩,⟨⟨(R u90 Z927 90),(R (zp true [14,28,61] [] 0 0 (by decide)) u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1755,(zp false [17,53] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨(R (R Z2651 u20 20) u56 56),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,(zb 35 2 (by decide))⟩,⟨⟨(R u70 Z1124 70),(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2043,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z2043,Z2043⟩,⟨(R u120 Z2872 120),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(zb 61 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1159,(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨(R (R Z2097 u72 72) u102 102),(zp false [30,33] [46] 0 1 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u120 Z2892 120),(zp false [33,39,53] [] 0 0 (by decide)),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u8 Z308 8),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk45.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 61 0 [60,57,53] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1590,(zp false [6,17] [46] 0 1 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.1.1,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R u84 Z1022 84),(R (zp true [14,38,47] [] 0 0 (by decide)) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1853,(zp false [20,24] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 44 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u79 79),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1181,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1181,Z1181⟩,⟨Z2203,(zp false [53,57] [46] 0 1 (by decide)),Z2203,Z2203⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨(R u8 Z363 8),(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1411 u92 92),(zp true [35,47,61] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1629,(zp false [6,54] [40] 1 0 (by decide)),Z1629,Z1629⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1065,(zp true [21,26,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1889,(zp false [20,54] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2754,(zp false [23,33,39] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [22,62] [16] 1 0 (by decide)) u127 127),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1198,(zp true [28,31,41] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u78 Z486 78),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1505,(zp true [41,47,59] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp false [17,20] [40] 1 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,23,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 27 3 (by decide))⟩,⟨⟨Z1097,(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),Z1097,Z1097⟩,⟨Z2012,(zp false [23,53] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨(R Z2812 u56 56),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z194,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z194,Z194⟩,⟨(R u120 (R u84 Z1245 84) 120),(zp true [28,59,61] [] 0 0 (by decide)),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,28,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1573,(zp false [3,20] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨(R Z2486 u80 80),(zp false [17,20,23] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z959 u20 20),(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1779 u102 102),(zp false [18,20] [40] 1 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2659 120),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u70 Z1133 70),(zp true [22,26,28] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2048,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2048,Z2048⟩,⟨(R u120 Z2876 120),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [14,26] [16] 1 0 (by decide)) u79 79),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1163,(R (zp true [22,38,62] [] 0 0 (by decide)) u127 127),Z1163,Z1163⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [30,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2916,(zp false [39,51,53] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨Z345,(zp true [47,61] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1361,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1361,Z1361⟩,⟨(R u45 Z2312 45),(zp false [3,39,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(zp true [11,47,59] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1600,(zp false [6,23] [40] 1 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u84 Z1031 84),(R (zp true [14,41,47] [] 0 0 (by decide)) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1863,Z1863⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (R (zp true [14,62] [32] 0 1 (by decide)) u79 79) u127 127),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1185,(zp true [26,31,59] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨bk43.1.2.2.2.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2329,(zp false [6,20,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(zu 62 0 [60,54,30] (by decide))⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [14,21,61] [] 0 0 (by decide)) u79 79),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1634,(zp false [9,18] [46] 0 1 (by decide)),Z1634,Z1634⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 21 0 (by decide))⟩,⟨⟨Z1071,(zp true [21,28,47] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,63] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2764 120),(zp false [23,39,51] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [28,47] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u8 Z1209 8),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 59 0 [58,57,51] (by decide))⟩,⟨⟨(R u78 Z496 78),(zp true [11,22,47] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1514 u94 94),(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,33,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 63 0 [61,47,31] (by decide))⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp false [17,24] [46] 0 1 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.2.1.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 29 3 (by decide))⟩,⟨⟨Z1104,(R (R (zp true [21,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1104,Z1104⟩,⟨Z2020,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R u120 Z2820 120),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1278 u26 26),(zp true [31,35,47] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z565,(zp true [11,31,41] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1578,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u84 Z968 84),(R (zp true [14,31,61] [] 0 0 (by decide)) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1784,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨(R u84 Z2663 84),(zp false [20,30,53] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 38 2 (by decide))⟩,⟨⟨(R Z1143 u94 94),(zp true [22,28,38] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u8 Z2053 8),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2880 120),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [14,28] [32] 0 1 (by decide)) u79 79),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1167,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1167,Z1167⟩,⟨Z2155,(zp false [33,63] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2946,(zp false [51,53,63] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),(R (R Z350 u72 72) u79 79),(R (R Z350 u72 72) u79 79)⟩,⟨Z1371,(zp true [31,59,61] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.2.1.1.1.1,(zp false [6,9,20] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1621 u79 79) u127 127),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u84 Z1038 84),(R (zp true [14,47,61] [] 0 0 (by decide)) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1876,(zp false [20,33] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zp true [21,59] [32] 0 1 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1189,(zp true [26,41,47] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,6,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u90 (zu 57 1 [61,41,25] (by decide)) 90)⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,21,22] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1467,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),Z1467,Z1467⟩,⟨bk45.2.1.2.2.1,(zp false [6,23,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (zp true [14,22,31] [] 0 0 (by decide)) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1639 16),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 23 2 (by decide))⟩,⟨⟨Z1083,(zp true [21,31,41] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1960,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1960,Z1960⟩,⟨(R Z2785 u102 102),(zp false [23,53,63] [] 0 0 (by decide)),(R Z2785 u102 102),(R Z2785 u102 102)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zp true [31,38] [32] 0 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1229,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1229,Z1229⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,20,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1521,(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),Z1521,Z1521⟩,⟨Z2435,(zp false [9,17,23] [] 0 0 (by decide)),Z2435,Z2435⟩,(R u120 (zu 63 1 [61,55,47] (by decide)) 120)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2626,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩,(zb 33 4 (by decide))⟩,⟨⟨Z1113,(zp true [21,41,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z2032,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z2032,Z2032⟩,⟨(R u120 Z2868 120),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u90 Z1286 90),(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1582,(zp false [3,51] [46] 0 1 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z979,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z979,Z979⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,39] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u84 Z2669 84),(zp false [20,39,63] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 41 3 (by decide))⟩,⟨⟨Z1151,(zp true [22,31,35] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2060,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2060,Z2060⟩,⟨(R u120 Z2884 120),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩,(R (zp true [11,14] [32] 0 0 (by decide)) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1156,(zp true [22,31,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u120 Z2081 120),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2889 120),(zp false [30,33,51] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1343 90),(zp true [31,38,41] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1587,(zp false [3,63] [46] 0 1 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨(R u84 Z1018 84),(R (R (zp true [14,37,59] [] 0 0 (by decide)) u79 79) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1840,(zp false [18,63] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨(R u84 Z2674 84),(zp false [20,53,63] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),Z35,Z35⟩,⟨Z1178,(zp true [26,28,47] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2195,(zp false [51,54] [46] 0 1 (by decide)),Z2195,Z2195⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R u8 Z360 8),(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1408 u92 92),(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [14,21,31] [] 0 0 (by decide)) u79 79),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1626,(zp false [6,51] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨Z1044,(zp true [21,22,26] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1886,(zp false [20,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2742,(zp false [23,30,51] [] 0 0 (by decide)),Z2742,Z2742⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [22,47] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1194,(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),Z1194,Z1194⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R Z483 u26 26),(zp true [11,21,47] [] 0 0 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1477,(zp true [38,47,61] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,22,59] [] 0 0 (by decide)) u79 79),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u16 Z1644 16),(zp false [9,53] [46] 0 1 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z1094,(zp true [21,35,47] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R Z1969 u6 6),(zp false [23,39] [46] 0 1 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2809 u56 56),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(zb 56 4 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [31,61] [16] 1 0 (by decide)),Z182,Z182⟩,⟨(R u84 Z1238 84),(zp true [28,47,59] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1541 u26 26),(zp false [3,9] [46] 0 1 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R Z2483 u80 80),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zu 63 1 [59,47,31] (by decide))⟩,⟨⟨Z936,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u127 127),Z936,Z936⟩,⟨Z1771,(zp false [17,54] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨(R Z2652 u20 20),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 35 3 (by decide))⟩,⟨⟨(R u70 Z1127 70),(zp true [21,59,61] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2044,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2044,Z2044⟩,⟨(R u120 Z2873 120),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩,(zb 61 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1160,(zp true [22,38,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2102,(zp false [30,51] [46] 0 1 (by decide)),Z2102,Z2102⟩,⟨Z2893,(zp false [33,39,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z309 8),(zp true [47,59] [16] 1 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(zp true [31,41,47] [] 0 0 (by decide)),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk45.2.1.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [11,38,47] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1591,(zp false [6,18] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u84 Z1025 84),(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1856,Z1856⟩,⟨bk49.2.2.1.2.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1182,(zp true [26,31,38] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2204,(zp false [53,63] [40] 1 0 (by decide)),Z2204,Z2204⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u79 79) u102 102),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1420,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1420,Z1420⟩,⟨bk109.1.2.1.1.2,(zp false [6,20,33] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨(R u16 Z783 16),(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1630,(zp false [6,54] [46] 0 1 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1067,(zp true [21,26,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1890,(zp false [20,57] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R Z2756 u56 56),(zp false [23,33,51] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1199,(zp true [28,31,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u90 Z488 90),(zp true [11,22,31] [] 0 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1506,(zp true [41,47,61] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨Z2382,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2382,Z2382⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1673 u92 92) u94 94),(zp false [17,20] [46] 0 1 (by decide)),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨bk49.2.1.1.1.2.2,(zp false [20,23,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1099,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1099,Z1099⟩,⟨Z2015,(zp false [23,54] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨(R u120 Z2816 120),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [35,47] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1254,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1254,Z1254⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,31,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1574,(zp false [3,20] [46] 0 1 (by decide)),Z1574,Z1574⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z960 u20 20),(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1780 u102 102),(zp false [18,20] [46] 0 1 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2660 120),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 37 4 (by decide))⟩,⟨⟨Z1134,(zp true [22,26,31] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z2049,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨(R u120 Z2877 120),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [14,26] [32] 0 0 (by decide)) u79 79),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1164,(zp true [22,41,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [33,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.1.1,(zp false [39,53,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1362,(zp true [31,47,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,47,61] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1603,(zp false [6,23] [46] 0 1 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u84 Z1034 84),(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1864,(zp false [20,30] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.1.1.1,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [21,47] [16] 1 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1186,(zp true [26,31,61] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 62 0 [58,54,30] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [14,21,62] [] 0 0 (by decide)) u79 79) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1636,(zp false [9,20] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 21 3 (by decide))⟩,⟨⟨Z1072,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1072,Z1072⟩,⟨(R Z1939 u102 102),(zp false [23,24] [46] 0 1 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2771 120),(zp false [23,39,53] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [28,47] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u8 Z1215 8),(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 59 0 [58,51,27] (by decide))⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [11,22,59] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1515 u94 94),(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,33,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨(R Z906 u20 20),(R (zp true [14,26,47] [] 0 0 (by decide)) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1106,(zp true [21,38,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2021,(zp false [24,33] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2823 120),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u120 Z2823 120),(R u120 Z2823 120)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1279 u26 26),(zp true [31,35,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z568,(zp true [11,31,47] [] 0 0 (by decide)),Z568,Z568⟩,⟨Z1579,(zp false [3,30] [46] 0 1 (by decide)),Z1579,Z1579⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u84 Z969 84),(R (R (zp true [14,31,62] [] 0 0 (by decide)) u79 79) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u84 Z2664 84),(zp false [20,33,39] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 38 3 (by decide))⟩,⟨⟨Z1148,(zp true [22,28,47] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z2054,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨(R u120 Z2881 120),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩,(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [14,31] [16] 1 0 (by decide)) u79 79),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1168,(zp true [22,59,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2175,(zp false [39,53] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2949,(zp false [53,57,63] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R (zp true [61,62] [16] 1 0 (by decide)) u127 127),(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,⟨Z1383,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z1383,Z1383⟩,⟨bk109.1.2.2.1.2,(zp false [6,9,23] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R Z1622 u79 79) u127 127),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨bk49.1.2.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u127 127),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1879,(zp false [20,39] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1190,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),Z1190,Z1190⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,21,31] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1468,(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),Z1468,Z1468⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R (zp true [14,22,37] [] 0 0 (by decide)) u79 79) u102 102),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1640,(zp false [9,33] [46] 0 1 (by decide)),Z1640,Z1640⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 23 5 (by decide))⟩,⟨⟨Z1089,(zp true [21,31,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1964,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1964,Z1964⟩,⟨Z2787,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zp true [31,41] [32] 0 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u120 Z1231 120),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨(R u78 Z503 78),(zp true [11,26,47] [] 0 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1523,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨(R u16 Z2455 16),(zp false [9,20,63] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u120 (zu 63 1 [61,55,31] (by decide)) 120)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (zp true [14,28,38] [] 0 0 (by decide)) u79 79),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1731,(zp false [17,33] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨Z2628,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zb 33 5 (by decide))⟩,⟨⟨(R Z1119 u6 6),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2035,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z2035,Z2035⟩,⟨(R u120 Z2869 120),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.2,(zp true [38,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u90 Z1287 90),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk109.2.2.2.1.1⟩,⟨⟨Z579,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z579,Z579⟩,⟨Z1583,(zp false [3,53] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z980,(R (zp true [14,35,61] [] 0 0 (by decide)) u79 79),Z980,Z980⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u84 Z2670 84),(zp false [20,51,53] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 41 4 (by decide))⟩,⟨⟨Z1152,(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),Z1152,Z1152⟩,⟨(R u8 Z2062 8),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 Z2885 120),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R (zp true [11,14] [32] 0 1 (by decide)) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
