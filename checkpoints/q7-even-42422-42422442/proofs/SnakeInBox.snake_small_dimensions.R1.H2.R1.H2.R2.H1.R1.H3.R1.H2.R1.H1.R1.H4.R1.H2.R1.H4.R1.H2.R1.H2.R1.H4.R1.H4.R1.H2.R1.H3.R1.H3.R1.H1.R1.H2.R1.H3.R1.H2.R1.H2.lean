import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852675792889672658419772) (lf 57349) (lf 57349)) (node (lf 96218610196615) (lf 95667175669776) (lf 96218610196615) (lf 96218610196615)) (node (lf 106115691307167) (lf 136353669906516) (lf 106115691307167) (lf 106115691307167)) (node (lf 1827023) (lf 747687701855387684) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370119) (lf 3326229) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228243495) (lf 900806791724777500) (lf 4228243495) (lf 4228243495)) (node (lf 8486430125394151096454) (lf 122606955462698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 9445831934216913190948) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600842271574581174410) (lf 3391821) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 31339638579237) (lf 105563719991326) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532717199) (lf 6051198663690790535176) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 846774590507515954) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279119913) (lf 9372026949020989390894) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827033) (lf 8707628892800135020558) (lf 1827033) (lf 1827033)) (node (lf 112434528969722038816768052) (lf 9003083069142965534782) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1204363) (lf 9445881521099734106334) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 864774695634042904) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592317) (lf 950362884595482632) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 9002776810074652622884) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399556) (lf 3277089) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015105904783) (lf 819754091852234780) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035269) (lf 122607492333618) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 8560136018197622521894) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 1116979577328959518) (lf 64325524299813) (lf 64325524299813)) (node (lf 12396716465226540187664) (lf 6936723444023752441864) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9372026984762097385646) (lf 882808885621522488) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4093878293) (lf 10940039198) (lf 4093878293) (lf 4093878293)) (node (lf 16845873331) (lf 139650057355316) (lf 16845873331) (lf 16845873331)) (node (lf 8120901717) (lf 6567779561946705330196) (lf 8120901717) (lf 8120901717)) (lf 8523817079))) (node (node (node (lf 13221568645) (lf 141304358969585) (lf 13221568645) (lf 13221568645)) (node (lf 7046897705) (lf 95667712540696) (lf 7046897705) (lf 7046897705)) (node (lf 140750441922748) (lf 1044951121959649300) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 1062939679261130788) (lf 6778560549) (lf 6778560549))) (node (node (lf 112159850840196) (lf 3178801) (lf 112159850840196) (lf 112159850840196)) (node (lf 4362461225) (lf 1117002666804314140) (lf 4362461225) (lf 4362461225)) (node (lf 15772262603) (lf 950367286131720252) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1071950177184972842) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 3162479) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319459988) (lf 8855301938875533361192) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 696403) (lf 7010609499510527197192) (lf 696403) (lf 696403)) (node (lf 111225898279995991999184976) (lf 1071986461069115448) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 4362330137) (lf 13087801408) (lf 4362330137) (lf 4362330137)) (node (lf 1548349) (lf 900825486912454720) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 7674611227969055965204) (lf 680011) (lf 680011)) (lf 70926621024313))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 109961363914776) (lf 15771984011) (lf 15771984011)) (node (lf 125908377247941) (lf 1044957720103157796) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 9445588739837034741796) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 3211577) (lf 96216999387275) (lf 96216999387275)) (node (lf 11289650596080848748562) (lf 6715371534432717832222) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14832771277) (lf 1062965523690389572) (lf 14832771277) (lf 14832771277)) (node (lf 130307833233612) (lf 9002866885365735079978) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268893331) (lf 3506553) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220062870) (lf 1144006672785571880) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470204565) (lf 9445795890026731372552) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 8560226102284798001212) (lf 1990771) (lf 1990771))) (node (node (lf 3557105701) (lf 756683904920027152) (lf 3557105701) (lf 3557105701)) (node (lf 35738356146207) (lf 131954818023496) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056395) (lf 1098959680723943444) (lf 2056395) (lf 2056395)) (lf 1153058410315284696)))) (node (node (node (node (lf 90119) (lf 114852675792886373586534460) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 9150404794865009737744) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292319) (lf 1080980467123880020) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 8560036937906308562980) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 3375389) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449600047) (lf 86869740339228) (lf 7449600047) (lf 7449600047)) (node (lf 57729259986953) (lf 950367284923760682) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 6936777503711955402790) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973577) (lf 3359055) (lf 1140973577) (lf 1140973577)) (node (lf 33538661834773) (lf 9371810767442782191646) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297806) (lf 8707529810309797806088) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 1071954575231483954) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118757524684948) (lf 819744752043212816) (lf 118757524684948) (lf 118757524684948)) (node (lf 66524816023577) (lf 9150449850652492824628) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 7231970431693979353102) (lf 1728711) (lf 1728711)) (node (lf 134706483601589) (lf 9445777915210640457808) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 6715326495137909162008) (lf 2751782921) (lf 2751782921)) (node (lf 4362575929) (lf 1062965519663857672) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 7231925407792333471780) (lf 1990819) (lf 1990819))) (node (node (lf 1269899) (lf 3309861) (lf 1269899) (lf 1269899)) (node (lf 131404458746023) (lf 864791188308672540) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668971721) (lf 1099000916571226162) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063144) (lf 9445579733737291612198) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 8855220874082240544808) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595529) (lf 765686707202113544) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211053) (lf 1071960072789655608) (lf 7584211053) (lf 7584211053))) (node (node (lf 86441664369572064459407374) (lf 878307491728326696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819259547) (lf 9150449851752004452406) (lf 12819259547) (lf 12819259547)) (node (lf 8120901657) (lf 7231862348601457147924) (lf 8120901657) (lf 8120901657)) (lf 17114800375))) (node (node (node (lf 11074183301) (lf 141304291852528) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 98966247473176) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 1153037513016737812) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 7010609514903689986084) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3162419) (lf 1171471) (lf 1171471)) (node (lf 7583834159) (lf 113258019799068) (lf 7583834159) (lf 7583834159)) (node (lf 8634004080183119200394) (lf 1044951124644003900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 7231970447087142141994) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 3457393) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 109962437656616) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 8707709954294892953608) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 7231979464182001549372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 4362313745) (lf 13826023502) (lf 4362313745) (lf 4362313745)) (node (lf 4362575901) (lf 927847084676726848) (lf 4362575901) (lf 4362575901)) (node (lf 1007643) (lf 9445498659048394145812) (lf 1007643) (lf 1007643)) (lf 113643491687329514818043960))) (node (node (node (lf 7305658333200028598407) (lf 3227913) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 892971) (lf 113259898847256) (lf 892971) (lf 892971)) (node (lf 7822338331541218279556) (lf 1099000915631702052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 9002893903664964468772) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431687) (lf 3211583) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920813158002606098) (lf 7084333437505344225310) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15906611405) (lf 1071984269629177960) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574799) (lf 8560226092389193351210) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 3375485) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813337) (lf 105564793733166) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 6272631653468280750094) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 8707908141265799938108) (lf 16443662515) (lf 16443662515))) (node (node (lf 810740302977712260) (lf 1143993478645252112) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216672815) (lf 113263388508236) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 8707709960891962720276) (lf 1810525) (lf 1810525)) (lf 2056315)))) (node (node (node (node (lf 1138821) (lf 115457138711704186097745982) (lf 1138821) (lf 1138821)) (node (lf 127005875298439) (lf 112159850332176) (lf 127005875298439) (lf 127005875298439)) (node (lf 17114325151) (lf 16644014200) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 9445480653445977653284) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3490077) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 864783491727163420) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 1062965521945559082) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 1044926379994841126) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 139273) (lf 3490127) (lf 139273) (lf 139273)) (node (lf 64324987412501) (lf 9371873817837565493278) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 738665109437841416) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 8707709977384637136946) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269787) (lf 107212584484888) (lf 1269787) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 918833288352202804) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2023647) (lf 8781496933888400261134) (lf 2023647) (lf 2023647)) (node (lf 134705544077493) (lf 9003074085033454960744) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483101701) (lf 70927023841345) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 6641584554839210524696) (lf 57727112241161) (lf 57727112241161)) (node (lf 8657575997) (lf 122605076414478) (lf 8657575997) (lf 8657575997)) (node (lf 7852597349) (lf 8781451909986754379812) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3227943) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 927847081589604380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7969930299079227113608) (lf 127558314950712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 9445804913718660546598) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 9150395800859894513704) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 8560054936911655288840) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584211025) (lf 1071961172301299768) (lf 7584211025) (lf 7584211025))) (node (node (lf 999903581552459926) (lf 13087653934) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12013887643) (lf 131953610063926) (lf 12013887643) (lf 12013887643)) (node (lf 16711885001) (lf 9002749779680795328532) (lf 16711885001) (lf 16711885001)) (lf 16577880247))) (node (node (node (lf 2617319431) (lf 3162371) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580068) (lf 100065759117336) (lf 127554691580068) (lf 127554691580068)) (node (lf 46734412161093) (lf 950357388916310052) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8707709969688055742500) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3391797) (lf 43432789811215) (lf 43432789811215)) (node (lf 925737) (lf 16643981340) (lf 925737) (lf 925737)) (node (lf 12249052440094493458500) (lf 1071972722408276028) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584194637) (lf 8781496949281563050026) (lf 7584194637) (lf 7584194637))) (node (node (lf 954862087250813074) (lf 3195253) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642841255) (lf 8855364989270316662824) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 7674701293364533772296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 9002866895261339729980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 12885917760) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 8707664924895688933396) (lf 2056413) (lf 2056413)) (lf 136905775554793))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 892965) (lf 131951596797976) (lf 892965) (lf 892965)) (node (lf 1630279) (lf 1004396186532397094) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9002947946860493013028) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3195205) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 98966650126366) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 1099008066416705644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361578709332567834670) (lf 8707908131370195288106) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282159239) (lf 3473789) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 113261375242286) (lf 66524816023607) (lf 66524816023607)) (node (lf 729159) (lf 8707601871202370748430) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 8781713131959281877052) (lf 2007157) (lf 2007157))) (node (node (lf 1026919682161262724) (lf 6420223621556246741008) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11732696719620923834398) (lf 13691224140) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8389369933) (lf 9445588731040941719572) (lf 8389369933) (lf 8389369933)) (lf 2089211)))) (node (node (node (node (lf 1138823) (lf 141304358985919) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 136349106503696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551768223) (lf 1144050653250683000) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925351) (lf 7010528450110397169700) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 864786790262095900) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 1099000916034355242) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1153012772662345766) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940559) (lf 3391829) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 131951999451166) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 8560027915313891016712) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 9003074055346641010738) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302683) (lf 286748) (lf 1302683) (lf 1302683)) (node (lf 12819341467) (lf 9150539922645040398388) (lf 12819341467) (lf 12819341467)) (node (lf 2023575) (lf 8781713106670514438158) (lf 2023575) (lf 2023575)) (node (lf 9150688575524852891828) (lf 9445831973799331790956) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4630814725) (lf 70926889590897) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 92369177608216) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744829) (lf 950349691261059092) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693637) (lf 855774093315080228) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758505099) (lf 3195179) (lf 13758505099) (lf 13758505099)) (node (lf 385065) (lf 1116998268757737500) (lf 385065) (lf 385065)) (node (lf 8560262142083443753096) (lf 134154579509304) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 846770192461004842) (lf 16846266603) (lf 16846266603))) (node (node (lf 83417800140907063963435012) (lf 3228009) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 9371765736944066543656) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 1044909887320424456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584194641) (lf 1062963868517138488) (lf 7584194641) (lf 7584194641))) (node (node (lf 2080612377) (lf 13087703092) (lf 2080612377) (lf 2080612377)) (node (lf 1126004373065187482) (lf 1144014369366966326) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 778333) (lf 6567806583544469602324) (lf 778333) (lf 778333)) (lf 9372063017957968363702))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 950362886474530852) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 7674701308757696561188) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370723237347941498886) (lf 3424567) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362412049) (lf 131949717749788) (lf 4362412049) (lf 4362412049)) (node (lf 13758980293) (lf 1153037515701092412) (lf 13758980293) (lf 13758980293)) (node (lf 1080994218402152652) (lf 7674701312056231444522) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 136350717116456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311307415701) (lf 8707800026287440527368) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 8707746011679214305340) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1368227) (lf 1597564) (lf 1368227) (lf 1368227)) (node (lf 12886450356) (lf 1116998269026631744) (lf 12886450356) (lf 12886450356)) (node (lf 1826971) (lf 855765297222058004) (lf 1826971) (lf 1826971)) (lf 136905641238745))) (node (node (node (lf 84122371432583) (lf 3178773) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154468903) (lf 1080947481775046680) (lf 3154468903) (lf 3154468903)) (node (lf 13490512007) (lf 1062965521677123622) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 9445777891021384646692) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198828687) (lf 3408201) (lf 113811198828687) (lf 113811198828687)) (node (lf 16308953267) (lf 100066161770526) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 1153055659186454644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735787) (lf 9445795908718429044778) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825410069) (lf 3383707) (lf 3825410069) (lf 3825410069)) (node (lf 35737953542185) (lf 136351119769646) (lf 35737953542185) (lf 35737953542185)) (node (lf 974919) (lf 8707610878401625505806) (lf 974919) (lf 974919)) (node (lf 66528305913909) (lf 9445831947411052724284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88859811120685952419553314) (lf 7379454313390888255504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114341567) (lf 136353267253326) (lf 17114341567) (lf 17114341567)) (node (lf 14832795852) (lf 9445804903823055896596) (lf 14832795852) (lf 14832795852)) (lf 70926889558077))))) (node (node (node (node (node (lf 90117) (lf 114852675792889672658288700) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 8855220860888101011472) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117039) (lf 14228095060) (lf 140200686117039) (lf 140200686117039)) (node (lf 2089183) (lf 6936723459416915230756) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111943) (lf 3375385) (lf 110512261111943) (lf 110512261111943)) (node (lf 3154436111) (lf 918821190502694940) (lf 3154436111) (lf 3154436111)) (node (lf 1646665) (lf 950362886877184042) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 6936741474914936373286) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7600842271574581174406) (lf 3440973) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339638579221) (lf 8855301933377975222302) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405532684431) (lf 6272559592575707807752) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058031) (lf 855781789896474674) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280490633) (lf 3539327) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279119897) (lf 100067638165556) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777863) (lf 9002776797980024717326) (lf 1777863) (lf 1777863)) (node (lf 112434676557187076642734132) (lf 9445804930211334963268) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1335435) (lf 9445881521099733975230) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 900803493189877784) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592313) (lf 950373879711924232) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 9445498667844487168036) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3178789) (lf 1138699) (lf 1138699)) (node (lf 131404458746027) (lf 864790088797028380) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455598217) (lf 950362887414054962) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 8707709970787567370278) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 3359063) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 6715398561528040243240) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858317001) (lf 7674593206973476683784) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372022478413690945710) (lf 936852081955274808) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10478164998020038606868) (lf 13087522846) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684976283) (lf 9150666023434607001652) (lf 12684976283) (lf 12684976283)) (node (lf 5973385241) (lf 738671706507608084) (lf 5973385241) (lf 5973385241)) (lf 8121147447))) (node (node (node (lf 1220741) (lf 141304358969537) (lf 1220741) (lf 1220741)) (node (lf 7046766601) (lf 7084360455804573614104) (lf 7046766601) (lf 7046766601)) (node (lf 17181450430) (lf 1062965520469164052) (lf 17181450430) (lf 17181450430)) (node (lf 15906709733) (lf 1071946878650089508) (lf 15906709733) (lf 15906709733))) (node (node (lf 13691388042) (lf 3211569) (lf 13691388042) (lf 13691388042)) (node (lf 3154452497) (lf 109959484866588) (lf 3154452497) (lf 3154452497)) (node (lf 13758980235) (lf 1004410481660166204) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1098971775351849002) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 9150449844055423057960) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 7231970428395444469768) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 1099008059235991608) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4362330129) (lf 1080971125838446656) (lf 4362330129) (lf 4362330129)) (node (lf 4362575925) (lf 112163071557696) (lf 4362575925) (lf 4362575925)) (node (lf 1007699) (lf 8560054943508725055508) (lf 1007699) (lf 1007699)) (lf 113643749955258445950943320))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 112160387203096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 117111747289221) (lf 1062965521542905892) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 7674728330355460833316) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 3277113) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158069854242) (lf 7084306415907579953182) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 15906513101) (lf 1153037516237963332) (lf 15906513101) (lf 15906513101)) (node (lf 131957302001868) (lf 7674728333653995716650) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10671562903) (lf 3539321) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 6272559595874242691086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679219) (lf 8707800054874742849596) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274414891845003001860) (lf 783705503086903312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823350956079) (lf 136352864600136) (lf 69823350956079) (lf 69823350956079)) (node (lf 1663131) (lf 1153002877057695764) (lf 1663131) (lf 1663131)) (lf 1121531563521933528)))) (node (node (node (node (lf 155655) (lf 2089087) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 136355548954736) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 8707610890496253411364) (lf 942183) (lf 942183))) (node (node (lf 92919001325701) (lf 3391773) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449468943) (lf 1144001175226662940) (lf 7449468943) (lf 7449468943)) (node (lf 57729796874309) (lf 950373881993625642) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 846767993437749286) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140973577) (lf 3408207) (lf 1140973577) (lf 1140973577)) (node (lf 64325524299827) (lf 109961766567966) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125265038) (lf 6125057697579801018376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 1098976173398360114) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 972861642219094152) (lf 10939924496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279021593) (lf 864790092823658548) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023635) (lf 7674692289463813898254) (lf 2023635) (lf 2023635)) (node (lf 136905641205973) (lf 8781713142954398154832) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 7158066364012550996100) (lf 2105473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 7084261376612771282968) (lf 7046766631) (lf 7046766631)) (node (lf 4362575929) (lf 1071972718918615048) (lf 4362575929) (lf 4362575929)) (node (lf 1597603) (lf 7674647265562168016932) (lf 1597603) (lf 1597603))) (node (node (lf 1400971) (lf 3326245) (lf 1400971) (lf 1400971)) (node (lf 131403384938639) (lf 12214255644) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 1153044112099770418) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 9445588740936546369574) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460787) (lf 9371729708147047514152) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858284177) (lf 6936741458422261956616) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 1098981670956531768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421577519247) (lf 11275624488) (lf 87421577519247) (lf 87421577519247)) (node (lf 16845889715) (lf 109963377180726) (lf 16845889715) (lf 16845889715)) (node (lf 14564368585) (lf 7674584206371291693076) (lf 14564368585) (lf 14564368585)) (lf 16712130791))) (node (node (node (lf 13221666949) (lf 141304291852480) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9150395792063801491480) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 1004393987374891044) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 7231970443788607258660) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3195187) (lf 17043571204107) (lf 17043571204107)) (node (lf 7583686673) (lf 14227767324) (lf 7583686673) (lf 7583686673)) (node (lf 1679437) (lf 1044957721713770556) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7674692304856976687146) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 9371846801737359360040) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 8781496930589865377800) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8560145037491505184828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4362280977) (lf 14228414548) (lf 4362280977) (lf 4362280977)) (node (lf 8389140541) (lf 116561118134336) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 801722101290909716) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 113643749955258445145505848))) (node (node (node (lf 1122313) (lf 3260681) (lf 1122313) (lf 1122313)) (node (lf 4093992997) (lf 116558433779736) (lf 4093992997) (lf 4093992997)) (node (lf 8412634141899923931268) (lf 1153037514090479652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 9445615761434799013924) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 3350935) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 95668115193886) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1153049062921994344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 8707800044979138199594) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282159251) (lf 3391869) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 8855301942174068244526) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002017000365523092) (lf 738668407972724750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846348531) (lf 8781695117560772362300) (lf 16846348531) (lf 16846348531))) (node (node (lf 1026919682362613922) (lf 7084261372214724771856) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 69823216672799) (lf 116561923440716) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 9002857866071852417044) (lf 6241820749) (lf 6241820749)) (lf 8523849851)))) (node (node (node (node (lf 1204357) (lf 115457138711701987074490430) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 113259361976336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015642808479) (lf 139654620758136) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990885) (lf 6567806592340562624548) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3522845) (lf 110512261177481) (lf 110512261177481)) (node (lf 61027123585067) (lf 11274616860) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135754527527676485877828) (lf 1071972721200316458) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 1062940778772758566) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5435957257) (lf 3244369) (lf 5435957257) (lf 5435957257)) (node (lf 33538930286629) (lf 116558836432926) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434573) (lf 6936714436824497684488) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452463) (lf 8781496953679609561138) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080612379) (lf 10939990040) (lf 2080612379) (lf 2080612379)) (node (lf 94300641436780481642561560) (lf 113261777895476) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1826967) (lf 9002857862773317533710) (lf 1826967) (lf 1826967)) (node (lf 1117027414004498644) (lf 9445795942803289505896) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4630585349) (lf 70927023808625) (lf 4630585349) (lf 4630585349)) (node (lf 3825541157) (lf 6715371531134182948888) (lf 3825541157) (lf 3825541157)) (node (lf 532537) (lf 950362884998135822) (lf 532537) (lf 532537)) (node (lf 7047258181) (lf 9002812838871671652388) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3260711) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 954868679756480540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560226109437932765320) (lf 129756532932664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 801734195918815274) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3162467) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 7084369471799921393704) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 7674647250169005228040) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695761) (lf 1098982770468175928) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459918) (lf 1080959579020197934) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16845791403) (lf 136351656640566) (lf 16845791403) (lf 16845791403)) (node (lf 14564270233) (lf 9445471637450629873684) (lf 14564270233) (lf 14564270233)) (lf 17114783975))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 9150404799263056248856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 97926681079912863791333380) (lf 1004400584444756004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8781496945983028166692) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863553039) (lf 3424565) (lf 43433863553039) (lf 43433863553039)) (node (lf 532497) (lf 1015836) (lf 532497) (lf 532497)) (node (lf 12249124504285802504266) (lf 1071979319478042684) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8389501005) (lf 9002857878166480322602) (lf 8389501005) (lf 8389501005))) (node (node (lf 7822230218758660702340) (lf 3277173) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 9371873823335123632168) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 7674728314962298044424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 9445588753031174275132) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 352291) (lf 16644333688) (lf 352291) (lf 352291)) (node (lf 68723570810909) (lf 139650862661696) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810587) (lf 9002812830075578630164) (lf 1810587) (lf 1810587)) (lf 141303956300009))) (node (node (node (lf 79791760605869319544422404) (lf 3244303) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 892989) (lf 136349643374616) (lf 892989) (lf 892989)) (node (lf 5302198343) (lf 122606687027238) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 9445669804630327558180) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955787) (lf 3260741) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308936883) (lf 9150395795362336374814) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 1153051261139943532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 9003056036550084984874) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6715326495144419672198) (lf 3506557) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 9371873826633658515502) (lf 31339772715033) (lf 31339772715033)) (node (lf 974937) (lf 8781388847497343172622) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 9003074060844199149628) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368103) (lf 6641584550441164013584) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 139651667968076) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 8707800032884510294036) (lf 6241755165) (lf 6241755165)) (lf 2056435)))) (node (node (node (node (lf 1204359) (lf 141304358953151) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 9664692240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 1004392885984198664) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 7674611236765148987428) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3473695) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105904807) (lf 11677319196) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107132035271) (lf 1153037514493132842) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 7010609516003201613862) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059465) (lf 3424597) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 136350046027806) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 8707601867903835865096) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 9445795913116475555890) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269907) (lf 1335324) (lf 1269907) (lf 1269907)) (node (lf 16845889725) (lf 131953475846196) (lf 16845889725) (lf 16845889725)) (node (lf 9076798002143725928598) (lf 9003074035555431710734) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1103514964915290292) (lf 9445831974898843418734) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1122437) (lf 70926889590849) (lf 1122437) (lf 1122437)) (node (lf 57728185999397) (lf 9150341748868272947224) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953567420) (lf 950352989795991572) (lf 12953567420) (lf 12953567420)) (node (lf 7315693605) (lf 882795691481956388) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758505093) (lf 3309867) (lf 13758505093) (lf 13758505093)) (node (lf 532527) (lf 105561438289948) (lf 532527) (lf 532527)) (node (lf 1663051) (lf 134155384815672) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 882798990016839722) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 3260777) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 846776247694688404) (lf 7600923341861002149928) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1080978823360118928) (lf 1062924286098341896) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8657969257) (lf 1062977062656868408) (lf 8657969257) (lf 8657969257))) (node (node (lf 2080612369) (lf 12215148598) (lf 2080612369) (lf 2080612369)) (node (lf 1126004373065121946) (lf 109964048269376) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 761939) (lf 765693304271880212) (lf 761939) (lf 761939)) (lf 2039929))) (node (node (node (lf 11208302727) (lf 3260675) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 105563317338136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 125907840344261) (lf 1004406082002976804) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 8707718976887310499876) (lf 7986864231) (lf 7986864231))) (node (node (lf 81605370723245044590043146) (lf 3506487) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 7583834153) (lf 136347764326428) (lf 7583834153) (lf 7583834153)) (node (lf 15906480331) (lf 1153044112770859068) (lf 15906480331) (lf 15906480331)) (node (lf 131957302051044) (lf 8560145027595900534826) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161190) (lf 11275305000) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704738771093) (lf 8781587002582412951560) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837136) (lf 8781532987974186729532) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1400995) (lf 17046986878) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 936830091722686484) (lf 1728715) (lf 1728715)) (lf 141303956185305))) (node (node (node (lf 92918464454791) (lf 3195157) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228243499) (lf 783713199668314140) (lf 4228243499) (lf 4228243499)) (node (lf 15503843527) (lf 1098994318696153126) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820872) (lf 9003074047650059616292) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 6420178585566483398790) (lf 3424585) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929043885775664726162) (lf 7379562407478526738462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967755) (lf 1153055659991761012) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 9003083058147849257002) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 31337759285257) (lf 3408255) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 11677958190) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 8781397854696597929998) (lf 974871) (lf 974871)) (node (lf 68727329300565) (lf 9445669818923978719294) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88859811084653856798556166) (lf 92368640737296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691372719) (lf 13825441870) (lf 106115691372719) (lf 106115691372719)) (node (lf 778319) (lf 9445831925420820168724) (lf 778319) (lf 778319)) (lf 70926889492541))))) (node (node (node (node (node (lf 155653) (lf 114852675792889672121417788) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 98965710602256) (lf 100616656707719) (lf 100616656707719)) (node (lf 140200686117023) (lf 139652204838996) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 7010510435711887654948) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432581) (lf 3424537) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449468967) (lf 10603446300) (lf 7449468967) (lf 7449468967)) (node (lf 57729259987013) (lf 1004406082405629994) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 8707628905994274553894) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842271574514024582) (lf 3457357) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64325255864371) (lf 9150449838557864919070) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297862) (lf 6936642379230459625480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 936846584397103154) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84122707067016) (lf 878285499884830736) (lf 84122707067016) (lf 84122707067016)) (node (lf 35737953443865) (lf 819754096549871668) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023641) (lf 8781451897892126474254) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 8707908152260916215888) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1597579) (lf 9445881521099197104318) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 10200776728) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592313) (lf 1004417075240370184) (lf 4362592313) (lf 4362592313)) (node (lf 1925283) (lf 801730897383931940) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3195173) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 12080021532) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906181) (lf 1062965522482430002) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 8781496947082539794470) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 7600842277067709333544) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 8560036922513145774088) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1044938474622779448) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 819747502097350696) (lf 1302559) (lf 1302559)) (node (lf 16845873323) (lf 1080962874937835572) (lf 16845873323) (lf 16845873323)) (node (lf 8120901705) (lf 6936714443421567451156) (lf 8120901705) (lf 8120901705)) (lf 8523800631))) (node (node (node (lf 1351813) (lf 141304358904001) (lf 1351813) (lf 1351813)) (node (lf 57728185999369) (lf 7379508360984463310872) (lf 57728185999369) (lf 57728185999369)) (node (lf 17181450428) (lf 1071972719723921428) (lf 17181450428) (lf 17181450428)) (node (lf 16443580645) (lf 1098968476816965668) (lf 16443580645) (lf 16443580645))) (node (node (lf 13691338884) (lf 3244337) (lf 13691338884) (lf 13691338884)) (node (lf 7583686697) (lf 13690830876) (lf 7583686697) (lf 7583686697)) (node (lf 15772278987) (lf 950373883201585212) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 1153014971685601322) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190661) (lf 3342703) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930803) (lf 864783495753891880) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 7674692286165279014920) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 1153051255569743928) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1946361873) (lf 13423370312) (lf 1946361873) (lf 1946361873)) (node (lf 35738221977629) (lf 113262583201856) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007691) (lf 8707628896098669903892) (lf 1007691) (lf 1007691)) (lf 113643749955258445950943288))) (node (node (node (lf 11208417415) (lf 3178761) (lf 11208417415) (lf 11208417415)) (node (lf 352293) (lf 8855355973274968883224) (lf 352293) (lf 352293)) (node (lf 125907840311429) (lf 1062972118612672548) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257831) (lf 8560172045895129923620) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3309881) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 92369580261406) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832738501) (lf 1062965524495695952) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 8560172049193664806954) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3187075) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 6936642382528994508814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896691) (lf 8781587031169715273788) (lf 16577896691) (lf 16577896691))) (node (node (lf 99517145063557) (lf 864770297587531792) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956063) (lf 13422788680) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 7010609506107596963860) (lf 2056347) (lf 2056347)) (lf 1153058410315186392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634747998) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 8855301925681393827856) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 16107143280) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 8781397866791225835556) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3440925) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770743847) (lf 810740295393411100) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535120437257) (lf 1004417077522071594) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 855775192826708006) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 139279) (lf 3440975) (lf 139279) (lf 139279)) (node (lf 29140480991253) (lf 112160789856286) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 6272631650169745866760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485231) (lf 1153019369732112434) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118757524684936) (lf 9664225296) (lf 118757524684936) (lf 118757524684936)) (node (lf 94298575369917379513745432) (lf 109963242962996) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728663) (lf 8560136005003482988558) (lf 1728663) (lf 1728663)) (node (lf 136905641205941) (lf 9003074071839315427408) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1089541) (lf 70927023841401) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 86871619387416) (lf 31338833174537) (lf 31338833174537)) (node (lf 70922862567481) (lf 950352989393338382) (lf 70922862567481) (lf 70922862567481)) (node (lf 8929278100447367282850) (lf 8560090981101837107236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1663115) (lf 3162407) (lf 1663115) (lf 1663115)) (node (lf 131404458745999) (lf 1116992771199516700) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906121) (lf 116011093688376) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150634525732254580904) (lf 8707908129171172032550) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7084360464600666636328) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595473) (lf 7231889363602151653384) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211049) (lf 1153024867290284088) (lf 7584211049) (lf 7584211049))) (node (node (lf 105014032031887) (lf 13087604776) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819194011) (lf 112162400469046) (lf 12819194011) (lf 12819194011)) (node (lf 16711885013) (lf 8560027921910960783380) (lf 16711885013) (lf 16711885013)) (lf 16712130743))) (node (node (node (lf 13221798021) (lf 141304291786944) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 810731504132325400) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 950352990869733412) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 7674692301558441803812) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3227955) (lf 17043571204103) (lf 17043571204103)) (node (lf 532521) (lf 116556554731548) (lf 532521) (lf 532521)) (node (lf 59928820162629) (lf 1062965523153518652) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 8560136020396645777450) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 810731505810817156) (lf 3506545) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 112161460944936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 9002857859474782650376) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 8707718990081450033212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1297071879068254224) (lf 14228676692) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 68723839311901) (lf 131954281152576) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827037) (lf 6936777493816350752788) (lf 1827037) (lf 1827037)) (lf 113643749955257345633878072))) (node (node (node (lf 40134926016521) (lf 3293449) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315365931) (lf 9150539907251877609496) (lf 7315365931) (lf 7315365931)) (node (lf 8412670170696942895236) (lf 1153044111160246308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 8560226089090658467876) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124972175) (lf 3547567) (lf 113810124972175) (lf 113810124972175)) (node (lf 100617462112403) (lf 9371729702649489375262) (lf 100617462112403) (lf 100617462112403)) (node (lf 1695823) (lf 1071986467847127148) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 9002947950159027896362) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671546503) (lf 3416479) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 864786794288775214) (lf 35737953558569) (lf 35737953558569)) (node (lf 729171) (lf 6936714440123032567822) (lf 729171) (lf 729171)) (node (lf 16846315699) (lf 9003056046445689634876) (lf 16846315699) (lf 16846315699))) (node (node (lf 1026913085091496068) (lf 86871082516496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216607263) (lf 131955086458956) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369941) (lf 9445579723841686962196) (lf 8389369941) (lf 8389369941)) (lf 17114816755)))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 116557896908816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200551833775) (lf 17046683772) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876163) (lf 765702100364902436) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3359007) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810447) (lf 1080956277062172700) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877768) (lf 1071979318270083114) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 1071947978161717286) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (node (lf 33538930286613) (lf 9150539910550412492830) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523155985) (lf 7231862342004387381256) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407143362735) (lf 9002857882564526833714) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671579283) (lf 13087473688) (lf 10671579283) (lf 10671579283)) (node (lf 12819341491) (lf 116560312827956) (lf 12819341491) (lf 12819341491)) (node (lf 2023623) (lf 9445579720543152078862) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498612) (lf 9445804950002544263272) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 2483200005) (lf 70927023808577) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 7084306412609045069848) (lf 2751766537) (lf 2751766537)) (node (lf 8657575993) (lf 1062972117136277518) (lf 8657575993) (lf 8657575993)) (node (lf 7047258149) (lf 9445534696641506197540) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3309863) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 12885426204) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262138234951729288) (lf 129757338239032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 8707664936990316838954) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460773) (lf 100066832859176) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178546321) (lf 846751500763332616) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584194665) (lf 1153025966801928248) (lf 7584194665) (lf 7584194665))) (node (node (lf 999903581552427150) (lf 819754099167117364) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 855787295240175770) (lf 12214829110) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16711884953) (lf 747678905762365460) (lf 16711884953) (lf 16711884953)) (lf 17114783927))) (node (node (node (lf 4765048839) (lf 3195139) (lf 4765048839) (lf 4765048839)) (node (lf 127554691580040) (lf 819738703387082776) (lf 127554691580040) (lf 127554691580040)) (node (lf 97926681115941660810297348) (lf 116009483042852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 9002857874867945439268) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3522869) (lf 43433863667727) (lf 43433863667727)) (node (lf 925761) (lf 17046683676) (lf 925761) (lf 925761)) (node (lf 12249124504285802504260) (lf 1098994320172548156) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057873101) (lf 9445579735936314867754) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 116559507521576) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974708232082422267924) (lf 9002893888271801679880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419314385) (lf 7674728343549600366652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 417827) (lf 16644595832) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 9150666030031676768320) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 9445534687845413175316) (lf 1827019) (lf 1827019)) (lf 141303956283625))) (node (node (node (lf 79791760605869320014209030) (lf 3260687) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1351139265865924644) (lf 10201563160) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 13893181639) (lf 950362886608748582) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 8707908128071660404772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 3293509) (lf 96217938911367) (lf 96217938911367)) (node (lf 133602810945683) (lf 810734802667208734) (lf 133602810945683) (lf 133602810945683)) (node (lf 100949364644900102929465358) (lf 1153051261945249900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332567638062) (lf 9445777894319919530026) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 116559910174766) (lf 66524279136297) (lf 66524279136297)) (node (lf 680007) (lf 9445471634152094990350) (lf 680007) (lf 680007)) (node (lf 68727597867093) (lf 9445795918614033694780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30239724216359) (lf 6715371526736136437776) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 116562057658446) (lf 12953575599) (lf 12953575599)) (node (lf 8389369885) (lf 9003074038853966594068) (lf 8389369885) (lf 8389369885)) (lf 2056427)))) (node (node (node (node (lf 1335431) (lf 141304358887615) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 139647641436176) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 950352988990685192) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 8560054952304818077732) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3490079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218744414351) (lf 1080959575597105180) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 1153044111562899498) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 7231970444888118886438) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14026940553) (lf 3473749) (lf 14026940553) (lf 14026940553)) (node (lf 64325255864341) (lf 10604216350) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843385361) (lf 9445471630853560107016) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 9445831941913494585394) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269899) (lf 548892) (lf 1269899) (lf 1269899)) (node (lf 12685041835) (lf 136351522422836) (lf 12685041835) (lf 12685041835)) (node (lf 1777753) (lf 6125057704176870785044) (lf 1777753) (lf 1777753)) (lf 1117027413064843444))) (node (node (node (lf 10000343173) (lf 70926889525313) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 756688308603781144) (lf 57727112224777) (lf 57727112224777)) (node (lf 140750441922748) (lf 122605479067668) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 936838887815708708) (lf 7852564549) (lf 7852564549))) (node (node (lf 9664807044) (lf 3457325) (lf 9664807044) (lf 9664807044)) (node (lf 385041) (lf 1144019866924613660) (lf 385041) (lf 385041)) (node (lf 5302231115) (lf 140752454680632) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1044928579018096682) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 3309929) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098981675319574692) (lf 7822284270745919422504) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823360086160) (lf 1098953083654176776) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584161873) (lf 1099005860212703288) (lf 7584161873) (lf 7584161873))) (node (node (lf 4362330141) (lf 13087719478) (lf 4362330141) (lf 4362330141)) (node (lf 1126003272882405530) (lf 8855337980866691924032) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1007709) (lf 6936741465019331723284) (lf 1007709) (lf 1007709)) (lf 70926621122617))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 8855301930079440338968) (lf 11745452171) (lf 11745452171)) (node (lf 125908377215173) (lf 950367284521107492) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 8781505953182282924068) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723245044590043142) (lf 3522871) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11216124835161132302352) (lf 6420223629252828135454) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 130306155323589) (lf 1153037515835310142) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 8707718980185845383210) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691192343) (lf 3449251) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220161174) (lf 139649252048936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134705007206597) (lf 9002947931467330224136) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011731804368) (lf 9002893916859104002108) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1466531) (lf 17047249022) (lf 1466531) (lf 1466531)) (node (lf 35738356211743) (lf 113263120072776) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 1062930883168108564) (lf 2056403) (lf 2056403)) (lf 9445854497302812360920))) (node (node (node (lf 110510650499207) (lf 3277077) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154468879) (lf 810734797835190300) (lf 3154468879) (lf 3154468879)) (node (lf 13893165191) (lf 950357389318963242) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 9445795905419894161444) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7600770206283894702214) (lf 3457353) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 7527136360068471586846) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 6936615357632695353352) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090799) (lf 9445804915917683802154) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825410057) (lf 3441023) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023605) (lf 139649654702126) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038938879508502) (lf 6936741461720796839950) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329169461) (lf 8707908142365311565886) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691372703) (lf 139651802185806) (lf 106115691372703) (lf 106115691372703)) (node (lf 1040479) (lf 6272640672762163413028) (lf 1040479) (lf 1040479)) (lf 68727329366077))))) (node (node (node (node (node (lf 286725) (lf 114852565098911132447113276) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 100065222246416) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 9150666041026793046100) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 7674593222366639472676) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3522841) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228243471) (lf 1080950779503951900) (lf 4228243471) (lf 4228243471)) (node (lf 40136939708425) (lf 950363986388828202) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 801731996895559718) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 864777998195752990) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 7674512142180183867400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 1062947375842525234) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972861642219094152) (lf 107212047613968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023593) (lf 105565196386356) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777815) (lf 1071934784022183950) (lf 1777815) (lf 1777815)) (node (lf 136905641320629) (lf 8781695128555888640080) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1335443) (lf 9445881518900173848766) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 83571205439512) (lf 3825541159) (lf 3825541159)) (node (lf 532543) (lf 1044957718224109576) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 6936777502612443775012) (lf 1990851) (lf 1990851))) (node (node (lf 1171595) (lf 3260709) (lf 1171595) (lf 1171595)) (node (lf 105015105872015) (lf 1116991671687872540) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 1098994319501459506) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 9002857875967457067046) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 95668786282536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 9445480638052814864392) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 1062952873400696888) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 4228112399) (lf 864783498371137576) (lf 4228112399) (lf 4228112399)) (node (lf 12819259563) (lf 105565330604086) (lf 12819259563) (lf 12819259563)) (node (lf 5973286937) (lf 7010501419716539875348) (lf 5973286937) (lf 5973286937)) (lf 16712130803))) (node (node (node (lf 1613957) (lf 141303956250817) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 7822230218754297856024) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 1098994317488193556) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153011673150717988) (lf 15638241477) (lf 15638241477))) (node (node (lf 13691388036) (lf 3309873) (lf 13691388036) (lf 13691388036)) (node (lf 4362461201) (lf 13825064988) (lf 4362461201) (lf 4362461201)) (node (lf 13893197963) (lf 1004417078730031164) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 7010609518202224869418) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 3408241) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796967) (lf 9371810772940340330536) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 8560136001704948105224) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 1153055653616320568) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4362313753) (lf 13691805772) (lf 4362313753) (lf 4362313753)) (node (lf 68723839311925) (lf 8855365002464456196160) (lf 68723839311925) (lf 68723839311925)) (node (lf 614427) (lf 9002776801278559600660) (lf 614427) (lf 614427)) (lf 113643749955258445950812216))) (node (node (node (lf 13356032135) (lf 3211529) (lf 13356032135) (lf 13356032135)) (node (lf 499755) (lf 918817895189413912) (lf 499755) (lf 499755)) (node (lf 8412670172896167502018) (lf 1098994318561935396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 8707745998485074772004) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 3162431) (lf 96216999387271) (lf 96216999387271)) (node (lf 11289920812058490978322) (lf 9371702681051725103134) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15906480325) (lf 1071972723750453328) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574827) (lf 9445615764733333897258) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282175639) (lf 3219847) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 7822284274044454305838) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406036) (lf 6125057700878335901710) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846332147) (lf 9445669817824467091516) (lf 16846332147) (lf 16846332147))) (node (node (lf 125906229469349) (lf 9663905808) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638307647519) (lf 139651399532616) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 8560136008302017871892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1153058410180968664)))) (node (node (node (node (lf 1106053) (lf 115457138711704186634616894) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 109960827043856) (lf 127005338427527) (lf 127005338427527)) (node (lf 17114325167) (lf 139654083887216) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 9002758795676143108132) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3473693) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841409253391) (lf 819747494782369820) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 1044951123436044330) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 936839987327336486) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957263) (lf 3457359) (lf 5435957263) (lf 5435957263)) (node (lf 64324987412517) (lf 113260301500446) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 6567779555349635563528) (lf 1712209) (lf 1712209)) (node (lf 131407411798191) (lf 8560136024794692288562) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 118757524668552) (lf 13087408144) (lf 118757524668552) (lf 118757524668552)) (node (lf 94300641436780481776877608) (lf 112162266251316) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827015) (lf 8707709957593427836942) (lf 1827015) (lf 1827015)) (node (lf 136905641074869) (lf 8781713156148537688168) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1409359877) (lf 70927023841393) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 8855148807692109463576) (lf 57728185999399) (lf 57728185999399)) (node (lf 532541) (lf 1004396184921784334) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 8707664933691781955620) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3211559) (lf 10403045515) (lf 10403045515)) (node (lf 855780147877691534) (lf 100063880069148) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262142083443769540) (lf 122608163455032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 8781713119864653971494) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 98967321215016) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 7674611221371986198536) (lf 132505178579145) (lf 132505178579145)) (node (lf 8657969263) (lf 1062953972912341048) (lf 8657969263) (lf 8657969263))) (node (node (lf 999886538786652302) (lf 11678277678) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16845889707) (lf 116560447045686) (lf 16845889707) (lf 16845889707)) (node (lf 14564368537) (lf 8707601874500905631764) (lf 14564368537) (lf 14564368537)) (lf 17114783987))) (node (node (node (lf 1006706695) (lf 141303889133760) (lf 1006706695) (lf 1006706695)) (node (lf 92919873962120) (lf 7084369463003828371480) (lf 92919873962120) (lf 92919873962120)) (node (lf 1613893) (lf 1004396186398179364) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8560136017098110894116) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3277107) (lf 25840603766799) (lf 25840603766799)) (node (lf 335889) (lf 16107044892) (lf 335889) (lf 335889)) (node (lf 100344827939109294114947140) (lf 1062972120223285308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 8707709972986590625834) (lf 8389533805) (lf 8389533805))) (node (node (lf 954846693886673028) (lf 3178869) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 113260972589096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 9445579717244617195528) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 8781505966376422457404) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 136352327729216) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 7674647256766074994708) (lf 1810635) (lf 1810635)) (lf 141303956300021))) (node (node (node (lf 79790579942186610048679940) (lf 3326217) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 499749) (lf 954846692208443416) (lf 499749) (lf 499749)) (node (lf 8412670172895966150788) (lf 950352991003951142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 8707800041680603316260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113811198713999) (lf 3178821) (lf 113811198713999) (lf 113811198713999)) (node (lf 133602945179827) (lf 7822230222052832739358) (lf 133602945179827) (lf 133602945179827)) (node (lf 61028331806735) (lf 1099008065611399276) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 9445669807928862441514) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282224791) (lf 3441021) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558553) (lf 112161863598126) (lf 35737953558553) (lf 35737953558553)) (node (lf 778329) (lf 7010501416418004992014) (lf 778329) (lf 778329)) (node (lf 9224480056519836713138) (lf 9445777904215524180028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8412526037914533249156) (lf 9371657637358869921808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11732417495893667069982) (lf 136353133035596) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820701) (lf 8707718968091217477652) (lf 6241820701) (lf 6241820701)) (lf 17114816747)))) (node (node (node (node (lf 1597573) (lf 141304358985967) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 131951059927056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833759) (lf 1117024657305698416) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 6936741473815424745508) (lf 1876131) (lf 1876131))) (node (node (lf 6198790635083801870468) (lf 3408159) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61027123585063) (lf 1116985074618007580) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135754527527676485861384) (lf 1098994318964588586) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 1098969576328593446) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956873) (lf 3375445) (lf 9731956873) (lf 9731956873)) (node (lf 64325524332597) (lf 954849990743326750) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434569) (lf 7674584199774221926408) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773255855) (lf 9445579740334361378866) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671579275) (lf 92369915805724) (lf 10671579275) (lf 10671579275)) (node (lf 12819341483) (lf 8855392017465150701620) (lf 12819341483) (lf 12819341483)) (node (lf 1630359) (lf 8707908115977032499214) (lf 1630359) (lf 1630359)) (node (lf 1117027414004367540) (lf 9445804952201567518828) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 4630683653) (lf 70927023743041) (lf 4630683653) (lf 4630683653)) (node (lf 7046766629) (lf 7379454317788934766616) (lf 7046766629) (lf 7046766629)) (node (lf 1056833) (lf 1071979316391034894) (lf 1056833) (lf 1056833)) (node (lf 7852630117) (lf 846766893926121508) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3326247) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 1080969471201902620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8560262142083443769480) (lf 130856849883192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 9002812842170206535722) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460757) (lf 9150404808059149271080) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080978823360118984) (lf 936823494652919816) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8657969261) (lf 1062957271447273528) (lf 8657969261) (lf 8657969261))) (node (node (lf 8191210140077751713934) (lf 12080930868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004373065187498) (lf 139650191573046) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1117012018828214424) (lf 6936723450620822208532) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 16577781943))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 127554691563656) (lf 7379562404179991855128) (lf 127554691563656) (lf 127554691563656)) (node (lf 97926681115943859833552900) (lf 122606552809508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 9445579732637779984420) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 3359031) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 925713) (lf 1117024657037197340) (lf 925713) (lf 925713)) (node (lf 14027432139) (lf 1099000917242314812) (lf 14027432139) (lf 14027432139)) (node (lf 132507057823949) (lf 7231979454286396899370) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087250813060) (lf 3375481) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505322663) (lf 131952670539816) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726246480931749908) (lf 8560226073697495678984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837160) (lf 8560172059089269456956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1351843) (lf 1335420) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 1080969472007602240) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 846758097833099284) (lf 2056415) (lf 2056415)) (lf 141303956283609))) (node (node (node (lf 79791760605869320014209028) (lf 3293455) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (node (lf 15503794375) (lf 1004406082137194534) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 9003056033251550101540) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955783) (lf 3342661) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282388627) (lf 7084369466302363254814) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929432590) (lf 1153052361456877678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332299202606) (lf 9003074050948594499626) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1677893641) (lf 3359103) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136281) (lf 131953073193006) (lf 66524279136281) (lf 66524279136281)) (node (lf 974931) (lf 6936723447322287325198) (lf 974931) (lf 974931)) (node (lf 68727597867061) (lf 9445804925813288452156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88858040197222780681601030) (lf 7084306408210998558736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 131955220676686) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 9445795896623801139220) (lf 14832804045) (lf 14832804045)) (lf 70926889558125)))) (node (node (node (node (lf 1597575) (lf 140204310388927) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 810731499300290584) (lf 2751782949) (lf 2751782949)) (node (lf 4362592317) (lf 122604673761288) (lf 4362592317) (lf 4362592317)) (node (lf 1892515) (lf 8707628904894762926116) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399558) (lf 3522847) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384971431) (lf 1144009971319816220) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147913) (lf 116010422566962) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 7674692302657953431590) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114358941237384) (lf 3490133) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538661720085) (lf 139648580960286) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226540220432) (lf 747672308692598792) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372026984762365821102) (lf 855787287454646328) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1946378261) (lf 1597468) (lf 1946378261) (lf 1946378261)) (node (lf 12685041819) (lf 12080611380) (lf 12685041819) (lf 12685041819)) (node (lf 5973385289) (lf 6272631656766815633428) (lf 5973385289) (lf 5973385289)) (lf 2023543))) (node (node (node (lf 11074084997) (lf 70926621089857) (lf 11074084997) (lf 11074084997)) (node (lf 3825541129) (lf 7084333434206809341976) (lf 3825541129) (lf 3825541129)) (node (lf 140750441922748) (lf 950362885400789012) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1044925280483213348) (lf 7852564517) (lf 7852564517))) (node (node (lf 112159850840196) (lf 3522861) (lf 112159850840196) (lf 112159850840196)) (node (lf 925743) (lf 13422362652) (lf 925743) (lf 925743)) (node (lf 13893214411) (lf 855787288863948860) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 1062942977796014122) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190675) (lf 3342697) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319574676) (lf 105564391079976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1080978823225868432) (lf 1152996279987929096) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8657969233) (lf 1153049056546455608) (lf 8657969233) (lf 8657969233))) (node (node (lf 2080579601) (lf 12886237248) (lf 2080579601) (lf 2080579601)) (node (lf 1126004372394033306) (lf 9150485886046581620800) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 761883) (lf 7231889370199221420052) (lf 761883) (lf 761883)) (lf 66528306077753))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 9150449835259330035736) (lf 15772016811) (lf 15772016811)) (node (lf 117111478853765) (lf 1004417077119418404) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 9002866882067200196644) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3178809) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 6641584558137745408030) (lf 1466419) (lf 1466419)) (node (lf 14027432133) (lf 1153044112905076798) (lf 14027432133) (lf 14027432133)) (node (lf 131957302051020) (lf 8781505956480817807402) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 3691241495) (lf 3473785) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 9372026945722454507560) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007206549) (lf 9445669789237164769288) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011597586640) (lf 9445615774628938547260) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1351717) (lf 83572547584016) (lf 1351717) (lf 1351717)) (node (lf 69823350956087) (lf 116561655005256) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 1071938082557067284) (lf 1728667) (lf 1728667)) (lf 1153058410315284712))) (node (node (node (lf 92919001325703) (lf 3293461) (lf 92919001325703) (lf 92919001325703)) (node (lf 7449468971) (lf 864777994168942620) (lf 7449468971) (lf 7449468971)) (node (lf 15503777927) (lf 116009885696042) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 9445804912619148918820) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842263877932630150) (lf 3375437) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 7822284265248361283614) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405666967695) (lf 7674485120582419595272) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 9445831937515448074282) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84628054252196339615170568) (lf 3473791) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638497305) (lf 1080959576402952238) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777875) (lf 7231889366900686536718) (lf 1777875) (lf 1777875)) (node (lf 112434676557187077582389300) (lf 9003074061943710777406) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 100617059377319) (lf 7600842263873569800208) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117047) (lf 131955623329876) (lf 140200686117047) (lf 140200686117047)) (node (lf 778271) (lf 6567788577942053109796) (lf 778271) (lf 778271)) (lf 114852675792889672658419804))))))
set_option maxRecDepth 524288 in
private def p38579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216c68b4feb800e345c7f58d2f073a09bc6a24fc18cca3f027f5c00704ca345a063c64b0dc1030e0618011018d3f8e2d8859a9fbb16d40c54fdb8cd21b0c7f5821a9f83018410d4d5f8b32062a6adc6510f29355e3d68d538b621a943f14d518bce3e8426c80c49a6f003c07d48f5925e23d2691c8b1114533fe26d84e90bcd254623b84b6927304a4474c0430299233e27285e6919711e40154455888e153422a485d8b56166a42dc2331a6d215e025856102a921563a186aa90a7019c10c47e780963f023efc7df0b0a1f9a428c8c50eff255449c43ef8d6e1b6a1dbc19d05c7066c01542e18c421c6a006c85100190a3e14e806104c6186410d413b83360ee2066c8550019032e32786da800f34dc003864f1ab209cc6a282691a5e18440eb80ab072e35447f18d3304c6194c6ae86491aae404410e8ff90f7e0b8c21183451fe5001e808821d1ff2075c09d8d4504ce09cc6978d59008a02ac35e81f104c609dc1478d53000e111c1db8d5d06720cbc6838d371a6610a40ea81230efe348c124829b053a0a7c6ab8d5119fe356c1a2872d05c2232446588cf10a6215c42e88c111d2216c16e83ef01960334006477f83aa09dc808821d1ff20d1c17088cb10ae22bc3bf81f91aa219741518d5a876f04ec6a282731ab2099c6978d37184602ac35e81d704c601140f89011043a3fe461283b710a622b446482e31a660ecc1d882f1074e35443bf8d23040200ac22685e711df13a4370477f84ee07441a481f903ee19740298d5b054a33fa371c72d0cf90b8e0ea87630dc60b8a1dbc42901561af40eb804504c609dc808821d118202f408382dd0e4a1b6a003d011043a3fe40008005000e00dc6838339065a35746998d370c7a1d8c17388c91196214c42b8935129e22bc1db877f0f7e355c1248d23068e07da1dbc7f90db6357c39287450e9e356c6ab87bf1fb50a3e02284e7018904ee8098d07027600b401b8d53051e356413483b71a5d0a3e27380c7020e0a3a1dbcc23184a02ac1db80c48dc70d141a38d510536348a09dd0131a0e075c3718d5904d234bc02280ab03e204ec06246378d8a179a09dc3291a660cd46ae8d371846309409d854d11dd04ee2658d590c6e3fe46118c250276115c477cd53076f139426c83b68dc7404c6838ff903ae01140f88335065235746998d37202a23bc14784cb09ce354c31e813b08ad0a3e8098d07008a075c0f883351aba405406280ab014e34bc67f86e30e4a0cd46ae83291a661d8c69b9011043a3fe437186e10d6e356c1478d5704aa18c43df87811fba25444b38936851f09f4808821d04921d3c6918d5f0cba10d41478ffda0060b72477c1d7008a07c469b83291a660cd46ae90131a0e041c16b88ef09960304053810d19fd23be022901502461d8c0ea90111ff223bc7fe88531aae232412482e5068e348a80ac54b0a9a354c237c44909ce11ba7fec7bf0c621d8c808821d1ff204ec3c0845712a2354c42b84e7126e3ff2477c8ef08ae354c27380c688af111c31e854d08ad404e0eb8049066607c2808c1d7202201140f650119fce354c2238ff90c5e193c3298d591aba09a41398d2f1a8a011480480ab06660ca46838d331a6e03142a68037099604ec22b488792ca2322431c863110d403e3ed87d30b354036224846ea017019c2cd49538cbe1aaa479c65f0d5121f6479894312a504ee091876303aa23bc479885310ba232443e895305ca1e041bb813aa013075c02281e8a00f018410b48b192ca22b242cc85911613fe67fc8d33200e34da450c9431141401e17e81d706060c146838d5d0092194c0f845038896018c281866709013fe617e81d71ff2341c02481f10c9e35647f1c26904e63f8c69750058d721aec2f35003915a259446042118c5a00ac108862d00561edc800c17106c13ffe0eb86530ed207c400982fa9ffb3fc424186829ff71f543ca4ff99a6e0c746ae82fd1fef075c329804503e122e64b388b89feb048c1704ff3871e23244b288de9fe31124026865508d53fbe224804d0caa11b243fc5ad0ad1217e42f887e9fdb259c4654feb8032098a7f4c5b3096d3f9e0eb804d0caa07b27f2c04501793f8e1ce8d449fc302c47efc6c304c53f7612483351aae357439686311fb7195c33e46df8dbe1844371428f83a6014c14781fa912b25e444a4fd98cbe1a9a081c6470d4d0406080801902053f5e1c38371071228ca7eac3750716293a7e9c0510cb207ea47ec255049e192435346b18cd21adc39146af929623f2252c6b10c1e1aba24cc4a50932166a7e8c6c30e393f3e36282629f9b1cf439c8f3a9f973efc38c4fc9877a3f1e3fa87f30c593f167d481b71f87065c01544b988ee11e410d44b38972160c2594fc188921584328846e9f7f1b0435f85e69f7b16cc0c54fbb8b660632342c96d12311a0e34286070d053ee648d895d1119134625e84d09223131c286486190c224427dbc14903153ed63008475097e148c2834fb38fe220927d8c4bf09d51c8630187b50fe220a415283ba8e3f1c8430c871e9f5f16d40c64fad913a24c44c04fab8d8e179a1dbc3a3031f0e942f34185831e161c0c243b5876e17941da4fa982d206540db4fa78556086a7d2c6450d4d3e8e0cc81b08b7316a41bb87c68adf15042b785b90aa53e8605480ad0bcd3e7e3128611009207c27cec12905f5) (ReplayFast.packedGroup 6 0x75c0f541ed83ae07b20f4c1d703d108660ec82188437076410d421783b2085a10ac1d90429084e0ec82128ad7150c2b545658a8615922b4c5430ad1132622684c888d31124234446b889211aa283c6010a0d1206225848084c7076c13145098c021422282c6010a09142e300850a8a1b180428648298c0620a2410c60310412096301882485f7077417d4f9d83ba3e72899c1671f5d06d630281b4835f18140d741b18c0a06c2411c6031045209e3018826a193102486450718f5e41c27d4c6051f5144c60b08186836f18140db512f9e86153479b512d88ea14ac25b512ba0a600aa894c0eb224f066420681b38c0a06ca892d0a30f8d448e01d8096a24314c4258511f82ba0d3a813c7b3204d44762cc8188a2370c741928e36a23306240c681412159414e3029052a22f113c2585039893e166a48dc77d2071240e04881631f7515462cf85410bea1b3422891170aa2135648d895d1206135288bc5f50342201426a911592e6241e4988906a07315042fa83d32071444e48f8972a2231924355510f82ce062a81cc803026e40e2886c7a90fc21f943c39024a21716a43ba90b7215e1f22884c0df01ca00aa85bc5a90bea42da883c5350122061c882c597096d440e3d0882d0fd617d41e9877712d6200a880c9590f8543fe0a490bea10f075c84348fb92ba23ea449c8ed112525de3e5895712f217f44bb880e919b255446650fd8f5a1f9287dc1630c0a03ac08f81af00f202140ca8fc2a1f30dd487bc7a30f9523263028417119143d605d802aa1e715042a850f183ae0cf2877c7e50cc6166a876c7a90fc1439619e90e5067d435620590d4a1d7190c31650e9812214d408f50e78a6a1d72611c6031845439602481eca0f311d483c50e38b66024408f80a7018a011c02184b121c3165c0c3491f9262247a484c9791211437e32f8718a1bb00ec05e504f83b6413a86dc3e91fc143662a085a1026e1de42f785528ac7150c2b14d598a8635624a4c94b1291435e2c385990fc14356175901e8e431ed4390906ea03310443019018a1a7181480c4fa38c0a3e8a868c1630c0a06bc0c6818901be04fc8564fe183ea0d3a2b3c5430acd25ae3e3835b86b625aa390c7f10816066486483bb0e423f82867c5a90bea150409987750aa6433685787c6a16f150409990b6a197052c19f87890f2218b20a5c14b028600aa864c60502de06640db50c7897e179a862c1410055430e383884e893b12742cd47278bda1c9a1adc96d12b10d661ac859906b54306448893112e51c9e3f587a10a8216843ba8726a17f059c85ec5af031142ee2e885d3077142e62a090b78eea154a85ac0e7023d308e2058c22a16713fc08050b18816411a48cc0911f751c9e2a98919123e25b4498895912f625cc3e1880d0e4e1ffa857c68512b142b60428079005540ce3029032a10b06340c4803d210942ae3d09030a1531fac82150a78076030246bc97911ad4296386909ea14741344ab50a188e6248e4bc89230af9427e3d787b30c5942764bf890f9296243a84dc5a10bea15043ba88030342154a84cc1632101425e30284111f45159e0a48566a12b169433987caa1233f1c84850598bfa0fb482c50938a8e179a848c40707720eec17c9040a11f1994355508d9f4200aa845c52d0a1542263d687e0a10f19240f550818c0a4202842c60507fa357402b81b49abb18141fe90571aba065401550838b221664840c3f71f453ed60778fb4913f23b444f507f864238d246cc95d11b122164ae8884a0fb1eac3d3862ca0f725b44b58804a0f31c1428250778fde1fb4316507580860534839c021018941c62a387ed0edd21fe2a1887ea0df180c3f88411105141b62a185f70acd41ae2a185668ac711642b150698c861b6a833c5430ac5028630184190e0e209a04fc09f001e0282812c6932049215632f864310a9419638687130c59418e3c3878d0c59418617583b4a0bf0bac1dc505d8df21bfc316505b8b6a062282cc6eb1021415e30283fd02de06c282ac5b52045414e0cb80df035d237647688dca0a316c434f87e4a05b40b448c504f8d7a098a826c97912ed412e34f875ea03b0f3480e50498f5a05bc823c2eb06b941162fe87a507be203a821c5fd0f4a0fac407504184be18b21b1c20d06c540fe34f875ca07b1e941ef9030a07725b44b5503992de40d42a950379236200c4ae896e892f125c48c896d11f140d64ae891aa06710240b78fa2a06317f43f58831203a203c817c96b205b25b44bd502b8fe21ea4301884307f2208a814c1630311409e32f8820a04b1ea430186870c5a1fbc37c8820a047059c0c450218a861e2c7df862c913b24c444e488b92da222a80fc1670f6a0d7280ec83120371fac401501982c63e8a7f5c78f1fbf16b43f04d5d832e06c26acc5f708b21592699c0ab053e3f7a68bc071115b22b44b288649a0f19b4335859a984b1b0c38d4c238fe223263da882290a70764336885290b7189430c805b042d001e7f58d33000e345c0e78c23184a0994138826f1a5e35646a286bd01560e8c1d28cff202e341c01a830d0246216c80c81e31146259446482e70ec6031c6ae5019984a308c0038d1704e235641328d2f04de351435e83a3074a33fc31786e0a02f010c0625015815602f2808c0431f4202f2801c59709613fe632186a89fe7190c36e485b800e)) (q (ReplayFast.packedGroup 6 0x2c6283fd25924d641fc78b526b86160c3c72b52599d0249647bc52698c9e07c2933c1bf142d499607681aea4c7281457881bf149133ee3bc85eb234133d667a87fd19f543ce22890f2a227444c80d52618eee497e3f59125101d49763d087a3176d496e600882d1809201e4b78806a4b30c1c78e48dd91ba260a92bc5a10eea17b48d052558ef21ddc537525388ea14a425b5251812a059c7dd524f8e0e209a85dc3f307ae0bac85d524d8e0a45020abc7ad245505460ab801302a1492e3ba87c6a4931a7c25752478cca086a922c2f905d61e6a921c3fb0879453e2cf914ea4831bac409523f816200aa147c0b1051d48f607c850ca4771fac48d52398d860a7c13152378d7a032a8c2d18509e948d60558262a467149428451a38eee468a918c6530f2548be1fc922d8e0e3eca242c4850f9148ae4239050a4530fd421e52278e0a1412912c65f20ed488e2cc81b6a00307fc800835905ee00aa910d0771041487e0588262a43b01140f8521b83fe094234ec6910d3a18b290cc201049d485e32592158d6e18b2909c1ff04a9484642190eca41f0aac38e520d8d8618b2905c6a50fc9482612f83baa40f19940078218a40b23dc45552038e221c2c31652018c9a11aa8ffc5991045065e0cb80f3035d47f6240859aa3f704dc6f644d589aa153a857c54f215e1f0a8fcc7c312c324a44b051f782be42a43d2857d12f947d630d8794a3e71d9c3ca51f182ca026a8f7c0a7017947b61b587c6a3d71fc441451e98b2a12da8f3c4750a0947960b3818ca3c7414c4b651e18b8a134a7e8c2a51fa1477e04a8184a3bb12f42e54d5f8b0a357a8edc5330ebd47660238468a3af16d488e91cea3ab011c8e9c65108d9474623990daa39f16d48e6c6a10fc9472e0478256a39303a401551c78d421f7a07ac1b701e303c407a802a902b018440a51c58cf243e27d8c5251f61470e42087a90fc947060478184a37f1ea441051bd811e06328ddc2f90edd43862c190e0a3731e948a451b78d3618b28dac655201946ce2cc818ca363058c0c651af81aa06a28d6c6710f8546ae35b86dca353016c12851a7889e1dc483351a5882e06c28d1c3830f8d125e22885eb092e43ca8d0d0cd0aa5467e023846aa33b444c3ff519b8bfa05743d28929130220328ccc4f1213a20328cbc0a7018146562cc81b0a32717b409a877d0aa546463da84171051463e03584b4a31b015c04c517f90721fac3d0917ea31710448c35189803605328c3c7f110454616487889aa307138c06051818fd620328bfc6e9101945f62ca87e4a2f7010c05e51798f620bbc3b7517784ba0eea8bac4c50df614128b9c5a90706440a8b8c7eb0f4220328b7c3b30bcd45b682190a30b7145ae2a084b7096611c422789250d0a153a8b4c0210299459e3228fa522cb186c3c951638e2e142288bd1170a9d458601d80c10a03006404c44c99f7e140426450f786ee43da8afc47309e5457632586daa2b713042f3515981261a8c08f84b3008e455e05380c49abb05c46ae5155808e03128a9c7eb0ffd454684e84f0a29f114487984cf120a247269dc1771a7525362c3905290c313c43a08861129945360b4802aa2971e848a4c7eb101d451e0cc81aea28b1944235514390561f7a8a0c4bf0a091e7637684f48f2f1e743098796a27f05a4096513d8cd2086a89dc64708d544e60ff82b6a23707fc1b05001840a400288cc0ab0189441e88387c2a21b013432a81f0a20f15e424950db897a13c2845c2eb06b141e625f8506a04b1eb410d50218dd60fa4409501d83fe0d627fac6a509653f6e3f590589fab1eb43f140cd80e203344334fd3807a01042b24fc580ba166a7dbc46120cd3e9e02485689abb05ac01549798f0a40824b6c5af2231259e2da910c92cb05bc6ae495d8c0a3f124adc5b3220d25563d290da8e4f20cc393494b90824092191c3232235251629490789287180484549418bea4072147c1db051d24fe0ed8fda92670e1c7ea41d583aa3fd2498c2311fa523b62d78fb683ef07440fb481583b23e9a174c1d505d10b960ea82e485cf075417341fb83a207ea0fcc1d103f1096e0e9825a88a7111c22945558a821552279c5fb09e5154e2a085528a9f15042a745578a82155a407c5fd101d06a62ff81a8902317f4408480d8bfa203227cc5fd102913de2fd84f889eb17ec27b44f18bf613c20f1c5fb09e9073e0e781e2917f23b445f48d591da2352494c93112512246498889090d3255443440cd92ce0332478c96711e121ee4b3887a914b259c45249059296241245ec94b117915f64ae857c925f25744ad48d392ba234a493c96d124d24064b6890091a325b446845cb92f2172a475c8eb128924b6475893e922b23ac48a48f791d623da43bc92f10ed21b6497886c91c7250c471460d92ca1832006c965001924ae4b2894091cf2594473487192ca21c2306c9330c19172e49585ca924f24b42e5457d924e15f2494c9290af92496492857ca26f19640fec1d103f93fee3228ffa8ac716ac2fb8562a26b058c0d848138bfa204a2dcc7a30b71409e3019026a1fb16d487e4457806e115a7e0c1d91f81401e0ec90069a67076c6994fff865e3ffa25cc1d909713f3e0ed8fce9f67180c7d949118c0224420f8c1d703e107be0eb81ee88cf1124233446d889211b23b7c5470edd04b62a4812c83d7) (q (ReplayFast.packedGroup 6 0x8ec60d53a3807a026a9c6c6652719335e7c093a31f02087462b8227047e312c66b8c1aa747087410f8233046a31cc66b8c1ea743016c10b537780b6084a617cc2f26ed33d619783bc99af016c5a8c665042d1fee3fd8cd719b61fdc66747fb99ea1fec3fc8cf0964b18043018b2516a22caa5afc32d07792d4e5ad882d16b12d463008603164a1bb45a94b258dd61ba45924b398c02180c5af8b290dde2d42573d3a115ce0f9c59c53a187da0fa4570539f8faa1e4a9cec4830a6d348e691936ea72b18149ca539b967e4e6455a85930b0206ec0dc8a0b237a296a9ccc60516014e569c99395272f07244f65395a72618145425393838606f44f353918c0a4e3e9c58ae4a71b085c00f862ca71706f454953898a222d3a9acc29d26b14e1e02889eaa70b1f8c42553838cd2085a9c0c34903f14dfe41b883d18294df602881fca6f7180c41a9379907630529bbcc9504fa30da9b9c6010c0a029c9b95375853e4d9a9b9c11726b931c639686570cfd30be300860504ee09fc142828b18e230bc03080a702094dc603082a702094dbe029829913d54db632f86010c061adc3a18718a6d705f403749eb8cba07ea4f2c9eb037227929b4c11d04ad4d9e30086030d8619a439153658fca1f843439062a6671e3c999536390d223129b0c67f26bf24b445b535d80ae03f29adc669200d4d663008605016201840824f819f0232c411b8c56a6af16d43f25355862a0c6472a4f81846609046304efb9c8a08dc79e4ee19df63e0413f8ee09df709ec1448efaa6a716c42da809ca6a30cf42b0833aa69f02c414e8262a41f1adc334874709fe483a152c2a504c54d3647b886e9b974d346e5831f1c494d3618483071b4549e620092789e0b1bbc4084ddb8ed20bea6e7cdcf1bb638f41868f04a69700ec08b9196a693191432f86c31f4a1e143164dcfa692373c18c8e2aa6930c041818daaa68f4d1c18c83031c5d4d1e720830d1e0d3ce6289851717b537ce6f98e6f06323ce29a2c05903024c72380c70108f614129a1c5f7097e149436b934188c213aa8a5c82d22954cfe2538647008211b2999c5b5029241b4999856889ab167c26a533d97a647fe5809097082247fa99dc6430c961f72057c127015e00aa99cc06125bd4cde2d78085028e061a99ac69b0fc54cce3d681670fc6062c998c0410c8e129c235532f8d7a4cb632786dca65719d43398b48a65301140624e8d83ea0fa4746528796364a1c568532786d22eca992d3251c7e38241168d18a64b4c9411082391a494c9669c82231d214c8e24186a6a64308dc11582431a1534de69b80be9c3b387476682651c9d3876133826f1c394c7e3619234a63b00f404e531b8e863fe298cc025002e0312724d3191cb609cc724531984de09c47a65317807e4c5632781eca6270a7c10a53118ca607aa46ac77911a94c3e00a80bca61b153475d48d5a1b204dc49088d5064d4c2e71082691cf54c2693e8a50a60f0c04711530583762bc2981c2691bf94c0604592ff80fe00aa709ce1304d209947174eb580420552709ceb504e2384a97ecfa1257e02f26e9d2fd1ba638cc18e8da09ba70c6c18c8dd2a5fb3c2c6e583251c494bee32781eaa5f3010c0aa52f78be6068a40ac66910294bd633087b8a5e7012c01552f1904a209c3d99076a4a71a8c92952ef880a44222bec5c10af903ce07b80f300554bb60239196a5d702ac05f52e98ce24a72973c049009a1592972c61d0c461c72971c65f0d4e4b86308871ca5bf086c3d9866910514b76043804504a54b6e22c926ea44314949104b918d9e1b445c852d98d161c0c3ae52d7836a178c2cb850ca5ab1da4969c64b0f294b3683392cd20d54b463ca86510ac94b3e835906702524b36025814ca59714d435184b6a14720b43f587c721462032964cd0704354b1e2cb816d0a0e4b16263802a9ab316ac6ac52c3825a00aa960c2630d861af43ad52bf8086011c2b251518dde11cc25e915109f144269499108a57b190c12952bb84020aba884d10903674a4c0da81b302da3f0a95cd09f104d4ade07080e700554ad6043807b00554ace0229268a563029c07f52218e0a12fc3ae85050d161a5c2ca9220a55f41dc852c823214a2092956c52925571c143ae52a98fe20fe44228822a54f0fdc22052a58bc213aa951c3f703320ee2950c19903654a7e1f48b62a53b161c2cb84b4a53714c4259529988fa03a4283529784e2386294ac6450ebd49be049926ea52706540b481b0a5230c2c1a65205a40a114a947cad3105a2b5289fc195227d4a360b49080a5171f1c1ad8808a51320b46015287837229ca942c67f00e24a0e436893ca2b314d48ac5281832a179a93fc4ff0a75078e25e81e2a4fb0714503527b838a28528a6c16d229949e607581b28aa3146c2a85277880203ac0da496192c21f2a93ac03b231942862fd90a0a2171e8c885527381f206ca8c2c0d5230a06a226ac5eb08a21352938c6d3100949be351853509652ee63d187a11771258e3bb877517291f26132827104de3b3a2b7c0490aab194c0f844858a82121448b89210d0a248c431895902fe12243e4448781de047a242c5410ade1554243817f1106218c49189630909121e243848f1246255c3e4526d8b4216a4535449b8952126c2cd526b8cc619842cd44978a36125a933c5a30b3e298292cca7124ce) (ReplayFast.packedGroup 6 0x1a5c83b54579d7e1efc77b5455889615142cd51318b5e05048985453a7262a12a28c2f1288d513e2bf858d030d4c2e985944d84e2099477b544b9f2209a477954498c221864356544782c204b2a22c57f0b1a062288ec5852239510e59c8218a8830594034543f8e9e4acc12b543d83ba07641af543b886610bc7964f1f8866109c2178f1ea873015c01d809aa22f103c64090c323d533ee0a491c080ef16843bc8cfb0f8e04bc4ac81870d0a165c88b407580ea000403b47c58f8a15cc3e65437902642740f1543582ce46f2974c5a10eea153c3e6844f25d1446e20a87b502ce446aa19c1650102061aa18c11d030950b62068fa2a24b1e841f2903088571dd42d087a107ca50b48a5842b224950be3da87af05f550b63d085eb0eea40c2a15c5f108a21322285c0ef0e2e142a879c5eb21e550a60e589e6a77728b40e189dea71b07649c650a38f42428a24bc59f092d259e4208966a77306f49dd4b3983b24ee2592cb25167140863d29020a84f05a40d75355863a4d527edc82f1fb543de2d490f6a08b19448224cb78fd632da98dc65f26354c4e3349312a65302ac99451a582de46928c9c5a3232525163018944927f0a7c49f456f867215ba838c2f320e150963d0880ea58b142c284847d25894d9e17581e703ca4d9a866c7b30f5e41dc82e882490bb150c42e44c98eea43342a740b38bce02cc26450b18f6a42c24b5c7a112d6406aa11c34106761da43c9542182c6063482990ac9dd73bac1338f62a83f211c222541ba836507c18b83211c81507e7938f7306363942a0ecf27060a3dcaa0dcf431cf60c4c7b95419811e1aaa81bc77d206e154aa0bc97b20761ffaa0ac97b2076406aa09c6150c461b6aa08c4490c4e18542d7856520ce05243ca52118b6a48427c3c1810b353e167c287291f0d503e6e98de1060236c2a06c71b0a19502e1fa821aa7eb14d49fa540987ea10eaa03d29d1f7550164cf81bb131d500e3508254a80307144cf53ff875a179a9fec30127f709941388ebea7f3224c0d153e38f6a4f8a9fbcd8904fa3b229fac449089602442d984b0a7e714b49f7c44d0896489a9f5c5ad0ac94f9e2da854508961eb49f1c1670b354ef62d8920a9e2718b49cd89d5277a270441b89dd0f52180c4e0854508963c4c2da859b02c63c22789c995038e267a784d3f3133d38c67188f091c860c1c7944f0986020bfc7294e319c623c241898f12a7a326549dfc1b9133d4ef6316939b13aa2764417902b13b94e6e41c89d8a6cf0d641028207076e3f1c1dc44c781c6131c2835359908246fa992d1ab0db21ae4410519d8bda46742a95321a6424c928dbc1ff080e0d82822c56108d932de41890449903103c8c34c738d1e46da404c65f0d7e18b2400c8010b7a2022618d367196e0a1413f828b18e632049ac8c30a6cf4e6c618827d050632049b38c72a7372054639827919020a9605886c305494e663fd8c1b190a4e469c8843a990b4e64642826f189d4e6613393eaa72302ac1fa904ea70b006405e4c77801e00640604c1ba7ce09bc1398c648ff74e1463b87fb18363e046138c4a98374e143fd8c1aa70b0cac9cd446f808e19342374c778ff64e1462d826704e6313c63b8c64a70b1fec137826527ce321463bc0ab209e101c63b537b98da09bc66d4c5fa7de317a675c7030dfa18b23fdc7fb06564ef4195939114164e640dd8ab48ff70cac2c985810ff64efc0f647fb8b22160432786530c924e143f087fb168a4dec67553bf80924efa9dacb190dd22c3a61bc0d1186d4e462c9858123792d860be8a3496a72d4c5b0432b86564ed265ac0ab209d24c60ee81db07790cae195843727c50cae195841d0c06212c2c8858112621f8c9f08cb527214e56364862c996b16442c98c4b1836335c61382eb080e0d72498c32b083a180c42583350faa3e049c8432b883a180c42585810b224f443f1833506562134128825712624e541cb8cb4a72b17642eb83bf1a664e549e1c11d0eb124c620e93d10c06212c2c085910fc60cd4128825700b600ec0ec83372786164c2ec832b025a1e343c7884d0b1e1d4c23784af013224c405c802b133e18149f9c1bd134524c620e8603109616042c893d10fc61e3437086bd196907460e88930a7e3016c04b53ef84de331a9f6c11d01794fae1328c5aa7d3005406253e7999e09c462d53e5808a4c529ebc61103d932d620e8433190209941348c5727ae32d29f1c43319794f8632493df808a07b29eecc6d04ca32729edc1bd163d4f660e38a2ca7af0cd42c886030b02212c426874f0fc54f563328214a7a70cdc3f04ceb997a090467553d18c06212c350884ca76319241268cb0a70b16443018581270932c601f81ec984f092c9d84c1f984e315c60f823d19614f3e569860527954f363348218a7972c749e4c1b914e94f1e3a78ff898374f1c11f823318354f1e62b8235183d4f16255809aa787164c2c08188a7830fec21d53bf83124ef69cc8ab5277706e452d53b98c3a083c01553b78cca08629dac42f086632ba9d9c05b00ae0aca625d3b3189608cc63953b3844e087c62b53b18cca4ebe02d8218a75b0fcc21d537b97a24dec60853ab8cd208529d4c06104254e9e179876e97032e044178b76a74b20c45be505f905a2de263bc5d90bae417a630cc5b043e31da613cc27048a08e46304c27984e)))) (q (q (ReplayFast.packedGroup 6 0x224c482897523c1474628891d0a24b4194a84509583fe1ed420a836080ef01dc89249618bda52ca03bc0772a3910ae33c87c480ef548c1be80770eee06f4215922d12c225f449787c50ce24e4c2d285a115962b1455f8f7b88b2024494d442b837a10ac56a496186fa0f94930442ba24a06f4569842b24a21ddc1be81c1037a1eec5658aab144a16844b087c6885710ac9c9407d88b216ac465807d096110ae03b81bd03822b14215853324a21ddc1be87bb155628944b087c70f8a1694338952c92c30f1c20e895911a240ec400827105760c9c54d812f0f9910ae1be842b0eee10743dd884f12c110ae9c98077037a2b143dd841d109e4944a9185af078e1ddc1be81bd0bfe2aac56787a307ba057c2158f7b2a1e1f1484a938b0ce22afc047951388b212ca7bdc959207620041648a9b0e72103c7bd442b8bee0df428785270a622b1c2158abe92c31e5c7a3442b8b4a19cc239842b12c225bc2e185bb28b949463bb837d0f7649443cb9512a4a31eec928552d957e116404884b2aa5716bca1a5529876e179aa93c62d0daa130412f86c8aa3f1e5c2f085d123e61184a8f55258bc217442b1845923e6547e32584eaaa3709741df44fd89fa166aa2fc7172a11356e2b28d5b20d501de03b9125837a2a9203bd51d0be21ddc1e3912500ee06f456a44878a6a1d7a03bd51d00ee1eec0d281bd0382514c512925115561e8c243945f157e546c2cc8918aa37107488b951985762a6aa2fc15f07ba1e8c3bb837d0be217fc2d287c712ae256444a88d720760d3ca2e81f30b92170c0d4892301920a0c2398a9b2a32103c15b4487878e1ddc1be85f10d9a546ca2f8673251625a455f82c90e5a1cf42b8890901222a6c86d8487158d49460de81c1144a16bc0d29453083a1ed4a1a91172a3e4e2a3e6d11d222d10ae33985a5125e1f342bc909480ef494403b87bb0f2e06f45698aa506fa10ac3ba81bd0b422b5455f942b0f46544c55546af8a361aba03bc0772a4706f4a90c1c1144901de03b9251837a2b2a03bd51d037a2a940de81a524a20f1c1be87750bd616842d99453155602443d18077251614d43668acea4a310ac0de87bb24a2107456a8a930fe2102c3da90c32a3f0b0454d551d837a2b4aa87c3812a1d1abe2f584510ce61abaa8dc3c728b55466a8c87050e0e2dc2a8ccbf70e2e2dda929c09524a5545e8578963173d22fe45f8974aa2b1ed420591ea8d5f169435755138816109c7995511812a3ef2883c5f1079649c2857c2fd12c61de4601491d8b4242ba357c54f123a1a143578959220d543e33a87c4aa1b3f1c2f3522d87ca452a604c40f24592e9666a827319dd2e5e6048b971749232e22588caaa1707fc84551a7873a0ac23e6c92f11f61f348d38492aa131ed420a8828aa0f1ed420a924eaa0b07fc12745758aea249aa81c7b5104154063518758a06f04d481b54ff84ca395a3e3c7a306e21f1aa7ec6430d4d53ee38382b2a9f30f941ee8bb6a9ef53dc5bb82db164d53de16082c916ad53d61a0864b284553ce3ba8802a9e30aec59354ef8402094aa76c7b31051430e41190c3105153ae7ce83bca9d311fc33754e78f6a445a0f1c51301aa078aa72c6710ce62eec29585ab08ea538e04984b6a9c312f448485cb0aea436aa6fc61729bb18a43ca51f58c1e47d2a6dcf2b063e39126e5cdcb1c6e3c041868dd6a9b31854313879498132e5c3bc8c08a9af19a412a54d59a0e0862a69c61d0c4e1ee4a2a54d1a4d61a9aa67c24f1f82095aa06c61d0896188c226940ca34316848d054cd976e0f9c5be51b582ce0d82233c04d2369010623484671fe201043238256970b0e0c1bb8b84a997409c35454c98c22186435454c7809207ba243c52b090d3b0676082671e5153160498254a987012493454c1814e03eaa5fc64304ad52f6109821500ca341aa5dcf7304de39ea67bc26f1cf92c965928cf6a43301ec90c469d84ae1a74a5d4d3b9a1234eaa5dc257049e19947d254b9888a10ec1fc8848a96f111421d83ff109144ee250913aa96b04a41dc54b38b4242e26cdcd9b034e3dfaa58c5850b0e0d7223cc479010612d2a57c6110c421e52a56c057012d52863f594a0a957184431087929a1305e40be8d08a917522c5248381147152a610583609e833cec3968f40a01b1944023900ca94f4d1c6ee8daf294b0c046e854a38f6a209aa50d4172295527e2c085e6a93b07fc157546b8ed251aaa4dc64b0c9a15aa69dcd3b1bb952662d085a517bd525e23c84b6a92b1a1485c522f908a48baa48c3d12922523a8e4c0e32391524e4228442a92307844b788d3064d523e36983d11001523632981eea4c31e84930548b87060e2c59754898a5a1422a43c64b0f2516e61bb87a3125e23642dc834d0ee20b7c19f54859daa09bc71154838ce2486aa40c3f91f6551fe4b4904d215146a68d48256a8fb1e5c6f0547b908a308a8d4d1a90131515ea2b8ef0a2a71dd43699152a8f30fe48c354778da6134aa3ac84528e70fe421e5471880a21228f6c7a323d951be02d809aa8db4c6c990546b8ca61e52a34c5090a1a11d429f4b978eea1ddc5cb5467a3e61e5417c83b8a8cb075c19d546383ce0d02a30c5850b0e46daa2fc3c70eee516c1ad87c4a8bb0f1c3bb880283c71bb40f151e1900a16f62de91e0a8b71ddc3668800a117101c84554598d16) (q (ReplayFast.packedGroup 6 0x1f0e27880a30d5e2f342c78775249612245dd86730b42257c4ac87c30f4243545e946af808213c42c785a10bda15040518533123a1abc5108ba70f46235c4ab8917238a42e459f8d5f825e470246bc15f0bfe413449190a908e211cc46b8bd29443028c2c7924b032617b45108b87026e43641e98d55a7f22482510c0a30b1e492c48e86af09e216843ba895f12b225ec86a82eb17a61e848a587c307b60fb433c835916d207fc59f495f8d0a40ec86a8bd30fd6426a48ec0410a6613c42c785a10eea17b405185ff012216cc48e8ba702be1e8c4a4d16b0ce21f0c0c28959025e525248ec48909e1170e3e189590d0a40ec36790b9034220022c7c0a309e22f2c02080a30f76170c2c7924b0bea24745dd85a512922e1c5d38bcd0eee0f4c1b587a30d9e4a2a4a4c7bb109e495c0518cfb094a54b45e6932b1e7d247692585f50f7601042c785c3109e16bc05190ff286a2eec2d28b87167e1ddc1e9838112d61f366118bd28b1f14c42c745c38082028c3dd85ff0a6624742c7924b0bea2eec2d287cd170e2e9c3bb83d306d6440c0af87a323da2f4c4ab89592076200c2e1892308e211cc46bd24d17891f360518041123a1eec299858f1776169492b8cfb02922cfc5d3952d2a6e1e8c4ab88d7209a3f848548b690f9a2f4a2c7cd59028e05242c7491d808214cc3dd85af014643fc0b39435266e492c2fa858f0d5e169448e8b87167e0f4c1c0896b17a61ed488b82b916d124763bb8b868b1f158c7bd858f0c8a5372357c0a3177519d694c83b68b1f16bc2fb85431ab211640489525028212c42c78fa11195117ea8789592076516a0f1c3812205010692b80a30f7617fc22f8a5b24962f0c5e585f50eea16840208bcd0d5e2eec04885b30cea2e9c3d18919030a1664097872721722f4c48b8685222e24244ac8b690f86078c338912d178919d63ba8bcd0d5e2eec244c1671231010622f80a3179616843ba8541249617d45e1925714b617fc33a8ba702be1e8c0208535012216cc8b586710f8624744ab844f124611c425840418f462f2c2d087750a822f0c5dd84512856153c48e836b06ea245c3388b87167e248c8e0808f0912095c02083391aa919d6051925714b6059c33a8919177519d62d08775249617d40c980a324ae296c228854f124240d4449896f0cea2e1c09b83d3034519d686a915317a513c692b80a32772288222fd25701461eec22f8a5b24962f0c5c385af07a61ddc33a884f179a516c4b4896f12124134497950f167e50d45d3836b215247b43e28bd30ae253945e28513097a078c2788b690dca103c7d946758146117c5c3877724ae296c5e18675174e25244ac903b291d256e030821892931ddc8f685a52a7919d63bb924b07a617d4051925714b616bc2a187bb02ce50d459f867512ae2564484903b2036200c5e985c50c061ed420591170b3647ac5b484710dca1c145e280d509ed19d61c0877708561f145dd867112b604bca48456da26200aa22fd25701461eeca8e884f24964ee467d90ff17862f34a968b3f174e1b3433a87a308be255c4af88d7209a25247f090a916d22f4c2078fb30dca1c5c3a085131789117e92593b90292028c5e1951d179a495c87f952d19f62cfc5d394510cea1b344df89c10b5e17d40c987bb109e17fc8e290f90f8a2eec2b68771012250cc83585691abe43842e8845d08be00aca658bd30fd642a44bd8927097a2f1429584c6a9974c94a658f92aa3b495c05187bb24964ee467d90ff029254b459f8ba70f465144a8e8957238a54f6a9c8bbaaa3b2e9c59f89bf1382235c82690a917a654747f0c15f07ce3f82a9cc53521c554de8e290f9177619c44ad55358c9a192c833552d94b62e9c67d8375167d54765b491170e0e103c3d98d5f00f242b410c825d05614ba6021814ea4af06e492552518b2a161435194e2a497028c55a50798a4e41e2916c6190db540de0af81a888570e04215502da29640b44b050238d9e3dca4cec3ff0885266631286da8f3b11cc3ce487987a249423e3c5ed206d13260f08e3687bb0f6c1e0843a869f212421f434d80ae00aa051c00d2a3901de2d0924a801b4e4c006922d12f61a140e081bd00ee289405181492a59028e916897d125e25ec81d86850f424704549838701462aac8e28abf0b6602440c3834d158a356456585ed25d10d363f59106814743fc8118acb0b3a492a02ac08503090036a919535038206f403b82fd083a1eec2ff81a528a6267c4cd8aab1332267456a87a306e20f740af9537159615042d085ed0eea495c26487c7025e00dc4ab91c111ae248c549834f069a01540fa8123153604e4a28911710f2357c00680a3215954de0de9539158a057c1ee83710f460694a298077083a1eec67d81491ab22a4c55f91c512ae235c1a781f52a6d54e62f883710f4606f40d29453085e54e456585a10eea50ac92b84c925162afc097844f0d9a16cc0488acf2a77438429a84b0aa7306f40d2945300ee10743dd8cfb02922a4c16095378f9a2a6a8e2c5a5238954d6a9181bd15aa435403b5533852a096aa28c19b28a154c6045952f828a06128ecc4df23b14f5e02280ab27ae098aa96c12f12c22b2a861c7b5082a430aa84c79108c311842b554b38f121dba9c5c59703194a6e16682d305aa27f2928c6cf1001478603080fa920b0b0454a488f911e) (ReplayFast.packedGroup 6 0x2be0579576a08f1eb4823560b80ce085ab04c94b0fda4d62b03c16501023eeab02c2eb077d55ae8ae956b0db5580e36b862cac033f4c46b55ff8c861f7aafec7eb105e2032afdc16f036157e61fa8262abef1ea441355f5a93615ac83584e70b56467aaf9c81d055a1c7aaf8c29d0cca401a9cac5450a8e176c2ee9394abdf2f345e9882f17a157b6323846c90fb133424684528f03153422a887d0f0157ae332885390a60864032859aabd327044ec883b13a9129e25395d2abcf2dec5bc883b16d1348e69181ce93ff043c27789feabcb02f4a29c0a9035d4e5e5dd85191789003641d800ca7274e5c9c98ab50376282a9cbd453272e2c02a29d45314fd578e00c80110135578658d8b1d105a2c7aaefca1d105a286aaeec76305c918fe31f8325006a073a45dc0d910ee22eaaedc01103d9576631a81ceab630d1cad855d78442073aaeac5e5036d574e32386ac919716cc465802b010212c2939c40124e5567e076852d2b3d574602b92b0a777059407281ae8b8702442d985f708b2356429885c30962050405c88caa3e306248f881849bab277c0e48a5a863f0c7c18c830d1e190c7e6f183011ba904e6091813886134eec52d4307aba20c1c6d983091c690c1e18f83071ba9574672b8ded061a3c5aae7cd4f091e3d7aae6c4770969572e328919eab930cc47ce55c78b6214faae2c6450fa21e52ae1c72d0e6a3e5aadbd5b71769117e41c845eab83051495b55bf83ae076412755bda6c601d2addc5f30bea2fc2adcd4bd042a199460f445f8eee117aadbc839176156d612b825100b6086aa78c2cd29e156ce2088199230e3ecc2cc82a5036d56c6458888726fa182c172534d8c66123c03a934d08a556be4168839181d56b62029492815f02bc0d855ab8b6a02be0c6818900ae00f405755a9807e569e32481eeab4b47040479013049d568e2a4854302a93e26398872d1f1156868e0808f2026095aacfc16320a606bc08f81952159531e19c94c6a70318cc0e8922388a623c445740b38166488a99cc1990fe241bc15283baa5bf4b7c99c816d036d159e2d78566a6cf0fcc79582eb076a0d6419d833d040e08140a587910f1209843164f2b87e64d9a78ac22727013c2e7958e331e2a0c4c7854f2bab3e39541808f2aab3f0bfc1838e44ab3b3c9c1a38f10a36f1eb48db559b81d6432221fc3fd087d4b462d785f725a241b2accc6bd0d720eeaacbc5050a1211f407d55958032085aac9c5b50fc156463cd93eb0f29563e029828303f5563671f822b1c01562e6d183111c89562668391fc9bf737ec7a383191d01561e093814cab0b150c2a3879aab07058c8a355818f460dd47f0557f8f6a20a2abec597035d55ee32186acaaf31c249fc557782c606d2abac7f1104155ce2478452aae32eec28e8bcca843375c6f083211b4543468688195284155be3d48841239d40c62b99030aadb1b1c131521f8d7a487a918d231067d55ae32187e2aad3059c3d6943ca24b41dc892468d8d321a3483b4fb78f1616b47db5429838e50a2928c53524a146ee3d891baa1e7167c8795439822e50e2a13c195284d40062039000890b169c242536783ae4d9a97ec54325f94d260ed9348a2a314448a852c782d24b1a8fbc5fd23ed559e26086c8aacb0cbcab1c7690f3545f62c1917caac31a4c3f147158e2a1432aafc40f23d5557637293f8aab7194c3cd555987a25492aabc7ab0fc955563be887896771ba459d55538c92554602481f0aa9f080c12a554d8d1a1f92aa5c6bd0db55526325879a88c3155423081f0aa8f1fcc3fa8c731f8e1eac3f155458ffe0c5c40255438d9e0f44aa0c7eb100954fe3508256aa7b15242a382faa11f1924124908eaa6f1fac408495586e62552a96cc7304ad54963678804aa3b16b4836550d8d3e12caa72c6990fc553761f68f04a997191c3ac5495908e10f2848c40724ae4242a48d4490eb1142e295850aa8cb0114975545b87da452a918d231067551467b982691da550ce105908aa8570774a3253f981de4d0e2939233897e1422498c931077647ac832931ea2831494380844b228147e625f92328e03150c30084bf0a4a1c048fc50c78c02431a231c4630ac93ec630084bf0a4a1c047d886d70daa424a995c20304a1495e10682b6a49b19fc229924b91e224da291c4bf0a46479a913c40f214947e69a1950ca12718b47e39092a3671ed41ff8826a2ef12fc2929226a2d71a5425751538d1212ca8a2c19d0bcd400e8018918a25b248444990e0a11b16340b2908ca1f311ec2cd50e1879e4bda3e5c67907021f2a7d6cfad0351433602584b0a1730edc8bb802a86c7101c1b1509b8266154a822c015004e05327bdcfa101893cfe8668822965b2cb451a838114852cb61c1838b16592886018863b039d25de094804902a9257e03582549293012c822491d8b0a46ca475c8eb116d235e2b2914520d51f363d089768f8701240f4472786fa0e1c1c48a308d5f04fca2845c38b664afa2c7c229270d142e23a850a89e307740ed83b4814703bc38489428083028c5e880a30bfe01042c785410eea1684278924b0d5e2f343938ba702be1e8c2e185270a622f145dd84730ce647e22e1c5a10eea17b43e18bbb0ce6170a3e1c5a10eea17b404885b312911c9e05186af179a1eec427924b0b1e17fc39387c3170d1c9e09b87270f99))) (q (ReplayFast.packedGroup 6 0x5c261eb843aa5cb1ea4b8392e520dd5c1e3d4884123154e6e2a084730dde466a4e3c54d1bd103fe012801f2b065b1c07f457593b24e6c2fd917f0aea25ec4e3903b2dfe200cb82c77513995c0e0b192769c370dd433c8e9086b73b2c1378e1a80ef0d6c03b56f18b664f8a4c8d6f113215c0676a82691ee95bfe2fb9410ab17151422585af27c54406401903b2201374e20b88c902de57526c3c2ab01fd35ee10d8d7a861b0c346e98305061e562a6c2d3d1134535ee6c28d87068e35eab7ec40308790c8678596fb06423c02b7dcf0b062e3c02b7cc847239d33a639285b50c3a18540b393e7286a24644d686ab138a19dc67456f7846a08fc72356e3802e189c30a879b2dc65bd686b905aade71df481e56f18396261a050c7a910820282b77c78f029951562d687ad28a95b463c7940eab5316bc2b2540f8b5e5b42186cdd3281e0c0c1868e4496e70934ad448078d96201a37bc5dd0bae166a37ac6bd269d03460688b728c131bd430486f6addb092c0c6537998264de45e956eba00a41a2b74c049066607a2882cfbb0b664412ab2c6532ac95b9e02481ecadcb043467e5261905a498285ec149217943c62fd851108e615042f58451124a240426850e5a1e24392b71c02902a95b86416925eadbf4d1c6ee4d05adbe375c0be8d04adbf05e40bb8d34adbb076c0ec80eb08020aba923c24f248e095ab6dc1632ce55b66a9896d78d5e00aab02c6a10ebd47464bf890f23a147363d691cc8e4343240cc95150fe21c84152960507b15b562f184eaada71ec417c835cac33211cb0c56d1829215a2b67d61b2d9b0bdcb12557781d655dab65c1492cbd5b2604a8fae8aeb1fac3d08513097a45fc37491990aea25eab63c16328595b163d28812a0e7010c839814ead871facb60c7a507d24542b5fc41729455af69738554ab1307640eb8250a017402cac452818a924a02b5dc7ad0b355ae63d395929f573eac1df4e879d2e38041878e86ad6f0f5c22256b587ea110ab59ce01061a3a1ab58c5ed2d3557263b495c89d57059c0c68eab27415abe0b2818cad5b1eac34387e4ad570fec9d056a9866a4c42747c7ab0f4e485a703ce071d1e087c71e4e078466089c70352178ebe485c3ae495582ba2552b53cd1f043e3442b52c40108855a8e1fb8442a083410415a56a184be0efa979c0911232581c0c2816125e555ce0199572ad3f08dc748569d84360952b4dc59f0aa55a66b178d20ad2f0fe4a4952258f5257dc9128822ad2b0aa49d547018bee1c028f3c52923cd5a4e0dd8a14ad23186c356568fa6761b82b46c6430e861b6aaeec3052bb9492e1cc839b19fd19ee319848b0e56114c925867a8203565c080513b89be44ea6a8c0471aa122ee323919e84b7029414a84ef1176096ab45c86500dd5a2602296750666030c05e84e1004205540a696878b5e419ab42d11d26ad4d861188659091e00cc31c938103a21b449b04455806e1152ad8c1232b61253e458894ead07014432c823103f95a0632c935eacff1e9c17d567d8c421e6ab3dd4af0dc159e69258682acef18843705675866a1552b39c08f1f5d59c67f38568a41716c43d6920aacdf20ac2215665acca43cab36c847088559ae0e28a48a32346942f29190acd345342cd5027a04e1ab2b33c7b506c113d6239851909e951de25e94768af317142bc525f8eea1e8492f52718bea0f549385665922e24248e850db8f52461a84ed09d21b5598e95f9108a22b4454402516f876245ba84dc5ef213559863d4918aacbf1e3ca8e565d881a06d2b2dc51922bd59662f281aea0d7052c83556578b6a4342b2ac4ab26ad594e045818aaca31e143c59064ac9f16c43f2564d82c2416a03ec0bb0a6235642e181272b0e02e403e814aac97165425856498b6212da976c4df25d9531e32994c6ac8f07740ec8358ac8b20bc5ad55738c6655cab21c1990fe210441dd535f83f64d7c33e4d2f9dc6123c69754ed842a4eaca7656418bee1164275563f883203e441485e10bca14342cb81b6ac7b1de48d050ab8bda1dd4855457d9136243c44c85ff08e603542be84f6ac771eb42da90fd0fc21914ab1476daa7a3e743b685e6ac7302547dd563782c204fc82d53a384ae09540f2820121712c561808f1895df2c54577529b83ba076c1df4b2182ce0d840c6818900b64e8a58bc163035d2bd694d8af516820b5c4fb4af5859e0b445064af3962a2bca577caef15e92c5658b8b210efa2c5258bc7770ef22c5a577c77515dd4f8e30193e2ac6b05947e256338c1e48b260bd4ab22b9301e0ec81db05652e8e5cb8c1717461df4603508d82c24232824c40920913f8e35586a90f5a3f8a70bc7c91ca209a470b5631ac621f043de8f6cac633de43df8f6eac5f08e41168e02a9b720bc5bd542189c6030a191d4210646536a190c3211c490c2e1858f0a9e033c04182831b1c4d3c0671b830f1e0158b657581b9148158ae54d81bb15d558a62da920aac4f1d2cb0456258f5a0d72b11c16706b958861eb9228aa4b17d41ea9524ac3f183c10d561d87ae4eb2b0dd055226600f40aa56198f5a0fcc0b3835d0b6a422487e86452489585e30786650f361f8a7f0c3671fc146162399184ac2b100421d561387fa10eaad5d5ab03693aae1fd844299bb3374a5e8eaaac2323242f291a48af315e427b560f98e60942b06d15b0c59) (q (ReplayFast.packedGroup 6 0x150c212402d8a8600b4212c6410c7632242378c90805b5a3445988e3115e22942c5858d03e60d84b4f8c87069208842a185492bae00b401a8c3b084a0e340ba814ead1b162c2c681f306c25a7c64383490442150cb46888711465a9c89b81fd191e181caeb80390062322499f8c1cad4f08842a1800100a2575caec8c1d0c82323c99f8c88ad3f0bf4180953d18f95a36643834904425a3414081f8ad1b321c1a482210c165a3463e82e500165a7ab46cc87069208840ee968d2d3f0a040fb568d80a601446168c1d069b00ec2a28549014e0d32b3ecc3f02f63082a4fc57f293d59ae32e936f0de723ac379566789de4dbc45a887701b146762d1919cac7f0e1c1b88ae0a7ff192cac24b31870a2cc29bcc60f0c221c6a9aac7bb26a903ee00f802501f54d569bc8f01105a2f42785c317072a0c3240fc595103e1412780d379106a20c4608432397e220ec5e1431786460c5c9aa8da5063637aa185c30b1e023c2a190c16706bd0c2e18583208f3319143cc431786464d5418983171b610ebe1d793feab8b04a40a754299baa296c50581c515693756a148dd51449570e5cd81e116ad361e053811909fe01846c352278fe2489a4ffc28b13fd4ce62089338a70300cc9c0534d80664d32757c5f11d5d56360b3966690fb18e443e556d8e76570aab5c6b72d19426e2d1909a88ab18f422a5171905a45c2a90c7652b895036a0680fe816f02dcab64fb78bee3eda9f7d3ef01fd4fce9f980fea9c30a748038619269d24c63f889308d3b54b434e5091980e42422dcc15d0b710846b238210a28317dc8a054a18bf65382230c5f708c11f2e2d287caa34716a48d1545d905a5282a21d44304254b2e41d945c986309dc618514f8bd6453a85ac09325952cb603d90b486c71edc1b147278e4e2cb2a6cc33300920532a69c66504965aac61354778f5619949ab504b8a5e211c825541382c64cdc8845411807647ba8ddc7f323754fb601d80ab27d95016b549670a6b70aac9ad54019436071456953f5942e29c40e28acea7b32814b358aa49d2355ac4244d258452089cb5344638bee118a68fd3d91a3e090411f8d249a3f4f6468f82431d214f661138229045634e2704ce09043e089cac64e099c1208ccb4f4e099c02090470453d18c0a179c2c681b0a4bf1af4063510b8c2259f27cdc1db0022009405881b29d5f1454a3b4d99807e34ea6bcc5b3011a061a58ac9fb160b28e40e28a9295ff2bfc757828b1af12bfe14282831b3127265898b1d0eea2c6a4e2cb0715fe1dd458249ad935a4ee4a908ab4935b2a149ec8b0090c70fdc07692a08aeb1c5cb1f415982aa00ac0b2896c81ff05644cf80ff037a270207fc159133e064c07f87bb13923e6c8858b1524be218c4ec89dd137217d43d087eb0eee0f4c2ba880313a225a44b9896f27ea413448f892f138a42a486c85a50f9626f44e6952b1359497e0ac940524be03fc7cd83d7162a05644cf8193139210ec1ed83f5231e4fd40af87a313ba26c44e280d50dde16942be81a8a4bf03fc3dd8f9b137a0f5c00b86230c4e009430a83f321760baca0883b50f260cf40f6950b04c5463e3dd83d729712c561fc8b152e1226e258ad0b7108a2744a0989d907f203fc3dd82fd0eee536417e80170c2a10ec0f8930b0d9e0e747a18b151cf5442e07f882b1f0642de1fc84429f374f440ac4f8393b220b44ee4f31ae0a2762431d40502b11216020939282b3267c92f8995134603fc4e485fb13b23cc44e681330eea42dc4908863038e27042d48449089640cc84089bd0b0e05643d18377221612140bf8671231e2712798c99f24be265479881c713813cc607f925f13461eec7984d7b9f3635ec7c152e58866109c797525fa5ca268c84c81630c0a03fc3dd89c113ba20d481990d3137a534c1ed83710b3a16bc4e6925f13b14b9680c89a2a32b419c19c85649f2f0cb4197856a9e6342042c383f72e123c26224801700520534a6c85689d2b0f5c6fcc3f70875204e37783e3102535ee2a68df899d310440cc9195222d261e4c3906e9323462c4c3c599212d25061fa970880ef1dd441d87a100ee25024c2c3cd20790f1e2f683c681ff275407f89dd205626144e040ff81fe268c9e8899f13b21fac4c289c1101627544e486230c3a261c415884713a21c643748991137a5c3c61bc97b207654924c8c0ff134627544e48025003e33a49f380fd186e263a4c3c9d50892261c4e696d113b226144e0880b01fe268c4ea89c90c46009430e801f13225c444d881050e46035437797190c4e00a430e801f137a0bec6bd49919016272431186270c56187430a89d10e32504c78986e90d9e3e5a4c3c985138227542a596b72dc50f1e1e396f2930b3c2407fcf311d2a261407f81c91321261607f8985038e261a798c9c11d2a42644ca9401131d3a564ea89c90c46187474a89c1033242641fb902b20ae49e44ca89dd137a26c439186ef07d23cc421d836907ae26e274ac9c913aa4b9440586230c3a007c8199129137a26c4391821b0dde267c0e389952db63a544d652e593ba4b944ea4e9586da07d474a52e5a2524b92b8dc0911f795c66423971787e6110ab8ac7a9108255d2b89c5b1096932063d4884119015c4642396b4ae1f1ba43d2880cae1b1664b7c56ef8892005c01485ad0bee419cb7793eb8bee4faab85c7a91901) (ReplayFast.packedGroup 6 0x323c2a1858b0afe00b461d8c7f0fc6153418e87bf173107f60058c4d027200fc04b9675192e323c09e8c890c66150c17e8333065231fc61d8c7d0f7e153401b8763142a1e0408e848b191504f6647800b189a04e401f809703ae150c2c5858d0afe3fbc32a84a319160d3490e81ed2cea30b419482470126325c3f1810f18fe31f41af8c6f0f7e0d1c504413998fe307404b800b189a16342bf813d1876062c0bd8139191e07f402284b708d259d4522831d192d07f609c8c8f183a002c6268097027a30ec0bd857f0b1a062c2a1858b066a325c3f187bf14da153464484b71fdd04f62a185490b1a15fc0248333115104e60058c4d0c92307411f8097008a4f840f8901304920bf41948c3b18de31f4017817b2b6201441a3886511be01bc169838c812f002c6268989134a320c4fc81fd001631344c48c3b0bbe177463f8097191e4ec460e817b027a288204bcc7f0a86320c09c800b189a0b941398c9108de322410e81d70b1215fc338863308ae0d341238c2d18de196445388b7125a025c24184af0cfe138c305c7250dbd025e172821d001631340eb834d185a091c63788a71166238c45788f10a86320c4c48273192211bc64482fd0c16122c645811d09c6458436f81750ea6025a305c5431906002c626898904e632442378c891876177c2ee84551441115e3388c7f1876002c626858d0afe30740c584b702f611a452b42e583fa002c62689891906177c2ee93e519221ff451041fd9906230c0058c4d131207f4197867c83fb320c63f84290a8611bc644800b189a4f9409c8c3b0b1a15fc64b81fd0a9a18f452c818b043a262417e800b189a075c1a693b1048e30b46478c6f0f7e229c4a78782827330ec0058c4d131204e41978c9705ca07f422b8c890a9a150ca228a6e88af320c2a1846f11850b9664b8c7f083a05e409ec00b189a320c3fe8c910a8611bc644854d10fa00dc9f2821d0ff2326c4c482fd027a220442f88f711ca115c1c984cb0f7e1b7c3a78c8e827330ec09c81fd82f231fa09cca37043a28c461d8c7d024631fc20e898905fa288c6378347071a237c47088b1110e21ec17281390c1600040fe4a23946e28c40058c4d0b1a15fc1238249183a062c25b8c8f08d2288a51bc9890016313419f865327bd28c643e8c3a944333d464b49f9885231fa4fac227068e2cca4d2c5df0bba2d7a4c4cc830016313495988c384e63242455c58d0afe063225bc5430b1215fc25a84b709be119a454c18d02a5229e32c958e90fb068464142258c6a089432c867e8f3322a447a84568e67190c3a886aa8b1f0a142c741098cbe0422005c00b18fd18fe32384b088d3150c31f4425a6aa3c045e74073891e4e02005c00b00e504262a385450c86485204bc109193500d62478bbe801710cc11985430b1216342bf8035183a06340be8111012e09c4648846f0016322464784b5091e28da04bcc1d0466077c12b8c870017002c6378665006210942a1846f0c86322432081cf114e22a4471886d072601d43dd8483091a1a9c3a88c8a806b002c63781d9069a30b4086854500b600ec2198233006a10942a3854304e232442378c89007219040e788a71152229447188f511861ccc22984cb012e1994125864308d2085c31684ab04ee1adc64582dd0e62324a04bc433191e1e6404b8175288a0e4c19b87bf192d025e01d85890afe027404b811d095d1e663cc887d1147024c061487d8076150c2a4814f187605e45304799811e030a399c54308de322401d848308d2323c2458c8b0d030474a10446980b619941258c270c860274356834308d118fe241848f092232248ec8c8a8bb7013c0858070806b00b461d8179005a511401a41098f8210d41c94035884a002c6378035183a08cc518824b02124ffc6434035805a30ec21285430b1a15fc035823902f6062c5238035192e18fc2a688a9191221b40848543008e57b489d84831916044c03a4109992e162c2bf8c8f0fc61efc5254035884a15fc016858d00d6062c61d817b047228c401a800b18de077c9ff8c91144222a447a886d0bb630b4027810900dd176e648806b03b217742ed85450a920184053802b008e322443e8c8b1b0e1b242a385450a86095ca9687988c7700f40c6442585fa0c6461d802d8086568a005c02d00160c4c1808c83072a31f2005c543084a002a156c4e30a7d002e016800b068e31f41ca807384de320a005c63b00e6322401c88a910da228c44388b1005a08840f981df0d020ab40058c1d00a24df40fb865d19261ccc1418c2c8e6730746448733183a177c12788ab216613fc3a5871f234a04444fa48ab983a32242c4857f191612c4246811313f11cce083811900e21234645400b855a002c1418733022e30b2005c1f903ee182c005805305ca30b463e81dd06991cce2c5858d05060a146168c9300ae0d3495884ff287a322c08a8988855b09dc0fc81f70cba014c64982ad18591a060f9858b0b1a323c32c913726fa014c60e8c2d069a50f412889a48cfb17742ef83bc88d305d43dd839080e722ac49688a910da08842a1804708d2322c33e8c8f267e57b460e8483006201440be807288d3011c2a1913b09be323c80684690cb2325c24187bf0d0119f62a1846f1922011c32c87330cfe19f424187bf23a6325a31dc5430c76575c01c8c8908de321e1388c908c77))))) (q (q (q (ReplayFast.packedGroup 6 0x51c0ac557d8ad616da599cad510622b4a51dca3b149528d601d811e94675d0495a811e86f728d41bd8365146528d65998369146936d6b598db497134a6425f976494771c9c1bd837914752cc6076852d0a12250c2f1957c94971c9c5258b31171153fea5292f8a9a7087cba1435b8ba60ef2135c35b29a609aca7f54d3aeb2393278ec0ab202d3c36bb293b69c6b5d747238241044e39e4a698e108397072c7868e3506363c727a3c6132d21072e0e58e47061e3d1abb5d30b2ed6384abb7ce132d1a0c0c9cf576d86065a32bb5c3052d195da60dc8a92aecf08ac453c2831ffa229abb2c00f00320312942c0510cb24a12bb1c2651b795d86768828b1af95d062269740aebf214416e575baebe5d6c6138233043e3a62bafce47047e089c68e8c271c215d76bad8e47047e3472badc235046634fabacc26706b553fe1328ecaa90b521413394feaeaf112c226850501fd1f2670b87c904ce09cc70f575585e204eaba8c44b089a03fc2969750aea71c0c344875cae7302acb9c57518a0a0a9438480b70a0d5d3e3ab893f04a15d3605595f8ae9706e45895749ae9238dc1328eb8ae93099c1378e14ae8f1d6c32f875eae8b37f41338e02ae8709bc1328e8284b7014c35a825aae83112cb9680fe827b3ff409e573f9b4a07845ac573d8e1203fc675573b96ea0fb460253e980464fa2a52c021002603129cfd39f04ca5292b9cc03b01895cde1418e82ae6b31345525733962606e4535573184e23be2b97d69f1c4558b6b168a9aae5b14b4283572b94ee5ca658f81b915a944b609b912d21b13e1e0c195a31f0d5c9e00d800f02a95c960dc8a76ae47071450e5721826e17bc6aacd5521b15c7e71282711e0d5c7607881b2ae0b010c022830cade707a4b748054adc714ac8714d298eae14d4a244d039a0605dc0bc8d289a07340c0be8dbaa91303b4a4455e580765044af256df807e4ec42aa87dead6f00fc12381e89b7336e46dd8ec306223aca6dccdb91b8e0c0c75b4db9863a0c146dc56abad7a419ab53c7ad21ae0d82b4fc26504d239f2b46d3fb1c2a09a472054a5a73e09a46d74c2d84e24d1ca5296de863f0c7c6168db2a52f04c494b564f847e3902af9cd0724d63822aebc021002602f275ac0111d6931461828c50ab8b00f40a655ab864a09946dd4dfb9bf656ac18d831d1b6556ae6f183251c8d56963249012a52f0dfc6d14edda52e396c1328edca52f09a494b558d9e5e09c471c552d9d8a09941348e4725663d12a1ec249210d509686b9624a83b00fc0f450898b6a4222a0acf07061e3d0a9cfcdc504e2367a9c0cddd04d236ea8b2c60f22c923ce81583f90d5223cc3d991eaa6bf0e8c67f53558c921aa2389c7130f66557a7ddc66527423eea9a0c3ff2b194c063d4964e9f77059c8998fbb094946463da816f06c246449ad81b4a57b05240c24ae78fda1d9441442e18c360b8256fc7eb282a5092546cae715c927ce4f98a8d03762b7a591cb5916b620e45ab4ae7952606ec4fd48a995ce22a459152b985d6082c1ac52af8bee16b48335215847e08d471f51fb82c656ac89a51d386d6440a79fc7f11e7d469604795a5049e192412a4fad8a0a141c37280c91f5a13e28c4c00f03ca491a8b4d301030927963f883be86134b9c0f441cb86020c1474041bf861227940e581bf1601072e18481cb13c945860a895c50679451613180b722893f5e54783871559294e59b8fd714a544de53981c715a144ae7d0901694a70e141b68a528167162c0595115908e471c74787e4a1d731cc3ef49e5861227940e089eca1670cbca464b37966e28d47eb8a3a966f2cdc599837716852cde1b78fd7166d22b603788ad270d3c5630186010e3d126632384990b361a9c6f0c5ad08d933d65b48b7719df20f45bd4cedab2626b2673c0ff0e3a4abc38c4ce584924d6a670c64f2025134e2e385c9222a134a64dc5e10ba24d023f7c7ed0fde419495c4c9783722be2649c6cf17613246a0e8f1098df31bc5164c8f83722c6231fc63f0949322e41c8b9a991307640ed82b0990f1fb43f7905d2571320e8f7800f256131366268af098ff003c8c44c7d837231be0dd89de989b06e45244c3b838a27b2616ce47060638d260ec1bb14092e66008916896bf058c9dd912a81f7112c07f93f301f61c142864b2b9086110a56ec1bf13cd29be1c181350ef23782523c587148e435a536c6470c8a419a52cc1b91639295e029865905064d7a523c6450fc929163299076946f06f458d4a31801a2a12511d0ad030d288620e89ac941316bc6ad49f98092569a4d2c1bd1639262632792bc929f101c82348e5a0160d8207ac40d01e923860a891fa9187230c394873919cd230e676873119c922a659583eb15b9221e1d3843a91031a84212413d850a04f243ec6bd0dc121ee6218cef0a9a33820fcc28503f11d8e1a38bb08a8b076c2a385450ec5217e62c823319591e0e1ce835c8f03076c2a385450d7a193c31647638d7a43aa371c22b114d0a061408f148cfb1adc8ae446989fe1d34af94457890611521c6c6570c6209043df86e286530a9c9d442e58cd20aa410d41fd848e4e820fcc227068e04f632e81f88273089c1a381f8812f151c2a18645273d002e0058c4d02724ec40058c4d0272075c1a68c2d012e04340fe40978016313409c803f012e59d464b813d1912) (q (ReplayFast.packedGroup 6 0x3ecb0c5693837a26820f5c4d709c2179a07dc0fb0fe24d6442087a90e0e55bc9ab87430d2610740f551fd803605848fe41eb87b207ac98f87c881f706f407d565d8c0655a49f3896681f716d442087a92d5a564c3c6878710821ea4b8a918b19021be407d89a10c5919ee32b867a81f7113407d5619a6861074a97c8410f52462c4d6511b8c36446a832c71701fe4192a4cd6ed1f7551d683b91bea8d310749c9534385aa41e480c926d837a2c6292dc5d3035d41e683c841d2851463e3d4882b2315446e310871ca22b03b49a15079944244a40e38a41059229c26f2c0ed20f12ffe20b816f1f452fd6334836097d70f141e68b9e97bf418c8dd93350c59065e5d8883d176903de0cb80f7005513d606984f4975f058cb2e4a6b88224a820e8c8b103a1117e0598bcb038e29aa059c0b31595116e3d8835c816702cc84c926d0166272c4e68c0308be116c5f58de5175e2ffc81585b52e2230145ba87eb2a722f7cb608bf50a5a4454a3a4bff98064264589819317fe3004b67969724b5379660190991626064c5ff961928f6300492d96ce97ff426458983d72c3a5de4a049697175e30045ba973b180a057c8a5897d1302236444e958103522d5406480d5011e2fd4296811e88bf300c6f280b308be40ac88d909917fe2c4c6029793175d30de3f58c36a237117cbbe80b28d9b029c08f445f88be116c88d879717d62ffc6018c01175e2e544b186cd06d61b7c7a1511ba31e300222fc45f10925c5a80fcfc72d4218b222fc0b308b62fac86a8de517fe300c6008b9507a6117c5aa911b203d496e92d8c02a3f74f9c8fd527b810a54ba936d795142946be3d4916ba6764c92059cacb14d65d2c1fb966f016537966018bff107220bcbc7453ba8d214ea059ca6b180649ec0a8916b2e660fdc0cc845b0bf2379405981c5142a49e45ca8baf16ea3014098917307d230044238df09bcb49ec0a8916b2e66116c5f591af07ee17cc5ca8baf17fe2dd409883d306d21b349368c012f4240ac6f283e9180946be8d7973281672114059527b87ae37e4b9951af833249e493d516ba0665cca643c5e10bc60ee222dcc8722d62b2c60190991626064c22d8c01205630144178bff2e225a4c4158b75139a272c29991af0d4251d615c8b54a35f5ddc9ab445b939a20aca3a978b08b62fd45ff8bdf2932300c4168c05184651e4a40922f175e1e7c3728b7502be15f41f391aea2d7300c6438acb14d645ac600902b180a20bc5ff81b916260fdcb36516b9056300c4168c0513225d2a22dc9cb10565e2c5ff852f180620b460283f928f23cfc2c2859508b645aabc5c839180551d6601882b105a20e46028bff0e0a5202882c5f507a61ddc8804c879596321c84c8b13220a300c2fa9475172a5b3c60096192056211cb888baf180a2dd40dd87a5233242a450a86cb12fa14cc46c96051fc22d52b67cc03172a0f4c2fa909916261eeca8b87972d9e2ebc1b5978b16ea0f9c79983f9180a51fc80d578b87ea48bc79983eb18095b3e1e985f521322c4ca3d8c050f42406c4b4896f209a24bca2d8b75037628542448bdf0f965e7aa3acc0321322c4c0c989cd13960f5c357894128ea5874b9d8c05175e46e40af89810376227450a81a90a665e2a882cacb190e2ffc84c8b1318065b3c5ba9105180240ac60287eb186e3f6a882d6cf1596321cbce8b9518062ffc84c8b132a2e441480fd51718062ffc1f98b7515962e5484c8b1310f225a44b7904d125e3f6c0dd950f180a28545aa901f23820bdc97c56cf9596300c2fa8c872f3a2e545ff909916260fd4bd18c0120565b3c6028baf2f4b1b3c8cc57a3af3a2e546018bff21322c4ca8b97a3220b2ebc3d1836b07a617d43678879251625bca4c892f03761f1450a86710a62024488257a3a1322c4c43c896f125e06eca878a152f3f2d54a309434af3b2ffc84c8b13180658745d7918f180240ac60297938fd630dc854578f980a40ac6004c87959629acbc98c032f2240cc1fb8baf2b5a301474a8151172a04c48b98c01108e5e3c6f88a1507d2321abc9ca6b15962ffcbc8903307ee2ebcbcf8151172a04c4bd097932056301460183d31bca0fa4bce57a194d640cc5d78b9506d206641e08c030bea1b3c9368c01205630143f5955912d24134810970f16ea49cc5fa526da4da1e8ca8b928aaf3f3a54bc8579d838a2dd48948a14af373c9c1388e36af27300c5658b9507a65e4a643cb7507ee321abccc3fb2c495e5e4248444af2b06ec589579398022b2c53581510f2e545c5ca81311bd55e46535974b15955e3e53581c515955e2e064978aaf1b4a4c07881b4af17047c05c90aca8330244a0c578981c24ad2b6ec03b0131321e299957901fe5b7488480eb1469232620b8c8711915b3e0b396cea1f714cc87d5787aeb638223cec0d50f39580e36a9602af0b101cbbd57838c92194c3f15781996a5212bbfc50d01fd5df61f9977b82ce411cb6755018a5e5402bbcc3d7283d5dde74787de89930d9c26457758dde45c287ac0b921e95dce2cc85870d421f8abb8c597036938d64238e352cd902ce3f880b2a22b1a8488a40b383321814208918b01663ecabacc09504ad5ace2628508aa8b0a9c803529187fa44228cdc35506ae402a8ccc7eb0f4a057c1f5904312f625f481d88d90ffe2014aa292908b8346642e0919aad23) (ReplayFast.packedGroup 6 0x272e53686a681f7072407d44f58dde13d2261c52f0986590207dc08b1432022c51b905d01f6022c4e58c00919718043db90f88987130c6ac84590a5e05044655079897a41ea511c16320a6288a82ec08b226d2dd630a8627247913de2e384f696ab41dc41449cb93aa274c0b191e28fdf112c226977e81ef1fbc852408ba0f206f407d905d01162c4c0de80f7163e10749c985b5163a272c5758b5515f250d41608ae496ab16d44c282c10ee22b94350808f142324743f149cb837a5a4c4d1841d2726272c57c87ad221e51524e5c1bd2c1a0d0c20e93932f7655842cc967281ef55bc6408ae505822baa045c1c913965b1c0e48b7514022d54ba59033140e058c8a3898f131618142da87eb130a0b043b889fb0d423ebcb64905b0fc6022c02b8a0f02821eac3d380f71e66284cb608a1096eb5b1cb6d816320a64cdc0cc9795277603fc5ba97a900552dd6ac1811722612d560e48b552e0e28725aad6c72db6273680c8b7d05822d724e5c5b5139a272c50a96572db62d54b0582c116e94176a4c979e8fbb21043d487dd0f0a4174b8a5079a0f24ae416a926ca5735cec0e48a1705925b1c500508ba032287280fc4072c8e407a102c171040a0d7a80fd1bb080e422c95c820d076e407a799c3b7288d3c0e7998e39061e3c0a80fc2eb2116101c0ec901eac1b16d43c781492d965b440c2911d2c191bee29691c90df55156203816706ba0bdc99b92b728a9558620e85ad011e1a8412b95bf04aa443c3f182030f0a5cf4a728fc70c5a097c1ec8fff06b65af2a72c0ff0a5a5d5a3eec5ad0f161a4c3ee545586c20d7410682f920814f8e07f860128a9443e2d6878b2ac14106b9e9040a0f714448af4bf58f1e5aca5efc69f17bd251e0a3846291cb17dcb5e48618b5a150c9f181670f52180c205951506ba0d845fa82f900ce2184758808f221e051c1db88e50abe25e2472c5ad0f520d842a1860310c23ac499a920311c921863d486030b5a150c38b965120ca539480547418e8221844a385c520f55ace86b96b2af6341c4bd7d0652abd5e1683191c6aee330144188c02ae670a7c391529b881a03e4bb88506930b17d44c2506b8b5a1e3c83540f58332103494d80f4ad671e3c0a496d12d963f7499887deac931c149ac560da6621f8aa89cd07288f150c7db85f722b73f1cb0650478a5e411a6abc7ab20fa3f1c8ad48e58f5a16b42a18d5711c9474637791d11e094e560a09446a4a7141c07f4fa7a21a3e9a8eec45d0ad1439641e8b9ea08f1a7ca894fa981d61034ba081b51f5205b487a903183b2076c1574f018f5a3faa61bc5630d55269680286da8bf703fc95b432b8bf6477207dc32b134a2e7407d8c13186e0f8c8188c10986f0cac5bc8a370656103486991368df71becb594a21883a3c024d2c32b0392286451b913702c6414c4e989d50d5e5b1c0cc8b79277600aca9882c116b10f362d9925286570cacbdb8a212e6606f41e689a497bf024429a9648879b152c1e6978515e25ec481843cd95e25ebc818432baf6e30dcb998a21037a0cac2da85ef083a5ef43d68167129e0bac9f3835f17be3ac48238771134a4e4c82a891916160f34418812f0b3e444a823c167208e55a42da908905d61eb43f186930d0e1d243a79395072e4392bdec5ef083a26949c98af9130a1dc4bdc97bb859a2b92bdcc08f2ee63ebabdbc1bd01f65ccc58f4783872e1e0a5efc1670f5a0bac1af86af2ad216d43509653040a081c82d87e3076e00ac5ef83370f1a09847e45365a0fa4d92510d73314415ed67588360af67032428457b187c60f9457557af87be0f9457c57ab8c9e56d2bd0c3e307be2d9291ed73d089a48f407f4e8d86da3a32b99d0332f42058c2da80fb2f560724ba596c7228e263c4c58a1d2e661abc82d91b1028a015c07b92b0af5b0b044fd42d985b20b1c59357abaf425b6cb6394f0af5326bc16089aaaf4f1a0c9418074af47167c91d4813a06629422bcc3e30dde204c2bc8f04af433754bcfc1c72f3b0aec5204dd5883a3752bcac0ed2b05588e3d69622af2704bc82d578f9d620d7a6ead1291ba95e2e14d824eac17058c07581af20a6065485692f9030d57ee0b280790319526620e8dd5248b44a44d6494f82ce253a758c59b1a0e582a61bc0fb2bf630dc20e854b0b6a1eb442690fd211219140b3924506ba0d7c2039498986f03ec7588c372e97072450d4c37a6fe072450e8a17186e281ab99ca05078e281aafdc41d1d623752209c4132bf53ac607d81bd2e663ac4819816720aa246409785ef083a21349bf8b1d163e2c2c84483cd0b3e1dc4889503190620f342f7877d206248ea758d733037a1074426937f2e9626946068c15176a5b1cac196db16f603b49d48b5b0dd61c7c0fa8eb0ae975d2cb9d85b50bde2be458c89850ee2435c0c682db011e2b92ba5cb1f2e775b1cb6d94f6ae671074b99903313595cce0e3937f14a229dc53a8a71186f30dc65b5113a226154a9bfd37f2e6558ee3d681672c760d72b99cc0d1062303ab50c77d182103ee07d8a3720325a82b76c60f0d2e56d2b29c1452ca551f62a5877d28f91e7628b879cad4303ec89b50b182de42c2aedd5db04c515d620c8575252603fcb8e4575883215d407c96a0abab209c41285992ba95b3e20c82b4a317462c20896a18b3206d2b0cc411268706641df40fba686))) (q (ReplayFast.packedGroup 6 0x25a49c98bcf1776413404890a922662e9a533c077138226fc52d85c327260236215807717a21fac2fa8b87138226fc52d816314ce2f2c09b923b078a1df4a9385730b3e25a44b98bcf1776413448f9149101a155c1ed86e5089e148c5e286e90dde2f345b4852f0d3e12cc046978c94cf01dc52d8163138226fc8f1807714b6251c2d781630c0a4bf48f7965894cb299c53c86d314c9299e36786d114cd355672883011e21324609492f894130e7c802442ba18629dc03b8bd3085616d45d08193182a17d450480b3026e1df40dd8a1d1aaa303caaa89731122247c87085572d622fcc2278be7012214c48014a09982a10ac03b8bd3032612145048d55181e1b7c6af8bf30da616d45d090e7221a48747fb86132f0615a464887ad1f39439e5f986d321ce37ca6afc07717a610ac60a85f5090a28246aa86df181e2fcc3698ba10326439c4478df30346357cb7950e797e6143c28d90e317cd37ce2fa888f034604bca188df29aab16d45d08847283e59b41f98397176e54b41b38b5d2e1a46f2504c9dd13b6170e05c896d02c2059487a442b98262e8403b8bd3032630542fa81bb143a10ac05981371aa910ae5d08c13182a1ddc4ed85af1412303c43c897312de2244497950f08562d745f391c10b8604bc97b8bf2941316bc5d08c13182a1ddc5048bf32a72523c5f3896f125e10aa504c5af1742304c60a87770bea276c2e185f7128e2f9c21589591116068c0978a090aca11848e0861b2ba62d740f083810cf238fa215c5a5085647b45ae9435176d130e4a384c2a18b575c97c50c380ee2c7c53b909917a542160b19084a11706ec50c50298376281a79acbe50f962d6a242c1bb143903460d28484819f033c0684e9987320e7c1ae4dd58b4a078a60cc3eb038d300e1c19326962705d49ec4af3908e473256fc37f06d22cd251bc9dd07ee2df493c85d320b927362a1951291c344a4431903316f22fe4b608bb2906b0fdc88445a78a2e169a2e0c47108e637945e245a78b4e1e942e040f981f24a822e0c6e908e617023bcc0fb20662e9a28ac6ef0a2a034ca1b45798efa1de460c43c9880249cc07c92d6878b1df41c3c5f5203507261fe96470c0a47ea0e3c777033906f647080b2833b17d456f40fb86d62bca03bc1c700ed022e25f8527253243d203bc1bd0af22c742bc819d180607240458dd528d203eca858af906e201dc67d8b1286fb09243ac408b81f615e4578837d078a0674405808b083a27320e4c57901f60674572838703922c4c03b8b1c839307241e490ff1ba907262bc8ae5033a2bc407d8387106a202c045841d163a212c2fa87eb22061ddc96585a512d225bc585904d125e45c4a8787c50dca2c6433881c921ce27b21e4c57915ca2be451b83c901f615e40ce88351baa022c20e8b1d0bea40f465b93930ee227244be8567125e17dc8e282db161654e458c4a378af22be40ce8af1163a0f1407d85f50eee40f24a1c08f22625a448e0419d833a250c0de8dd50af2435458f4943837a15e458f8e99033a022c20e911701f615e457c83710f46166407d8579163a20ec2fa8dd50116447485e812f162627248d048eb8e0a250a0cec1c911d606f407d808b0fe2107474c90c3218a15e46ea89a113462bc44f68b1d15f220ec3d18af3222e2c4c2c285990f5e06247ce8a37033a25b2601c57918053a662bc81bd18070aec5754beb8b4a15f2475d3db0af33754b6388eb1baa40cc4058163033215e435795b120a626149dd82bb135e00aca9894f08af307242bc498581fe03b4ba0940c8af303ec2bc8b6516c62dec3bb89848af32fac07d90c52f4206643d0883502c6022c74c9147019215e44b48f3514362e7c4eb89d920a6023c9dd8af30ada300a79ac16301f617d43f5807725962e5450289b71372414c04793bb0ad915e641a8909209a15e48a58bfb2f2a286a74cc80b083a212c86297a1106a058c79a8f2d072e3b148a393a904f23a624e6c42507b2212c79648eb91d65b1c6ea48eb939a3752378c1fb11d61bc24e6d01913ba276c84581992776058c82989cd2db240640cc93bb13ba40cc045841d084a40a22b6d3370ad9422e0e4908aa61f008c987560ba5e6029c7f2824eab630aec1698a00a5fb030c2fb92fca4bb20fc41d8c0ca18b0df41b88b82a05303ec5db837113b649740b1905317422bcc60285af266e431481442d985b256c450055efa0da3fc2ad8c2c72f59375620e89ad1baa5e72ac1c7eb2a49558624d86a6aa4f16843ba9112a9330f6c869546bac0613aaa2ac4bb2f652bce2f781372c792bbe5778af2a58b5d5c96251918f1a4cd251dc41d1475105e20b919094a71074529407780ee03eaa02d6e9280948f6181923ca8231684b70537fa6fe57ba5bac44b16e94e9e3f89618a7471fcc9d352f3822e504233ec7450cf9291e2cc8a46a5730cbca354ab381662aca4a3c5af128d44ee023913a81171eec045526d8dfe1be438280ff0c59495eadf93a28d3b56fc34e472188121c8266fc61b2c2d337666f8cdca17313c485c488f8be2223a224c44925e542362c9908c9e570f5c795523d845a56c289bc64b2cf52bbe3dd8aee8f8f168c3e3510f9ab20cdc2b15041ae7a495c8204ceb9f8e33aca9350f989de0a64b3550a58d5a382283dc163217903d68a680f4a0bb03ac8189662946f1fc420783d90771) (q (ReplayFast.packedGroup 6 0x21ca6745c78b5a28e4a0281e106ce391c42381e385a229c20e3c08d0b8e4eb404680f10b8e40cc21581c703c6064c45e84892b761de405981370f96549c8968bf08ef312240b385af217e46f4097877918222fbc3f5888da5ee430493847798f42247c97b888d112624bc4ba87791e69247e5f88bdb1baa2d3245ec42b011a03c42e39033038e078c0c984890f8a02ccb9087cb98225e8c5f147c587e6591c5d541e389122c7458d8b0b0b4a48ec0f180b32a562b920e3c08d01e2171c81983f3085629cc53a8a2d0eee071c1c383ed12d225cc4b88a41209a247c45e90d901661f140ef91710dca1f2c53186d304ea096415881ff20111f2e8b886e527f229a48bf8a710a661f2c3ac921d0d2e40223e5d2fb19c249a4a3084628f8b0234539842b14ea1ddc1c38969209a45c437281c701e2171c8198a2d07da29043e28a7514c61b4c539877707e61f2c89c81ff11af045c12747cb94e628e4a4581e11c8a44dc72047c58eee0e1c4b9891f21b202cc0e39033145a0fb4520896f125e22443f587a1206628b40c985f5034604bc6ac8a610b4a1f2c88294831471171e078808d0856171c84c87c5131602cc4c78a7914ce10ec2d788d70ae217442e9910d243a3fdc994861329d615a246bc8d71e5a395c18d8301294a3de46ed8f1691af16bc4249539294a235c2e885d318320e9c055830b295e57e260cc7c91d5e0ef246bd7652632150c95f88d7018a0edc05680ab190a5d243e48f7b0eda54d48f996fa97575bfc2e14a798856023407885c721321f144c7898b016616bc5338a79175615c4a0285d10ba647048d291bd2026059430786130c2a086c7ce951b12852eae04680f10856171c84c87c5131602cc2d78a6714f2110c2d78a79109254e4a528fe118320fac5da8bb317561fac3d085a5220a078c33891cb1669306660c85d10ba63f4a7f0cf1d015601540624fd39dba0efc757c2fb1abf184cb3b4c198b5e4afc46b8f1d1dba44dc900968694f30fd421c8397072a29e4b7991c1234a46f480981652c3d29e6a9681cb226e384cb4f930694cf10ac04680f10b8e42643e2898b01665bfc2e1898f9376274c60c89d6931717bc09b898b0f4a03ec1f58c11078a40bc8dc498b976a549c5d94813816e0eba3e2c0f108562c7458d8af90f8a1ddc8e983870b4a25a4585904d2a725b8c9da91708b8f29cc53a8a51038e0fa41f58a41225228b20e4c1bb143503c606180f1011a07246af8a1a839303c40468813085607244c5898f20aa44cc01e95a3025e1eb40b38a0503261fac2fa85b507e65dec1b08fb72d6e171c50b952512e622440d1498f940a06942fa8a070f4a42a48cc897b12fa1b3c81d88d9142e0e1cb8888470ee228048e38fe11519262e0dd81c981e202340e4909913d9072640980f1011a10ac0e4898b14cd07260e482bd131d262e3f585f5131602cc09b83c5247625a44b985730b3e41344489149101a068c1ed86e5032244d457c8b0b07d2148c5758b0f2e225c3c58c498ba1322be43d2898b12d241348a483e9131f2bacb888a78931717dc2b887eb0bea55641c38b190ee2211ca8e8fdf03960504b3f481381e2023421588131432281450d81c70eee0f6c1c3896912e625bc826891f11a645c486c86e50166262c1f583ed140e280485f812f064e27ec80e81ff234e10ea193c1e107020c9a4c5c0f1011a204c5028a190856286c3bb838712e6247c86c80b30b5e263c4c589ed210a1f12409c0f1011a204c6afd09903762c72409c0f1037602344098a67a1322bc2409c5f5011a10ac3e28813016604dca9390991635204e85f812f0bea426458d8777070e25a44b9904d112245c40d181911026299a53cc2d71631299e57586e507e610ec1678ae5203a07fc8d34813a2e21b944d097750dd62c3c8a08b188f8b0234215881316362be43d080fb016617dc2b887c49027426404647c596362be43bb91d306d60e1c2d2896f1616234c4978d590f8a04bc338832703c25d6457247798eee0e1a2e3c3f32c4a0be43d68361131e262c4238af32d5a27ec67581e118da3ac22b8c5af221a5af4b4340f193be06ec51680f114c6277c046842b14ea1fac938896912e641344838eaf14d20664819927314a2155e52084f387d246e2078c9df0376277c516877914ea2924046842b0bea1fac07880b3026e48ec1e2877d0b3a15c42b9926712d225cc484904d1122247c40681a30aae0fdc840903325421b942e3844f0b2e2944064852314d25c3c2798a710a1e4922078c08d085617dc2d687eb0bea264c4ca83f7251a40cc95092cd14a203243b887a5070e25a44b98909209a2244407880d07d21b9452083c901e229a42318fd32e1e04bc53881a3208e171cb2d8a608ef329cc53a842b149202340e38777070e25cc4b7891f125e4364059881307b64a4c2fb8a490eee264c4ca91d306d60fa42ce85a50f8a290484092a114c219c407884591fa64a72046c42b00ee296c5c3808d14ce01dc5e18bd10be601dc3f586d324e225a44b9904d11221de4580819323324bdc5d3812f01a241545e7477980ee1de45e796db167e0ae45b495772b360f6c8dc8ba68ef301dc4e089bf038e1de41ed94131795299e04680c28ceb149c25f8675218d1de603b87a10ef1023603b8b8714b610ac5e885f5011a2c045338bcb026e48ec1e295270b3e) (ReplayFast.packedGroup 6 0x25a4826888d101a2e0a446c7eb204242a4b878b6315e203e45c9442b82ca02340ba842b101b40cc626442b87b205940468175189a02340ba928d2102161c5d08b9f17064f643f587a510c644a45c98b630dde20344bd903b070e49c43b88b8f0bee4b320b2c16507b2023421580b30b4606e48198557963e48ec58e442b87b205941f98443011a0f640b283f32c8e05d4819842b06fe0e0c0dc8779250e2c744d18ae50f5a16b44238b190d9e22345cc855720662c643d689a3057e58b40ff9001007a093a446c7ad0b5a40cc0ba888d221a5e0c9f581f10dbe3662446d647057e58b480e81ff05ee0e741279789055d171e5cc83f320ea010cb77814d1aba5b32215c16507b240cc04683f32c8e05d42158b9903721de458f81e30f5a16b4423855716321eb44d182d115ca0afcb1681ff2002021c127442ba066150c1f9813102ea30f40dc8b1d163e078c3d685ad108e2c6436782d1057e3774572962d0dbe3a4480e85f714110b8ea9a89a482cb02341ec81650166168c1718369176e48ec5da42e3811a05d40b2815107b202cc0988de3087206e4171884708562c7444684c98fd61f1a215cdd903324a84215927901da1c7c2e38ddf05122df2171c79728fa29bc6084165811a13240b28369192d05960b28543011a0b8c09881751bc6244445e8e46922356942b787de917b32f413882651e8a3b1483a87cb874a4d7a171c4c902ca02341ec813102ea10e442387cb111a0b8c0dc8af9163a2c643d285f50fd655644b4904d20425c3cafe962d161e1b949fc907485c716b42a18175187a37640dc8af91342268c58e8b1907d21b3c168962d1bba2b9436f85f71f6e118c23080b9134a4864171488d82da02323e5c08d0ef306e461d44c982ca02341ec83f709920da456f8443176a26f44dd83f70b5a05d4423928d25422ec4367930901be1de488492b529b2118c36f8d0889930f6426496a28f8b08a470844c983320f641fb81650b5a02340988175108e4a34215886322521c7c26488e90b8f37646ef828916ee15ce3748b70899328dc15f8c0e885702340e2817527ea500493e8a1d0d9e17d43f5880512d24134810970f140249cc5094165811a0594184c16d03c705d40dc928722e62c720b6c1b9163d03c6078808c82cb0f641fb808d180604c40ba928d2102161c0b68f0901e244a40b2830922e62ed44eb81e316f50c264e98bb316f2078e88483e9008637620b2c08d18062edc6098c1513b61e8c2d485f50eee4a2c36990f517e503c60e29723280245cc50c408d82ca0234524909915e2064c07889b7137210ac5cf87eb03c60fcc0b383092cda416cbbd8b9b025e25b4a92897311224bdc05c8b8e861302340b28a492132078c5cf85f501e210ac5ce8309286a47042d7812f2a4e02ca184c16501e20234524909903c612245c68b9d0b4a10ac3d08b9f0fd617d45788193165e19e48809517217e1f14097888d171d078e2158165173e1fac2fa8af1032603c452489b713722e0c0af83eb215225ec4be8981111640ec497889d2a4a49c40d48b9b171e032429990e9023e28d45c680b9011e01e40d1802b165e04bc0b091c520b62e720e3d41d03d201240c241bda6223e9c0f4416581e2023421581c7037a42640f19409275a507c2da83092382023c8de891d02ca491c024978303e10c262da8309262250748438a10861316d4184857303c23164264457396b61f2c59a44c983c2335c71b94bd044e380a184caf909922b920f1c1c7011a06f42da909901e210ac18495690f5a0fcc0b3913320aa50d4bbd966d266e0d741b0941d025e05042a193e3073a05640f181930ae602e4add81a3112625d4168954316b515ce6068b572b860f1495b80b90dbe2fb476e86d3034e35c21e2ccd71d61078e0f18ae4861316d41e28309238246f40b092f8878b16d418491c1011e24741e28557af06404a1e2d099061246940ec85b5237a165c047891d2df20f140c98165238205040a3924704ae080c34d8557176a26f45d886cf12864adc05c86df023e2eb42878df28aaf0fd48e08141028e0fac2ab85c713b2250c1db8fc7017209747e9455787d60fd460689d10bea46644a186cb04ba3b721e2d1c10282051c58e8af913462c643f587a5128654944b4904d20425c3c4068aeb161e1b9495b891086134264b7983090aae0f145d882d116690f161f583c50ae62d6c3e5cb570b8f17d4bd2457383c20d9c71c43c588720e5c1ca81cb2a5a1dc41e24557908e59b41cb8395039654b43b883c5166a078471a43c586ce2d6ca3f838686132b940f08e3503c70b4458c41bd838e03c4046842b03c606f49d68a50837b0c2405981bd0bde211c5388a750d9e155a184c5ad14ea17d42ab86cf0da61f2c5388a631472211c2fb81e10612395a0f1c1c701e202342158a750bea1fac2e38a51206628b40c981e3016604dc91d83c50ae6499c4b4897302ae41344488a7120b220348708a410dd2298c7da8a6883c740cc51683f314ea1fac4c989950b5a078c57987cb14e220144b4904d20b229048db81ff203a05ac1ce949d256e021c127921308861f547d341e394725c640f145c794ea17d42ab86cb0d9e1b4c3e58a7114c6412c2e380b324ce48ea2abc7eb100a46644b48a2d209a44a42ab47cb8d961b3c3698a7114c614cc42396048ef30fdc95091092252)))) (q (q (ReplayFast.packedGroup 6 0x1cfc7b15105888a4dfa881c7370e763da2880c7a920a143c65dd8bcb2cca2f12873c1d720c64c42870c6052cd1436621b8a0b057a2da2861c9dd13b220c44e041b7a29a06da860c30921fa412a6f9cdf314154246611893ea10b42146be82791aed421613e9736a0bf33f413e8d2aa0b3197c32486ac8ed71dac37b4c19983235140878cfca097094433495b4a08f123c2ed50458d8619a4b9943098612095a817c03f27e1409e5e6925d1815400e6ae835e9fa33f445e14de39bc62cfa378c65d0de140062c585dd10413f8681384249703100cafb4b7f97022dfa20ac415294530ee0588c3a9fa72ccc55a4fd197e620c45f84fb5a51e2b427d3c4450f8e10dc55a4a19abbe28627a8c09b013e16d4b1a4f399a5609a46a44f358d6643e278bc24304523a82782c2271a693abe11f8e8a9d232df482f8b7a9ca7302cad78c0c9bc7378c5ac4e3599aa33042a68c3e9be7286c41d8a189a9b35243fb8d4c9be337c46a3823f1e4937c612182411a6937b608896e49bd73d443fb8f4c9bc720ec5ad4ddf9e4e375e1348eb89bab5d8413f827d1b21372676682691ed102fe05580be9b3300ec80a4ce784e23da264bc1151ec502fe01d811d017d31be68982711a9130f6225977e8c6f4d3c61d81990c6d28ae2478a2a98770a748f04c198226042c6c546f38cba1bcc9c34c0f83b63f1a601c1f3181e363c57f8f710216300c9b74c0f84e2394c6b6858f050a042c601c8b1118210dc16e49eb93d6380a5fec7370e5e3dc249bc93705b927ae1388ea2926f2314434936a83f7190401c822300a2123491189ea800324d449b88b111e207ec000845297d313a426d83af196a2f7497982b697bb190c0ed8cb500b6309c5ee803b076e42425eec24b2be12f6e329973c97574fb4b804ab389562aca5b8cc230e3524f602d824b1425181e08984cb09ce4f947af821d091a181c7b7873d2ae64d3447a893d0d063cb4b18817b0ade37b2303c033043a09247968ea900a201c44328867116223c422986070c7a4df47bc8343068e3ffc78b4b138552339a587c6690d8613fc40a8c230e452bdea5292c495bf193c3704ab38e96264a53ccf7504e2395a533c73d114d28de3a391aa945700cc31985db250631c2509c03b023a4f12508cf2d088a50ec0be8a5c9413231c16e49db82fa01d24c9c65f049a44424c7c64d233d262e11f8f2c92eb19948884971974e2da40fa8b3e9287167c878492189fe3f4248fd4f7167e2f341628b6892232f0c470cbcb08a22eea45ed4f917a60fac5d3489388321c1caea4891807652b2446d5cf1edd1bb679c8bdd0a362fa22b9c6ed0dd615ca376cbfd0dda2df23e3c4450f8d20362da91ae8f8f50ec55a477995721dd455947418f52571c8b545c9888a26b22e3c77918dd170630986210db510ae28b915e83c70104515416d95c60dd457b40f18bde25844909035112625bc0d185c929e502360b681e3011a03c40b28175189a10ac22045018076140405e41e382da064603b8b8682db05940788cd919b602340ba81311bda05440c885c102da16b40f18e5704e241d40218f750bee3edcac389a48b8306440b2941f02d9078e5cc8151221a15bca6180491f3e419cb80814d2b0e57e42e894b482db0644046816501e205b495381e282db0644046816501e204c46f6816d008617020c8c08d02ea059407881311bda054466c8cdb00ee2f445e985f522e61fac5e785c7179a1b3ca928f7512e61b7c44885f71f6e26940c881a28b8f01dc0988ded0b8e05d40a885ad239a2e9c1b48f2c8b8f2cfc1bf8f2c8aaf11cc3a040f1811a05940788175189a01dc5c3843b085701dc1fb8b86861300ec8d440f1811a10ac07880b30b4606e42ab842b02ca37e2078c08d02ea1f1c83a808d037205d43e39045061210ac42380f12dde203458e8b19163e17d43f5955912d241342e38af920421e94b878aeb2bfa20d6aae8b0e901b05d48228c7f251a43d23e3c42b0612211c078808d026205940dc87c70dbe37a41e4c3c9181a1b445f847c78b5a05d4b7793eb2a3a118c88687d51b4a375c0f0830106d237343e38ae515f209441a8843a8f8f077441a43c98d9e1b4c5f64309885602340ba83c9061213de02184f68b8305d427bd28d02990f260468165026213dc1e48c1089ef02340b2884901e210ac09884f70b82078c8b987eb17de1b4c4708de917c64acc8ac973e8b83304c5f987770da637ac89b8de889ef023421580f102ca04c427b81e322e6274c4ea80bb106913de60983c98706375a078c42b011a05d40788847038a1de4a0093f5143a17d43f5955912d241341e495fd0f4a40cc93e43c98dca1bac3748a010792284a215c08d026205940ba807717a2212c5e9884d0bea1fac3e38bcb085626b483a8b99285201dc4e089bf0086561c884914d07b606bc06480eb01da045c5b48bc5208e3c143778bbb12f625fc2e0888b121e13dc0d1442ba85210ac6d289ad04ca09c46de8de9015644a4827442b8b5a44347fb856882cb0594046817507b210ac05981510b4617bc099880d17422e7ca939113173a1dc444683f32d4e1f7ca12943d073a36cc1328dc8911b0f6421580b3011a04cc0b2880d174205d40a88b83162631341fb819924f24a7c6f8480d811a0f6421580b3026617bc0b2817508722e845cf87eb2a4e2e744238b9b2a4a) (q (ReplayFast.packedGroup 6 0x3f8e3328b5100ce3f8a9ddd21318494ed687e809ea70b19a4aca9238a2e744cc4d64ab7956e3c9a122c2451e4d4506b7889ac9ffb4d4c3f24f3984763c9a789cf5121113c166e9939294bb43f4a3b821a9423003c9c249eb9ba626b2490ca0b10b301dc4f34279888a09e231cc1192c1509e613c86391ede3dd439a87c700ee3aa4782821d10b227acb80882325e6041c4538d9490b350dc31cc2791eea216439c8f670e523ddc78286390d361a3c35089eb2e02208c99486c3263e149c8a0871890b33c14789863984f23dd4782821d10b21c9439487391eee3d9c32f913b1ebe27ac1268d4f11fa120c31c8d9512425c0231cc0330c72176c43388f10da2114a4f5c27914f121663e380771d523dd442c8d9514f2075c022824d0c92353c4f589c32e02208c90e82a51eee28448e08285027e4adc54e49eb9eea21646ca970110460a9408c875a90b31f1c03b821d00a60a0c1388e57049a353c796826902163b5416e88c510b2163c0fb8f7706924c7c1518f5284f3111413c8ea30e6e3e9c03b8f0513d63ce47fe8e8b2776094460188230ade023c6db817914b93ff679c89eb04f23a8c3af811d2826208c6014f39a86e27ae13c8f0513d63a8c39b8f138d42488a601c2691d0527ae22282791f4e01dc4f58ea118063a2a4f5cf1304f23c1412689ea9e273c1412a883f1e0a093c13c8ea3286209a479c8e8299df0a14676cffd0b1d2ade0bd8de8904702ac7f2453fabf2110213cc44504f113eea2c882084f309e455b8f05276a208c9f18bfd22064444126868f0d361a9408e853d1c2e14fc30084fb0d86138478985470c4e4dfc1d7922490474ed413c8ab71e0a51a49f18bfd2206444432f869b27e204649ed947d0a4e487407f937f20ee208c8b9908519de1c3420c906319d951f678291030d4a2ff48888537265242149bf871719dd51a69da82791f4e01dc78293e317fa440c88886a50a7a13fca30cded14154fc63d4937ea7c709e491153b584f220fa96bc2a3263d300e3e08bce84f34ed413c875f023a50da13ccc03276a3c1435082791e7302ac96b932884f3300c9d88f050d4201149da8fa700ee3ce49f180c50a661d6ca1282791d7205f45e78a5b0f7a47042b79450a7c73c1435080a727e1300e9da8f05180645243af4c03a76a385cba880ab156e3c1435092d7294a4f8c95a821d180631ba9f1d2cb263d4b5e29992d70eb54ed69f19413008a1d5c3af8ab71e0a030c05e91ef0a5e006401280ab210a50dc04c93b50dfa1c0ca1297852dbd50de12a8f04a8270944782518ba3164e4a9f1cf0528264f8aa18cf0528270114a095425884a1c1caf354138d42582c05e80ab27e3109484294fb2bcd4f8e70b80ab21ba4f6e1278f049907385c05586a10d2e2adc06180bd002e37cc2128f3f244237b41508c82a78b123cb3c9572a7771f7c41f53b59d8e55bcaf34a9d953a01dc5b553ad813a4e9602c8fc4a70f01cc7af537d84e24f8472b535f807e5232983d6fd1bc52d4e5a9930716b14c9e22291d29e0b3c14222925ca61304444fb4c038e4a1d6c08c8c02a60f20b45ae50398456089c7924f518fa21f6481c8f50a57f08ac1148d469e0b3c1495f8ea104823a2a95fceaf1e0a4ec495f4eaf9e0a3abc69052d7a5824b2e38384249e0b3c1410f822b044e3c949d88e369e0b08a478252bf9c0608cc745512d8ba65b525bbd12d16ed4a9e1168f26a53f143429e528f8b5a16c47f7528380ee2f3293ec1851359492655a883d15a54406301803f22023d4254acb4100ee2a52911cbcd00ee2b3a813d24916ad2fe65fc89ce9ca7488c5ab483f907e409a419c8331ca549ce03b8a5b038a282a467c4d9119d499e5b48077153549765498077167d3f8e0328fe2a49359145ae4197832e2e9a677ccef16d1488e59f883d16b5484e61193128933176424c409f8fca16c404f49538c92254a905c7a92ae947ee53a882f14ed20ce4198c13105e3042419c833107230528f6c3471945478eb3e8caca25b2de441c8b7a907f20fc5e7883d182120fe41f912ca36f3a7c76582911ec92fe64df883d13ad2f8e11196991d15088e5f182232c5e38da5f1cd13044234d241dd1d32bee378a28ccbe30a322fe45fd883b17892f8e5f18bba97cf2f9c5dd42939a560a4c6a54a4583ae291214bc297236e3c941108e4e97c72f8c41d8be4a3c347847ab84911a854786245848d1a8d474e5ad8b3f10622d72713cdcd1c4e0c0c6d24dcd86020c646e651b784560a5a11ec23d1c9e344c1228e36847b08f411c823b1a8d469e3938a3b06fe297a11ecf25047a34d28d0c2150426183c00781eca3335dc45e5517f8b0a592a522c7a9237e1f7c8be866f14893d3eb56821a97cf2f944188be69d8f2da49d28b7a85270a44690428d9d8e0a4c752828d1da13b1e7638f4f05223a6a294d4390a52574214bcea11c0608ec7454293852e0a4c7414bef91c21144bb8432386462fba8b9c6c30cbe19248a0871ca2d7153405950c1a182482c825515f9aca0a0c6db5149823a094a6efcdc90f82377a55bc1d703b6385a482ca9d120a2ada8a0c71701fe076c1519224a2731e147ef50ed8bee29b23bcc77915752f6e55a8ad110762b4a4c9c1d717b512b601f81d7095a1f7c831948c895b00fc0eb95a7132612b483190eca26b3b2c13c8e9ea25b20e45e851118e6e) (ReplayFast.packedGroup 6 0x70c01a94e5084a026408c81170eba262405086d509f62f6c07ec077137d02863ae86a329ca00d437080a10c4a1aec35c92f1103e2082050c26b064610dc5dd85111789026684282b32bcd0176222883d013246fc3f680350d7201740e1822317f2028427197572c1d02863d491af101a4c942d892751311026602e883d006a252c04c80a109b6138c5bb9085051a029c2028100814320f44a5809900ba2ddc842828d014e101469b405d888a017204cc4030561017641e81c3006a252c35093592ade1d7412984e30076028402e918d255a574202ec5e10f5240043018035210a1fbc29f805d0b62127202ec0990a72017428640a180760acc05093b3014e463495680fc9297252caf382bd1be5252e4a581c289f7427c27d494bac160aca41ec4451079224e39f8892907b20f49bf48938e5e3d9241ec445038610943d8c6a104a11d065bf94db16f914ee35d853a8a7f1ea42c38597267619bc4d790768833138c3a042d998b2099400541c3888a070a160c64b2bfd0a4e50e8a17105e286a0e1c1c31ca6070c1118be3022e2bd2111d085056633d20e1c1c304460a4ca728b2723a6378c842935902321fb43ae894b086e269a149cb2723a6378c842853f236e14a414982d92611088e0e1803517c60a5c3a897570582088c08b9084858300d414b87512eae070c11182c10586282a111cec72bce26bcb0441c38566088c0e194e502321d748e98de3135658220e1c2230562474c20c8b3f13f6070c572453fa6b21fb4287875d2eae26ac4a5422385662f8c08b82b30562088c0538057287200ec060852f0a461d7407e869f08321092111c22329a6380a13cc83d143500d613c87b11a66111401a889304f214fc1248f6f1eea1d5c39a88e1a5061f1a29fc03511261ec413c88e101564f7c308853e91c334cc3e380771eea3ddc39488e11682538457a8d9526fa0ae47b78a9d04864ca46a793f917562f1c2778f6691c33dd49be8756912700d453c485f8c921f667f193d48f6300d4b8044ad89964f12254d3ab1ba900d622284a9006a09e40ec84ad17fa440c88887b104923394324883f12a614ac9bf80ff244a0aa4b4a8fbb13d51ec613c84ad0f622ff2254c445095209e43ec8249220612b23ecc7d90f6209e2413c669053e3092386c6650cd651dc9de8308895b00d491144a984f21f6433484a91422085a254c4a904f21bf43ec44a984f21f649ad803509524eac782937e89531f6413c829f1c2e00d40ec84ad2206444441f8649210e254c9f884a926fe1f843c39064895b09e414f8e17055219a401a8fa700ee07645a089c3104e4dfc38680f7095a19246f84827806a20fa3ecc4450fb11fde9bb823c8fb300d45fe92228e970fcc49f46fd8552110201ac445006907be42f83c4806b1d2c3af87d90a6600d499481ef0e961d7c9b487d8806b1d2c3af87d90a66121c3fb86fd0e0a03fc37c81ef04f219a47d3807703b2385c12380451fe2361c01a97850aaa471a01ad42527ee37246ef803520bd1f663fb86fd0e0e1d2c3af82790fb22c3c8c546fd83de1d2c3af82790fee19a47d380770dfa209c29684870a66411470b8247008a3fc46c384251d8e3f448e393f711c21e3c2d691cd0fca086c48e801b14b6053468248278dfa07bc3a587f70fb2109441190c08fb307bc3a5875f0fee3e9c03b82791c2e091c6c394608dfb07bc3a5875f0fee1b947d3807704f2076414f86fd0e12385c07f82470fb2121c2998ff1084a3f448e3865313261e1483e88e121e2473c6a1817714b51f6613c81ef0fee0a7c70b82470556224a0f7c2790fee07bc3348707184608520f7c74b0ebe09e43fb866903de0a7c82282170a4a14b463b41ef84f21fdc9ad874b0ebe19a470b8045104e14b424385331fe21f6410a87230c2207bc2128ec717ce3f447808bef27ed24f60d38b068fb31fdc37e827926b6209cba0874b0fb2385a413ce1704f21fdc9ad874b0ebe19a47d38077104e4e8410b8c7727c6417c76348939f4e01dca3048278fee1c2407f86fd04f21d2c3ecc669084a439c3ef474b8fee1d2c13c82490f6334cc70b474b84f21fdc9ad874b0cd207643d887070df24fbc5a893d52426003c0338dd31c2e569c324907724da45e42a390e7228241623d8c7f704f250dc413829f26ea1b0c9898b51271a01948dd85470f623ac43ec8424904f4f8470b44ab849212ac412c03f28dd1fde13c87570eb6076449e943118de539429993291e1a1fdc34b94591e7e540c14d9765248d1fde786875704f21fdc61193d48fef31bca7287570eb609e40ec8f0d2c4e378ca188c830c8a14cc9948119127a3e9c03b829b1126209c41285850ba229b45e88d4d1bd651a43fb89c5034e363aa34c2351ca93c363ab88810eae1d6c637853304f23c34bb28b509e1b09e43ab875b286e199463785350d5a24f4786959b22e53c3613c87570eb631bc2998f0c98df50c413c87570eb624f44118c6f28fa51a414e8c23299d51a613c875728fa1d6c49e86a128d151f6637943104f21d5c3ad893d03b257c43f7962728d337b46f94c83abe21fbc33281d920ee3cfca81829b27a931bea18882304f21d5c3ad893d190631baa1bc693084931bea1882791f4e01dc3ab875b18de030c9f1c52f23a64f8c5054c6f904624f4637543184f21d5c70b941384924f829f1c06d17cd))) (q (ReplayFast.packedGroup 6 0x20da105c44500ba00d40f7c643025b1adc17040c1855a3062045c03501824f94045812d041632d46ea81ef0eba047411e8b2683df0304105805d011600d43a8866503dd082e096808b006a03049f2820b05b21d7408e823d260e2d4a16cc08b00ba00d43a882d92a0e1a3216cc20b05ca1092105c08b181204b4045803501824f94105875d023a08f491491d2841704b40459741006a03049f2805d03b21d4434f86fd0416235c5ee803b26a60ad464282d9233655e457b46fd8ea21a36613811e85cb01749218c2712ba022a096c08b006a030402e86690e8e04b40f7d3a1023d04b6045805d04ee0aa40968441284904b602e808b0e0e00d43a180c127ca1bf48e9823d00b64f34acd8099a1fa26b2045c03501824f9402e82e5196a02640458dd519ea2c9c5bb91b303de1fda045c2e5006a03049f2805d03b21adc334871d2742085c00d801f011655ac11e8b230d6e27aa04cc03505ca32d402e940d013204b20f7c6650c862d449ea86ab00ca1eb42d881ee85cb030488282e50fde1a34a40883e8d1b0174172803527ca2e048df87a91ca61a3411e805b00763ff2346c1d90cca190c34686aa85cb017415482e5088220fa172c05d006a1adc16082e49627323c56749a98c321b8243ec199135913566f891d285c30b949bf428d8cd20a7c9dd40c181820b8402e84d504960a3226ac0c105c200d44d4875d04ae14cc327887d006a01740ec82e12e8203044d482570eba143c29985352566111426a8dd5084a579cb6787f1104224744d644d58c9e1b2c8e3878f0dc21dc430c88811fa22f9c26a919893530b844aec03511af1d4408f44fb8d42190c36a84fb08491ac669582651a251726222842481830b8401a874311ae095c04780c10e0e412c6e985c8818300d417087470e86017433486b72e8207644ae86b1088a1094bc291c7058241f48be87e526ae4acc90b87690f0a5cb4263858704ae178c06092b492bb00d4170874300ba19a435b974103b209dc10082a9087a5094bc282c120fa1f949ab85872566095c01d895d1359235e170803500ba1d1c123811e85c30b84882844511ad2206160947485c3441402e82e100691bf637e805c85c31adc1708881107d0b9633481d90e2e2c4a170c6690d6e076421e82a907fe1c74172801b003e022c36c8ff32f5504b66ea844519e903060a8812c8133076435b866926f20b84316405d813201745bf87050e0e26a457a80350e8e1d0c0608bf717fa0a5c65a8b27226a04544fd49a980ba00d45bf874317fa0a5c04c8707196a4214593803516fe01744d48bfd813201745bf8707006a32d43a393ef0dfe1c1435b81d727ca4acc5fb978515ea421422294248183026402e8b7f0e0e00d43a18bfd01824f9465a8117052e421459340c197fa026402e8b7f0e0e00d43a180c1184a53c459f4c25a8e602625fec09900ba2dfc3838035088a32d45fb8117210a499a5fbc74304a903f607e899a97d301dc4fb4bd580ee49245674279942e09e45054babaad600d25bfc445107e00d402e86b711012b5e5ea807715ad2df67d789ac961f46c49c94af5822e574254ecbe117da14445fb4a7994b60ddc5d34a6d979e01dc5684a459d9236f42a68ed293d70b0436c40998132441245ec8bd1601270e7b08d45091e3d52384c73f0e763d8204cc4450e1202644e1811721b1270e02e80350e86030412a91d28e130264979805d0e1203fc38180350e861adc06089eb03ae270c965805c93d700d402e87430182094c8e94099806a026432781d700ba1d1c4a586b7084a41f44f58ec7210a098caed8011239e49a48e38feb0ade46647e9807714b604cc8af49eb884a00d404c864f03ae01743a3894b0d6e1c0c4f5803f24d25e140f649eb80ba00d43a184250132075c35b874712961c0c06089c3a3a65e1495949a98e8609424a5c44b089a494a04cc03500ba1d0c128805d006a1d0c14b91d280bb111402e809911af482c41f405d806a017404c80ab1812413a04cc44501324dfa440c2c10db520de50b8a0b106e287204cc0990eba017401a88810c9e1af427186e0910302641288099052e4c9a04cc05d006a026491b8035256632d49f29621110120f635e881f8c861b822a2c82f17410266222809926fd14feb639392813310949ed805d013200d463086bd0c861d44bab86870a8a2fa437043238156429a04cc6a123a501762228099006a0174327832326fe180c80091bf0ba217944d2432380ba0c8c04c81d70a7e207ca7296091489207e8df85e10f52400401f9101049a55bc5229301231a30f229fc05d0646026401a853f103e046c9d8875c903f4c5c01f80570fda1f7c2b791d70a71203605391828fdb1a8434f809a86470c8c04c849da4164dfa191c09900ba0c8c0608255093914fe84282b31d8d14e69398fd2893b474c549807713522912191c099006a017432781d70d421d44343975728ea3abc8e94223808a47ba0e1c72f0e763daa060d2bf018102662228099107d030678b8d208133111402e81d7084a00d432780c129ca02640e180450232029c3ae84fb0daa0312060c0990386109401a805d0c9e075c02280a72bd2030436a84e309f61d720e1c05d27ca00d2080c04522ad01760e1805d02020c8c222822286471a848a4875c851b04743ae4101888a01740e181010447235c111410180ba) (q (ReplayFast.packedGroup 6 0x6fe00f805d006a03dc9078f77088a336c66c86430cca06fc14e8fc104160a247a9835706aa10245be95608417007c3e381c380ee2da20dfc0f70492046e00f948481ef18e402ec01f088a1f1c03b80f71ede01747b3873d1799017600f80f71ede11143e3807700ba3ddc04cc72d1799017604c811b006a1adc02e4099803e03dc7b78d4f1b2a042c10e87c700ee00d475489890506229c533872d1ece3ddc04c91aa81ef007c6ca821d088a1f1c03b80350c862eac7bb806d0492521435e808b1ece1cc42778bc724661b72045c035003e521435e864309c61b72036c01f1b2a3ddc14580351a9e042c02787c700ee3aa49b7808b116a3d9c436887700da03dc35e906881ef007c01a8ed5014a138c07b411ba122209a02ec01f006a0174a4240f781b213b429b40a182260a14045409f803e00d415291ab0c0e521204cc4cb09ba4e1a045c73119d901b624184a10bb600cc7af405d89c64cb200fc05d003e018401a808b26b601b404c900716a2216c30786db0eba046c294409980da017400f808b00c20764153844526e6045c1a68891287216cc04c883f084a541c927859929a9026608b889103b20d3401d93730132059c78990fc8133045c448947712b501b602e801f011601840368b51200e187430793a9088a076404f80a1119237c404c8de28143017400f808b00c201b45a8844509a9027e045805d003e01840368b51088a37c4729406d888a017400f808b26b600d414e82a727ca027c20a842510764dfc11e869f17ce0284358806d1241028621280eb22e5027e01a808b27ca017400f82a7088a01840ec895b276e183c30e823d01ee474a045c05d003e0764045809f014211141708af5084a57a4910934a8143027c045805d003e01840e181bf0142082ca6092b1084a1c14b5f9246841702840e1808b00ba007c0308279298102860df81c3013e022c00f805d03b200d422286f5014e046421295e904161d7432184fb0141082e030820b102909e621f94ce8387027c045805d003e018401a8249008a070c13c880d25621114955842484f3029c03081190eba111440a84250417584438281048387007c053805d04923f9400f81190e12111421b8bcc837f0b8404fc08b00ba007c030809f0d42070c1238a5d037e16c408b830883df082c7e841c38386027c35082570446007a0e1c09f0d42095c8e380350582111400f805d03b20464959875d0f0e19a493690c3242d06fe8e68f4e825b47844e1409f8116017401a812d0116007c222809f299e441489996111359027e02e80350492441404f82c12459027e01a82c100ba07641f781c313a22202045c01f00ba00d415582a7013e022c125843d0076029c0f781bf107d07beafb937f037f460c3ae408b803e017415582a7011606fc41f81d9006a07bc12b86430ea25d5c07b842483df20fc02e81d9006a193c21295e91e7d06fe02e801f054e0aacafb808b013e00d40df82570d4a1a8415688371e3e55c40888d44837f027c00f805d055600d412481bf0eba011440641bf80ba007c15582a72bee4dfc045c05d0116007a04fc05d003e045c07780ff054e076401a809f01ee193ca5f409f80ba007c08b809f0116109204fc05d003e0a9c15595f7011603ac04f82570fbe4dfc2b791d71359027e15382ab0d4204644498f1f1799022e1538440803f07bc00f805d037e4ddc04f808b18461092045c05d03de007c0df93a10cd6016c5a8937701164ed204fc05d03de007c0df93a10cd24ddc04591b3013e3a445a982c31431027e9d0866b00b62d4452e809e837f07bc00f805d037e09e422284251846092c12395b50cd655d213cc27903de017400f808b048e092c02d870d204a0b620dfc27903de0174123824b003e022c01a904b0e8e0b942228df32bce10943828dd3196a06fc04a85191d9609f46c542e580ba07bc125801f048e022c860427984f20b86222883e84f300d402e801f03de04b60968445093904b6123824b0d6e19a45b8904a8213183c4d440c180ee2cca00fc01f088a20fc6048424803f007c02e812d01820b84084805b21fa16d4b56821882130174045801f025a030413c81090a710b8602e808b003e04b4060810904f24dfa084c05b0f52042213cc05d0182016c096801f0116490c10c866b02134d5c89140c1803e00d406081090eba138c04580c28183022c02e8035055203043a38c19292a2482060c035025a007c9f2823d011600d481380c113f504b600f808b00ba00d40f7812d04f250843ae42d9a39e414418442798fbe08040ec874712963a3c8e790512db904b602e803504060764222812d0fde22049bf412d858204b20f7c4451bda07ba105cbef17cd07be045892082131114045803526fe09e4060c4191831007e045805d006a007c3a18751088a03046f98c19184e105421240c1803e017404580c100b600ec3f640c18116007c01a875118321114490401f806a030402e86651ff2190c0ec801f03de1fbca3a937e803f00d4060805d0cca3fe4321808b03b2490c9db8c27003e0424a3a820b18320a4a105c05d006a190c06092430212022c271853b0db104269db801f0cca3fe432186ab0b62076435b810926da41f442940c18116017401a824b088a03043a886a1183237ca060c445041620fc3f7805d049600d432186650116076435294750182) (ReplayFast.packedGroup 6 0x16d4afd88772f72084c20d92671d1a2a4a447c7eb208625ec81d86af01fa229c2da8ab524e2223c5e148d7866616d41eb80fd114e4344464c1632bca46c219bc33301f2059c3d682eb06be253c2da905522660cdc02d8fd50d422d42057c163015d229e4cf80771381224e5d380771555113e555902915f10cce19983d728510cce1eb8333248a0e1e55a82bb24cd0cce1eb942907ae26b403b83d714b60e1c5d383330fd603e419a87a5105601dc894926707d2113c27c897b12fa1a1446c8955167e471c3b8878f21364662227c6e50dde2cc45e2438787ae113a199c3d728520f5c07c89ad00ee296c03b9049174e06644e089bf0bea1fac1e0912924ce0fa48dc897b12fa40ec46c83872a8249c44aa87710d962f0c59f85330d425dcc3ac8fa3228e414c825839501ca0ccc0f292c2912316d4447d5fb21e922065458077161121de3578533017242b40c295c1023d216e0768de50b2e451a41dc2191c1120de04391888443349c68e82211a7d209ebc393af2eb920369ab87df066e44723fbc5b5123a4f4c0c247ef91c621aa3e3c7230eb11e8e334875c8e8f527c0c447218a661d6c3ae86872c051c76372850881f303e4384c3d70a9d03e619a80f907ae2f4c28cc07715a903e61eb9223066a0f5c9bf80f90c0e14642948ab5001a2b42294c0770a522f3a28cc3d70d9e03e419a884d26fe14643038bf50e121fac1e08acb0bda20144b4904d1fb642a454d894f15551c2603b958312d241347ed90a924ce253c5d3453b8a762b42303cb0100ee2a1228cc0f90a31104e57c81b914a103e61eb922301f20b5455a40f987ae488c19a937f00ee0664ac18969209a03e45d3904908262f3c5b486eb22e103e6ac18969209a01dc3f5902123725c3c5b483db01f22f12227d04913590cd622783350c0e01dc20e899b133e259ca974607866a107416a9222866b0f5c19a86070e122f3c4df89c112cd1c263848b3f05a22f32386c78d0faa4892384c607179e0cd45e687a90b6a46444df86d9057e2da236cc7a92f5e1e1cbd8433587ae26b419a8b3f0db25c1c16892228dfb174c2c3905c866b0f5c19a89ac8dbb1e3c2d68fd4866b42c419a46d98c0e2f3a358c82b1845155e3c39178866b0f5c52d8335160206e455a43358c0e2f3c8c783d7135a181c5e787a9137e155c3c3878d066a5ebc36c455797a22ad42fa8607179e1ea44e089bf0782354c3468bbb179a104483790710dca1b3c35886710d36480c5e285170aad1b663d4966120de1f5482546b18fc6161c7d1468d9082471a335d07b179518e63ac881d0ebd181e3dd844e8a9f152c5e844fb8406094a227c44f09f6152e03b8ad289f7113c1eb8bd0889f13ec2278ad089f713ec80c844f07ae14ee5188ab489f713ec227851907ae33a4a8c451987ae26b227dc44f07ae2ad2227c07707ae2f3c28c901907ae01dc580939301a2064c03b83d70a3243545d3853b0fe2180c4158c0916d2113c2a58bcb0a8605242d7910f09f633eca5e8bbb1fc225c470d8de28a970f9c2ff815f0f4615042d0854b0d0a258409791c11bc6560446d889d125206a423880d522ee2f12227c5190a7601dc1eb90d5174e20ac6048b6907ce057c3d1844f19f60ae46f1444f80ee2f0c0c985f507822f2c2a085a10eea152c445868525ee153c097844f122216cc048953a8a9717fc44b8925035211c406480d511d62f1229dc51920320f5c41f85288a73052427d452980ee0344580451987ae01dc5e783d70fe201dc4df89c114b61464a1493b9160210440cc8721174e29e43d18529105633a496f90cf1796261c950909722121d243a282a50b0e4b74a02968c8a531fc48ff451980ee0f5c3f8880b107e213ca148041267914162d591dc89f717dca8440fb8f4603ea26ac1750a96135226ec179273d0db67eb836d06e22a5a268c88f25ed0cae288832b11fe134226ac1510f2e29ba24ecfb925ed0c863d6832088bf2b6c03b8bd8887f2b2403b8bc8886f2f5c03b8ad888332c1c03b8a88882b117c5664409905a06721b9c4711f590d5e57d807715010b965c282e486ab162428243099aa61a943f3940685cb29341b58a5485c705d4499837317510b865a1804115c5078e0f18a5e85b35e0c90e42ad8a860b8a146c2a5254109e6949971c8417010454341bf8f46447a07bc3eb06d64982050c5a10eea027e2f69112813324cc59b408b87ca29ea036c5ed29e501762f687750b4225aa01ac01f1a9e044402e801f088a353c3e38077006a01b4754935b1eee022c7b782430e5a2d02045c01f006a01740368ea926b63ddc03084451a9e1f1c03b93b716a210544c58b4113ee2d1c0778b3a80db017400f84451a9e1f1c03b8229167d00d602e801f088a353c3e38077006a01b40458f6f04862d043968f77051a4f94a42408b803e353c4c5801f01163d9c02e84450f8e01dc01a8b410e6255ac7bb408b80ba00d49f2808a80db007c6a78d95009e017422287c700ee00d47548229168201b47b786e30e7a1cb445a8f671eee21b427193e52356395c32680312b9e01c2036c01f1a9e3aa41148bab00d9017602e8099003e3d9c7b7873d088a238202ec05d006a027c12486f50235027e01a8643003e02647b3805d043a353c3e380771d52028404f8f768133017400f84450f8e01dc01a80f7241e3ddc0df80991edd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16443db915b21da326c3ac8d43077d368680a87c896670cbc599416b9fce4652043c3f32c8e425480e950502d60e7404385fb2939355e3248fd89a9b4434b554d43873a262c1ac4d3f8b5e150c30187f107fe4bf261bcfb7186d34f61f68a9a96ff2dfc56a4d37a7962b4a693c1b920662c72692c3f718312ab628891510dde15ec8c24aa19d2e087c114822b1c8a34f45b98f3c86eb0dd4550838115590dd61b38375154d33e66048aa499db075ca6f830c99d35e1c9bb975c99cb17dcb434ce3975a2dbc46e8b4c96ef2ddc7044b65802600a409490028bf703bc2fd4a69832640da375c7eb237220445d886eb16c91a3e53480d514810c56347825486271a3caa742ff9b960c4c18a82ff1b41337e0dd8ace991f16a41c192608a2b0fa428a41358efa04d48ce4bdd97ba2e7a602d28918093006a8b8b9d2d4230020e4c1c915a5322e3479556989333e4671854d1891321e3ba945c9907020ca4b4c7d80fe5aba242c485163d31de2fa81370efa5a6a637cb8315e20f9c5b14c61868204a419e4c5d8fbe347c9af8e08987b1eac2d8954c987350e415b4c27a3f629c260ccc190875309661283e907d62baa612d4cd163d1f163e2843a8a8b15145cd4bb7976220bc5db4af78b6a2bdc3ef87e116e6247260cc443078220ac0b241c983922c72604c3c102c92ff62c1938a97ef2e7c6458b9c97df007c7b74be78b522b425eecb9d105a2e825aacb5517652f665698acf105e2b525e4d5b717651f161fb85c68443088411a87c4978f4d6ca364bab8f4220b48674ba9a13e461a5c4cc5d187215346334b7f96fe2e025c2c7a123452e0600f808c92ab5c9458f48dd92aa0fa446e91b896eb2dd45494b7f982a0f4c5d04b7596ea2b425bec3d301190cae1958ad096ef4ddcadc4b75950a2a6c5698b7515aa23644be945a96eb2aac542958115352b765978b3501f62a4a2e3cadd0b8d2a1e5ba8ae4945f2a1c5174add98fa2b745124b13962629c25bad76914712dc68148aaa8b8f171c5424a87991e2a1a5aacbb7105a2ed25a0cad115a620e456740f795aa2aac5128ad30b5203da09dd2cf02764b3234ed2b90ed21a7259dc2fb0615236e1a088db067d2cce19695ef0ad1263e3c4907091b70cb4b38470987e60bac1ac819d190e257427890bb0a66236cba88b330e123f9c4c74b33996a13aa46dc2eb2866097412f820d2ea2236a1ffc3ff0fe255fc9a087b50c06059c244943520161c5c7584b3187e658ea57dc77515f526a60ce975491ff0fd40ce833f13520d0417982f103ca42e495b807b040223fc15b82af0cbe4832584c84724561a7cbbb4b0792f640ec4f54afba05a06842044af7a98e4d7c0c24ad987b65c22566c5b52bf650d40b395692c361eb482a8021002600a4094979920062b264068216953b16bc476965325fd29360a28a4c952f05244924a8b82921e3cb6896cb1fe20d02544cfef12920cf2540c1dd03ae0cf213cc40104f1003e007801b02b129ee0b181af28823f0a53cc1dd0c2e075c3148793067929be2c287af1ab529768e386a12b6a194c0f896df001e086ca014a578b5a2584b56944694ab0f3c00f44a98d3e121a208c4110519116e254908485df0bbc22d4a4d83ca0d0237ec40124ee1bf493c4a3187aa007a101c203053e2d52146c987051a590a0b6d63f02d9217e124885e945708748d34861ab1621821c2c94b258d06fe1bb81be85c70e14171405d905a0172050c82d01411bb63768a9c86270c4c6e64165833a05924fbc243145527ae417958293872e2450849c1833a44da4d4c19d28c5263e0ce935093170a7c9c2496b848e40ba4b0c7a7227125760ce906092b706747fd433f833a0cfa1a0c19d06810cf60ce833c8677067419d43d9833a0f62499c4e7131d24a60ce93fe805b06740164925833a50aa490c19d201124460ce93988ff706743fd48ff833a495a0acc159029923ae818904091c3162c6ab48db833a432a46bc7d11d1d03e607c94b68b7306742dc4861aad22182448c54923f908c61189284911f00f47c345bf833a5bca269c5bf09a51fd63fa8faa90ef0c6cad548318f5643ba406c7ab19bd1fde0ce92308e1306749b346fb833a53d2335c19d284514eeba197448a532dd487d45198456295a1ebc1f31a490db603b836c866f4e8c63987e2866b1fd4904401f9056007a199c19d2c2507be299811e833b1c2419a819d0a32067419a83d717a506760f783d7033a14ec0ce833503de0f5c2128528833b0f5c0f7819d15a22ad41999429066e5b1c54d433787820f8c855907b15950cce1eb819d156a07bc56883c1066641ecb63903315965e84855433387ae49140ce83d7070d06761eb833503de109403b8bcf066650a433583c10eea52640ce433387ae07bc03b8bcf07820ccc83d90d317960f6c3ba8408866744a41eb807707820cd40f78425179e296c2d485f510961fac07c92672066224c53c83e923721f344bd8671207649c44028bc30d96476a195d08b163507be1eb88d727260f5c19b88310666235c30383351fa6064c2fa86af01fa229c3f5882b17ea2f2c2a085b501f20cd440687f711221a4c34f80851fa207bc9b28be706561bec5e2433787ae235c9c983d7066e224c46b86070fd6410c4bd903b066a0ccc07c83c1111e01dc8838ac52d962b2c2f6903d0ee201dc44980fd114e) (ReplayFast.packedGroup 6 0x25cc5b18a0509a6241c28585bd29422e4a26ec017004e3d147cc90eb1f261efc5ce44d1802e0674013882b21d62fda1ffc11b11aa0ffc08d819d17362e4436f89b5087226e472d819d17220b4406184dd173e42644de91c1011e04bc80b80a70d9a35c428781a709a229f24dec19d165d26e636f811b033a2e6c1ff819d172226d421c80c309ba2e7c84c862b1dba26e40c2812f202e029c366850f09a229f40d382651b0113460ce83c109a22e3a4ddc19d07822e3c55284d189a613424dcc0c3033a023c1198b2e89bb06745c8907513723424b9c84dc9373067452449b5833a39f41328ef91e3a02ac6fb80c501865ce402a8d6102f629224c2c08d154923562a2819d20562fda1ffc11b033a2e6c36f83fe8a8b06742a243ffad1a06745c897391e3a18ac69d8a4882371b7c08d83ff0c565a321ffc11b2132235436f819d018618ac1e489851cfa318c63284391dba0ffc7099347060a0d149cf930b29fe405c4d880a70fe61fc46b8895b1092069c73a878b2c460904ad08ae087ff1b7c1e4811b130a030c31588d51cfa10e476e8c6518c642640ce83a1136a4c2c18e939f29fe405c2d780a71ae2069c1ff819d15f22c74542836b16fa210c58d43ff87fe26de60c8a84936b52940ce8ddb136226ce82a90bf0f2d26c62fc912a930b030c31594a5213206740f093fd06360c64709944d273e0e541d08ddb005a53fc80b85f91dba54ac053912b15ca069c61a462b9e3a5ce40c2411b8dbe26c4315839d0236067483a9739136636bc4c28d0093670c0c9a389851a1d26c636f88d50236267c21c819d1dba529483a939f06320c0c0bc831d1c2629949858e1f1bb61da413d903312b658b4538921b05a22a1a4cfc19d20ea0c7c1ce972f06324e7a08dc6df033a5a343158e4114ca41d4b9c811a91ab1b7c415899f136640ac4a58b4106ce23544d8968c91ab42644cf882b1366252c1b394790b3240ac5a083f903c21b7c1e083c91cb60b446058b1911aa069c0598d7122ae4cdc06149b3933e20acb5a82b90e8126c60f08e4114ca3c7494b499f9056267c4d1c3970885267e4cf90271056067401380c3134626aeb8b96b50895268e36f8bd9033a41d49cf8131184d267e41586df033a2674a3c87af133e268c18083190c56384c7ce939e9347267c36f93fb0c570e74315499f9056252ca3c83f9033a1b7c1e48e5b1c820d1471794a5285d252e4ce894a932b2edc5da45f98abe17e24c2c17d14c9252e8158bc8914f4e7c985831d2d1920e618e930a8cd7313c1348c648c573c7461646279c5639c41828e3c869741d418642ff83722c32108c03d2199046e6d181771a21009e00a80fc80470bfc713401582360f041a5882b002a05944cd4015802e1894013811b0696005401186170c5210e410881db03ae077442288430db61e54b468e131dba4c2c1a2830513690d2e4db84430696046c31281d7004e005401181d90c3e185c0ee95bf04a20fd41fc80bd25e6469408e814d1b9e0c7c676873f0d4226cc36d871b0c4e2bfa1a5c66b07ea19ac31589ab191207640ed82af03ae07740f092f3264255ac70981db03ae076476e834b2606382a335c9ab057226ba315c62b07e626ea315d6471375189e4eb86cf139d046e4db86290c4a076c0eb861703ba1f2436d811b108e4b4c185411b82360f444eb411b83b6075c08d45458a8a2e7a28ac7a50a29188e30792e08c3b17449524615802e076c91f444d83b2112c109401d803a01e404f818488974704047809f0052491c10d860f2aa110be5c380ff80ee2a9204fc0170032003a014c2552aa6093a012c3cf0119005e04f802926325bfc07f80170896009405e8de51b09027e453899f0052189c315861513aa276404f882b10723e0c4e8926d2901027e4ec83d500522754059809f033a26e409b80f0813f027c4ec83d50052275479886270c2a1e4c3118f79108a274436d9022813f27641ea802913aa02cc2d08f310c2a005c012808d13ba027c0978133132a19ac0f691c10179028e21784331e4d00a698c88a71d2e03fc29397570146188c30e862b002e00a44a585fb20561c6a051c44b01fe3a5c05193f3130a11349df89a2889b3a5c9f989dd089603fc74b80a313624fcc4c2852d0c0211344ca89a327ce0fb44de8e8d13b2267c0af87eb03263eb274bc017004a02f2747c7f12c9110c6218801e9d1b26f43d289dc9c37130480284ea9c2f1e34bc183409bfb14d4a864df385d60cf4203901f29625e0a254c5b10a6a211c34f84a90eba1adcb4743dd922e40d4826896f0fd6452c1ee806c95f70fcc60c495f87d62bea0dfc5b9037e43dc09781f30ce2257c0bf428d880a0a325afcb5f035a442207ac25d01e937566ea8dde9ad309cc1348ecd1da61efc75c4d67ae02099c1398ef8934f0e9c3e44997978601dc5624295934e01dc4cb4291852237f414a8d6685230a641488d689bd70d841ca835e9bbf3e1439887391f1d3756396873d1f15374e39787371f1d2af654c8abd07da29fa682c82b2e2d340e0a8831684db340c69d826d1a093736b198643283137262fd82b4954f1dd43be8aa69b7b5e6c71b874f046e3c926adc0b1016e3f3c2f34d438a661d7c34b921c993702ec87a83b705ee0efa3dbc5430bee02eca94435d8bee02e429996470a863c246ae96d31ab6561c0ac812906ba)) (q (ReplayFast.packedGroup 6 0xe8c65a83a522ba41a40d5949f05821f8c424860323d6179c14f8e0904a200b4a228a868583162c2c88cfe801f0674959801109ce138c27488e50872003c8ae90690db618bc160949b0022132c0ce867b10a20994192873f1d863af443b84c88e7f099411987991b86371c43b873e8f3300e418c873f039e1e647794325833a3704776832511e921460ce88511ce236ac4b18e3c90a30044265841d033a22a4428873d1b5a39dc4b1c31d11eb15345ca4851973621446d6831d1ced22a6722916b1b4521462458b9b048222a46d88d9f1b4e2e5c08a827b10a122a601b831d08a6397c71088f5022a09ec504467b8cf639946d48e691c76398c39e831d173519ee1328ebb1b7e3b94771831909931cf45cd42c1801e1b6c834915d033a4acc00884e709b6138c27488e50872132cb19802d0582175c2f287f110921eec7db92f92e4e0544aeb8125251a5decb3985b504321f8c0c68e090b2a4bcc28382af1f9622a433d826509923b5a33dce191cb239747028d6f0d6a1cc487c44c984ca00e476c8edb0cf63b7a160c017005a010c007915d033a004427384e911ca10e416080270992404467f809f076d17060ce8aa4801f1ae40ce92b30022139c27488e508720b0400784c90b82150c005802d016609945c445c1802e1ae400884e90d6e139c271819d004e386c7d0839f0336170402181592021170600b819d25660044013830d17360afc16b85c1056a0ac403090f5140917060ce8b62899306741e085810b26180c2ec9067077e02cc6488189279e05940ce83c1144a2b542648aa4801f005c35c86110022139c27488e508720b04b1985c1033a009c1e0892925a65524ac888430086003c2ec83bf025205340468acf0b860b5c4f348e585821704008819d12c624a4969915d2a9216b435e88e527ba26d24b1c2c1002206744a5896309c626e45cd89732ad641a435e8eef0e623bf24dcc1cb1bf60e7c1d0839d005a327467f49738022139c271896312960b042659633033a2e6c7c489b90d7a25cc36d49b99d8a388c7738eef0e7e3bd24b9c01109ce136c27483a3074a527ca9a80b312e631246bd85e7218e180c38c496380220b044a584e709d2258c016897320ce16044dad24b088525ce0168011033a009c97c81512bae5c5c22183f524963c542258cd71649258eafa80b304ca3a04735854d1b65252e0ce92b28e7f190401c823b09164814aec463b833a02cc5538b9e89bb17dc9f592d30ad5003e00b80430bee009c79990111f42003a160c4dd0b82067431d95490b5a00442fb8d4d125220ac16086db0d7a1ae435b82df08860fd41f9839924961d048638cd7185e2bd4a67902683574a849e881ab1f451aee58c882f163918ee41584dd05820b7c2a2819d0d7618ec959830c8c7720ac26e82c10db61af435c82df0a8a58cc00b8ce10c9a435c3ef8011033a009c39f85850b1633fc1cc819b0c751aee00b801109ba20ac32682c10db61aec35c819d004e0e7c27488e1120f527c3f0463b8c76012c1db814d02aa31f461b473f9fbe564c0a8464d8b0216443f045bd86360c3c75944dd8b7a1cfc4198603033a170496984dd10560044a3c94810fe20fe42c285990b161adc36d864d0c760e7c67f45bd89ba16f40f0873f106620ac35e9069290242444b145bd8e7e20cc26e85bd120e1af4834882b2902252c848836712c7094459149078e7e20cc0ce85c125a6137441594792902308c3f883f9168216142cc86b70db6193431d8f9d0ad202cc09b85051b6118ee0ce83bf061a174c0cd906702aa18ec0a8473f906620ac32786db0d6e52022dec19d0b824b4c72296330022138c2738e3d1c761cfc5d1856317c253f42458e3e8a172eec03b8abe85bf005cb1986db0c4a1adca3a40118792005c1ff86df033a009c16f882b0a165aa4329856f2cea0044009803f22d216f400b802707f2436ca578ba88b7b34ec613450b8a16134436f85bd072a0c422ded66f05bd142e00b82df10560ffc0ce802720265ba47cf861321d620cc1fc966e8623142c2de8f0706223d0a428c2dd10a21a0a2dec50b063a0c0c78c42df89a20ffc36f85bd08720b7c3f789b50fde3d0c797819d221a3cdc6ee83110a9a3c1c059839d0ad23afc2c385af243a248402294a522ae09ec7d1861312c50b7e26886df120e25cc16f8303136a142a4b9c907087213441ff86df12e626d61ff80492b4a5ba421c819d221a030cbb2932922ae0314a7f9075011e469448e94072a5616bc366844d0fc614dc15a8717109125ce00b819d004e26d418e850b1bde0e744b98dc4936b005c0ce80271efe3c641ce8ef712e709ec90e8921008a030ca5291570c2606cc8e0896385f65274b16490787fe1fbe0ce8ff68b7b3d143f785bd1bed1fbe0ce83c10ade404cad28f990c263e4c3ef83050f7e3c6c7ce8c23011a2b422dec19d063a3fdc7cc450b9bea37441828ddc8a0b42bcb5044dd833a2fda269c7ef072513461ff8921033a3fdc90e86110c2613443248b9b17221b7c26e843909a6210c60c8aa489a7067436f8b9b17220ffc4908ff7243a1844309864909a2137421c8b9f171e01141e08849173a142c33984d3171a3d0c7e689630a0a04bc4dd450b802e2e747be8f91057e0b5c4b18b63140a1bf457881a722ae365a269c5f10f7e19cc4008b8d057e0b5c39e872d12d2) (q (ReplayFast.packedGroup 6 0x211c3f2875122ea2cbc5a68dcf27122d22148cd5f08b605242528f9d05211296a3d8afa8523005c2d78149004e1f0c0a381092bf6041410c9697076e12941fa91190a1210e428f855f22ae0a440e58b2e85232cbc5a98b270fbe1d0c14882650a8a16f47614291852238341418d728a8b0c6c18082651d6d147e2a195350dc21adc8028b2722ae30ba284c017077a3f242e89534894b005c2d795fb0292009c0a383b72d2e54e4900814102b2357c084843b2cda110c4e087b90ea61d14b4386cd0b9a173c2e8888f077e120430a850888b70414549444d84ce515a1ffc61713310fee1ea8be486eb16d448e8185031a564c0b0885684b7096c6738e4e84b709bc1398e748427099c6864105843a084c21d8105038e49ec0f686110c9e192412d974d06530ca41139039045609cc79d432986523ab41208e92865309cc60142e7802e43d212dc105043a084c21d825b07e6468212dc21328110416109843b020a087412d87c9015657e4308861905ce1aa4704829b07e60852173c0ab03b608742da95fb05ce38243559419123211240c283c3202d0b9e14d821684b7084c082821d2c66096c1738e09042a4e8489994b685cf005c36f96331ff241a46e686430d5616d4312818d0a62581c05d81610d9a00aa12dc1050dbe58cc109843b088a08741fd8403109216d4afd82191c1241a46e6956b0c4a1af40c682b30176096a109c213087208742df810511ca5c5c1fa83f9072e33a42a2968d06ce2652109c017043a16fc1098f811c1204140078443033a009c1ff801d055e16d417382190b862032173c0170b6a067401381672da61eb4bbe8e9913990abe0ce8849055e545469f85c113161e5c98542af8fe253b4389821884270414221821d0b7e0ffc1098849094a23cc2d989190a6202442cb863e8427110c42184431056041460482d1159d0416082947b0912059c10e97172c3a0fcc42381c705ce5b4c60c8aa515a62afc56881e10cf20e043bb8e3f12b63912090cd1f0e464f0a082c01704265c2410e819d088a04140eb86af24f607b432489412342347c85680912132193c308860f0ca63f9ca0788451056048405980ab287204743ac8723098e160c2cb8189025e2dd40ce821d055e0f5422d80f116f10abe15c8b7a84275a5c17388550426029c8ab901700a9084e00b879b02420ca431d821d10aa54e42268e09119a3b74a528f4705f622ecbb29099004e0abc10986c7146a0dd41db86ad077e19142e8930b2d0e147a363c11d0d8e08821bac017024218ec3cd832910aa08742268e090cc60abc1099539294a3d1c17d92f52eca42640138a35023e0edc1df8c4b06ea174444785af2c012336084957a889b5d949e68219276e113408481190eb1215600b81210f360ca484c8027043a14cc05c80bb10aa047c466935b00c24edca2183b7183e1d743ac8549226220ac67f83a106e923362998855023e02ec090879b065218ec84c8027043a4c8441d822104260ac42fd8bc722621e5c466483b802e009c41d85c30f2d0ca61fa832890ab1e6c31d8121043a01e40489439089a382448982b306522152489d31b0cbe1ab4253864519ca23362e0930a90ab087431d8079012250e422685330f3642640908e0910aa55ec356875b0c8a20ea42ac79b043a18ec03c8091287211347049099024247d4221883b802e009c415874f0b864c2c28f8edc889b11349e683f50569147e604851e8f3708740e3463b8c760b9a3b0c3d501191cce72a82731cf51b1e3aa811d26410b9e10e81c705cd18ee84c8027024208741cb839d038e5a5c221801d10560dd400b85c30c5515e6021818486eb1e5c60483750af218ec28f8f028af3087477d93b71541147e0598aef0c7615e455383eb155d0ba691a80ab196a4c7c69492c085cf1114082843a84b705842fd4121802e507c423844307320e5c1ca839b043a5de457b85b52bf65ab410c8e090d3e1a4c62580270e4a041c12d85970b2a1624240905b0fc213b429689491c0e26c42658fb1249643d42fb8e132d1a04843cd87610a3e244c46682e706ce0ba212dc8470886096c1fa97790d8d096e10e88472ef22bdc2da95fb2d5a0864704869f283e041c0f08e0918960e541cb825b1bfe38041828303047e383c6ce8d0b2a42223a12dce09043a0f5c113968d1c2a215439994391c86381c12d8d6a8d8f0ae45b14329843a04141f98ce907f2084e15c8e90820b0fcc42381050122084c30b861f03b24292082c84708720ca43e480ab2bf2186408287551c120a6c10a4105abf21b1c361811f0eb20a84a24909923ce581c08243298e9e1d4c7048329023d084e0488079108e10e408e883b0042084c3e495f90d865242109c74f1c120fd4109483b802e01e485690f501561f243a7810910750f0e2cb85872241009617e802486f70f441e18aba86f30dec1b3837906fe293a4ddcafd00ee2a0a4dccbbb178a145c5e64985801e0f624b9c21d16ed1c9e3938a3b16850d961b28a9106ce2aa21b2c37906ca2a3a4b1c233047e342a47acfb30f52213a454d37f109a072a43bc85118aa32e41878c9e90a321446288c6690a30c0418d8ca68f3332f4636830119551cfe0ce83c12a2a261233dc5b50fc517060ce8c0089934a4c81982fb274d0c9660485c085832b745ac400f91ca10e4008819d09d2136c959800f0d7a) (ReplayFast.packedGroup 6 0x5c849445b802e5162225c0171ab9104e00b88088807005c63943dd802e4d221dbc017076d0d7600b91088367005c0d94337802e480a192c01712cd0bfe00b896c85b3005c83142c1802e42b2157c01712c9052e00b814a8557005c4bc4211802e427a0f7c01720ed06fe00b8fc6833f005c7e4415b802e18b2015c017005503de0ad802703461eec00a80f715a629d45cf802509aa301452c801707ee42048848587033d03de1a18015105a1d845128aa501ee323c54283e922522a6a0adc1a3002a06fc4168761144a2a9400b81a3037e20b401380251556056c54280bb2521056e00b87770b520e0c85186e5105a0f445c28959207620043658879159e14cc3ac901b0b76255c02e80b3191e0f6c01387a10bfa1eec00a815b07da248c54d84712af22b1c8508abf0b564b6c6ac856300fa084434a835d28cd06fe00a8ad314ea349c5da41a395aa005453b8d252e51067e021846282ff1b3c0078f4482bb2fcc5f8817f02ba2fb456282ff002e20b45628025171e1eec1998bad06ee2eac05986fd00aa338a0bfc01514c5057639287bb10921c940088444820b05f479340f18bda321a036c055033a10ec222882b002a2b3c5128ad115aa2f9c07887a107b60574036897d24820fd454d4055833a10ec1ed84451056005402a8a2515a22b4c56a8be7229625f40828a8507fa2aac0ae806c820b0054512819d08760f6c222882b02b601b4078c3f3155501b646c8885125e0ddc0df4055833a10ec00a805514ea0fdc52c4055833a10ec4a083f7033a10ec1f985f507aa0674222843b07b620ac00a89550fd600a44b48805002e0f542fa819d088a20ac3f5801508760f6c014896910061dc454088891106255c3698055025e0cfc1d49287033e01b48a580b312fa260444e84130b72298c51687010d1e40da02ac7710346064c9438a2d15f22c3487b89c906ee16a40ae856302fe2c2c24885331e4500a682691b90825005600a808f123a00a400e96f92d2e01544a08b9f17ba1d845524055802a041421d83db00aa20ac00e9697011e2474b7c91c1025e56fc84c83f3089633ec05981890bde07bc1ea80f116f2304c5d98b1b09e6064c4bd888b034503c600a808f2b7e4704097801d123a5be4b4b80551056041421d83db07e6112c67d80b3031207bc1ea80f083df005c00e8015011e56fc082843b07e6112c67d9697238204bc48e96f907b6426493d813f016606245da8b7b18222c7460a85a11772057c0f786cd023e00ac06491c92c0e29a45fd8be50dde15f20f7c5350a5a14cc5f28bfb12862fc20c4cad115a640b456a410580aa20ac00e969700520c9202ac015011e56fc2228443033a0fcc225401d805200748158055281223541924055802e00540478faf02c216d463e9133123a56fc8e0844b106e491c0ce81e7076e00ac196856f2a8e0cdc13083bc803b005404795bf297206744d580152972067400e91a500521344047891d2b7e470421c884923d6015449f818880ab10e400a819d003a00a4268808f123a56fc8e081670f060622014c015011e2474adf91c105fa007401481672a562b3402a94b700221e0cb8b83f30311015600a802905fa54ac56680b30a0a12248e0812f28f65c5c1f9882b1832041455f8ad315aa0f74b58402985fa005404795bf089601548e083f5088607bc0148043202e5294366874d1b9100a617e8015011e56fc22581ef07ea110ca048055245e2474b7c9703238200a4299811f287e0aac3ac943d107507be00a8055011e470417e802904ba0a740f7901680ab005c17e8015003a023c8e08029123a56fc02a801107ea110c0c483a5053e20a487a8849052305847d7418985ce058409381292ce627944244055802a023c8e082fd0052111421d84030536212400a82fd011e24742da82d900aa1b7c3e44105804a2b4202ac017002a007404795bf237a058487a4015802a015422d401587ea0fcc1ed8055002a04148138a9316ba2d5c5ad8b070dd501561fc801500aa004421d4055a16e210c4158015020a52e41fc819d0b7e003c013801d055e4d0402a82c10165015600b85c2802b5a5c082801507b6071a00ac017093a0624082829116ba1fac2fe8015016617b42a080550a6614245ac8acd161242645498b49165e2cd4572859f18ee1e940c9815f122e225482685cb214229a427c84bb169e032438e4509905a1d84549449d802e04141488b5d002a0624059805524f65c24bbc83db16b240b4097818500f202e4b6b4015802a5de453c4291852207740eb801502920cea148c0170b8601520e3cc19152506260828b5a80ab041402a966d2e12524c5a98a930ec22d6a02ac3db00aa02cca9c810521325a5c0c48a93033a0f045ad8b2f169a2d24572813718ee064c24e418980aa02cc082941f16b22a4c284877516b50156148851f020a01540c481c7165e2d6c2a1969708b60e5c1ca839b2d1a384c9fe830526162d344d886d318c9116e60c845a8a3f041422d80550312071c597969705223064252c397072a5dba148c0550312071c082845b2d2e2cbc1e78b80838f0674b848149134e0cea0c4c5af038e49ec0a488db0f2207b202ac45b2a7216bc082829100aa061488e8189217e48042cb81610ad25a5c3b8864b19621294b84960d07b614265ac8b5b16ba0f5420444a58c961b846af82fb25a6)))) (q (q (ReplayFast.packedGroup 6 0x5a607680eb01ca075c6a182e7243a05a430781b10d8320743914387840e03b407585330d4258143ac8841070e1674391860f24391a36299910d09d5167607286c10d7e1daa1c3c0ed01d6037c07281d70c0a07940158549032a4bcc7df94d70e45081e07680eb01be03940eb86050c9e1d0c2bf859d126216b42da86a10b624acc0f297790056065447f868d0fbe20ac26d92f319fe09543f48941040e0e1c03b8b6914b62f145dd8ba717a64e6c5e54941832a1b54302847092634acc06f80e503ae079401589130e86139c93789232afa050c2db4923827e4702489c339257244fa3a1c0e50e86136c3b548ff8672559489f476b8c0a4a040eb82e68e871d0c273926e8e8701142f081d711fe1d0c345948912261daa47fc04503ae23fc489c0b90a8923fe2f281d711fe49943b548ff8bba181468385e504aa4bcc0d7476b8c2a12043b548eb803e3362472c6330916195c92648e18c66123c118401d834a007246ec5fb0565236e1f9895c91af45ec0168eb50bee3e8242dc01f1e5900a65678c0d2446273c1ea885714e22c4c9fa802900221b7c1e4828d09930fdc1ae428d8076010c55b8d488053488c606885716264fd446b8a7103720f540b2828d099601b40144165833a05941fc92a110b644a44c382a52236132246bc82b13223492466d223113b2c6400ec01d16251d1e28487469117177c2ec85e501524044444d0dd03092216415937f2cc220fa441c4072951215e91183d190ae007600e8cdf142d01761e8836b00b9215e58c9099244520eea29802a906f173c3f148358016099c1328c58900f3a6c6a08f491e964d847a6473f948a09a44e38f588e1319949aa46bb9e4e1efc7b4467984ce09cc7784409951a0054543439986ce0dfc528438b81760d72199ca1122f64bcc89180a9030206ba0d1c01f1ee905ae7b182711c9905760d1815d02d6067400a968d06660fdc0bc8c4d143d0cce008815d03465a5c0b5966f2d1a067400a8c0902f2287a0d1c01102ba52940b5819d03462114a3c942f2eda384a0d1c01102ba52940b5819d002a5a34181831d0632384c9858ddb1a0a068c604884715a20e0c512415d82ba0042174cc7f2639071e361815a8347267c723416b802a0674008816b02bb0e5c0d1815d073a00440ce8015038e0ba419989a310561d54b9c9075049e047c9a7828f295e0c3439f433385d200441cb874908850ba6b9c8256855b0a943ac41c7908e1a84b8b974e83470e5c0ce802728f6211486d85c3245e5bb4174416ba0ea4e7a0aec1c7033a005460c8ac5144a2b4c55286d306fe0784720413581ee04d456a80152e4904d607b801502ba4f240b58969026905ae82681b91fb629c20aec2bf159d04d60dc8a7513d629c207bc02901ee05745688135016617dc2d681350166150c4cd8ad50c0a40cc0cc83f722524a8455582ad06ba2a6c6ad83e925ce3b7209acad3159e1b3c56a87eb17b2005451281351d2a2a920aec029150903de0148a8507ee59b45684029805220acb51802901ee20ac00a8b1f16362c7451689a10fd628c42fa83d5033a2bc40988c19072e0e641f983f515f22bac1b4815d18621e0a0aec0b302a2464c3be9381206a201a07bcd250d762c7a014cc0900522c7c74a8b7e8053009401480f702ba3044bbc8b9e82bb44a400a87612ef20ccc5d98a7316f2215446e8b5881ef2c6cbbc8af0805330240149129163a2c644f58969209a03dc9e08af881ef1fac3d291812e1e20d2014cc090052584c58c82bf15d500a600a8d25163a2c6457c89eb184a00a44b4406d82ba068c41b87eb105a03dc3d0801500da0f540b5838b0cf2203c204897b0eea40ec05989eb03721c2453847cd85d60cfa1c5c1a3106e01b41ea8015107628b41c580b302d61fac41680f70f4219e4407897b207627ac3848b188cf32b6407b438b826602820b5c83700da0f5441d81a3105a03dc0ce8015071628b457c8377175602cc2fb885715ca19e458585ab02d60b447968dbd163119e60d18837105a20ec1c58015145a2be41bb885715ca16a43f580f70cf22b643e6485781ee1eec42a438b906e01b441d81a301ee1eec00a838b10ab067402a979687170f5441681b914a228e41f5895f0052102405989570ee247142b18a6080db20ec0d188370fd620b407b8015144a2a142d4806d15260e2c42a8aab07d645b4a0887cd0ee202cc33c8563157d2156b0e80f680db1eec036483b9d2a03da41bc0f7033a37e4406cad3002a4f2a00bc0171be503d600b80f49013005c5af47b7802e1eda401c017193503ce00b80f284f3005c13c47dd802e44923e1c01711fd1ee600b8a9c8f37005c53d469d802e1a72101c01704051c3600b870c8dfb005c37e40af802e02ba3c1c01714ad1c8600b87208e3b005c6074675802e19d2389c01721c106de00b81b68e03005c4e6456d802e15b2261c01709851bae00b915a8d8f005c47546ad802e51aa354c01714451a3e00b87dc8c7f005c675463b802e41aa316c01711c1185e00b94468c2b005cb0145cf802e41f22e1c0171e7d16fe00b88d682b3005c0ac45bd802e567a2ddc017256916e600b91c88afb005cb28407d802e01f22a2c0172299147e00b96568a13005c8464505802e489a27cc017217113ce00b92ee89ab005c79544d1802e3ec224ec0171261122600b954688e3) (q (ReplayFast.packedGroup 6 0x259e0108b648117022c55e49258f5229ba470c22b14cd220e01988e082e305c444148cd81ce4aea1e7c1a511990dee1e7837a90a3076442841c783b6071a278ca97004d0ee65408026866b249401342f9880e13c40df83b9066a0be40ad496583ba1da40ad43c5843a0f12380c1d90e0118de058863682b3009c0ac4827843a209a363c4070d8d18b62c8862c8b7f1f3c2df4951a2a612cc34a84708ba3018408f435ba4d62542171c5d106b5026604c8a5305c62cda4b1c00b04ce09a4666495d9fca1f22171c2e314bd256603b83d5079e2e2a4abcbbf00ee2b024aac2fd16f92526561807717812516034802a92870cb4a6147a38cca1e8a4a0cdbb261a3b0a498c40712b9244e4898c6304e63162489c26f04e2333247fcc7918f61ff463a43e385b24e8a1f0c6af0055022e03b83e101162a7a1f0c41d07c20f8c440445388a6292a47ac8f504e209cc68948f59a3609bc6a448d984de399246bc26f1a2923561378e6290c71ad4052953290a3029c030802a8f7b014468b858e8e4f0edc1de463d8d16553a313c53703611226205884a873301b4943434b8eaa5582172c34b05ca27021a5c19d0bee1e5c172c84707b1071e32f81c6831f0bac19d418382ce1eb42da97b481e71eb433d40af91ae030a04fc09f07b25bea04fc0f3015e0c3404f803d2df6214417e802702a25714ac385ad024a060c21c8847251a58940088399081217dc7db92af091235420c1c30d05fa027c07995c5024a02bc0a885ad007a561c428802712c220c430b834a81e700540c740af813e1f2c71980f3002a5bec18680af0872072c3de83f7065502be0c1801505fa009c05786270eee0722079c7cb013e0c3401e8e3305fa009c31e82e5250e09e40d9929301e62bd2172c2fd0eee0e0c1c082e50f7e28f41ac824b1c5918f63e58e332df610e40e587bd250e10141fe8a7306d22d52313c015030602bc195445385fa28ac393409fadf60f64b7d87cb013e063c18682fd1c66343c313970508a6384c78e823f10a200540a895870bee047c6ad829d01d6093c543445391aa044c11f84cb09ce38a431e8033091a114c47b886f13b5063e18682fd22f6030c75a8b990156158c67289331c25027e17e96fb10a20c340138863013e063c46ad075113300541ec418f89c2135c27182e71c26049c0c74863a2f6030c75a8b9909be33923e5c30106362144b7d970504e2099478c8eb70f96446240ac81506360c04654481598d20c1462947f599760c3c62b47c79bb65724b26479fa6fe5c2c67a457d8f5215f4aaf476b9a3209046884743a63a4d147e24723aa2a212a38dc3d712c636d2382c51b177513f630084fc8dd31da4ac846c1856a0d4415946bf8e0e16da346c243242918e6b6385c9a25250a22dbc2112abd0bd64dc807705e9169e20e8a2101a116760a0802a895323d48f540f7833a03dc217417f928a1784b2441658bda406a07bc19d078203dc2ce817f00222a94b9a816527b105fe0bf819d01ee211467c417f81ee06741e08aa5011a40ac5ce817f2b5a12a4578417f833a03dc1e08aa5011a26745c1859d149240ac5ce8377173e05fc5cd459d833a00545028aa521324c12254c8450b4d03de0ce85b70b3a03dc84c8a4881ef23542db859d033a03dcad68bdc81ef05d42db859d033a2e7c3dd93d920560664841903301ee49e443184a917422e0c5c78b6317265b0c5c645b7833a06945529735033a005460e45a7834a0674a3d948128f248bc5528b830dca1c143cf8c6f16c6064c0af8b9301aa06a444c8beb11b22e340dd9581140a4944597459d833a2bc22a7c0152e690b26324921c840f1fd48a241b78d86098a0dac055040e06d429380ed097e379494c859708f64a6c38d86bf24b61daa0dac055040e1c7c07582c900ee16dc5e2854f17a61fac9bf8c090052075c0cc840d01725b1cacd81b5066a06dc52d88930b0e1c64026803f0b4e197cae68bba840f16dc103805500520b2403b8bd30b3a4dfc604854f07aa3dda2cec6e50dd244545e243df87be16721f7c64f07dd0b2689480550b6e2ad401482c91535153e2db854e840f081c2dbc1a5099601b407b459da192224a17acac70a2e2afa103c055109907962a281ae8363375439a8dde80ab02e429981d700aa01142a280df035e4f947f3912c80b3509c08f914700b20b9a06fc5330172037a0b4c7590eb61a8442540dfa84e28ca02ac0df09d2015206fc53303ae06c406f838b27c218e206fc1b102d2037c0eb81e50a8a425a0d8c53301ca06c407680eb03ae0b9c979820727be4f8430786110f8d081e10382a505ea09548198814870f01dc5e842f58d421d242e48d66840f1d643ad86a1251a212a0b4c0550ba614cc90e90090c2219240b487588363075c1ec928d05cd015602a81b100264c540ca854901da03ac29981d70c0a3f9c0f68e1b0c1e19243ac875f0d820d72060c0c11fa628c45e841b183ae0394173405581ca075c17382070a660bd43ac864900aa004c0f8405581ca037c1c3820705ea5404299875b0eb2192434580ed090207940eb802b124606c402a884a8363075c2a2802b032a06c42a48605103607bc3898d51122616dc0a5856a85eb0e1c07680eb01be03940eb859d0d1a079c0f2802b25e61d0c391815b042207bc17a89130edd1d0e34594d68d1b1674103868d0bc6) (ReplayFast.packedGroup 6 0x402490e8649096a11e404a802b02a602ac00589c9016626aa4e4c26910f5271ea278ccd23c633443948a70938326cc271819d0a62208c4b149bd907e213c679827319b126ce2c4857f09624ec425749ab8bbe16349c99429035e5794a2780a722f5269e56d8aaf06ee289a4d2ca551f69268e3808c6102520c2c49249919c4a314c04f480d901a07222c1d2870eee34da29bc5830b5614dc2dc850c8ddb1bb46638cc52009027636f80c3013a21144238991256621549f2499f992a099c669499b8b12200a4c8c9910dbd027604e8444932302749f481091abe264435e911902b6010c3258700932302742228df90c5125ce1fc83b4842709bc10948e584de31aa0bbc97304de23940bb821292e725cc4c881772ec526461328d2a92e736940bb8d1291cb099c6cf471b8b161644401435186a2502a376c0c7200a099c64640c784ce002a04ec19d256603dc061801520ea02741ce925f061902760ce80c3002a41d400894a51abe4acc07b86ed013a3c2c221409d802252946af80c30dda067400a90752eca042495980f71252031ca57864b2a921ae435b85ad11ca24ccac885cd0ba625cc1df83f707e60fd40b98a5d29aa102438d803b013925ce6af80c30022529437687b3872a110a37dc2651b8d1bb60ce92b3004e03dc3148439108e40cc1ae92d305f65c12287c2bb057e2832280c50f0a0216ec26380b90dd918a6043869d0f66211442386fb0c5204248fa84cb09d2139c46d83998732171a46dc1492b511bee04387b3108e211434e864b089e20d464287970f2626443b384e906fe404437d4629889e021c3d98847108a1a7441a8c850c5223343c488db12e6132c30a806d13a525ce043844f190a20d434e87b30c52211c46688db002a211432587710d961b8480285e912e65cac69b945d250d25ce1ed959891b7030c3c4930f0c29233632592d323e633fc6af4629889e021c41a8c850ba6179431490110186139cad485c68c5318a4043869d0f66211c32586e1295e02a43a780c52eca00ec12b88db04324c842044629802a1ecc42388450c511ece043869d0c96113c41a8c8507fe1b7cb1988030f6623343ea8fa500fa305a466c44f010e1ecc00a86df09c609ac70e873d16251ece22780870d3a1b7c271826b22ba1ae4b1985f1106a321480887b312e6305c6ac8fa5119925ce043844f0d3a457435c8835190a17c480887b30dbe138c13587d5119b387439e92588f671b7c271826b09ce17c4ad48c1707a21f5439e8e1c8d3b2334043844f0f661a7441a8c850af2265422788cd2e92021c3d9869d106a321432185f112e640447d0888892e7183c21d8819109216d407983ab07ea25ccada96fb067a27ca466c44f2e92021c3d985f10d3a20d4642843b133640441d596fb067a498a401c5f113491ece043869d089e030c27384e9106a32143d98341067a40441d5843a8f67030c49284c3062e3394862470186820c5c492469d8b52113c41a8c85010e1a7419e87b30e9e1c0408483f507e656d410a8e0908111ece2d4869d067a113c41a8c85010e1b7c380c3ab075233fa34ec44f087518a626583988b5316a42a745f189d21b7a2d4c44f002a130e17e830b12720c5a1c0c3830701113e2278015010e003c423884501ee0f04365882b250e01b46048a2515a62b541c185a90eee17c43d0928a889f113c043800f108e1d14422843901ee20ac2e381c9065615e43bb91ef18123b8415a8a9a889f021c0078847108a10e40ce864b25aa0b944e091f3077e0dfc44585c686ff132c0bcc0150731021e04381790237180c3e4819d2bae1fc42e380af023505e604387c908723b744158179060730242278a8507d62b520bcc82b0f9210e476e808702f2171c0ce95d702364be42d7857923de2844061802723ca18a46048a850812026c4f384c305a2337a0bccc09150a34f456a411bad1a1f2407b819d273e0c74181930b1c2626cc6ed40878f9220acb46811b010e005407b8179150e0dfc1c041798f9220acb46811b010e00540ae84cb00da4a1c05d819d004e10e446682e7076e152434e8179273e04a40a88125077e3edc2d685f70bae1fcc0df862d0e02166c33382b08d3b00541c0cc091449021e00a80f710864a1c1c0838306d610240438a50823700543e4968d033a009c21c80f7133e2114421811b250e1fc41c083830812200c3d9856300fa024ca57869d13c9200e3e480f7033a1e5c92a930a8f6702ec2a185f70cea200c8f595150b0a1ecc4e595b490074b8c12b904b00f6200a4cfc7c9133e01b4265815c933f00543e4928701ee211c08d8847002a267cb1649a19a065cd24cdc3171335147655f8a0f03762c2a1fdc9a10a3a0fec55f49a194360f544f3499f8f76210c09a499d9f463e6c2a2499b8682498a4ccc3d1128b1b3c0e4472b8b1a16242a4894480d3160c2c38068848b3da41228d48847700e411d872a932b030c05e84e901522692069c64f2dcd033e0678b1101a62bb24c8cd5f290d261e35e8ade930303fc55149798b6a5ab24b6c96d290915e601d85788dd3192c27386e8924b03fc4928191154525b69598d66924b24944158845154a1d845cf492581ee11123d7c7af1f3a2492472c535207d18a6203949c885b10b400f43e38c520f8a3b5c68d0ed51cae39588e4906f0ee441b40178f5a005a07ac1db01e9))) (q (ReplayFast.packedGroup 6 0x1b43b7906523d5027e40a83d6804303dc0ce86490c8a008404f843920661a741ce830d29623c74b8280ab21da02f416dc01502a1027e01086470c8a192404f87db0fa61a6c3498699068a0b6c03b830f05d22cfa187c82b0042027c34d86490c8a191c3ed87d30d261a641a282db061e26b4010809f0d26588c205884c85b70d9454982e905b6101cb1189ac85d3067417483950742059c1b08c91005a5a1c1e2884d0b9a517c8054365882e21321a2d03320aa26b2187c19d0782105c04642e9833a24e204fc84f00421d2439140218c8a190c3248613033a009c07b85a91f3a008417484392e0a0c3c33e8815013e1f2c9858e7b1cbe2674406834519250c3e07b9705033a009cb46971f0d021b9c4ce830f002a203458986cf1c810ba601080f70c8a19240ce86130b523e74321860f0e7e1f6c3e9869b0d320d94174827128290f5e3fa8ca085d303dc1b28877033a315c72088531d0e49741eb9345274a0ba4447885709021ca439c8e4309fa381a1b2c8770cfa205404f836510a60c0403b89f51c1d1cfe42780218c9219142d486470d2600841ec46e7ad1a5c1480a4021833a211401088e925f2005436ccce501850086010928d0d3a3c741bf917a8b53184c3248645033a03dc18682fb2bae03dc186839d033a0f6494685a88d6f24945cd40f5833a066420689a901ea0eea306c60d01191a464ac837b13011a0672282711e8519f618d8305132119ee0d880288b6f192c33e85b6839307241958fb5105a1212103c397073a0e8c103466f8b6a322a306c72526fd162e03380652d7652f2278c2d705aa282a25bc1d703b61f2225ac4e30dbd12c612393ae887f10fc28b894882d705ac139826f1cdd12861ea86df1ec511e670b86d888df5ab40ad445f8dce183222ac09d0fde057221ecd931b1215346b24429808a465a20ac023067624921f5cbe913c10d9e22f83cb06cd08be117968086d3268c59d892486cf117c1ea8ab886bf02ac8bd8700869f2ebc9c94321867a2492041c08313dd081604189e883c3020c50e40739ed201cc7ac41bd8cf21cfca25418fae9a1102011c0231b95055e5b987e4829f1b0c35b87c88267015c01541318b6a1eb470b81671fba0bac0c78321048e32c2087c39d089d034e2e7867a8107020c4058c0913cd020e42c80831415031e1f68aac8107202c04180c71431020e04189de818f031c07b89e714625002063c0c3018e27b40699033140d034e06389ed1056034c1f496a51401034e1b480c713da202c4f3819907ee18141498083105604c417e80270f0605446ec40c78372279a041c0c7010616bc405829301a61eb41f9815715e62c82069c82b0106031cb068a0513ce295484c89ed10160a4c2d78a0707d6034c4fd81bd06ce078462b8e3907364bf2069c97912c2583427891c70d4229743c5973d0c7e02743ab40838106031e4058a188107286c4f3882b105e00a44bc8a31033a2cc4b888a0114ba0ae44fd403781063f9c01b4083806e020c0ce910c8107053c01b804d03ae152422a80c704aa020c055802a818f043c06386a50d4626f2063c14f0a8600dc23381d70a8e16242c5910d033a031c22a80d3085248dc30a922b0cde1fdc3a283a70879034e01b910d033a031c22a84150b1a5444099804d0a86119c32a81d70a8e15242bf84df015600ac6418083069e1a8c0e38ba5138e1ff46218c29118605ec53840c7806e053c02685430a92031c0698254818f00dc886819d082a162c2c6814f065a0d7c2b781330d4610a45d288ff018e1b3c3fe91ed1761031e01b910d033a031a0a7c249048e12da099c133033a053a099c133040a0d3e01b8543267e19542a3910d0ade3f9c214832f0d4611540e389c704e6031a102c0370a86119c7f38205104611520a7d10d006d04ce099834f029d10a601b8fe708aa1a443c0434f806e0bac8864133829e54f419680370a8604cc99f84a10a8e19542c58fe71aa61a8c348841508aa1e041d381c723d6271c461834f08522f5a22ac54308de258a099c14f2a7a0cb401b858b0b1a15fc3f18fe72a2204cc20accad0a8609cc2378cb2840b16242bf853129c504ce2a189a7082a3044102813314e9081662387bf1881053e01b804d0a86119c0eb85490b1615fc7f3810f12c6031c1398cad1946137c0558cc500561ce41028c830d4609245d8834718e9043e01b854308dd034e04a814e818f00dc7f3804d0a86119c32a81d70a8e15242c5857f196632944b184df015600ac1028c830d4609240e38c7911861d8a01bc0370092228c0ce847903ae16242bf80c712c6519405589b30232047439594130969031e2c4857f018e12d434084ae818f00dc06988a3065a067423c85df0bba1a8c99783bc806f24142ee85df114600dc197819d077900de01b89050016228c0ce826719a900de482800b1146067401b8267198100de451819d0906177c2a1858d018e30fc71a8455006e23dc437810f1366047408c944f035e5e42087c8a3033a075c2a185890afe28544e084b1198a0d340878c329383150c50a8905008a228c0ce8479090616344b1919705a60af4167864f013a4f9451b8c3316ce176ca8882b312d63082063c0c7120b11e499442db920a0b6c1628a98914711e42c4857f2012487432488a3096911e60eb85430a9216242bf89b30a62270402292b31fee) (q (ReplayFast.packedGroup 6 0x1b20bdc053045d0566807825481e31d3c3a294e90c29002e005801d075210ea067c4f30369002e041809d02b2250c27495f509ce193c00e80b301e2002c0bd8803108a033a0bdc603019d002e00582671c69033e041809d02b203c44a184e909b64f94327801d03ba033c42383ef0e3600a406586b9293e1f8c12493b102f60fd4158417b8ae6267cb7582bf1d82513c6158c4502f629020eec09d09c6136c04192b30c9e18040ee92330a0e1d144cd41dd938601140ee80a705e200aa067c083013a01149f2801d019e029c97991ef036a10ec9b882550e9e2122078d2b327ca250c0ee8cb507661f0c41140cf8106027427192b327ca077406780b9023e0bc42dd40cf819e00743e240cf810602740ac894309d257d405984e7008a4f94365801d002a47bc41188490e8a47e4106843b162e061419583db101a091c07882b3019e2872106c20d04ce10f2106cd7f1b0615346b141df8bee3e5a0d5c01d087505662b78769065e556c88684dc821f1b0c26086110bce07ac2fb87930faa211c33d408d876633fa041c01d08760fdc443862880bb52ec1388732804308fcbcd401d87b2020c0d2808d089e017401080ab001e069400e82d10812094412b923927da06c2046c05d011a01241ec87ef033a44340ef805d0022020c0d28439014245ec0ac8015033604a40a892af10920f3c4f2880d04b209d2050cb9919ca3ad202ec3d903561fbc423884501060694415805d0142338400a80f7101a160c94381790da60e047a140a187b201740d587ef108e211404181a5087203dc0878045002a0694406858302f2132c36991571b35017607b882b01060f6442280250356211c0d28439033a028402289210186171c406832b08c20d840598b7100ba2b52103c417062102863f7819d221a04bc0d283c10b8e20341958ad501421b6405941ab810606940d58207041a171a103c20707b2020c0d282e4841b0f6404181a5089e211c422837f1e3906ae1ec8015040e020c0d2844f108e211421c80f7105606ac195820d06062dc41b5958c841b0e74a5893ed23c906ae07b882b01060f644228025040e0694227884700421d6400a83a30dca03dc1e0839d074a20341958ad503561ddc8b8812f12f60284468903b01660c9c80d948f0a8610242f48ac5218e4114128420787b2020c0d2844f108e211421c819d004e03dc1e0882b0d9602741038015073a203419580250eee20044b48ad5209a516c8548a9b15560d6410681672da61852103c3d9013a132c04181a5040b211c422839881070f6421c819d01060814949909911d1081617483d9010604bc01080f7033a0f0422783a50b9a05442a1838b0c06210c4228011001e17dc103880d0b064a1c10284630d9e25bc46983270812094490d893f1e820e0c1b58a288b9b0f6421c89b707b20054174844f074a020c0ce8603015d0ba61ec80830872067488687ef0c0a1734094897729b233941744605a5264264a6c45cd87b210e44db808307b201240ef8439033a180c3f88845015e0054ac389e504b234dc517827587821b3c13a88bf08c70f64422884301ee20ac2c1887904090e2e2e683d885d3004442289b6812f0c3c2d78c7c8107020c046c08d07b2003c008802101ee067440682050d9e025c3f78311073a0e841cf910d0d9e011423080b30efa21ec174944b03d61cf47c6409787b203dc04b94a6840b22741ec408d87b2003c0088439033a009c1e0882b08c62cac014808d07160b5c102408387b2211c041860508c70f6421c9099033a009c01080f721024a842c38627012e029c18694a70a8a4bcc3cb827104ae1dac2318b0502ba27ea313d2a1033a009c022835d23dd18161ec88450b9b10e44db4361830a447412391b485d332641348cf085cb211c422844f073a06ae07b94a70156203436982e881070f64423884501ee067404e87530996252c0d582e52a3e24a496a8dcf022a0d840bc808286c30f640ce83c110561814046820506c244a410341ab87b2252c04e843901ee0c340d5810f929603dc186810f0b9a171a087c3d92132043a2e6c3d9108a211c1bf809c835713a426d83a1035516a6333847b0c4d167607b819d20aa1f1ca5344fd9a7208dc68844f7811e5072240c95700820d5a20bc2691b710f5e2199766878b4e4c8699428872b0674648968712710746028848f0066220c03882bf03a221921b2c0511a2e5a0a1a2c9ad061f051c2ce425d81ee067405788a6804300841ec4203824e179a043c2490e110086010819d061e021c90e8097873a0e7c07b819d089e5a3484c928d20ae24e46ed8839273d021e0ce8439010e1f543cb8021061e025c4ad861b0ece1fbc1b08621246a0d940559521004e0d142af855b1e3a45ec26581790c0648bc479820304ba093a1a2c19d0872021c3ea879700420c3c4ad861b0ece1fbc1b08621246a0d9440680ab01ee529c1a286d3108a0ba21b2c02721324a34840899d0dfa23a42c3846301850d8621c9343089d0d160088d590d4d0ba60bc88890b8d0976103825d07460674013803d274a26740158125272a166c2e3849f02ba19d42404087861e00840ce921d01ee06741868087213213da043c0f7013e0c3443b843905d2021a187c74f001d0ba61d183a5033a009c07b8f1d2e0a02ac26580bd002a05442fb8207119e4abc83392870b0a) (ReplayFast.packedGroup 6 0x1f249ef93e10ca608ba02fc01d08760fdc02f4063814e47bc072802a80bf007400587c900be194c9ef821d1fee15bc197806304924ec40c2826d0b8e041c06580cd0242099c6e2412183422892066cf271bd23c447518d49247a00bc028968a8197171c3ea928702460774369880c80c7007400587c900be194c9ef8ff70242005406580cd02b22c4c422884706fe018a0acc27302971ce439a8f60819b032c0908015019a14cc091cb130d9e34da066c01d00161f2402f80cb0ca64f7c7fb8063108e0f22065c1210196007400587c900be3fdc32993df065e011425b80cd298a024c0918531018a119c05480632e2611dc0cf4123801600743e4805f1fee194c9ef809308760114366811f018a4dc403082a70a46135489e40cd8242032c00e800b0f92017c7fb832f008a12dc8ea814b019a04648ab80610c3a1c9a066c00b003a1f2402f856f1fee194c9ef80cb0242052c123826d23aa0054083821d065e05647b48ecf1bd23c446c78f591a92074c0178123014a111c247804f0199056669b83d51449052e00e91d5002a1f2432993df1fee0cbc02284b704aa01ec08e8eeb0e4e06fc30e9165294a211c28085a91625048600e800b0f92017c7fb832f0ca64f7c02291ef0ade171c21d80cb23be04848ea8fe5015a02a406180b307b61dc425b882b101a17b417184eb12e6067c1de91650fd2211c1e8905b0ffe14f42cb89690a1a4134372881105ae2872090c01d0f923f9405485c71fee0cbc32984b7003a26644239165033d032e00e800b0f92017c7fb843b0ca64f7c2b7832f008a12dc20e878f0f12018c26585f7019647bc2e395a9217a4af426f8509048e206442487591326048413990852c562802090c7c9008a47bc77580f904ce04546c08e850506280207ccf691b1e3a8c08a88e0819700744b9817880c7030c174884510a9017e00e800b0f9201140ac820d002a017c0628063221a2e64164887f045e09d49434063803a10ec1fb80cb003a002c3e4804500be031410693b10d9a1d5403181e7087602b4a529765002a05644b184b7024203e442481730c06206c40e849b0a6e5342090c01d22761f242d686a5232a2ccc17140cb80c6007421d800b00be5294bb2820d002a05644b184b7045e09d494388470b5a3f543f183c902e616442ca80cb04aa531408e85011dd5032e1fa92c880d33da43968f7080c7007421d800b0f92011402f80c5015a02a48ab820d002a4f7c9f081890c1e18441178401080a0ff40d782150b0e165c2cc87e301962d64b96812080bf083400a8159003a002c3e48045096e033c02f910d05924abc117928680bf05642fb801d001612dc3e4820d008a033c05c801500be06249d8807b045e18ec943405f841a01a408f81590bee007400584b70f92011406780b9002a258c0c481e702964a1c423965f255e18ec196805f00c6018412a8315033e1f4c24c414b801600743e4820d096e0114067843b031201a408f81590ac602e426589630f76077411781df029641b419f8581003a002c4b183ab0752233a0a5c1e70d4e198c330832d0296156402f94d10dee17641de41df801600743e481590bee13ac0ef861d0bc60ef2034c1590bee007400584b70f92083402280cf0172005426f8119232a4abc2b59287029601a40c48249045f06f46b4844d0d7508360ac800b003a1f2406185f7041a159c2b8420d8b8e002c00e87c9008a12dc1fb825882b3007421d83f7003a10ec0058159002a34dc00e81bd002a02cc3ba9287108e2c4c15f83f52c59056600e800b02b208740de801d0016171c0ba843b07b602cc20e882b101a17b43ba877d0ee61dec1958843108e0f444cc82bf05ae263450e87eb041a3b3c793880503a60e4c4b488df209a2044407865b08bd08361ea83f513c506f6a28827304ce3bda0acc01d00161f24059815908764f7c30793e1008a07a425b818908020ff410a81bd1a3e083400a813f17fa47bc3cd420d808a41cc0678b14837b4bcc1999427002a4ba20c4c01d0f924f842048189037a3c9c1208f68837b19e413382411d7d062600e827304d23b341208eb882b3002c00e87c927c23f9c02284b7037a10ec0ac895d018a00540678a8704824e044a08269225d05663e4804503d20cfc9ef860f27c200641a883f70652102209ac1352c59032ea3892868017002c04e801d09d208340ac8015060618a40eb864f1116032c4239633033d032e10683030c52056400a809d09d24acc00581d71116139c46d804509b6032c19f94870ece1d1a065c20d060618a49598159013a0054274832b09ce236c059970907b604bc0658845101a40b4242818881970834181862902b24f9400a801d07a20c9c11785810b260634b1c80cb27620c44665432782b20834181862907a2005400e858d006e22ac065831127623322188c32b0ce61472065c20d060618a49f281592c72027427184e907a20054445801d07f61bb4065430382b2005404e84e905cb15e444591ef162d05661068159003a002c17242f1a7d64abc3c788e885cb0fdc1da4159813a171c106862927ca193c02281d705ca138c005801d2c66032c35c82f1033e1c9c2ef85d9033601ec08f805f10a2018c0ac42f185ca0ba600e94b885cb02742658845108e0e6413ac01d1bf109668f781b2845f01143278994841b00749c841dd908a))))) (q (q (q (ReplayFast.packedGroup 6 0x272050c545228d00461ec8011002a03dc0ce80a1013a057422a8045221a077c14880c520ea17042b4894d0b0502860088015033a028495980ad0dae1b540e5819d04ea079c0a841cb815a028436b80cf002202ec265818d802a067401384c90731033e0ce8027003a0fe42e140ad930a02861368011017600540ce802701ee3fdc06781df0b060a42008c0c304f200440ce80ad1fee44347f280a1030902b606195d704f2004c008801d01ee0674149917b25f202b405485af0bee47940c685930eda072c130826c852709e4008818484f300440ce94292bae23a42e38279003a03dc0ce8dfb063e0e7c82b8dda84f328440ce8027243a248402282c90c1e09e4157969c84eb007407b819d04da37ec18f84e90dd100461ec801d033a00ec13a8ff725665b7c886829100223f9406180a108c21702008c275033a3fdc9598291003a5b7c5b9803b004e03dc08e80150ebe004406785828523077400e8eff04d23e6213ac26d013a13a42738275003a03dc6fd8395039509d604e801d01ee192c494800f0daa09d43cc89b484db077400e972f04da5cc2099c03b014e04ca143d29326b909d60ce92d503ce558a136c01d2d3d09860ce8929119905ce0b9883e84b31cec6e9421baada3e543948f92841b0a1c0d3842715d107760ee83d8840b0b6c8bd41e7833a009c00e89610b5a11ba0efc01d033a0b243ef41dd872e074e00e8442835717244d6419f8aae056a0c5c58523d1060626f804725d504864ac860c815f192caa5409ba746056a03fc2cd271d004e00e85b500fe004c3d690fd02ce37ac1ec86651d55004e009819d0f8e2264057809b030a067486240af833a004c03f83d92622026c2da801d015e5ab401387850f16056c0df811b030a150c2af80f7024209848bd41219c265a3480883010cd5046e30a809c8137026c05797110a7d026e2da80af00fe026c08d869f007647c208dc01d2d09026e2da801d015e5ab403f93a1033a026c34f8c5d151a42641ec409b833a00f4ad181810b6a007405796ad00fe4e84009935f0136015c8a3811b1ea23174546411b98962a32057c11b031616d448e818d0b2600749ab8a4717fa06140ce8013001e004401383750af247bc05e80af015a1d9c0df81210c3a30f494f418b8b6a2c3c08dc3d900fe00440079099033a004c9af80290236004c03f819d004e007401d95d7142243741db809b015a4be43c5855f2c8218b4b2a411b802625142ce401380fe007407b819d07b2005490887df210e004c08d81cb03160b3c149418b803a564c48e83d9002a03dc0ce807f003a1f7c843811b061a1a7caf1917a82370074ac987a721ae42240ce8f9d20b5004e0ce83d900fe00743ef90872b261e9c86b9211002a42242da80f702360bec7ce801b002637ec0c587ed204d046e0ce801d0fbe421c3d5864d01ee072c813869301ee0c340ce8027037e02ba03fc01d00fe5bd41ec811b00fe1fbc0c4c01d01ee26140bcc4a50885046e03f801d23ad01fe03f87a7033a1eb47ce87a9003a19bc08d81790fa20f6400e819d08860fd4b6f95b482f3023c00e80f7238e1f7c014824d1152072c22183f505260b2c3a0411b923a01fe00e93570d360674013866f037e473c4c285b50fc256140218179011e01fc0c0815704960edc6f587c7031202ac05680a71d6a0efc0d789610abe100c2f383d90186046cab3860107ea1c7a0c4c179011e45ea0bcc01d26ae1a6c0ce80270cde16d43f0817902b61e1414892f882f3010c00e93570d360674013866f037e16d43f0910b0abe14247d74173a6fe20ac86d41218c8a104a06dd0e5170d017e41591d326fe1d7c9f28e088043069c581400b80be00846cc810f0042017c00e800b015600ec08e81ab2e9a18443618cb101065ce406d840102e5036e2658015040a186400a8b13036253243ea8c3702f1002606d800901b9043e00e843b07ea0074005805f004210ec08793b1263e208c9f683f7002a1d640d88b12821f007421d802100be002c04180ab2e9a06240b983ad02421b14310801d007602ac4898c1b021e03120c4c05f003a10ecba68619004200ec0558401053609440c487d5017a031400a809309964a1c0ee8fa48313017c00e843b080200840418121867a0c2c090417981060cf400e80bd002a2682090c0ab0a9e4372010c05f003a048401081890042048412b801d0876017c00e800b024202ac13186210c3218440bc819f0042244c60d83f907e6093c97a821b299e01941a5811e82f3067c00a817900420074090808304ae1f5419e830b2e69067e010801d0242095c21d824f07ea0fcc3328a1104350626bc5843a82f3017c00e817880430074010805f02f3048404180ab2c2a05ce7e792a2826b0ab408f402188120074005812111ea008413982352c9d048600e843b07ea007421d805f07f20fdc090974d0c2201140f6825502e6005409a88470eaa047c8ab84cb073104d600e843b00be0fe41fb817310921eec00a8135265105ce411805e8243017c00e843b05364f5c124812082470fcc147412180be007421d829b01565d347e78619075a0fcc10d828f024215fc2c08a11023e07ac994412180be007421d874b05360fdc1f9828f2e9a186410d93d718fa048499488230a662c4c15f962c8243002c08f81b10eb24962066c7c9008a1554164822e8197) (q (ReplayFast.packedGroup 6 0x192c8b2884b0ab608442cd806501e1026635c86d5136101fe3a7856f0132002c03f40998016003c025856f2e92192c37084db106a13a4642815b0eca1d3c04c874510962b9c88b840b2b6a08541b689710a750266021884700fe056c16c87670f0a080c0aa407f83b25624704829480db1864036800f021213a4273861b0e8a1d3c2b7804b0c96521c8fa88db02865d24995807f014e1b1c15a83f5013101fe30f804322f62ce446e406d8c961b84007856f0e9e4cac02597490c3e186c3a985bf031a1f5c423806d026e0b9c09280f480db186c0219549124a01b405c80a7069e2e62036c61f00560c3c092812906c60de2025c0430ade192c0ed86bd015e02ac65a86e109ce138c26d84e900961d3c3a285b722f601fc30d806d108e16fc3eb818d265600ac09280f52a923ea41a240f58a922444af9925c80db132c425801500da3ea4943407f801e02ac8bd804b0996076c021863f0e3a259403f884b25460dfa03fc00f12ca15bc42382d90f0a24940aa837b1c62066c2388c5f18b6330c665823b195d012e00781db0a0a02ac021856f22f6067431f871d0eca012c03f82d9124a0554102819b06f611c400f8cda80ff003c28280430ade1e5c48880f508e248a41db842502e2486403f8827174e2b8c5488b45168e2cf44af8b4280971d942a3856f0ab61e143c48925001e012c4d2937a809702ac8bd81db0f6e039c025419d83b6186c38187a30e421e4c8fa85431222050c1d785fb056d063610780f083133d7c6ca8bef1eee27dc6a7417b854a047a0acc00f084a212ca42410f801e21349bf948481f3003c427883f2909000607c8001001e4acc1648f6904d2208c76640f9801e0b249598f6904d23b34411800f008a07c430882c925663da41348ecd0156098c13b910d03d2041c08c811d2252363407c86cf0e521cdc16a8f6b1ede0a8c699800b127a201a07cc00f221a3d5c6a38033009e09dc10e8f25019b10cc49b4001801e01140f886130c220b240f48ff72566075c0008f6d1ed209a40a58ecd0d6e02ac1318b2d00563c94182831d1e1e06246f34001801e4434164804503d24acc0838001021e05647b1873d091603346a481172d6e028c07c40cd801e08740668f2702fa5e9a0acc00f25664434087804503d208741648ff702b209a476584cd02f634ac11793c482f7003c02281f10c5e4acc08b96b71afa033428c8e82821f003c7ac82691d910006007804503e218bc308910d059207a47fb92b303ae02ac1318277165a00ac08781172d6e00047ae8f551e42362474e873d0f7e05ea087c00f04ee047c09a84b3025a0a949a782a10362201c2138bbd021e1102000c00f008a07c4317861303d208741648ff72566041c08b96b70002028c07c8f628003003c0a586b7031a067424584cd000106760078d8b07ae3c8a0c6c00f1d4e3a2c182831d1d1236dc0c4c2f71f39000632c80010cfd05e69bf87f102f220fc9bf87a910424b5c0b94179801e4dfc41f9661003e06f43fc87a92b2634da0aec79f107d054e3ea8048828f003c218943a826f211c9c987d7108e2324a14411b87aa0e1a07bc3cb15a5033e00787008167003c1858320815b003c1af87c8813f003c218404ba74a047a024c00f0d420ee49f087011346010c02487db18361f2448980ab0056012c97495fb1b41012e00786870d2602ac38e86a127c21c0404f892500960c2a04fc0ab067a012e80b92af0762233a024c00f0d424f8438083b90d0e1a4c32680490b5a3f7c4b085cf037e4bf400787c9029e02ac39090168093003c35093e10e02268c024800f0d424f843e486870d2602ac38e89130c9a1c04021804b067a0ec417981c70eb607ac80b404b801e268c38083692d72054a024d08925d100b602595ec803b07b484380490f99003e00783d90fde00740ef811a803b003c4a5800f0fde077407b83d9005a081c00e87b2805b0f640ce800f221a0074ad296e90ebe5a2400a8d4320e9004ea5282fa80231a3427e400f8022003c1ec801501850046007801300220674013802d013e1e5c96881470bee0f6400a9099023628441db81c903ba00740ce83f92552308c3d789e4813f003c0ee80f707b2005404f968d2ed64c2c1d0831b0cd6097204fc3d9001e004c08d80110dae033c7da83d9002a004c0ee80f7033a139caeb84e92d0e02cc2e092f9026e1bec6d8402d87b2184c00780130236005406781e100223ed484c81bb2bc1003e0ce83d9015a010c01688e902a241d4ac395d7024a132c007811b013e184c067818c8237004400e90b71065027e1ec80ad033a24e40a8907511d2575c01680432b0e0494007809f003a14cc08d97472496074a08dc3d9033a02b483a88e92bae14cc49c8151005a010cac38125001e027c2fb81dd004e007407b811b0dd64a54bb5409f8bee00440ce802701ee180c2ea809f106647d42b085330d59003e2fb819d004e00747db85ad12c218b43f2815d03ba0674013801d08864a341fa839b19ae2a1c3508403001e3c54ab3415d803a25842d6819d004e20c430b40ad87b20674013801d01ee06240ae809d0dae139c27486d502f2173c056830d125256440e9924b0c360fdc1fa83f319ae297454340ad813a13a426d801d033a0e84056839f120d05e60c4809d0dae033c26581d307ee0e620aec3d9003a05e407b40ad8dd2) (ReplayFast.packedGroup 6 0x16c6a4802f0a6a01d47b4848f04862d22030c00f00023d6402d8d49009a01846c7814300ea068c0848f688003003c02d8d49026e3da4121804d005e00040838ccd199e3c9c041801900ce019409581531ca204d43e441539fe2119c0c5885c8257003c793805b1a9201340ec802f0a6a47640d1800b05fe10cc5b04083808e020c9e682190eb2183c29a846a8107003c02381d91fce1f24055802b0896268c3f395cb201a1054b8d8535090e16ac2ae808305da04ac22987591a0e0aaa09bc00f00b63524026802f0cca04dc34f80991056054c5a88f27047e0554aa280eb00164b94170415580b601d408f415380ea050e02d85d10099049e007823f1e4d016e08e805b0eb2000400793b1024d016e007804d00b600bc9c193cd053e1f24022893103d104061208f26809b003c01780010e4a041c751804d1a9204047ac93311ed204743ac81171b1e5d9c7f384270f924b5c7a64101801e3a8c080800f1ed201346a48143022e363a0a1c00f045618cc32c804d1a921c9437188b7125a19fc245813d823a3d8a080c00f1d4601346a48001024e003c751804d27623522038c2271e4d013600792a7001e014401780010e4a041c038804d090604047ac8ff11ca204dc7b484910c6a3d8c0d1874d1ee2467cae5811919de0a14309800b1b1e5a042138d230f763d3417e848906d104de00088ba8203003c3928107110612347b480751ec501c6007803300623d647f38e50809b003c028802f0e4a041c038886f125a04047b48883044a08c41b28f591ca218c40268f7321665672080c00f020e068c00787490f7a3dc2017c00f005e028c0804127ae721f2203ac00f0eaa068a017c00f0e4a041c0938f69005e352408b82471b1e3a8c0519766805f003c0938f690e4a041c0178f59110604f4751402f801e04dc09380010e4a041c7f884830a6a1d6403a800f1ed20874bb38ea31a663b3c058827d005e0b746f488c50ade1dfc1178682827b003c0938f69027a04640d18d8f02131d34084413d801e00cc0938f69091e04dc10e8725020e1d646998ecf016201d603a8d8e816309f40584127801e087400081070d464ec412488bb1a923a8c7938f5900a200cc09384351eea1d243aa8f711ec6163c2468d16824f003c1248ea32762352410e8725020e33bc7b887490345040600781011ed21f2405580012e72031403a8d4904a6011c6c78d331eb204264fb8f708203003c3e48e51043a000439281070d2e1a8c8cf8f5900725ce46a480751b1e02643a487551ee23d8c145848d01630b749b185da80eb003c000807502021f2203ac00f043a00043928107054a3dc403a8ea319de5ce46a4407580ea0a3c81980f880eb000405890172381000600781070a66007c0008e5100ea352409380af0f9204d408486a1026e2f3c0208606826f003c0514109801e0422093c00f015e000403a8127034504d600780311ec61c947b48759092218d41188d331d45049e00785330f9204d42088153109501d600780750213000472880af24ba08ccbcd4075801e023c03d84b705ce4bcca1380f88003003c02a84cb020e04246a480011fce3d649f080f91ed205d4122934c8003003c0848d4900aa14cc7b181a30996041c10e80f902ea00040938f59091a4d3403a8f6910ca1d2412488b11ee2163c7514127817204960eb91c1257a11241968a8882130154084808f01f1042600793b11ed2068c005805503ae14cc7b1801f20123f9c7ac80b925e6122c07c82c121d20d5c068963712ad000600781750996041c88684f720123d646a4821d269a000207cc0af135903d61138349027903c601f84b1048e183c0f640af8016026600781a280ff003c208406d8016003c222405f801e063a025c2c1023d0056007805f008615bc02586df07fe457425a8c85106a09ac27384e90d72386c7d08127005601b4a42801501f252bc419833112e50056007856f00be012c32584b504d6457435c8c85106a1b7c274901107fe010c7d084e71c36049c015806d05be043c00a82f125d101b60078835190a002c07c87cf0fae1f54ba493a51c3a090412b873d1529017e007805f03b615bcba4806d290a10b422289be80bf003c325856f00be01fc021804b190a026435c86d50bf23dea04cc00f0ade01b4a428c850c96017c03f815b0ece1d9405780990f120b64370974919fe007c09392e9002a10941b388210f8255ac70e40af91de404204cc00f124a192c02f815b0ece15bc0369485190a01fc02186e119fe007cac3801506f501fe0078547106a076c35e815a80bf003c036856f009604246428835290a138c00f87a30a76017c8fa91650292156cba4807f2ad61a24330868b0e86084c1168de329022d4a03fc7a30eba094470486ff16a5017e007806d0212138c343875d0dfe012c2b787a3290a01fc128977900bd01fe343864b0c3e18642e7861b2a92156c3f2406d81e2003c2b7804b190a20d404c807f00da192c37084e70e9e1d4c8fa91650ab603d432580990dc2002c05740f5801e050c0a4861f106a321402182e701ea19b468384af235252f40b78629272503d61288e09162903c6007804b0ade321441a809900fe01b430f864b0dc21d3c42387cf0fae03c407a82e7026d03d6007856f106a32140928d072be6094492e40f18c3e186c07882090b1502be23f861f0c36))) (q (ReplayFast.packedGroup 6 0xb41238f271d4601347b9838d126a22c414081f91e9a0e9c788404d801e007401f93b11ed23c9c1238ea3050a195c2b785551bd20bf41978f1102720d1c4578fed03a900e6007801d0dc622bc45b8fed125a0e347b9856f0aaa37a417e832f1e220d1c0ea402d801e00b408692f31b1d00b6010800107d50086007801d024e3524793824127623da200ec00f1ca200840168039003a352402b800f043a284c79c8f68803b003c00e4039801e00843e4800100720a741508ea31e9a109c9798d49022233bc3978f75001613c201cc00f1ca20004010802d25da3d6401c80a70f9233346678fcf142253040cc903303d60a3c8cb83231d460a346a48111005d00c600787c8805b003c010802d25e63522016c00f00421f24000802d1d4630ec819828e805b003c0108e51046a3d8c089803100021ef42468f59008e47ba010c00f1ca21f240108d49006208d40168009801e363c0558105001e3d8c39884ef0216013c14586e5000200bc0378ea310ca21b4438892b118e002430482dd034a0f947a6829b13fe02dcacb402d801e363c0108d490216394411a8031009e1f240558001005a05d40378867114a06047ac8f270c82073c18c917b1bd100b60078d8f004235240858001020a277a010c03b001e00046d0401f801e007a00ec2391e4d001602982992ccd000602d8001003a093c00780051ee2019c026400180da003c0308021005a363c0028f71051600040518b6a80c3003c0168d8f00c23524027805b043a00840028f71051612dc08387310e5e01a47b18f75049239443e48f27006202ac89d800b1eb2028c0be8641147e01bc8e08867012e22940e782fd19223552030c00f00b6001412580690099016e0078021005a363c0028f710516000402d8f6900d20404594405b801e016c7518071001e01846a48021005a363c0028f710516000459480678e6204f2030c00f005a363c01080051ee20a2c000822916521cbc7ba800b123d016e0078021000233346678665042e1f6442f80190c22098c3e44021801e00147b884b7005a363c00e8e510f920134398872f00d23d8c7ba811d0016352411a802100b63a8c14d8f4d084e069c571959b240e06ca02dc00f003a39440028f71009a1cc47b1811d1a9200c4083805a8043003c00e8e51000a01340348f710e623d8c89d8f590c8204746a48235005a363c0278107049e003c728803103fe3c9c0be806f10ce22940e7941b1aaa0c64ae48de8803b003c00e8ea300e2003c0168d8f00a600147b8936f116a21b4010873100d24f840078f63020e09347938d4922763d64019936a8043003c0168d8f000a3dc49b788b111820a2c08380a305b90076026800f000a3dc40008ccd199e1cbc0348f75010e092432489750b621f543e9801d2bd5005e5d88491002e0dc41bb95bd05b9005ebd3868306de5d7a002c00f0002333466780051d460184010885f010e09244a98045210e026400785b1199a333c3ea87d3002e57aa010c00f1ed2003c03080051d4619a40168d8f0002019c08e84b103fa3d8c04c959b05521cf40058f4d084e0082033c00f000a3a8c699802d1b1e3b3c052827d020e3524027806705523d3421381a701ae21d44508f2702fa0732033c00f00c200040028ea31a663b3c6a4802d023e019c02284b71b1e1c7c0d1800b103a3d340d9820c80cf003c121802d1b1e013c052827d020e13b4295852701b23fc44398f5910d200cc8234061801e00147518d330f9100160078061000a08a410f8d4927623942002c00f00c200b46c780051a924ec43e4931f22520a8c04c8f4d0016109c0d38b00800b003c030802d1b1e014c083806b023e44ec7ac8033000a04140374005801e0184016806b023e44ec7ac865f1b1e0a0c0298001020e219443888e7000a1f240a7931f05463d3421381a707e2037440584ed0e310016007802d1b1e014c1418865116207dc1a1886b11c6219c478806b03e6000416493e105fa3c9c051817d068e00141c98f111bd21eec7ff88fd08ae3dca032c64512c9001600782fd0c9208a40168d8f0506014c000856f065a3dcc788834703ee22bc45988b51fda238c43695dd071e00143dd93230bb501860078f6900c21f24032800f023a35247b4822b03e6041c0e88f5904aa3f9a032c00f00020192030c00f1ed200040308d49023a01967b1873d00510186035802d023e003c055822b020e07447ac84df22a900b608c802c80b70414017c22900a20a14456402d801e00bc04c800b1ec612dc00080290e621cf47b88f690cbe191c02d86ab05ea038c07480ed01f24704187802c80b7003c02d402f801e00bc02dcf63009a1cf47b487311ee202640058001109e003c352935b1e4e3a8c113925c805f003c7b1804d0e7a3da43988f711eb20264005882b096e00046668ccf0a060bd407480ed01f200bc3ed87d30b36028c0b0870505ce2f0a017c02f090101360008028805f003c24681171a910006007805b1a9200047ac80651ec612340308033009a00bc08380751b1e02c45a880830eb60a7c03340b1801e35240278f591ec6123401987251ed212cc3ac82432706176c13b82a9053e1c1c4328f4d1d9e2d2c43880a501620f9406b4083801e1c943a48f7109de049c2ed886f122a148203ac00f00ca0134017935b0eb257c4033d3e10f91019600780011eb2) (q (ReplayFast.packedGroup 6 0x41448e187e10d420194347815702a2402401141578fc20194448815725f2008a0abc9f902ae0612116c06d2851089eb8385b5041108963d48478844701b492e422180da265a10dc7b523d5085e036820f135a4a841d3833a837f0d0495781be841f01b434841d180da18e20cbc80b00da2ad43dd85a70576181c31c8a9a81a301b4068417980da49f20b9c06d27250576036883f00da05cc06d937f0f5220ac107820b03a255d421b956b02ba05e20b9c06d01b6083c10581d1228610dc0aec78d02b9036e036801f06f6036a0aec06d10564dfc3d482172aea05744428197041e082c3b8817307b62fe400f860717a20f4c06d87870f1e0cdc5e58bc501aa29a444b889b0d0a243c84d879d058a296c5dd96291ca5085e03686b126fd083e0368bd4841b0b64ac9420b80da2ad206dc06d01b61ada104c06d135907be0f780608227002c030c20900c2044a104c27319ed034e20180d2825b100c18985cf07c5003e007812c8297003c0a54207801e216a102c00f17dd080e00784a080bb003c02e4201801e12da0ffc00f134507f6007841483f7003c4894177801e05da0a7c00f029d07e6007896283ef003c17c41f3801e23d20f8c00f098507be007978083cf003c39341e1801e25b20efc00f111905ae007816a8183003c06041dd801e096a0edc00f1acd0756007979a8277003c09d41d3801e46da0e8c00f146100d60078034839f003c6f841cd801e08f20e5c00f1bd90726007853a837f003c8b041bd801e42120d9c00f09f1069e0079338834b003c24e4023801e008a0d1c00f183506760078e48832b003c701418f801e3a820c6c00f1c9d062e0078d888313003c7904181801e3d220bac00f1ebd05c60078ec882ab003c74e4153801e3d520a1c00f1b1504f60078f5a8273003c7b24137801e352a09ac00f1ed504ae0078d90824f003c7944123801e3a92089c00f1cad04260078e4a820b003c6894101801e38da07cc00f197d03d60078d4081e3003c7b040dd801e3c9206cc00f1d3d035e0078d448197003c6bb40bf801e3a2a05bc00f1a4102c60078f22815f003c6c640a5801e35b2051c00f076902760078ed08133003c7654097801e3a0a046c00f1d99021e0078d2a8107003c67e4075801e34d2039c00f1ecd01c60078f6e80d3003c6a74067801e3652030c2710001017e0078dd680b71b3c000405384b2086a027c0fd05ce270c17a89b915ae01dc105404d8a920654401403f801e09aa01cc077178900b60078199081a0eea010d42905ca4e4a009c00f062d002e0078013002a5214b9c82210016027492e401d8d5e0b0200bc00f002a20f4a424013801e521435e8015103e003ca4286f50016262c00a875d017e005c0098188802f24cc29a81808027003c00a94850016262c3ae80bf0dea005a005c00f290a1af4bc0801500161b843258012802f09bc7358d1d1cf239fc4fb8d74802702ac04e80c3018a2934922400b801e521400a80170ea2002c05f82528017003c00a94850d7a2494005978103fe1b843098012802f003c00a948501561af4492800b202e5e0496c80171a661d740328700802f003cbc092d9124a002ca4286bd002a005c4b2800f290a249400a80ab202e0c5a00bd7391311002e007800a802b003c36a86d7290a5e049bd803909b6138c27481db005a005496c84710336005c00781db0156080401580430829005e00a8017049d00560078017290a4dec01c802d003a005200bc00f09d2138c26d97810dae1b5400b800f290a076c9bd8039075e02ac010803f08e243740cd82c110f900fe38197530f4630e2016c3b10119008696c8471033616ec86e401d801e521426d891109d2005c27184e72f021b5c36a975d0042003c488948503b602ac016819b003a17ec05e402d801e09dca4281db0156132c39284d108e2254438187a3005a00fc7b38e571a9e3d7c7bb81fb1d5100fe1378d1d1cc239fc7398e11083e4e5c6774039801e2394475402d83b60ebc150872a804302ec4d583af0789007600794850156047c05e4017801e0274a4286d500bd0056007892525f6002e83f8015060d00260f7884a800b003c14b4003801e2f8a000c00f0346002c00780a3000600045054003801e001400780031ee2002415287c88013003c0018f71054a003c004800100063dc40d1874d24fe137c6c38ea3014e11a47a68ecf04f613fc26584b7002e01cc6a482870265005e007800900063dc455981111a9100260078c96800b04346c7400380a6003c001800100120014145827f0512143c6c78ecf02463d32002c00f001200b47b187310006008400e86e5000200140274009800600b400e86e528261d62002c00f005a3d8c39880030042007400089fd048e09240ff8d491e4e005c7b440038006007400082228007003c01c8d491d46014c0168f630e6200846c790f9000a1ad400180091d9d00e60078ea3003a00fc9d88f691e4e013401c8d8e80af0a1421180f4809b013400e4053801e00b464b404f93e20df4501402d805a01b40078d49022200040518a0a805b02bc00e802d009b000401f91ee805b003c016801d007e0084000804d1d46091c4b5946f095605d424184a31ed23c9c7ac863318e224ec47180f12d6e032c1a182fd072101360078d8f1d9e008432e958f115e22e4431402d801e00749d88f690cae) (ReplayFast.packedGroup 6 0x8dc0808223015e000c08b811d00f209e405280cb0e924e0c00293d70379032e3ac812b16a2048a052c6e50eb22d449f080a5043e0a2c06540bf82c60a42001c223039e040411b801904464f8401881cd0eaa000a057c01904460434080820100aa08dc00080af03d23f9c05f811d0122089c134811b0156007205fc223015e4f840e740af8032088c0868237020200c405580c50a6602bc00182370202088c00c810d006202ac0628533015e015410085291056045c160809103aa07fc3ea864503be3d1c02086c702d902be018800513161d62040c1f303ba123c084401980aa05cc0b181f90076088c14182370202080400c90a7010204cc1a69439252616cc29780af017e1a7c24f8713103605a205fc11501e102bea1c852f0ce21d649ad8241017d02060b1822305060a44040822702861d540a880ae828704540a141f9850608dc0fc8755031907e60e7822280330064053829080ab015411641ed82d609c40c7c48d02110156111810d00a905be05082088007000caf8811e821b08dc080803b008a073400180310eaa57c451a40558202015408697650402088c11b80c522ae02ac018900903f24f840f682150c1e082414885870b2e16640b788530456047429a874d044e0acc0c782cd04a508ae36684af275904367f3804701bb44640184055846e040411680b9017614cc1048009225a01541118201006215140d792f329c2000a057c10d015d02fe06e822b017d0a5603f815a846f06541114101844604040cac2d10051063608a811101ad050e08681428203088c3a781950e9e4f940c68241020106561118233046e03720bac1750329063e05b8155091e063a007c4b3001e089a149c535044d0a46a13883a851f123c113428390b20a0a121c6cf0485046e0b88099091a122c043808d27621d3c018406d80da046a027c06d009d043e036810e82b301b40ac428d80da4dfa090c06d02410a2603688bc850f01b421f428380da282a0e1c06d03850a0603689ba84ff01b41ef427d80da1de213dc06d0951030603680c0832301b40c8427980da499a13ac06d112509b6036888084d701b420c41e380da078a0b6c06d02d909860368bda84bb01b448f425380da25c2020c06d0081086e0369116842b01b43fd421380da26fa0fec06d179506b6036884e834701b45c3419d80da290a0b4c06d1095056e036884c824b01b45b640df80da29fa06dc06d160102f6036841a816b01b45d340b3842604141328086811725940fe404ba642094c11140218f421dd42f687eb282e4602004c4e7001200840cc8208804301b405e80090166008406d80b5008e00c40cc80df033a088c025811729c2000c210819b0bf60964045404b8012137c01080b50152066c02540df8062178c2ec85df0ba60eba06dc06d0012008405e84df008e02d405980db135a037c0d6835c81b701b4018808f023e0a940b440bd801202a402380bd00aa01b47f3910d135a023c09240bd815202f2059c06d001217942ec85df0ba602d40598fe709ce00c426f80db0c321be49ac87590eb6129ca24882b08b252ac056805d0446077c12f8813043608540cc819d0006010421089c481b717942ec85df0ba6451406d8707299502d62738200816701b40ad86d50df2540400485e50bc61b2405a93590c4218442ec85df0ba606641d883af033620a42cc80b3221a3fbc3dc89ac816701b49c980470b7611b4059879511da26b20adc0090bca17642ef85d302b61b5c32a86510c8e119401880ad076e451403d94ee82b700242f2821102b6208493680db09ce137c3af803105921a8c4c78fee82b7002406d84e7006244340ad926d103a0bcc051415b8012036c2738031221a137c10885e50eb25404414868b1fde056c1d494b281b717942ec85df0ba61afc8a240378b623782004c4df09ce00dc01080b900123f9c12e80310e3a3f3c06d8703034509767f384e70ca200c41d980b2801300dc27384df0012195432380310eb2036c69987b0801301b401084e7017200dc26f800900621fc438e825d1f9d002603684e70042139401b84df221a0984947800884c301b42eb85dd04c20026004875f0eb2205c425400984021a2c38e800884c3080435087591f7e20dc3c782d923aa199c85a425d8e0605a2004c06d08b61a2c004842503b5068e3438758804301b42728020806f139c0d181fb0a8600dc7f741a380da139c26c84e50bce1fec88681a281fb01b407e425b811e470448e830884b30f54123425180da181a127c06d17a509360368bc284970244113424780da2f42122c06d085d090e1e58000847f12cc113423d80da01dc5ed423b8fd6057c8fb87a506e508e603694e6846b01b421241df80da29b2091c283024506560ef8753001d02960528299032908c6b1b802a807301b401c8ab0845f01b452d41a7834e29aa113c06d0a1508163d4881d0e161c4410641e1864a008a0d5c5b50fe2103c11289a9028a57ec0d941758e9e1d44013415780da2da20a8c4830ce208ac11b82410202073c41280be81b701b43f884251096044a032c06d0355002e00580db0225002e3dd96df221a019497d821d0d421c94107801f02ea01a410284ad00150196107801f03c24ca44118d432011009e0ba8069091a01ca005c1e1130e002a011c027044e21043d48603124a3a3cb8a86ff0df2)))) (q (q (ReplayFast.packedGroup 6 0xd4c0218013019e03fc3558fbd02ee0672005c01104461f54bae893100160572008c2570446004412092150466346200ed6370b6a57ec0154019803207cc01880ab21ba4bcc9f697390402016400e8208803301ac00c80310156011c06284df001200a401a8067006500d6018804b1a6606c2019c019006202ac02380c503f6085427284d922de0cf200cc031042a00640268037015a05cc031803500661f4cad94037809a00640fd80310156080410a8049006a1fc483887a90682318419e8043202e0e9c1d8802b037e07ac01b81a5138606ac311403380d6001401981dd00be0a3a024c06b000a00cc0248dfd00a10136026815d035a0182026c04d046a05a4089404d803201ac002805d00fe0824a07806d01ee09f200cc06b000a00cc026878f0f221e2400c804f00aa089c0378169035a14d403f90e3041101be00c820100c2057411a853524da45fcaba405580d6001424781dd00ce0154089823d04b20982027c04d00321e243c8878f00d6001401981fb040208542fb88db009e156c037822700fa0f0c298835b0dd501be0fd8031091e12340ee816b038e135c29983af006d013e2fb85650412161c03f942d018205a40f74019806202ac061917b0bee0062026c06b000a00cc027804d042a017c033c15d00c21f540d64063806a069c0b9405f83f600c4025929d0966017c26b853109c218dc01a8a6b02e5017e01880ab0186405c06281191af2451c104404d80d60014019804f009a12cc29a852f0185013601880ab0c8a1a7c3c994ab0eca0134131404f83f600c40558201042a089c247848d03ba05ac02f84d709c20ebc02781eb0332018c299817280c708048b3870d0069013e322806b0d8a1fc43f98fcf0e3a1e4c02786870faa088c14696f680bf089c246816b0186046401880ab202e01ac0028185042d015e06881de80ab123c24681dd0eaa05aa028c227091e077201ac15d0069013e20184fa806709cc019404d843605a411a8060806f057413d803582b60182019c26f1ccd00be288803e804f09ac1ea80de801f01fc1044005800a003c02384e70186031436f86cd000a003c49984e70a6a009a007c005006600dc01a802f03ae011432792b3042a01342f88003003e08244558923100617940548f7b0a1200ac27189191f5e2cb4007811f009e355c847921f03a609e2026c04d00c612d408f403f807201dc563402f806e00d40018005096a06b40078ff50d36089caa580b3007e00bc2468265021100de0198005003e05d4113853522a6543402b926f001e4f1c089403385060634a108004804f1d4c0334005800a0a0c0e58027008a00148f74027800a0a0c08881f2803356a411640058002015400c8075010200a4002814b0cbe017c05d80b9004e191caf684e5020600dc01982c900624c7c151871d07ba04ea019c0010296001436782010c761e3c4e1828704d20b5415f809900de0492013c00100aa0064014814b00ea089c02880330e6e009a02fc01900520154000873900bd020600c8029003200d40ad805500ea0064000814b000a0804134873902d602641648d5703564c7a03ac01900aa000401a80030052052c35281ac80df1b0c86f82112f61017e000816b04d24ca404c401980aa0064004801f00be009c0898057044d017e02a80190012003c001926f0101006602a801900be1d6c3ac86a30005017e02f803100aa05ea02fc01900aa015c8ac8fe680af003c93793e08033015411380571fe2006400f802680af089c0f9816b00a2124445d81dc80ab015400f85330a6a015c00c81132652076a02bc0471fe2037202ac055006a0a5410440558232000410080351056000c02a85310b66096cbb294a50052077c3688041050202fc02186a880ab000401a805700aa00a40528d330119015e89d8201006600c431580bb09c2015c2848faf035901460f981ed000100ce00c80290c920b2400c80010e5200cc02f81271aae071c3ea87d3274500ce001801900ea05f4000872905aa09a416482fd0006092400c8075043a041c0418171013a025c0198d5700a201bc3dd84d281070afc00082d50d9e000c00c8081023220ac09280ab0492192416480450402097c050812d11fa078c3318185027e0314a2082e680eb000410081f304d20b24324808700521ca403a813681030064000808101ae1ce401440818002089c1388081031e05aa040c227000209a40178019000608041648649010201d40024081803200a203acd57263e1b0c09640578fe2056a017c171091a026200cc725044e000c10e810700020204299800f0d421d24138826903be046c0178105026e092403a8019016e0a1402b80f5054209e2017c00104e2089c10e810701061234019813902d6092405880d919de0e240174083843a041c09e81090d6609240aa8051050a33bc3788077032d0206392822700060874083800101021d543a4827104d2046c04180af02a604f408486b3049206240aa82850de6015c87c85110302062c1508b6e815f08742468033027205ac12480b101b2014414280cc810709c499481048103089c000827101060202034c54b048d019e141801f00d2044c085842900cd023613487350119029639487350269020e994800104d2021c046848f02e1015612a8002803302dc09b80d71e6a020a002c7390e5204e2001c01900aa) (q (ReplayFast.packedGroup 6 0x77c01b80a383a20942012c043001e3204012409f8102449a04ec1c50372094403b8011010206e41288077224e0042029c0530eae00a2008c2790022082a04dc3d50796082a036c06d012902660448028812f003ca9b80688127024c0144095823e0a0a020c0410505024e1498282806b00d4141409184960a0a047c0bb0505023629982828117149c14140898a5a0a0a043c11d050502160778282810303ac141407b80f60a0a03ec117050501e6073828280eb03a4141406d81da0a0a033c0b90505018e03c828280c30214141405d81c60a0a02bc0e10505012619a8224802f1d3c00b40438022070a020c089044d00f63518226806b024c113403388ba089a018c695044d008e13f820a80430f2c002401d88f61c52008c04900ee036c010801100ee008c1278057001e00c4020886103bd0046024817300ee07f40188023049e1ed4109805702ce004400782770082077c2da81e120aa44ccb3995fb123200a4097806b007a088c1138677092e093429380332c6e00742dc92c5098e162401a4033a0aa16d4019961a806b059c2da88cb0f6a1804385820505b20bbc0c1933501a5008e03b803100ae059c024806f004600d499981fd0b3e089c48c8172806b202c00780808047202c007807700fa00c402b806f0b6a1eb41f6880b00ee084c0b380110c02064c0248277266607f42f7805d00d200d448b80610ee2422407987550d421a1c34987490086008c1aa40358fd617fc00780350a5a05ca030c03100de01dc02b8167266607f42f797930aa5017603b805700de00c499981fd0bde202c014806902b63f6c844897b0ee21a142a9812f0261015e02482088023004401f4043af6a010cbc740238bc213140cf4011802200860248172802300440ef8021006100460189033002200c413b82090b6a50d412e4011801e01dc008805701b600dc01181de80af2ffc018402380460822008c011044e003c01880770426093c02480db032600dc10481df20aa44cc01e806912aa1fac49280c7003a02e41264049a06600c2010c03720660942008c06900ee093c0088049001e00c43f58955124a008402b81df00da5dd202bc69f0db9008601890ff04110046007803100ee0174010869f00ae168c117895502ce02447de80f3124a0ce400840578d3e16c43f5800f0062246c4928fd50ee2015ca6e904900ee036a02bc5f5001e25ec342903b0aa606840b240218dde003c0ef81690b421dd43d09775004225f4365892f235a121a010c82d004100c603a8087001e015c033807704260944045824f07d2018c4be892f00c2088c16182830062077c28f808080634714018406180ce01d4128816300ee084c043800f00c2023414196db011e451c82981df01ca15b40fe80fb124a248ca988808811b015c007808700ee022c12783e900c625fc487806100ce09dc28a84f50442089c29780950d463fa425c8254811701d4128901900cd01d60c98275001e0184033807700ae0f9c06a815f0352227c4c18063049e008c03740638dde5b12030c0610051015e030802900ae089c03a803f00ce0f34111800f0b6609dc04381f5011602f40318cdd02d211d45ef81728117019c1e6822301fa16f4161828280eb019c02b8227007e01d480c8250810f01dc05a407582fe01be01b81de80af01d402e806f001e019c030807701b6084c01481e100ad020e047828280eb01d401f40818ec201a203ac061005201d403380fd0b7a0af4141407584a2202c13b80bd001e0184014848300ce01dc13a80750b4a167c0ef81fd151601f60348955034501d603b83ed0326003c03a824d0a4a12fc03483d501f208ea03ac1730be60fb40c9800f0bfa14b403487eb006a25a49384067801e019c104806f80ee01fc127406780d2082403b8067050601844058029016a0fa44aa87eb23722494036c97b207617d40369271100a088436581b50031019e03b81c5045d018e1f483e704d9018613a800f00ee0184127902112f640ec03b824f13d601a2030c07f0e4a09dc034820902e60974047805f87aa001202ec077049d01660a5800080ab1d3c028c00f0225013e697848b092234b2026cee91dca123469840078966089c0028007009a2364246826f1a31001e2598227000a001c027849111a9013e46b8004800f122c2478006809b09bc736404b8052144c126404980ee07f2021c2eb017900de00780d0804721043d4802303c255bc9ab965d03ae5d6c1114035912a4134408880f0dca15ec2bb81a928aa172a019cac912cd00c64818226803f083c002401b8d161a5c04581fe801f006c007801f07aa0982016c10702e5003e060800f02ba030407e81e08037027c123401385b2173c04d400b8036002c979801301d605e2005c00b029e103c15a400b821e002c0a786210c4a186401886152eca00b41118219056607249798229016500b600981592a7e023c032401b80621ae43128043005a006c09481e6805b010c009814f0c4a3724207803302b200c436f80310d7200b40a780430c4a004c2fd82b300161864bb282190d42472c104403380621b54087401380621ae401681728017002c0a792f3080e0ad2005c6210c32184431287dd2a0a004c00581588027053c009833d18c20d0436080430c4a029c2fd917a80275414008814f0c3218440fb840703360ac405182b510a2) (ReplayFast.packedGroup 5 0x141338022803732d40db8758800701a4111800300420ae40ab400380d2006c001820f0796084c050820900c60f8200ac06b00d1004e919803e801700dc013800b00ce004c3af820100d20134035401380ce00dc01386d70daa00540eb93e52566004c96c804d0c7900560338037001e0024013800b002a001c3a292f3180e0136032808300c6000c044820e806f01a404d800b005201641ff8005011e003c01b815b000615d4012403780e21cf4039402780d2013404f81df25e600140108037004d013604f81df001601a4026809500ca020c00d8003006e0f2c06d404d832a088c04a80258106082200dc75f262e0142005c01b00d201dc32180550db6552c005401b80be080404780670116006400f8025048a020c03d92f3005207c401586a1295e013400d408b80d201de9d8806b804200e202fd3e100b7006410780250052000c028404f88fa01d4283404d8412509c0a64023847e013c026401d803a008a024c01d1595010e00e8a24807300741054033803a2b52012c069041e016a00ec01d00d2027405382510376024402f401d8066167c034809d0086003c03b801d0192012402b808500f201ac0ef8213007202241228c771236009448b85c5005224242154089ac6e00ac0a28061030901ae021801d00920204025c03704a101260518042803b010c0e8807704260124126809d04a200dc0dd81df003a00a4012808d012a0644047806700c608c200ec251006e077c0dd8077042601241268069013a010c0078725009600e425f808b003a458c919850712aa056c3878595041a0642025c06900be11cc28b8251006e077c0dd80770426012412680330b3e01a404e806b00c6020c03082230cee125447c868518ee0644b1b8067005501262658069013a00cc021800f00ee029c128803703be16d4044824f190200a41e4804b0a3615442e2914f025e0122044c09d04a200dc0ef81bb032600cc2cf80690bde1504021800f00ee1fac91d8551032200a44a787eb101617fc00780b5051242a48fb897b08e6249c01c84bb011208ea051c1bb0145027604e8077045d00ce04e8077045e01dc0fe80a5015200cc3f880770346180c2d78543008601a41e9804b128e02ac3d480ad2a3a050420781b3274a0012056c077042615f402140ab815200cc03b81a300d20f4c02181df035a08e405a836b040d012e03b81a300d20f4c1e486df000100ce0348149015216bc03b82130086103c4c7827b0e2e419401c85390f22012c1e4856904064e7401940a9814e0944054815b17ea01ba054c1210051029e0e88042814b01dc0fe8043014e583405240a780ee010c0d18025014b))) (q (ReplayFast.packedGroup 4 0x44064808500ae01e401f802f005612f4239907902c244c400b890b121a012437289010d0a23ec2f5859f21e6114409784cf0926061c36586710b6a05a4029400780fa0042001c0130006000400580390066004c1288221001e00440648007013200fc83c890f12fe07040218069001a32dc0ef913304e9002e0078093002a0104003c045008e007c0058006802b00048ab80108027004401c8081057609e2008c033001e00648938001007203f4008803f003a088413c80690fd6474400a94f080230264008803b070a004c0d785e3009d006601c82512a4601a400c80830041006601c82cd0445005e84e8096802b024c01a809480270e141484011813201b2005c019002e00a2002c84100510006002800100130744016400580020af4169815680030004043801480070184104400180060004002803d00624f7c02a805a800b002c00240018006002c0008005002a4ec402a816a8003000c033808f00020024008809527620154100912d00b607940124011802201a2000c06900020046979806a800300a428b80690d9e000c005801107960004ab580128007002c001800580520b5415f81568007019c00580090036001497980090016019c00d800500d2023c001808300460f2c109816e804701ec0129427005607640de89ae800b) (q (ReplayFast.packedGroup 2 0x9e400480038006001c00580050096077a005c1470071001e03f800380260824009825100de001c0018011007200cc009825107ca002c0068279001e01d407e805d005644c40249133011201a413a83c70d6d003e0008221007e00bc23986ef002d003600080070006002c01c8033002609441f280fd0442) (ReplayFast.packedGroup 0 0xe403480010006182c1214003807200141638002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38579 : (runProg 6 (evenMask 217) (s38579,get4 s38579 0) p38579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h70 h78 h88 h92 h93 h112 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3180,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z968,(R (R Z4821 u48 48) u112 112),Z968,Z968⟩,⟨Z1606,(R (R Z5854 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7401 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z176,Z3420,Z176,Z176⟩,⟨(R u24 Z1153 24),(R Z5064 u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1833,(R Z6412 u92 92),Z1833,Z1833⟩,⟨Z2652,Z7488,Z2652,Z2652⟩⟩,⟨⟨Z350,Z3672,Z350,Z350⟩,⟨Z1309,(R (R Z5272 u48 48) u112 112),Z1309,Z1309⟩,⟨Z2038,Z6749,Z2038,Z2038⟩,⟨Z2819,(R Z7688 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z593,Z3885,Z593,Z593⟩,⟨Z1428,Z5583,Z1428,Z1428⟩,⟨(R u107 Z2227 107),Z7103,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2970,Z7815,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R Z4911 u78 78),Z991,Z991⟩,⟨(R u16 Z1628 16),Z5994,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2515 113),Z7421,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z193,Z3472,Z193,Z193⟩,⟨Z1188,(R Z5115 u78 78),Z1188,Z1188⟩,⟨Z1875,(R Z6496 u92 92),Z1875,Z1875⟩,⟨Z2672,Z7534,Z2672,Z2672⟩⟩,⟨⟨Z406,Z3715,Z406,Z406⟩,⟨Z1325,(R Z5310 u126 126),Z1325,Z1325⟩,⟨(R Z2074 u48 48),Z6797,(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨Z2838,(R Z7734 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4234 u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1499 93),(R (R Z5646 u48 48) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 Z2245 43),Z7191,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1007 24),(R (R Z4974 u48 48) u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1675 u80 80) u88 88),Z6214,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z7449 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3545,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u24 Z1206 24),(R Z5162 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z1924 109),Z6574,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7594 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,Z3818,Z489,Z489⟩,⟨(R Z1359 u92 92),Z5378,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6848,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2861,(R Z7763 u92 92),Z2861,Z2861⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4572 u48 48) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1519,(R Z5759 u126 126),Z1519,Z1519⟩,⟨(R u45 Z2306 45),Z7221,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3070⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3337,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R (R Z5024 u48 48) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1774,Z6332,Z1774,Z1774⟩,⟨(R u113 Z2603 113),Z7467,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z3582,Z329,Z329⟩,⟨(R Z1275 u29 29),Z5196,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u70 Z1984 70),Z6638,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R (R Z2785 u86 86) u126 126),Z7610,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z3863,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1411 u92 92),(R Z5417 u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,Z6880,Z2201,Z2201⟩,⟨Z2893,Z7782,Z2893,Z2893⟩⟩,⟨⟨(R u22 Z894 22),(R Z4752 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1580,(R (R Z5807 u48 48) u112 112),Z1580,Z1580⟩,⟨(R u109 Z2325 109),(R Z7255 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3184,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,Z4846,Z972,Z972⟩,⟨(R u93 Z1610 93),(R Z5858 u126 126),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2495 49),Z7406,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,Z3451,Z180,Z180⟩,⟨(R u24 Z1157 24),(R (R Z5071 u78 78) u126 126),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1847,Z6422,Z1847,Z1847⟩,⟨Z2660,Z7513,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z358 16),Z3680,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1313,Z5276,Z1313,Z1313⟩,⟨Z2046,Z6760,Z2046,Z2046⟩,⟨Z2823,(R Z7694 u92 92),Z2823,Z2823⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4002,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1432,Z5614,Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z7138,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2982,Z7836,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z995 24),Z4925,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u24 Z1636 24),Z6014,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2519 113),Z7437,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3495,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1192,(R Z5128 u78 78),Z1192,Z1192⟩,⟨Z1880,Z6528,Z1880,Z1880⟩,⟨Z2676,Z7538,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1338,Z5336,Z1338,Z1338⟩,⟨Z2081,(R Z6808 u92 92),Z2081,Z2081⟩,⟨(R u24 Z2844 24),(R Z7738 u92 92),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z750,Z4276,Z750,Z750⟩,⟨(R u93 Z1504 93),Z5669,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u43 Z2252 43),Z7195,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3311 u112 112) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R (R Z4986 u48 48) u112 112),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6230,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z7453,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3553,Z300,Z300⟩,⟨(R u24 Z1210 24),(R (R Z5176 u78 78) u126 126),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1939,Z6582,Z1939,Z1939⟩,⟨Z2731,Z7598,Z2731,Z2731⟩⟩,⟨⟨Z501,Z3829,Z501,Z501⟩,⟨Z1365,(R (R Z5385 u48 48) u112 112),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,Z7769,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4656 u48 48) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u22 Z1533 22),(R Z5772 u126 126),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2311 45),Z7226,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3076⟩⟩,⟨⟨⟨Z139,Z3353,Z139,Z139⟩,⟨(R u24 (R u22 Z1099 22) 24),(R (R Z5037 u48 48) u112 112),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z1779,Z6344,Z1779,Z1779⟩,⟨(R u113 Z2614 113),Z7472,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z333,Z3608,Z333,Z333⟩,⟨(R Z1280 u29 29),Z5225,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨(R u70 Z1989 70),Z6680,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2795,Z7618,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),Z3873,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1416,(R (R Z5546 u48 48) u112 112),Z1416,Z1416⟩,⟨Z2205,Z7069,Z2205,Z2205⟩,⟨(R u113 Z2928 113),Z7787,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z930 u86 86),(R Z4767 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1590,(R (R Z5818 u48 48) u112 112),Z1590,Z1590⟩,⟨Z2329,Z7261,Z2329,Z2329⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3235,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R (R Z4878 u48 48) u112 112),Z982,Z982⟩,⟨(R u93 Z1614 93),(R (R (R Z5866 u48 48) u112 112) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2507 113),Z7410,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3456,Z185,Z185⟩,⟨Z1161,(R Z5078 u78 78),Z1161,Z1161⟩,⟨Z1856,Z6434,Z1856,Z1856⟩,⟨Z2664,(R Z7526 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3686,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1317,Z5297,Z1317,Z1317⟩,⟨Z2050,(R Z6783 u92 92),Z2050,Z2050⟩,⟨Z2830,Z7701,Z2830,Z2830⟩⟩,⟨⟨Z618,(R Z4052 u78 78),Z618,Z618⟩,⟨Z1437,(R Z5630 u126 126),Z1437,Z1437⟩,⟨(R u107 Z2236 107),Z7142,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2992,Z7844,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3268,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z4939,Z999,Z999⟩,⟨(R u16 Z1641 16),(R Z6132 u92 92),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2524 49),Z7441,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R Z5150 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1885,(R Z6552 u92 92),Z1885,Z1885⟩,⟨Z2680,Z7565,Z2680,Z2680⟩⟩,⟨⟨Z471,Z3763,Z471,Z471⟩,⟨Z1343,Z5349,Z1343,Z1343⟩,⟨Z2088,Z6813,Z2088,Z2088⟩,⟨(R u24 Z2850 24),(R Z7745 u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4404 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1509 93),(R (R Z5698 u48 48) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2276 107),Z7200,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4997 u48 48) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1742,Z6306,Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z7457,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3564,Z309,Z309⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R (R Z5184 u48 48) u78 78) u112 112),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨(R Z1965 u6 6),Z6590,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u22 Z2750 22),Z7602,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z508 u78 78),Z3843,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1397,Z5399,Z1397,Z1397⟩,⟨Z2177,Z6857,Z2177,Z2177⟩,⟨Z2878,Z7774,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4696 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u22 Z1537 22),(R (R (R Z5781 u48 48) u112 112) u126 126),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2316 109),Z7244,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3080⟩⟩,⟨⟨⟨Z164,Z3382,Z164,Z164⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R Z5047 u48 48) u112 112),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1784,Z6352,Z1784,Z1784⟩,⟨Z2628,Z7477,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3633,Z340,Z340⟩,⟨(R u93 Z1286 93),(R (R Z5242 u48 48) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2017,Z6696,Z2017,Z2017⟩,⟨Z2809,Z7623,Z2809,Z2809⟩⟩,⟨⟨(R u107 Z558 107),Z3877,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1420,(R (R Z5567 u48 48) u112 112),Z1420,Z1420⟩,⟨(R u43 Z2212 43),Z7078,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z7791,Z2946,Z2946⟩⟩,⟨⟨(R Z934 u86 86),Z4785,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1596 u29 29),(R (R (R Z5830 u48 48) u112 112) u126 126),(R Z1596 u29 29),(R Z1596 u29 29)⟩,⟨(R u45 Z2337 45),Z7271,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3241,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R (R Z4895 u48 48) u112 112),Z986,Z986⟩,⟨Z1618,(R Z5872 u126 126),Z1618,Z1618⟩,⟨(R u113 Z2511 113),Z7415,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3463,Z189,Z189⟩,⟨Z1167,(R Z5105 u78 78),Z1167,Z1167⟩,⟨Z1866,Z6444,Z1866,Z1866⟩,⟨Z2668,(R Z7530 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u70 Z383 70),Z3708,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1321,(R (R Z5303 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2056,Z6788,Z2056,Z2056⟩,⟨Z2834,Z7728,Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4169 u48 48) u78 78) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5640,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2240 107),Z7167,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2996,Z7851,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3275,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,(R (R Z4947 u48 48) u112 112),Z1003,Z1003⟩,⟨Z1655,Z6174,Z1655,Z1655⟩,⟨(R u49 Z2528 49),(R Z7445 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z277 70),Z3519,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z5154 u78 78),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1889,(R Z6562 u92 92),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z7588 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z480,Z3795,Z480,Z480⟩,⟨Z1353,Z5362,Z1353,Z1353⟩,⟨(R Z2097 u112 112),(R Z6843 u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u24 Z2856 24),(R Z7755 u92 92),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4452 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1515 93),(R Z5707 u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2297 45),Z7216,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5015,Z1042,Z1042⟩,⟨Z1768,Z6314,Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z7462,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z323,Z3575,Z323,Z323⟩,⟨(R u24 Z1218 24),(R (R Z5188 u78 78) u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u70 Z1976 70),Z6598,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2781 u126 126),Z7606,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨(R Z1407 u92 92),(R (R Z5409 u48 48) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2196,Z6870,Z2196,Z2196⟩,⟨(R Z2889 u88 88),Z7778,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4704 u48 48) u112 112) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R Z5786 u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2321 109),(R Z7249 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3092⟩⟩,⟨⟨⟨Z172,Z3412,Z172,Z172⟩,⟨(R u24 Z1149 24),(R Z5052 u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u107 Z1819 107),Z6386,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z7482,Z2648,Z2648⟩⟩,⟨⟨Z346,Z3653,Z346,Z346⟩,⟨(R u93 Z1293 93),(R (R Z5253 u48 48) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2022,Z6710,Z2022,Z2022⟩,⟨Z2815,Z7629,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z577 16),Z3881,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1424,(R (R Z5578 u48 48) u112 112),Z1424,Z1424⟩,⟨(R u43 Z2222 43),Z7091,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2962,Z7796,Z2962,Z2962⟩⟩,⟨⟨Z958,Z4790,Z958,Z958⟩,⟨(R u93 Z1602 93),(R (R Z5844 u48 48) u112 112),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z7291,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3181,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z4822,Z969,Z969⟩,⟨Z1607,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1607,Z1607⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7402,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z177,Z3432,Z177,Z177⟩,⟨(R u24 Z1154 24),(R Z5065 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1837,Z6414,Z1837,Z1837⟩,⟨Z2653,Z7492,Z2653,Z2653⟩⟩,⟨⟨Z351,Z3674,Z351,Z351⟩,⟨Z1310,Z5273,Z1310,Z1310⟩,⟨Z2041,Z6751,Z2041,Z2041⟩,⟨Z2820,(R Z7689 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z606,Z3886,Z606,Z606⟩,⟨Z1429,(R (R Z5593 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u107 Z2228 107),Z7105,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2972,Z7831,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3260,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,(R Z4912 u78 78),Z992,Z992⟩,⟨(R u24 Z1630 24),Z6006,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2516 113),Z7422,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3488,Z194,Z194⟩,⟨Z1189,(R Z5117 u78 78),Z1189,Z1189⟩,⟨Z1876,Z6498,Z1876,Z1876⟩,⟨Z2673,Z7535,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),Z3716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,Z5328,Z1326,Z1326⟩,⟨Z2076,Z6800,Z2076,Z2076⟩,⟨Z2839,(R Z7735 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4236 u48 48) u112 112),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u93 Z1500 93),Z5647,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u43 Z2246 43),(R Z7192 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3297,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1008 24),Z4981,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z6218,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2549 113),(R Z7450 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),Z3546,(R (R (R u70 Z297 70) u78 78) u86 86),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨(R u24 Z1207 24),(R (R Z5163 u78 78) u126 126),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z1925 109),Z6576,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7595 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,⟨Z1360,Z5379,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z7764 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z785 16),Z4576,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u22 Z1530 22),(R (R Z5763 u48 48) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2307 45),Z7222,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3073⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3339,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1091 u86 86),(R (R Z5031 u48 48) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1775,Z6334,Z1775,Z1775⟩,⟨(R u113 Z2604 113),Z7468,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z3585,Z330,Z330⟩,⟨(R Z1276 u29 29),Z5198,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u70 Z1985 70),Z6650,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R Z2786 u86 86) u126 126),Z7612,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z3864,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,(R (R Z5516 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2202,Z7040,Z2202,Z2202⟩,⟨(R u49 Z2902 49),Z7783,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z907,(R Z4754 u78 78),Z907,Z907⟩,⟨Z1581,(R (R Z5808 u48 48) u112 112),Z1581,Z1581⟩,⟨(R u109 Z2326 109),(R Z7256 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,(R (R Z4863 u48 48) u112 112),Z979,Z979⟩,⟨(R u93 Z1611 93),(R (R Z5863 u48 48) u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2496 49),Z7407,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z181,Z3452,Z181,Z181⟩,⟨(R u24 Z1158 24),(R Z5072 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1849,Z6426,Z1849,Z1849⟩,⟨Z2661,(R Z7522 u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u24 Z359 24),Z3682,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1314,(R (R Z5280 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2047,Z6779,Z2047,Z2047⟩,⟨Z2827,(R Z7695 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4030 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1433,(R Z5615 u126 126),Z1433,Z1433⟩,⟨(R u107 Z2233 107),Z7139,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2986,Z7837,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3264,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z996 24),Z4927,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u16 Z1637 16),Z6018,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2520 113),Z7438,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3496,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1193,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1193,Z1193⟩,⟨Z1882,Z6532,Z1882,Z1882⟩,⟨Z2677,Z7545,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z449 65),Z3733,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1340,Z5339,Z1340,Z1340⟩,⟨Z2082,Z6809,Z2082,Z2082⟩,⟨Z2846,(R Z7739 u92 92),Z2846,Z2846⟩⟩,⟨⟨Z761,(R (R Z4294 u48 48) u112 112),Z761,Z761⟩,⟨(R u93 Z1505 93),(R (R Z5675 u48 48) u112 112),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2270 107),Z7196,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3313 u112 112) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z4988,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6296,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z7454,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3555,Z302,Z302⟩,⟨(R u24 Z1211 24),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,⟨Z2734,Z7599,Z2734,Z2734⟩⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,⟨Z1371,Z5389,Z1371,Z1371⟩,⟨Z2155,Z6853,Z2155,Z2155⟩,⟨Z2872,Z7771,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4674 u48 48) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u22 Z1534 22),(R (R Z5774 u48 48) u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2312 45),(R Z7238 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3077⟩⟩,⟨⟨⟨Z141,Z3355,Z141,Z141⟩,⟨(R u22 Z1100 22),(R (R Z5042 u48 48) u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1780,Z6346,Z1780,Z1780⟩,⟨(R u113 Z2616 113),Z7473,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z3613,Z334,Z334⟩,⟨(R u93 Z1281 93),(R (R Z5230 u48 48) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1990,Z6688,Z1990,Z1990⟩,⟨Z2796,Z7619,Z2796,Z2796⟩⟩,⟨⟨(R u107 Z554 107),Z3874,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1417,Z5547,Z1417,Z1417⟩,⟨Z2206,(R Z7072 u92 92),Z2206,Z2206⟩,⟨(R u113 Z2930 113),Z7788,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z931 u86 86),Z4774,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1591,(R (R Z5823 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z7263,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R (R Z4884 u48 48) u112 112),Z983,Z983⟩,⟨Z1615,(R (R Z5867 u48 48) u112 112),Z1615,Z1615⟩,⟨(R u113 Z2508 113),Z7412,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3458,Z186,Z186⟩,⟨Z1163,(R (R (R Z5083 u48 48) u78 78) u112 112),Z1163,Z1163⟩,⟨Z1858,Z6438,Z1858,Z1858⟩,⟨Z2665,(R Z7527 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u24 Z372 24),Z3691,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1318,(R (R Z5298 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2052,Z6784,Z2052,Z2052⟩,⟨Z2831,Z7702,Z2831,Z2831⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4102 u48 48) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1439,(R (R Z5633 u48 48) u112 112),Z1439,Z1439⟩,⟨(R u107 Z2237 107),Z7143,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2993 u126 126),Z7845,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3269,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),Z4940,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),Z6134,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u49 Z2525 49),Z7442,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),(R Z5151 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1886,(R Z6554 u92 92),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z7578 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z3765,Z472,Z472⟩,⟨Z1350,Z5353,Z1350,Z1350⟩,⟨Z2091,Z6833,Z2091,Z2091⟩,⟨Z2852,(R Z7746 u92 92),Z2852,Z2852⟩⟩,⟨⟨(R Z774 u80 80),Z4406,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1510 93),(R (R Z5699 u48 48) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u107 Z2277 107),Z7201,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z4999,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1754,Z6308,Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z7458,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z310,Z3566,Z310,Z310⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (R (R (R Z5185 u48 48) u78 78) u112 112) u126 126),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨(R Z1967 u6 6),Z6592,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2754 22),Z7603,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z509,Z3847,Z509,Z509⟩,⟨Z1400,Z5402,Z1400,Z1400⟩,⟨Z2178,Z6863,Z2178,Z2178⟩,⟨Z2880,Z7775,Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4698 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1538,(R (R Z5782 u48 48) u112 112),Z1538,Z1538⟩,⟨(R u109 Z2317 109),Z7246,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3083⟩⟩,⟨⟨⟨Z165,Z3385,Z165,Z165⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (R Z5048 u48 48) u112 112),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨(R u43 Z1789 43),(R Z6364 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,Z7478,Z2645,Z2645⟩⟩,⟨⟨Z341,Z3637,Z341,Z341⟩,⟨(R u93 Z1287 93),Z5244,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2018,Z6698,Z2018,Z2018⟩,⟨Z2810,Z7625,Z2810,Z2810⟩⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,⟨Z1421,Z5571,Z1421,Z1421⟩,⟨(R u43 Z2213 43),Z7079,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,Z7792,Z2952,Z2952⟩⟩,⟨⟨Z936,Z4786,Z936,Z936⟩,⟨(R u93 Z1599 93),(R (R Z5831 u48 48) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2338 45),Z7279,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3244,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R (R Z4896 u48 48) u112 112) u126 126),Z988,Z988⟩,⟨Z1623,Z5972,Z1623,Z1623⟩,⟨(R u113 Z2512 113),Z7417,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3464,Z190,Z190⟩,⟨Z1185,(R (R (R Z5110 u48 48) u78 78) u112 112),Z1185,Z1185⟩,⟨Z1869,Z6446,Z1869,Z1869⟩,⟨Z2669,Z7531,Z2669,Z2669⟩⟩,⟨⟨Z386,Z3710,Z386,Z386⟩,⟨Z1322,(R (R Z5304 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2061,Z6789,Z2061,Z2061⟩,⟨Z2835,Z7729,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5643 u48 48) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2241 107),Z7168,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2997 u126 126),Z7852,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3277,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4949,Z1004,Z1004⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6182,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2529 49),(R Z7446 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3524,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (R Z5155 u78 78) u126 126),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1890,(R Z6564 u92 92),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z7590 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,Z3797,Z483,Z483⟩,⟨(R Z1354 u92 92),Z5375,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2099 u112 112),(R Z6844 u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u24 Z2858 24),(R Z7759 u92 92),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4494 u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1516 93),(R (R Z5756 u48 48) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2298 45),(R Z7217 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1068 u29 29),(R (R Z5016 u48 48) u112 112),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1769,Z6316,Z1769,Z1769⟩,⟨(R u49 Z2586 49),Z7464,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z324,Z3578,Z324,Z324⟩,⟨(R u24 Z1219 24),(R (R Z5190 u78 78) u126 126),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u70 Z1979 70),Z6600,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R (R Z2782 u86 86) u126 126),Z7607,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z3860,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1408 u92 92),(R (R (R Z5410 u48 48) u112 112) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2197,Z6871,Z2197,Z2197⟩,⟨(R Z2890 u88 88),Z7779,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4706 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R (R Z5791 u48 48) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z7251 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3095⟩⟩,⟨⟨⟨Z173,Z3413,Z173,Z173⟩,⟨(R u24 Z1150 24),(R Z5059 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u107 Z1827 107),Z6394,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2649,Z7484,Z2649,Z2649⟩⟩,⟨⟨Z347,Z3654,Z347,Z347⟩,⟨Z1304,Z5268,Z1304,Z1304⟩,⟨Z2025,Z6712,Z2025,Z2025⟩,⟨Z2816,Z7630,Z2816,Z2816⟩⟩,⟨⟨Z579,Z3882,Z579,Z579⟩,⟨Z1425,(R (R (R Z5579 u48 48) u112 112) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2224 43),Z7092,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2963,Z7807,Z2963,Z2963⟩⟩,⟨⟨Z959,(R (R Z4794 u48 48) u112 112),Z959,Z959⟩,⟨Z1603,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1603,Z1603⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7292,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3182,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R (R Z4833 u48 48) u112 112),Z970,Z970⟩,⟨Z1608,(R (R Z5856 u48 48) u112 112),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7403,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z178,Z3434,Z178,Z178⟩,⟨(R u24 Z1155 24),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1840,Z6416,Z1840,Z1840⟩,⟨Z2654,Z7497,Z2654,Z2654⟩⟩,⟨⟨Z352,Z3675,Z352,Z352⟩,⟨Z1311,Z5274,Z1311,Z1311⟩,⟨Z2043,Z6755,Z2043,Z2043⟩,⟨Z2821,(R Z7691 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3976,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1430,(R Z5596 u126 126),Z1430,Z1430⟩,⟨(R u107 Z2229 107),Z7125,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,Z7833,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3261,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,(R (R (R Z4916 u48 48) u78 78) u112 112),Z993,Z993⟩,⟨(R u16 Z1631 16),Z6008,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2517 113),(R Z7434 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3489,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1190,(R (R (R Z5122 u48 48) u78 78) u112 112),Z1190,Z1190⟩,⟨Z1877,Z6518,Z1877,Z1877⟩,⟨Z2674,Z7536,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z434 65),Z3718,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5333,Z1327,Z1327⟩,⟨Z2078,Z6801,Z2078,Z2078⟩,⟨Z2840,(R Z7736 u92 92),Z2840,Z2840⟩⟩,⟨⟨Z724,Z4266,Z724,Z724⟩,⟨(R u93 Z1501 93),(R Z5648 u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u43 Z2250 43),Z7193,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3299,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1009,Z4982,Z1009,Z1009⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z6222,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2550 113),(R Z7451 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),Z3547,(R (R (R u70 Z298 70) u78 78) u86 86),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R u24 Z1208 24),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z1930 109),Z6578,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7596 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z499,Z3825,Z499,Z499⟩,⟨Z1361,(R Z5380 u126 126),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6850,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,(R Z7765 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4604 u48 48) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1531,(R (R Z5769 u48 48) u112 112),Z1531,Z1531⟩,⟨(R u45 Z2309 45),Z7223,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3074⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3351,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),Z5032,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z1776,Z6336,Z1776,Z1776⟩,⟨(R u113 Z2605 113),Z7469,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3586,Z331,Z331⟩,⟨Z1278,(R (R Z5203 u48 48) u112 112),Z1278,Z1278⟩,⟨(R u70 Z1987 70),Z6658,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2787,Z7613,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),Z3866,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,(R (R Z5527 u48 48) u112 112),Z1414,Z1414⟩,⟨Z2203,Z7044,Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z7784,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z923,(R Z4758 u78 78),Z923,Z923⟩,⟨Z1582,(R (R (R Z5809 u48 48) u112 112) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z7257,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,Z4864,Z980,Z980⟩,⟨(R u93 Z1612 93),(R (R (R Z5864 u48 48) u112 112) u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u49 Z2505 49),Z7408,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3454,Z182,Z182⟩,⟨Z1159,(R Z5075 u78 78),Z1159,Z1159⟩,⟨Z1850,Z6428,Z1850,Z1850⟩,⟨Z2662,(R Z7523 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3683,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1315,(R (R Z5287 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2048,Z6780,Z2048,Z2048⟩,⟨Z2828,(R Z7696 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4031 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1434,(R (R Z5620 u48 48) u112 112),Z1434,Z1434⟩,⟨(R u107 Z2234 107),Z7140,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2987,Z7838,Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z35,Z3265,Z35,Z35⟩,⟨Z997,(R (R Z4932 u48 48) u112 112),Z997,Z997⟩,⟨Z1638,Z6118,Z1638,Z1638⟩,⟨(R u113 Z2521 113),Z7439,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3498,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1194,(R Z5135 u78 78),Z1194,Z1194⟩,⟨Z1883,(R Z6534 u92 92),Z1883,Z1883⟩,⟨Z2678,Z7557,Z2678,Z2678⟩⟩,⟨⟨Z455,Z3735,Z455,Z455⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨Z2085,Z6811,Z2085,Z2085⟩,⟨(R u24 Z2847 24),(R Z7740 u92 92),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z764,(R (R Z4296 u48 48) u112 112),Z764,Z764⟩,⟨(R u93 Z1506 93),(R (R Z5682 u48 48) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2271 107),Z7197,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3314 u112 112) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z4989 u126 126),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6298,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z7455,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3557,Z305,Z305⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R Z5181 u78 78) u126 126),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1955,Z6586,Z1955,Z1955⟩,⟨Z2748,Z7600,Z2748,Z2748⟩⟩,⟨⟨(R Z506 u78 78),Z3831,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,(R (R Z5392 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2175,Z6854,Z2175,Z2175⟩,⟨Z2874,Z7772,Z2874,Z2874⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),(R (R Z4676 u48 48) u112 112),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1535,(R (R Z5779 u48 48) u112 112),Z1535,Z1535⟩,⟨(R u109 Z2313 109),Z7239,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3078⟩⟩,⟨⟨⟨Z160,Z3357,Z160,Z160⟩,⟨(R u22 Z1104 22),Z5044,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1781,Z6348,Z1781,Z1781⟩,⟨(R u113 Z2617 113),Z7474,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z335,Z3620,Z335,Z335⟩,⟨Z1283,Z5234,Z1283,Z1283⟩,⟨Z1996,Z6690,Z1996,Z1996⟩,⟨Z2797,Z7621,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z556 107),Z3875,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1418,(R Z5549 u126 126),Z1418,Z1418⟩,⟨(R u43 Z2210 43),Z7073,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2937 113),Z7789,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4779 u48 48) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1592,(R (R Z5828 u48 48) u112 112),Z1592,Z1592⟩,⟨(R u45 Z2335 45),Z7264,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,(R (R Z4889 u48 48) u112 112),Z984,Z984⟩,⟨Z1616,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1616,Z1616⟩,⟨(R u113 Z2509 113),(R Z7413 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3460,Z187,Z187⟩,⟨Z1164,(R Z5084 u78 78),Z1164,Z1164⟩,⟨Z1862,Z6440,Z1862,Z1862⟩,⟨Z2666,(R Z7528 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3696,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1319,Z5300,Z1319,Z1319⟩,⟨Z2053,Z6786,Z2053,Z2053⟩,⟨Z2832,Z7703,Z2832,Z2832⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4104 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1493 93),(R (R Z5638 u48 48) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2238 107),Z7144,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2994 u126 126),Z7847,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3271,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),Z4942,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u24 Z1643 24),Z6156,(R u24 Z1643 24),(R u24 Z1643 24)⟩,⟨(R u49 Z2526 49),Z7443,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5152 u48 48) u78 78) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1887,(R Z6556 u92 92),Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z7584,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨Z1351,(R (R Z5358 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2094,(R Z6839 u92 92),Z2094,Z2094⟩,⟨(R u24 Z2853 24),(R Z7747 u92 92),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z775 u80 80),Z4422,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1513 93),(R (R (R Z5700 u48 48) u112 112) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u107 Z2278 107),(R Z7205 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5000 u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1755,(R Z6310 u92 92),Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z7459,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3570,Z320,Z320⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R (R Z5186 u48 48) u78 78) u112 112),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨(R Z1969 u6 6),Z6594,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2763,Z7604,Z2763,Z2763⟩⟩,⟨⟨(R Z510 u78 78),Z3854,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1403,(R (R Z5403 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2179,Z6867,Z2179,Z2179⟩,⟨Z2883,Z7776,Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4700 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u22 Z1539 22),Z5783,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2319 109),Z7247,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3089⟩⟩,⟨⟨⟨Z166,Z3386,Z166,Z166⟩,⟨(R u22 (R Z1120 u6 6) 22),(R (R (R Z5049 u48 48) u112 112) u126 126),(R u22 (R Z1120 u6 6) 22),(R u22 (R Z1120 u6 6) 22)⟩,⟨(R u107 Z1815 107),Z6366,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,Z7479,Z2646,Z2646⟩⟩,⟨⟨Z343,Z3639,Z343,Z343⟩,⟨Z1290,(R Z5245 u126 126),Z1290,Z1290⟩,⟨Z2020,Z6700,Z2020,Z2020⟩,⟨Z2811,Z7626,Z2811,Z2811⟩⟩,⟨⟨Z565,Z3879,Z565,Z565⟩,⟨Z1422,(R (R Z5572 u48 48) u112 112),Z1422,Z1422⟩,⟨(R u43 Z2216 43),Z7081,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2958,Z7793,Z2958,Z2958⟩⟩,⟨⟨Z941,Z4787,Z941,Z941⟩,⟨(R u93 Z1600 93),(R (R Z5838 u48 48) u112 112),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u45 Z2339 45),Z7288,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z4897 u48 48) u112 112),Z989,Z989⟩,⟨Z1625,Z5978,Z1625,Z1625⟩,⟨(R u113 Z2513 113),Z7418,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3465,Z191,Z191⟩,⟨Z1186,(R Z5111 u78 78),Z1186,Z1186⟩,⟨Z1870,Z6448,Z1870,Z1870⟩,⟨Z2670,Z7532,Z2670,Z2670⟩⟩,⟨⟨(R u70 Z392 70),Z3712,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1323,(R (R (R Z5305 u48 48) u112 112) u126 126),Z1323,Z1323⟩,⟨Z2068,Z6792,Z2068,Z2068⟩,⟨Z2836,Z7732,Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4171 u48 48) u78 78) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5644 u48 48) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,Z7188,Z2242,Z2242⟩,(R Z2998 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3279,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R Z4950 u126 126),Z1005,Z1005⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z6196 u92 92),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),(R Z7447 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),Z3531,(R (R (R u70 Z294 70) u78 78) u86 86),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1204 22) 24),(R Z5156 u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨(R u45 Z1892 45),(R Z6568 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7592 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,Z3799,Z485,Z485⟩,⟨(R Z1355 u92 92),Z5376,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2100 u112 112),(R Z6846 u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u24 Z2859 24),(R Z7761 u92 92),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4496 u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1517 93),Z5757,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2300 45),Z7218,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3065⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3324,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5017,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1771,Z6322,Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z7465,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z325,Z3579,Z325,Z325⟩,⟨(R u24 Z1226 24),Z5194,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z1981,Z6626,Z1981,Z1981⟩,⟨(R Z2783 u86 86),Z7608,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u43 Z522 43),Z3861,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1409 u92 92),(R (R Z5411 u48 48) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2198,Z6872,Z2198,Z2198⟩,⟨(R Z2891 u88 88),Z7780,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4708 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1578,(R (R Z5797 u48 48) u112 112),Z1578,Z1578⟩,⟨(R u109 Z2323 109),(R Z7253 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3099⟩⟩,⟨⟨⟨Z174,Z3417,Z174,Z174⟩,⟨(R u24 Z1151 24),(R Z5060 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u107 Z1828 107),Z6406,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,Z7485,Z2650,Z2650⟩⟩,⟨⟨Z348,Z3656,Z348,Z348⟩,⟨Z1307,Z5269,Z1307,Z1307⟩,⟨Z2028,Z6739,Z2028,Z2028⟩,⟨Z2817,Z7631,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z582 16),Z3883,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1426,(R (R Z5580 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u43 Z2225 43),Z7098,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2965,Z7808,Z2965,Z2965⟩⟩,⟨⟨Z960,Z4795,Z960,Z960⟩,⟨Z1604,(R (R Z5846 u48 48) u112 112),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7398,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3183,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R (R Z4844 u48 48) u112 112),Z971,Z971⟩,⟨(R u93 Z1609 93),Z5857,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2490 49),Z7405,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3439,Z179,Z179⟩,⟨(R u24 Z1156 24),(R Z5069 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1841,Z6418,Z1841,Z1841⟩,⟨Z2659,(R Z7512 u92 92),Z2659,Z2659⟩⟩,⟨⟨Z353,Z3677,Z353,Z353⟩,⟨Z1312,(R Z5275 u126 126),Z1312,Z1312⟩,⟨Z2044,Z6758,Z2044,Z2044⟩,⟨Z2822,(R Z7693 u92 92),Z2822,Z2822⟩⟩,⟨⟨(R Z613 u80 80),(R Z3980 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1431,(R (R Z5612 u48 48) u112 112),Z1431,Z1431⟩,⟨(R u107 Z2230 107),(R Z7134 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2976,Z7834,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z994 24),(R (R Z4919 u78 78) u126 126),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u24 (R u16 Z1633 16) 24),Z6012,(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2518 113),Z7435,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3493,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1191,(R Z5124 u78 78),Z1191,Z1191⟩,⟨Z1879,Z6526,Z1879,Z1879⟩,⟨Z2675,Z7537,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z437 65),Z3719,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1333,(R (R Z5335 u48 48) u112 112),Z1333,Z1333⟩,⟨Z2079,Z6805,Z2079,Z2079⟩,⟨Z2841,(R Z7737 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z732 16),Z4274,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1503 93),(R (R Z5667 u48 48) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2251 43),Z7194,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3308,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1018,Z4985,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6226,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7452 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),Z3550,(R (R (R u70 Z299 70) u78 78) u86 86),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨(R u24 Z1209 24),(R (R (R Z5173 u48 48) u78 78) u112 112),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z1931 109),Z6580,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z7597,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z3827,Z500,Z500⟩,⟨Z1362,Z5381,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6851,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R Z7768 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4632 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1532,Z5770,Z1532,Z1532⟩,⟨(R u45 Z2310 45),Z7225,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3075⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R Z5034 u126 126),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1778,Z6342,Z1778,Z1778⟩,⟨(R u113 Z2613 113),Z7470,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z3606,Z332,Z332⟩,⟨(R Z1279 u29 29),Z5207,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u70 Z1988 70),Z6662,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2789,Z7617,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z548 107),Z3868,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1415,Z5545,Z1415,Z1415⟩,⟨Z2204,Z7068,Z2204,Z2204⟩,⟨(R u113 Z2924 113),Z7786,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z924,(R (R (R Z4763 u48 48) u78 78) u112 112),Z924,Z924⟩,⟨Z1589,(R (R Z5810 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z7260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3234,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,(R (R Z4871 u48 48) u112 112),Z981,Z981⟩,⟨(R u93 Z1613 93),(R (R Z5865 u48 48) u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2506 113),Z7409,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3455,Z184,Z184⟩,⟨Z1160,(R Z5076 u78 78),Z1160,Z1160⟩,⟨Z1853,Z6430,Z1853,Z1853⟩,⟨Z2663,(R Z7525 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u24 Z363 24),Z3684,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1316,(R (R Z5293 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2049,Z6782,Z2049,Z2049⟩,⟨Z2829,Z7700,Z2829,Z2829⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4032 u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1435,(R (R Z5627 u48 48) u112 112),Z1435,Z1435⟩,⟨(R u107 Z2235 107),Z7141,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2988,Z7843,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3266,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,Z4933,Z998,Z998⟩,⟨(R u24 (R u16 Z1639 16) 24),Z6120,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨Z2522,Z7440,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),Z3500,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1195 u88 88),(R (R Z5136 u78 78) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1884,(R Z6536 u92 92),Z1884,Z1884⟩,⟨Z2679,Z7561,Z2679,Z2679⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1342,(R (R Z5347 u48 48) u112 112),Z1342,Z1342⟩,⟨Z2087,Z6812,Z2087,Z2087⟩,⟨(R u24 Z2849 24),(R Z7744 u92 92),(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4402 u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1507 93),(R (R Z5693 u48 48) u112 112),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2272 107),Z7198,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3316 u112 112) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4992,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1731,Z6300,Z1731,Z1731⟩,⟨(R u113 Z2555 113),Z7456,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3559,Z308,Z308⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R (R Z5183 u48 48) u78 78) u112 112),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z1964,Z6588,Z1964,Z1964⟩,⟨(R u22 Z2749 22),Z7601,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z507 u78 78),Z3842,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(R (R Z5398 u48 48) u112 112),Z1385,Z1385⟩,⟨Z2176,Z6855,Z2176,Z2176⟩,⟨Z2877,Z7773,Z2877,Z2877⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4694 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u22 Z1536 22),(R (R Z5780 u48 48) u112 112),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2315 109),Z7242,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3079⟩⟩,⟨⟨⟨Z162,Z3359,Z162,Z162⟩,⟨(R u24 (R u22 Z1106 22) 24),(R Z5045 u126 126),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1782,Z6350,Z1782,Z1782⟩,⟨Z2626,Z7475,Z2626,Z2626⟩⟩,⟨⟨Z336,Z3632,Z336,Z336⟩,⟨Z1284,Z5241,Z1284,Z1284⟩,⟨Z2006,Z6694,Z2006,Z2006⟩,⟨Z2807,Z7622,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z557 107),Z3876,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1419,(R (R Z5561 u48 48) u112 112),Z1419,Z1419⟩,⟨(R u43 Z2211 43),Z7074,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2942,Z7790,Z2942,Z2942⟩⟩,⟨⟨Z933,Z4783,Z933,Z933⟩,⟨(R Z1593 u29 29),(R (R Z5829 u48 48) u112 112),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u45 Z2336 45),Z7268,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z4894 u48 48) u112 112),Z985,Z985⟩,⟨Z1617,(R Z5869 u126 126),Z1617,Z1617⟩,⟨(R u113 Z2510 113),Z7414,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z188,Z3462,Z188,Z188⟩,⟨Z1166,(R Z5085 u78 78),Z1166,Z1166⟩,⟨Z1863,Z6442,Z1863,Z1863⟩,⟨Z2667,(R Z7529 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u70 Z380 70),Z3707,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1320,(R Z5301 u126 126),Z1320,Z1320⟩,⟨Z2055,Z6787,Z2055,Z2055⟩,⟨Z2833,Z7704,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z659 109),(R Z4126 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1494 93),Z5639,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2239 107),Z7163,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2995 u126 126),Z7850,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3273,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1002 24),Z4943,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u24 (R u16 Z1645 16) 24),Z6160,(R u24 (R u16 Z1645 16) 24),(R u24 (R u16 Z1645 16) 24)⟩,⟨(R u49 Z2527 49),(R Z7444 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3506,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),(R Z5153 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1888,(R Z6560 u92 92),Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z7586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z3794,Z478,Z478⟩,⟨Z1352,Z5360,Z1352,Z1352⟩,⟨(R Z2096 u112 112),(R Z6842 u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u24 Z2855 24),(R Z7750 u92 92),(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z776,(R (R Z4450 u48 48) u112 112),Z776,Z776⟩,⟨(R u93 Z1514 93),(R (R Z5701 u48 48) u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2294 u112 112),Z7206,(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5012,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1756,(R Z6312 u92 92),Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z7460,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z3572,Z321,Z321⟩,⟨(R u24 (R u22 Z1217 22) 24),(R Z5187 u78 78),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨(R u70 Z1973 70),Z6596,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2772,Z7605,Z2772,Z2772⟩⟩,⟨⟨(R Z511 u78 78),Z3858,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1404,(R (R Z5408 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2180,Z6869,Z2180,Z2180⟩,⟨(R Z2888 u88 88),Z7777,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4702 u48 48) u112 112) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1546 93),(R Z5784 u126 126),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2320 109),(R Z7248 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3090⟩⟩,⟨⟨⟨Z167,Z3388,Z167,Z167⟩,⟨Z1148,(R (R Z5050 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u107 Z1818 107),Z6368,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,Z7481,Z2647,Z2647⟩⟩,⟨⟨Z344,Z3641,Z344,Z344⟩,⟨(R u93 Z1292 93),Z5248,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2021,Z6708,Z2021,Z2021⟩,⟨Z2812,Z7628,Z2812,Z2812⟩⟩,⟨⟨(R u16 Z576 16),Z3880,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1423,(R (R Z5577 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u43 Z2217 43),Z7086,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2959,Z7795,Z2959,Z2959⟩⟩,⟨⟨Z957,Z4789,Z957,Z957⟩,⟨(R u93 Z1601 93),(R (R Z5843 u48 48) u112 112),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2360 109),Z7289,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3255,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),(R Z4908 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 Z1627 24),(R Z5992 u92 92),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2514 113),Z7419,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z192,Z3467,Z192,Z192⟩,⟨Z1187,(R Z5114 u78 78),Z1187,Z1187⟩,⟨Z1873,(R Z6494 u92 92),Z1873,Z1873⟩,⟨Z2671,Z7533,Z2671,Z2671⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3713,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1324,(R (R Z5306 u48 48) u112 112),Z1324,Z1324⟩,⟨(R Z2073 u48 48),(R Z6796 u92 92),(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨Z2837,(R Z7733 u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z672 16),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z5645 u48 48) u112 112) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u43 Z2244 43),Z7189,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3282,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1006 24),Z4969,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6198,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2531 49),(R Z7448 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3534,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨(R u109 Z1918 109),Z6569,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R Z7593 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z488,Z3800,Z488,Z488⟩,⟨(R Z1356 u92 92),(R (R Z5377 u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2101 u112 112),(R Z6847 u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u24 Z2860 24),(R Z7762 u92 92),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4570 u48 48) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1518 93),Z5758,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2301 45),Z7220,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3326,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5018,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1772,Z6328,Z1772,Z1772⟩,⟨(R u113 Z2602 113),Z7466,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3581,Z328,Z328⟩,⟨Z1254,Z5195,Z1254,Z1254⟩,⟨(R u70 Z1982 70),Z6628,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R (R Z2784 u86 86) u126 126),Z7609,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z3862,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1410 u92 92),Z5414,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2200,Z6873,Z2200,Z2200⟩,⟨(R Z2892 u88 88),Z7781,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z883,(R (R Z4746 u48 48) u112 112),Z883,Z883⟩,⟨Z1579,(R (R Z5802 u48 48) u112 112),Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R Z7254 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3100 u92 92)⟩⟩,⟨⟨⟨Z175,Z3418,Z175,Z175⟩,⟨(R u24 Z1152 24),(R Z5063 u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u107 Z1830 107),(R Z6410 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,Z7487,Z2651,Z2651⟩⟩,⟨⟨Z349,Z3671,Z349,Z349⟩,⟨Z1308,Z5271,Z1308,Z1308⟩,⟨Z2032,Z6742,Z2032,Z2032⟩,⟨Z2818,Z7632,Z2818,Z2818⟩⟩,⟨⟨Z589,Z3884,Z589,Z589⟩,⟨Z1427,(R Z5582 u126 126),Z1427,Z1427⟩,⟨(R u107 Z2226 107),Z7100,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2968,Z7813,Z2968,Z2968⟩⟩,⟨⟨Z967,Z4819,Z967,Z967⟩,⟨Z1605,(R (R Z5853 u48 48) u112 112),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7400,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3179⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38579 ok38579)
