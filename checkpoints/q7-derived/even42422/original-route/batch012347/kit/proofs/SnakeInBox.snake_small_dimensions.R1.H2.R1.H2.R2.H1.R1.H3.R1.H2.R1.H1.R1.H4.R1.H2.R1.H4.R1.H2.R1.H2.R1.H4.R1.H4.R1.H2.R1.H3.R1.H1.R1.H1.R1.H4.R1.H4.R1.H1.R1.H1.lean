import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s38206 : Store4 := (N (N (N (N (N (L 3589 34021419701 16246159497252 3589) (L 7612490269928584 27691621416 12117486886954 7612490269928584) (L 7664849433 24441802780 7664849433 7664849433) (L 6165082517612825622 16517686654006 6165082517612825622 6165082517612825622)) (N (L 9808654857 206093 16246163167282 9808654857) (L 5299825683971458054 27431573568 7331016079339558 5299825683971458054) (L 33324599 12803044298782 33324599 33324599) (L 59095757 15420836846656 59095757 59095757)) (N (L 10611335695 220481 6203737748031496 10611335695) (L 31856089765 10877021469712 31856089765 31856089765) (L 28104297097 15417615608872 28104297097 28104297097) (L 29150759 14527762571272 29150759 29150759)) (N (L 40708755 217471 8175025209238540 40708755) (L 92725 14039194292248 92725 92725) (L 107089 32257376300 107089 107089) (L 8882986311850156 16383592684558 8882986311850156 8882986311850156))) (N (N (L 83595 125625 15971282112550 83595) (L 9998687764228108 26217610284 13081438616632 9998687764228108) (L 15492651 14591636559900 15492651 15492651) (L 111193 16520371018806 111193 111193)) (N (L 13764334260870 215325 16795920558136 13764334260870) (L 14103629321 14595423774792 6486180168229936 14103629321) (L 102083 17341508773918 102083 102083) (L 24202299619408 17345814767688 24202299619408 24202299619408)) (N (L 14177456166022 212309 6486037360566280 14177456166022) (L 16540175 17340431357968 16540175 16540175) (L 53843595 28476211240 53843595 53843595) (L 24753131261992 15346491738124 24753131261992 24753131261992)) (N (L 28628560531 33874059280 8595176361568270 28628560531) (L 30698005 17341507201048 30698005 30698005) (L 30253883081 33885870124 30253883081 30253883081) (L 32139496654 14527765717012 32139496654 32139496654))) (N (N (L 37032581 66443997 14527771484202 37032581) (L 30241272465 24470388790 6204153822991396 30241272465) (L 17069621 32259992604 17069621 17069621) (L 111257 14593515618362 111257 111257)) (N (L 7118946179815563 202023 16795923703876 7118946179815563) (L 12804953031818 33878525524 12804953031818 12804953031818) (L 30791801541 21239463966 30791801541 30791801541) (L 120551 15421650026580 120551 120551)) (N (L 19499129481 197987 8599298724896776 19499129481) (L 17064493 33860648976 17064493 17064493) (L 5984586550283113484 32266296360 5984586550283113484 5984586550283113484) (L 62773995 15352397340684 62773995 62773995)) (N (L 14430743 51138588 11703824700436 14430743) (L 16792295917716 12802256827416 16792295917716 16792295917716) (L 7895689420968080 12806014923828 7895689420968080 7895689420968080) (L 32408707761 28368257080 32408707761 32408707761))) (N (N (L 18619911 205711 15350796159024 18619911) (L 5262036981152760836 25007259706 8316178236731428 5262036981152760836) (L 17071675 15420568410140 17071675 17071675) (L 114331 33885877306 114331 114331)) (N (L 27552717451 210231 6905775927597064 27552717451) (L 6588484109 66183363 6588484109 6588484109) (L 60657287 33867978792 60657287 60657287) (L 30722629 14521856968712 30722629 30722629)) (N (L 23798817417 218023 5992632050796556 23798817417) (L 91699 12802238986264 91699 91699) (L 8318658068976780 7471479496140844 8318658068976780 8318658068976780) (L 32408721069 14522663851022 32408721069 32408721069)) (N (L 7656975881 66094620 8597238751192084 7656975881) (L 25683650215 16521168463896 25683650215 25683650215) (L 6128983214411523092 17345004215348 6128983214411523092 6128983214411523092) (L 25579378755636 14522132745252 25579378755636 25579378755636)))) (N (N (N (L 9739 33353319 14522670142502 9739) (L 7616011 66094632 14316510158890 7616011) (L 8739115545 27400359964 8739115545 8739115545) (L 126681 14180660314166 126681 126681)) (N (L 4758337233298133510 198933 14525359225912 4758337233298133510) (L 30913938566 30115938368 8317827772620838 30913938566) (L 25684438174 14177439076382 25684438174 25684438174) (L 17347430951116 15421642156096 17347430951116 17347430951116)) (N (L 21378702987 202053 7329637663262728 21378702987) (L 16241464267940 12801165250576 16241464267940 16241464267940) (L 31329723081 24981304360 31329723081 31329723081) (L 64869095 15972884860936 64869095 64869095)) (N (L 76309 26210220048 8175849842965516 76309) (L 15718443571 33862733848 15718443571 15718443571) (L 13040393801 17344196808748 13040393801 13040393801) (L 33349227 29972572180 33349227 33349227))) (N (N (L 6836920372497540 16937801330872 16383598976038 6836920372497540) (L 10069198377858062 15417364758580 15970877886544 10069198377858062) (L 32273963 12531118139420 32273963 32273963) (L 25473609 16521176328246 25473609 25473609)) (N (L 11278859 215327 14527776727102 11278859) (L 7661177353 14183643782220 8316179847344176 7661177353) (L 13576213061 16517143489566 13576213061 13576213061) (L 52837 16521182095436 52837 52837)) (N (L 10876100109 210267 8174887233413128 10876100109) (L 11292175 12526288923664 11292175 11292175) (L 105037 33062952 105037 105037) (L 61198025 15347297047564 61198025 61198025)) (N (L 28635902613 11841667356696 14315163262990 28635902613) (L 32931932851 7190139271932952 32931932851 32931932851) (L 32401366673 12531120761908 32401366673 32401366673) (L 32409246385 16383594257428 32409246385 32409246385))) (N (N (L 39131781 13449173914926142 16247771682858 39131781) (L 30107057296 14594749278262 8315216164049956 30107057296) (L 15489565 14593515615260 15489565 15489565) (L 63051 7191380785926202 63051 63051)) (N (L 3896777221 204075 16795926849616 3896777221) (L 16105366963338 32271024163 16105366963338 16105366963338) (L 7473132551373956 17344998448158 7473132551373956 7473132551373956) (L 124651 32271039584 124651 124651)) (N (L 21647138441 216423 8383657542163468 21647138441) (L 17064465 17344994778128 17064465 17064465) (L 31863445133 33878485032 31863445133 31863445133) (L 62772939 16247763818508 62772939 62772939)) (N (L 14433815 42762268 6274108103346196 14433815) (L 15986880051 14588952215576 15986880051 15986880051) (L 108115 14592710311988 108115 108115) (L 63283889 28371402820 63283889 63283889))) (N (N (L 52236935 209815 16246162642992 52236935) (L 5263726381305709572 14594750326842 7331840444631076 5263726381305709572) (L 8740695583 15420836846620 8740695583 8740695583) (L 128715 14183076237376 128715 128715)) (N (L 27560059533 205113 11015016163336 27560059533) (L 14642600461 66160254 14642600461 14642600461) (L 10890807817 13768073439272 10890807817 10890807817) (L 64344805 14522662278152 64344805 64344805)) (N (L 7329364009621640 205173 8174063136557068 7329364009621640) (L 5516420955041973266 32252114968 5516420955041973266 5516420955041973266) (L 6020685853485732934 12392624318508 6020685853485732934 6020685853485732934) (L 32408718029 14523737596942 32408718029 32408718029)) (N (L 9857679021583380 26213908510 8386957150813204 9857679021583380) (L 25683644055 17347412803608 25683644055 25683644055) (L 7755433910044820 17345809524788 7755433910044820 7755433910044820) (L 66448115 14523474927652 66448115 66448115)))) (N (N (N (L 75397 126647 14523743888422 75397) (L 41760395 13767023562796 12255731147824 41760395) (L 24878344857 62935068 24878344857 24878344857) (L 108183 24460689462 108183 108183)) (N (L 27017941639 206101 14527775154232 27017941639) (L 7661178405 66143808 8315629286219818 7661178405) (L 50162846 33864306718 50162846 50162846) (L 48671 32271024192 48671 48671)) (N (L 27824824975 213321 6485350165793800 27824824975) (L 16241464264844 14175560028176 16241464264844 16241464264844) (L 8177095005538440 14593515615272 8177095005538440 8177095005538440) (L 62770855 16385201724424 62770855 62770855)) (N (L 11422413333 21915271184 8317824282959884 11422413333) (L 15717393941 7470927055968280 15717393941 15717393941) (L 10891858449 17344733681708 10891858449 10891858449) (L 33349199 15347299144724 33349199 33349199))) (N (N (L 9703941 33355323 15348110221354 9703941) (L 7821947101064334 32259474996 5992772710976548 7821947101064334) (L 33738815147 14592710305820 33738815147 33738815147) (L 56994505 17347420667958 56994505 56994505)) (N (L 40704651 198949 16247776925758 40704651) (L 14107828777 33876444748 8597655094587442 14107828777) (L 5840188786643076100 7049677465744414 5840188786643076100 5840188786643076100) (L 58987 33876409420 58987 58987)) (N (L 6581131785 207763 8175436989231112 6581131785) (L 29120015 7190413076100112 29120015 29120015) (L 14651005509 15420031537192 14651005509 14651005509) (L 63296201 15348370793484 63296201 63296201)) (N (L 14592728181394 26212335640 8174063404992526 14592728181394) (L 24877812373 17341775637528 24877812373 24877812373) (L 32405562061 17341782977588 32405562061 32405562061) (L 63299281 28363538470 63299281 63299281))) (N (N (L 51718789 129761 16797527500842 51718789) (L 20003 32259999286 7330466055086116 20003) (L 13916701 28476211228 13916701 13916701) (L 114397 17345005788218 114397 114397)) (N (L 10342373893 201009 16386432490600 10342373893) (L 6588487181 33881636899 6588487181 6588487181) (L 101959 16522780655646 101959 101959) (L 117349 28366126640 117349 117349)) (N (L 28093784719 209257 11428944694284 28093784719) (L 8737018385 17347410706448 8737018385 8737018385) (L 31864494733 30097850408 31864494733 31864494733) (L 8812479994762410 16797519636492 8812479994762410 8812479994762410)) (N (L 40185479 28496930844 6274520420209684 40185479) (L 5588619561984091174 7472851201331224 5588619561984091174 5588619561984091174) (L 124627 24192254004 124627 124627) (L 30729779 31193907304 30729779 30729779))) (N (N (L 52252295 201993 16795918460976 52252295) (L 15692245060258 33871655971 8319476771639332 15692245060258) (L 17062723103 33878485020 17062723103 17062723103) (L 113245 33875333184 113245 113245)) (N (L 7189451020506244 205117 12116138418184 7189451020506244) (L 28596749 19337852944 28596749 28596749) (L 5911824443228325896 32259467304 5911824443228325896 5911824443228325896) (L 62245573 14523736024072 62245573 62245573)) (N (L 7330465535301768 215971 6204150601765900 7330465535301768) (L 25146254995 6555171302161432 25146254995 25146254995) (L 6020685853350202382 7471616935095340 6020685853350202382 6020685853350202382) (L 32408705709 14525348215822 32408705709 32408705709)) (N (L 24872563349 32263453726 12254120535076 24872563349) (L 8668436978551958 33862777880 8668436978551958 8668436978551958) (L 45639 15417355059252 45639 45639) (L 34021435061 14524548673572 34021435061 34021435061)))) (N (N (N (L 75399 126697 14525354507302 75399) (L 12803069781130 32257366051 16241460828208 12803069781130) (L 24878082200 12530044393500 24878082200 24878082200) (L 126663 16520102582326 126663 126663)) (N (L 10464723799172 214297 16246164740152 10464723799172) (L 6587436553 51182656 7331841249937450 6587436553) (L 17068593 17340435027998 17068593 17068593) (L 115297 66124864 115297 115297)) (N (L 7258857692533894 210255 8314937528044552 7258857692533894) (L 29123115 33860636688 29123115 29123115) (L 104011 24997557288 104011 104011) (L 119401 15344344246284 119401 119401)) (N (L 4974933052512019460 32263446544 8389842295115788 4974933052512019460) (L 7664323093 6556683130660888 7664323093 7664323093) (L 28105874121 16521173706796 28105874121 28105874121) (L 32275027174 14524544479252 32275027174 32275027174))) (N (N (L 18094597 65922747 14525355555882 18094597) (L 7824008685366414 33874077748 7329778860313636 7824008685366414) (L 17205419664554 24444431388 17205419664554 17205419664554) (L 115417 33870642230 115417 115417)) (N (L 44899979 207141 14527778299972 44899979) (L 5372024290913567754 15420854419534 8317831799152708 5372024290913567754) (L 30789702341 14177439088670 30789702341 30789702341) (L 120549 33885887566 120549 120549)) (N (L 9575649051678728 217441 8316999112361992 9575649051678728) (L 10629947431865358 14038120562704 10629947431865358 10629947431865358) (L 14649952781 32265771048 14649952781 14649952781) (L 28628523 15349981412364 28628523 28628523)) (N (L 77335 33874063384 8388193296097294 77335) (L 12668723873940 7190414149841944 12668723873940 12668723873940) (L 30253879953 7471892886746164 30253879953 30253879953) (L 32408720081 28366159920 32408720081 32408720081))) (N (N (L 3936775 199555 15349185540144 3936775) (L 85667 33870612022 6486178557617188 85667) (L 21723152930844 14595394670620 21723152930844 21723152930844) (L 113307 14593526638650 113307 113307)) (N (L 4830535838627795972 202035 16799283079276 4830535838627795972) (L 11818509 30115953760 11818509 11818509) (L 60658375 33864350750 60658375 60658375) (L 27576869 15343537888264 27576869 27576869)) (N (L 28089588361 204141 15964430192652 28089588361) (L 63005356 20411594776 63005356 63005356) (L 31867640461 6415948325611564 31867640461 31867640461) (L 12814616116631596 14521858541582 12814616116631596 12814616116631596)) (N (L 41758343 62998044 6274932737073172 41758343) (L 24878343847 7473263518194712 24878343847 24878343847) (L 12504566293 17344735778868 12504566293 12504566293) (L 64874163 31999213678 64874163 64874163))) (N (N (L 3359904261 198925 14526162962482 3359904261) (L 85543 26221280314 6697147621204006 85543) (L 16545311 66183196 16545311 16545311) (L 24422989 32265771072 24422989 24422989)) (N (L 73231 211265 15964429144072 73231) (L 23264578189 13763241588752 23264578189 23264578189) (L 27030030985 24444431400 27030030985 27030030985) (L 60132005 14525346642952 60132005 60132005)) (N (L 13380115 210303 6486037897437196 13380115) (L 6556824359486610 12389920559128 6556824359486610 6556824359486610) (L 7825252091006094 7894104281216044 7825252091006094 7825252091006094) (L 34019318445 15971275821070 34019318445 34019318445)) (N (L 6484940155332744 26213940254 12116950016038 6484940155332744) (L 7664855593 32253688860 7664855593 7664855593) (L 48663 12806267106358 48663 48663) (L 64342741 14526159292452 64342741 64342741))))) (N (N (N (N (L 5637 8883330578753716 16247770109988 5637) (L 7612490269927560 30107549736 12254925841450 7612490269927560) (L 8739121705 24979722268 8739121705 8739121705) (L 111315 17342320374838 111315 111315)) (N (L 4757210232804084740 208141 16383602121778 4757210232804084740) (L 31052353159 28496930880 8175441015762982 31052353159) (L 17062194719 21223198750 17062194719 17062194719) (L 58043085 32266296384 58043085 58043085)) (N (L 20718095 222127 6485212726839304 20718095) (L 31856089741 7047751441333264 31856089741 31856089741) (L 31329718981 32259992616 31329718981 31329718981) (L 27037223 14311929716744 27037223 27037223)) (N (L 47000211 219519 7331012589678604 47000211) (L 14969395 14588952203288 14969395 14969395) (L 10892384841 33867989036 10892384841 10892384841) (L 8882779749193900 16385203297294 8882779749193900 8882779749193900))) (N (N (L 99979 64344761 15972892725286 99979) (L 81439 12531146714164 16242534570040 81439) (L 15492635 15416273426460 15492635 15492635) (L 25473621 17345004739638 25473621 25473621)) (N (L 13764334260868 217373 16797531170872 13764334260868) (L 7663276581 33875379784 6697698719199280 7663276581) (L 104131 6556821374921758 104131 104131) (L 24202299617360 17347425386568 24202299617360 24202299617360)) (N (L 74257 214357 6697143594672136 74257) (L 29130289 12388849969168 29130289 29130289) (L 61710027 30089969704 61710027 61710027) (L 24753130737704 14522126453772 24753130737704 24753130737704)) (N (L 28635900563 26210270224 11428945218574 28635900563) (L 15717386773 12389939963928 15717386773 15717386773) (L 32401366729 32257408044 32401366729 32401366729) (L 32409246441 15971277393940 32409246441 32409246441))) (N (N (L 39129733 17419646130396 15352405205034 39129733) (L 21650550928 26220199990 6485628801799204 21650550928) (L 17069613 33870605340 17069613 17069613) (L 47691 32261046330 47691 47691)) (N (L 72205 208167 15971293122640 72205) (L 16105367230114 33878541908 16105367230114 16105367230114) (L 28642216581 7895064474849310 28642216581 28642216581) (L 124647 33885890644 124647 124647)) (N (L 21647138445 202083 8319473013542920 21647138445) (L 12868113 19360415760 12868113 12868113) (L 28105348749 33876909096 28105348749 28105348749) (L 65919723 15971275296780 65919723 65919723)) (N (L 8138259 24470383644 12253580518420 8138259) (L 93751 13764315349016 93751 93751) (L 8459670569719952 13768073445428 8459670569719952 8459670569719952) (L 63296209 29978869816 63296209 63296209))) (N (N (L 37556871 206083 14527773057072 37556871) (L 5263726381306497570 26221248570 8597653215539236 5263726381306497570) (L 8740697631 32265771036 8740697631 8740697631) (L 108235 32261078074 108235 108235)) (N (L 27560057483 214327 7327988395808776 27560057483) (L 14642600485 62998142 14642600485 14642600485) (L 8106588688450694 12531118139432 8106588688450694 8106588688450694) (L 30722597 15346490689544 30722597 30722597)) (N (L 28093784713 199029 6203738284902412 28093784713) (L 5514450355327091730 20417886232 5514450355327091730 5514450355327091730) (L 8318657665534092 7893691964352556 8318657665534092 8318657665534092) (L 34019333837 15347297571854 34019333837 34019333837)) (N (L 7656974857 66160156 6697694961102868 7656974857) (L 25683650199 17345802184728 25683650199 25683650199) (L 32941386389 14180404468788 32941386389 32941386389) (L 13096641922902068 15346766466084 13096641922902068 13096641922902068)))) (N (N (N (L 4650039322884967428 33353271 15347303863334 4650039322884967428) (L 15481371 66160168 15965777612842 15481371) (L 5622748059043647512 27669319708 5622748059043647512 5622748059043647512) (L 111255 14592978747446 111255 111255)) (N (L 4758337233298133508 199957 15349992946744 4758337233298133508) (L 15829951136902 62998080 8319477040074790 15829951136902) (L 50164918 14589757509662 50164918 50164918) (L 49759 32267872320 49759 49759)) (N (L 27821153931 204101 8174062599686152 27821153931) (L 8315629705185420 19344150544 8315629705185420 8315629705185420) (L 31327621769 13768878748712 31327621769 31327621769) (L 61198023 16246152157192 61198023 61198023)) (N (L 3898878483 13421542128656 7331837223405580 3898878483) (L 13919781 20434145304 13919781 13919781) (L 10892382737 7262022529488940 10892382737 10892382737) (L 17074802255 14521860114452 17074802255 17074802255))) (N (N (L 68101 128635 16385209588774 68101) (L 10069198377856014 15419382480948 16245755795536 10069198377856014) (L 25684698795 12805997094940 25684698795 25684698795) (L 25473561 17345810049078 25473561 25473561)) (N (L 11279883 217375 15352410447934 11279883) (L 14107824677 32265771043 8386548592046128 14107824677) (L 11427678725 17341777210398 11427678725 11427678725) (L 58981 17345815816268 58981 58981)) (N (L 6581132809 212315 8315624722817032 6581132809) (L 29120039 16517139819536 29120039 29120039) (L 14649955909 14045636759592 14649955909 14649955909) (L 63296229 14523468636172 63296229 63296229)) (N (L 28635900549 13424497027096 16376747580430 28635900549) (L 24340417173 7471614250740760 24340417173 24340417173) (L 30253882057 7471618008837172 30253882057 30253882057) (L 63299305 16795911120916 63299305 63299305))) (N (N (L 43326085 13449173378055230 16383600024618 43326085) (L 15414813339792 15417633194038 8385584908751908 15414813339792) (L 17066541 32261043228 17066541 17066541) (L 38427 17344200478778 38427 38427)) (N (L 6047408653 208171 16248990390376 6047408653) (L 88621 32271058528 88621 88621) (L 8036082504795268 7895889108576286 8036082504795268 8036082504795268) (L 120515 33881652320 120515 120515)) (N (L 23794622089 201065 6695219986180108 23794622089) (L 8737020457 16521166366736 8737020457 8737020457) (L 31864494789 28487231528 31864494789 31864494789) (L 62772907 16383592160268 62772907 62772907)) (N (L 14429703 51150876 6485214337452052 14429703) (L 8470687271 32252133400 8470687271 8470687271) (L 43603 15417347178548 43603 43603) (L 8495820645179568 29982015556 8495820645179568 8495820645179568))) (N (N (L 43851399 222127 16247773255728 43851399) (L 24338844293 32261043235 8176265381054500 24338844293) (L 17062723127 32266296348 17062723127 17062723127) (L 104091 14595394670656 104091 104091)) (N (L 27560057477 198973 6695219449309192 27560057477) (L 11815437 5569595485728784 11815437 11815437) (L 14112033289 14042952394792 14112033289 14112033289) (L 61196997 15347295998984 61196997 61196997)) (N (L 7330463521249416 207221 8314800625960972 7330463521249416) (L 25146780339 33862727704 25146780339 25146780339) (L 6020121941324106766 7049404466883628 6020121941324106766 6020121941324106766) (L 32408717997 15348371317774 32408717997 32408717997)) (N (L 9857679021583368 13770109259806 7331838297147412 9857679021583368) (L 33201942183 15413596962840 33201942183 33201942183) (L 8600134121530516 14592721332276 8600134121530516 8600134121530516) (L 64349909 15348108648484 64349909 64349909)))) (N (N (N (L 83589 64874167 15348377609254 83589) (L 49102491 14041901471788 12668048011312 49102491) (L 48590517 66080796 48590517 48590517) (L 114375 16519565709366 114375 114375)) (N (L 20573393541 208149 15352408875064 20573393541) (L 5513169417 66094656 6486179362923562 5513169417) (L 25684438174 21239451678 25684438174 25684438174) (L 115423 33881636928 115423 115423)) (N (L 27824823947 214345 6696456399899656 27824823947) (L 12867111 14587878461456 12867111 12867111) (L 8177644761352328 15418152481832 8177644761352328 8177644761352328) (L 64868007 16795907975176 64868007 64868007)) (N (L 11416119813 26210238480 8388193027661836 11416119813) (L 14969381 16515799734296 14969381 14969381) (L 13040392721 14041891772460 13040392721 13040392721) (L 32409245391 14523470733332 32409245391 32409245391))) (N (N (L 18092549 66451187 14523744937002 18092549) (L 7824008820896918 32263465012 6203878945082404 7824008820896918) (L 25145726619 32259467292 25145726619 25145726619) (L 111317 15417623494710 111317 111317)) (N (L 44898955 199973 16383605267518 44898955) (L 14105727497 27423210572 8177092699136056 14105727497) (L 5840189336398889988 16517680362526 5840189336398889988 5840189336398889988) (L 58947 16521182619726 58947 58947)) (N (L 10876099081 211297 7331424369671176 10876099081) (L 29130279 16517676692496 29130279 29130279) (L 10891856397 33875333160 10891856397 10891856397) (L 16524007557320 14524542382092 16524007557320 16524007557320)) (N (L 7471476828873860 13770107686936 8314800894396430 7471476828873860) (L 32931932837 12527378918424 32931932837 32931932837) (L 30253882001 12531137014836 30253882001 30253882001) (L 63299249 29974151206 63299249 63299249))) (N (N (L 51726981 123617 14523746509872 51726981) (L 22051 32263466038 8174890991509540 22051) (L 11122667424864284 62947356 11122667424864284 11122667424864284) (L 113363 7895892866672698 113363 113363)) (N (L 10346576397 203057 16798746208360 10346576397) (L 11818533 33881636931 11818533 11818533) (L 20746823 17347414376478 20746823 20746823) (L 28627557 14518635730952 28627557 28627557)) (N (L 28097979023 199021 11703822603276 28097979023) (L 10700453749739536 33885855760 10700453749739536 10700453749739536) (L 31867640517 66183208 31867640517 31867640517) (L 121453 14519711049742 121453 121453)) (N (L 48050839 28505319452 6485626654315540 48050839) (L 5588619561984091158 17344191565848 5588619561984091158 5588619561984091158) (L 108179 16519565185076 108179 108179) (L 32302643 31197053032 32302643 32302643))) (N (N (L 6977933276680327 206089 16797529073712 6977933276680327) (L 15691169481860 33871709754 8389845516341284 15691169481860) (L 16545335 28487231516 16545335 16545335) (L 25475669 26876612672 25475669 25475669)) (N (L 14041896524426 207165 12665894236168 14041896524426) (L 23801976485 11839088900112 23801976485 23801976485) (L 5912387943877872648 33870080040 5912387943877872648 5912387943877872648) (L 62245541 15348369744904 62245541 62245541)) (N (L 75283 199555 7330050516997132 75283) (L 32664021683 7892177451498520 32664021683 32664021683) (L 32132931215 16517147159596 32132931215 32132931215) (L 34019330765 15349981936654 34019330765 34019330765)) (N (L 29167530645 33864304158 16239850215460 29167530645) (L 8668436843023510 21216902172 8668436843023510 8668436843023510) (L 61017 33885874228 61017 61017) (L 66448101 15349182394404 66448101 66448101)))) (N (N (N (L 83591 126649 15349988228134 83591) (L 7616021 33868039724 16378899782704 7616021) (L 95803 23102248988 95803 95803) (L 102039 17344736303158 102039 102039)) (N (L 7047339141565572 220441 16247775352888 7047339141565572) (L 14105727527 14045667956808 8317828309491754 14105727527) (L 21998972989488 6415946446563358 21998972989488 21998972989488) (L 12391577405141072 7473132521691208 12391577405141072 12391577405141072)) (N (L 14175577117830 216399 6907837511914504 14175577117830) (L 16540199 19360403472 16540199 16540199) (L 20748875 26862452776 20748875 20748875) (L 14119899689 28361955340 14119899689 14119899689)) (N (L 4974933053048890372 33860634128 8600948529221644 4974933053048890372) (L 15718443541 12389923711000 15718443541 15718443541) (L 30253883085 17345807427628 30253883085 30253883085) (L 16524813913294 14525349788692 16524813913294 16524813913294))) (N (N (L 9710085 65918651 15349989276714 9710085) (L 21650813585 24201985076 8174203796737060 21650813585) (L 17205419664538 13768341875740 17205419664538 17205419664538) (L 59093657 13768878751802 59093657 59093657)) (N (L 53288587 208165 15971289976900 53288587) (L 25144153739 32266356302 8319481066606660 25144153739) (L 27567426181 14589757521950 27567426181 27567426181) (L 124645 33876933710 124645 124645)) (N (L 9575653213215756 218465 8177086256685064 9575653213215756) (L 10633247847369742 14175560040464 10633247847369742 10633247847369742) (L 14654151181 33876383784 14654151181 14654151181) (L 32300651 14526153000972 32300651 32300651)) (N (L 6565395 26212367384 8319473818849294 6565395) (L 16792295924900 7471889128649752 16792295924900 16792295924900) (L 32401363601 7894105354957876 32401363601 32401363601) (L 32408720049 29976772656 32408720049 32408720049))) (N (N (L 10228231 201607 14525357128752 10228231) (L 87715 33874078774 8597240898675748 87715) (L 21723958237212 32264720412 21723958237212 21723958237212) (L 114387 16522787995706 114387 114387)) (N (L 4830535840238408708 205107 16799286225004 4830535840238408708) (L 28596779 66183203 28596779 28596779) (L 52792967 23102249000 52792967 52792967) (L 30726757 14519709476872 30726757 30726757)) (N (L 23798817421 207213 16239308101644 23798817421) (L 32258742416 11840162641944 32258742416 32258742416) (L 8318658068976836 6556685815015468 8318658068976836 8318658068976836) (L 12814616116631596 15346492262414 12814616116631596 12814616116631596)) (N (L 48053911 63014428 6486038971179028 48053911) (L 25684176551 17344996875288 25684176551 25684176551) (L 15725791765 14042965514292 15725791765 15725791765) (L 65922739 32002359406 65922739 65922739))) (N (N (L 5509489161 199949 14527773581362 5509489161) (L 14438951 26886312000 7330466323521574 14438951) (L 33324603 62979100 33324603 33324603) (L 24422941 33876383808 24422941 24422941)) (N (L 4464139 213313 16239307053064 4464139) (L 31855040165 32250017808 31855040165 31855040165) (L 31327621831 14043220831272 31327621831 31327621831) (L 118375 15349980363784 118375 118375)) (N (L 13381139 211867 7330462833860620 13381139) (L 8527149196461202 12527360036888 8527149196461202 8527149196461202) (L 8389164252632206 16517684032556 8389164252632206 8389164252632206) (L 8882986311862476 15972886433806 8882986311862476 8882986311862476)) (N (L 7610840062175368 26219669544 13079022697510 7610840062175368) (L 7664855577 33864301596 7664855577 7664855577) (L 60999 7049680686969910 60999 60999) (L 64342709 14527769911332 64342709 64342709))))) (N (N (N (N (L 9733 126583 16383598451748 9733) (L 8141339 63014440 12667242704938 8141339) (L 8739121689 16797724 8739121689 8739121689) (L 114393 12806283359286 114393 114393)) (N (L 4758337232222555140 211217 16385212734514 4758337232222555140) (L 24471487622 28505319488 8175853332626470 24471487622) (L 33324575 13765120643102 33324575 33324575) (L 66435797 33876909120 66435797 66435797)) (N (L 10611334667 198981 6696318960945160 10611334667) (L 31855037069 17338552302608 31855037069 31855037069) (L 29178038921 33870605352 29178038921 29178038921) (L 6453313995429153830 15352396292104 6453313995429153830 6453313995429153830)) (N (L 47003283 221567 8175437526102028 47003283) (L 7664330277 15413589069848 7664330277 7664330277) (L 13040393805 7191378906877996 13040393805 13040393805) (L 8882986310277292 16795909548046 8882986310277292 8882986310277292))) (N (N (L 83603 119481 16246160021542 83603) (L 10069194215795726 12806024623156 15969267273796 10069194215795726) (L 32273971 32257366044 32273971 32273971) (L 23374409 14180672904246 23374409 23374409)) (N (L 71179 210207 14526166108222 71179) (L 6587435529 33875396168 7331017421516848 6587435529) (L 100933 12528167971870 100933 100933) (L 59089569 33885884488 59089569 59089569)) (N (L 2285640201 210263 6908249828777992 2285640201) (L 29123087 16516871383056 29123087 29123087) (L 54367883 62947368 54367883 54367883) (L 63296231 15346760174604 63296231 63296231)) (N (L 24333593221 26212317208 11703823127566 24333593221) (L 24877819557 12527362665496 24877819557 24877819557) (L 28105872017 33868020780 28105872017 28105872017) (L 63299309 16246155302932 63299309 63299309))) (N (N (L 43324037 13449173917031518 15971283161130 43324037) (L 15414813339792 13770115551286 7330053738222628 15414813339792) (L 17069597 24981304348 17069597 17069597) (L 63069 33871659066 63069 63069)) (N (L 3896777227 197931 16246171031632 3896777227) (L 16103487915146 28496952404 16103487915146 16103487915146) (L 30791797381 17344193138718 30791797381 30791797381) (L 118467 32267893844 118467 118467)) (N (L 23794622093 207203 11014211902476 23794622093) (L 17064489 7472850127589392 17064489 17064489) (L 31863445189 27681922088 31863445189 31863445189) (L 62248651 15972885909516 62248651 62248651)) (N (L 14429715 24445217820 12665897381908 14429715) (L 8470687283 14039194304536 8470687283 8470687283) (L 8459670569717904 14042952400948 8459670569717904 8459670569717904) (L 63296177 28369829950 63296177 63296177))) (N (N (L 39654023 207763 15352406777904 39654023) (L 5263725831013024772 13770116599866 8175853064191012 5263725831013024772) (L 17062723131 33876383772 17062723131 17062723131) (L 128723 33871690810 128723 128723)) (N (L 23257750149 219447 8172413332232200 23257750149) (L 12868109 63014526 12868109 12868109) (L 102985 12805997094952 102985 102985) (L 26511909 14522125405192 26511909 26511909)) (N (L 28097979017 200053 6485213263710220 28097979017) (L 5516420955310679586 14039194286104 5516420955310679586 5516420955310679586) (L 8318658068973708 16516878723116 8318658068973708 8318658068973708) (L 34019333805 14523469160462 34019333805 34019333805)) (N (L 9855475836790792 51182620 8597651068055572 9855475836790792) (L 33201942195 14588963235864 33201942195 33201942195) (L 32939281045 7895892061366324 32939281045 32939281045) (L 13096641922902068 14522669618212 13096641922902068 13096641922902068)))) (N (N (N (L 69253 126707 14523475451942 69253) (L 15482395 42794024 16240655521834 15482395) (L 10981929802819624 28476198940 10981929802819624 10981929802819624) (L 108231 32259997750 108231 108231)) (N (L 20573393543 202005 14526164535352 20573393543) (L 15829951136902 63014464 6486041923969066 15829951136902) (L 25684438174 15414394376222 25684438174 25684438174) (L 48719 33878485056 48719 48719)) (N (L 21378702983 206149 8314800089090056 21378702983) (L 16241464267916 13763241594896 16241464267916 16241464267916) (L 8177645701663940 14043757704232 8177645701663940 8177645701663940) (L 61197991 16247762769928 61197991 61197991)) (N (L 7121154581 13424763366416 8176262159829004 7121154581) (L 13919765 6345027140737048 13919765 13919765) (L 13040393745 7473128763594796 13040393745 13040393745) (L 33349223 14522128550932 33349223 33349223))) (N (N (L 3412485 33355379 16795915839526 3412485) (L 25677872783 32259467299 16383194750032 25677872783) (L 33738815155 24175994908 33738815155 33738815155) (L 23368217 14592989767734 23368217 23368217)) (N (L 4794436536768141323 218399 15971288404030 4794436536768141323) (L 14103628297 32265832012 8316592164207664 14103628297) (L 13578312261 12528184224798 13578312261 13578312261) (L 54887 17347426435148 54887 54887)) (N (L 10876100105 215387 7330599735944200 10876100105) (L 16537103 17341773540368 16537103 16537103) (L 10354461197 14183076237352 10354461197 10354461197) (L 32407669449 15348102357004 32407669449 32407669449)) (N (L 12389946041476 13424765463576 5992632319232014 12389946041476) (L 32930883237 7893826718952472 32930883237 32930883237) (L 32401365705 7893830477048884 32401365705 32401365705) (L 32409244369 28363014180 32409244369 32409244369))) (N (N (L 51714693 6885977045520137278 16385210637354 51714693) (L 30107054224 32259992611 6486041118662692 30107054224) (L 17066525 33871655964 17066525 17066525) (L 63003 16520103630906 63003 63003)) (N (L 10342375949 210223 16248993536104 10342375949) (L 6588487205 32271024195 6588487205 6588487205) (L 8036632260609156 16521170036766 8036632260609156 8036632260609156) (L 120483 66183294 120483 120483)) (N (L 28089589385 202089 8172963624921100 28089589385) (L 6588486161 17345800087568 6588486161 6588486161) (L 28105345677 32271024168 28105345677 28105345677) (L 65918635 16385202773004 65918635 65918635)) (N (L 40185491 26894700572 8596276678510612 40185491) (L 8470160935 33862746136 8470160935 8470160935) (L 109267 32259473460 109267 109267) (L 124531 28374548560 124531 124531))) (N (N (L 52240007 211867 16383601597488 52240007) (L 30783396517 32261047866 8177090014781476 30783396517) (L 17071647 33876909084 17071647 17071647) (L 128667 15420031537216 128667 128667)) (N (L 11839114384516 199997 7328538151626760 11839114384516) (L 28596773 7469551592681488 28596773 28596773) (L 14116233801 14592710305832 14116233801 14116233801) (L 61196965 14523467587592 61196965 61196965)) (N (L 7330465535302796 209269 7329775639088140 7330465535302796) (L 24609384083 20434139160 24609384083 24609384083) (L 6020685853485732878 7190141956287532 6020685853485732878 6020685853485732878) (L 34020383437 14524542906382 34020383437 34020383437)) (N (L 9857679021582344 14044987168798 11704364717092 9857679021582344) (L 8668436978558102 33885859864 8668436978558102 8668436978558102) (L 8599858840176788 16522786422836 8599858840176788 8599858840176788) (L 64349877 14523743364132 64349877 64349877)))) (N (N (N (L 99973 64868023 14524549197862 99973) (L 49100435 14179340426284 13080364874800 49100435) (L 48590489 33050652 48590489 48590489) (L 126687 17344199430198 126687 126687)) (N (L 27017941637 211225 15971286831160 27017941637) (L 14103629349 66160192 8597241703982122 14103629349) (L 17071673 6556134180149278 17071673 17071673) (L 114383 66183232 114383 114383)) (N (L 27824823943 212301 7329775102217224 27824823943) (L 16540203 15412515328016 16540203 16540203) (L 8177645701663880 32261043240 8177645701663880 8177645701663880) (L 60657319 15343538936844 60657319 60657319)) (N (L 11422415381 14044983498768 8599299261767692 11422415381) (L 14969365 17340433455128 14969365 14969365) (L 13040390673 17345002118188 13040390673 13040390673) (L 32409243343 15348104454164 32409243343 32409243343))) (N (N (L 5511685 66451179 14524550246442 5511685) (L 7824008820896910 33870080035 6485353923890212 7824008820896910) (L 33737762475 33870080028 33737762475 33737762475) (L 56994457 33885875254 56994457 56994457)) (N (L 53287563 202021 16385215880254 53287563) (L 14107824649 27431599180 8317830188539960 14107824649) (L 5840189336935760900 17342314083358 5840189336935760900 5840189336935760900) (L 6381115388755739682 17345816340558 6381115388755739682 6381115388755739682)) (N (L 10884489741 213345 8175849306094600 10884489741) (L 29117967 17342310413328 29117967 29117967) (L 14651005453 14183613110312 14651005453 14651005453) (L 120427 15349176102924 120427 120427)) (N (L 14592727393412 14594741413912 8315213211259918 14592727393412) (L 32931932821 12802240574488 32931932821 32931932821) (L 32401365649 12805998670900 32401365649 32401365649) (L 32409232049 28364587050 32409232049 32409232049))) (N (N (L 6907426824589445 66183392 15348380230704 6907426824589445) (L 26147 33870605347 8315628480913444 26147) (L 21723959814188 66093084 21723959814188 21723959814188) (L 113355 16521177376826 113355 113355)) (N (L 4829408839209325572 204081 16386966215788 4829408839209325572) (L 6051088909 33881687648 6051088909 6051088909) (L 27038279 33885862942 27038279 27038279) (L 30724709 15343269451784 30724709 30724709)) (N (L 21647137417 200045 12116139466764 21647137417) (L 32392960657 32250067984 32392960657 32392960657) (L 29715958413 62979112 29715958413 29715958413) (L 25028547102796 28361956366 25028547102796 25028547102796)) (N (L 41758355 30107549724 8385582761268244 41758355) (L 5588619561984085014 17344728438808 5588619561984085014 5588619561984085014) (L 109141 17344198905908 109141 109141) (L 65923827 31730778220 65923827 65923827))) (N (N (L 70153 208137 14524552343602 70153) (L 15692243223684 33871660602 8390120394250276 15692243223684) (L 8471211551 32271024156 8471211551 8471211551) (L 25475661 14183613110336 25475661 25475661)) (N (L 14041895736452 208189 13490527963144 14041895736452) (L 23801976461 12801165244432 23801976461 23801976461) (L 5912387943877871624 24192247848 5912387943877871624 5912387943877871624) (L 64342725 14524541333512 64342725 64342725)) (N (L 6040083 201607 8174475453420556 6040083) (L 25146779283 16513920678936 25146779283 25146779283) (L 27836386959 17341780880428 27836386959 27836386959) (L 34019330733 14526153525262 34019330733 34019330733)) (N (L 24870464137 33864320542 16789606033444 24870464137) (L 94777 11840967949340 94777 94777) (L 45591 32259505204 45591 45591) (L 66448085 14525353983012 66448085 66448085)))) (N (N (N (L 99975 125673 14526159816742 99975) (L 7616013 33874073644 12668316446770 7616013) (L 16545331 13766999693340 16545331 16545331) (L 126615 14043233949750 126615 126615)) (N (L 13763258682500 211229 16383603694648 13763258682500) (L 7661178377 14183106911304 8319477576945706 7661178377) (L 35395 7471477617092638 35395 35395) (L 12391577405141072 16520107300936 12391577405141072 12391577405141072)) (N (L 14177456430730 201041 7330049980126216 14177456430730) (L 12865039 7048713514014736 12865039 12865039) (L 54368971 27400372264 54368971 54368971) (L 24753131276328 29972568076 24753131276328 24753131276328)) (N (L 4974933053049678340 33865670672 11015017736206 4974933053049678340) (L 13912597 7471476811786264 13912597 13912597) (L 32401366733 16522784325676 32401366733 32401366733) (L 32275027150 15349983509524 32275027150 32275027150))) (N (N (L 18098693 17351060346042 14526160865322 18098693) (L 30241275545 26219707444 8314941286140964 30241275545) (L 17205419660442 14043220831260 17205419660442 17205419660442) (L 111305 14043757707322 111305 111305)) (N (L 44906123 197927 16246167885892 44906123) (L 31590275755 33876969038 8319482677219408 31590275755) (L 30791799493 32253706270 30791799493 30791799493) (L 117443 16522794811476 117443 117443)) (N (L 9575653213215752 220075 8317823746088968 9575653213215752) (L 90673 15412515340304 90673 90673) (L 5984586550283113540 27413485608 5984586550283113540 5984586550283113540) (L 29152843 15350786721804 29152843 29152843)) (N (L 8139287 26213891100 11291507836948 8139287) (L 16792295924884 16517678789656 16792295924884 16792295924884) (L 32405562001 16517686129716 32405562001 32405562001) (L 63298257 28366684210 63298257 63298257))) (N (N (L 6036999 201987 15349990849584 6036999) (L 91811 24470420534 7331015810904100 91811) (L 97855 33875333148 97855 97855) (L 114379 17347421716538 114379 114379)) (N (L 4830535840239196676 207155 16799551514734 4830535840239196676) (L 14641550861 66183331 14641550861 14641550861) (L 60661447 14041878648872 60661447 60661447) (L 28625477 28361953288 28625477 28625477)) (N (L 28093784717 209261 16376747056140 28093784717) (L 63005328 12389920552984 63005328 63005328) (L 7754883078391948 7049267027929132 7754883078391948 7754883078391948) (L 25028545517612 14522126978062 25028545517612 25028545517612)) (N (L 48049799 66078236 8385995078131732 48049799) (L 24878337687 14176646372376 24878337687 24878337687) (L 6128983214411523140 7473267276291124 6128983214411523140 6128983214411523140) (L 8813030826419378 32804520052 8813030826419378 8813030826419378))) (N (N (L 9804456457 203021 15971285258290 9804456457) (L 27021863 26894700608 8174891259944998 27021863) (L 17062196767 66124828 17062196767 17062196767) (L 24418845 27413485632 24418845 24418845)) (N (L 4464135 215361 5851894024521736 4464135) (L 31855040141 33860630544 31855040141 31855040141) (L 31325523593 14180660309032 31325523593 31325523593) (L 29151847 14526151952392 29151847 29151847)) (N (L 13383187 213375 8174887770284044 13383187) (L 8527424074368146 12802238992408 8527424074368146 8527424074368146) (L 8389164252630158 17342317753388 8389164252630158 8389164252630158) (L 8882986311862444 16246153730062 8882986311862444 8882986311862444)) (N (L 7612490269928596 42762280 14315973287974 7612490269928596) (L 8739122729 21239446556 8739122729 8739122729) (L 36375 7190418176373814 36375 36375) (L 64334517 15971281588260 64334517 64334517))))) (N (N (N (N (L 9735 33353331 16385209064484 9735) (L 7616019 66080803 13491876431914 7616019) (L 7664325145 26862440476 7664325145 7664325145) (L 111303 14043220836406 111303 111303)) (N (L 4758337233296296964 220433 16795918985266 4758337233296296964) (L 30917873314 30107549760 8177090283216934 30917873314) (L 25684700831 14039999598622 25684700831 25684700831) (L 66435789 27681922112 66435789 66435789)) (N (L 20725263 200005 6907425195051016 20725263) (L 12117892221068 12526286295056 12117892221068 12117892221068) (L 31325522569 24460684328 31325522569 31325522569) (L 62771943 15971274248200 62771943 62771943)) (N (L 7400970914441363 19344930832 8316175015505932 7400970914441363) (L 7664330261 32252121112 7664330261 7664330261) (L 10892384785 7472853885685804 10892384785 10892384785) (L 122479 28361959444 122479 122479))) (N (N (L 99987 111289 16247770634278 99987) (L 10069198377858070 24201953332 16244145182788 10069198377858070) (L 15488539 33867978780 15488539 15488539) (L 23374361 7895892329801782 23374361 23374361)) (N (L 3938827 213279 15350799829054 3938827) (L 14105727525 26894728264 8175442357940272 14105727525) (L 11428729413 7471615056047134 11428729413 11428729413) (L 7931769028452512 33875360840 7931769028452512 7931769028452512)) (N (L 6581132813 214359 7330462296989704 6581132813) (L 16537127 17341505103888 16537127 16537127) (L 8247326714725514 66093096 8247326714725514 8247326714725514) (L 32407670473 14522663326732 32407670473 32407670473)) (N (L 28628560517 13421544225816 12116139991054 28628560517) (L 24877819541 7049401782529048 24877819541 24877819541) (L 30253883025 6556824327711796 30253883025 30253883025) (L 32409246417 16247765915668 32409246417 32409246417))) (N (N (L 51712645 13449173917023294 16246161070122 51712645) (L 30107057304 14592999467062 8174478674646052 30107057304) (L 15493661 14043757704220 15493661 15493661) (L 47643 24997560378 47643 47643)) (N (L 6047406603 203051 16383609986128 6047406603) (L 8245948021818506 28505341012 8245948021818506 8245948021818506) (L 8036632798268098 17344730011678 8036632798268098 8036632798268098) (L 118435 33878506580 118435 118435)) (N (L 28089589389 209251 8172551308057612 28089589389) (L 12866065 17344726341648 12866065 12866065) (L 27567950477 32267872296 27567950477 27567950477) (L 62248619 16246153205772 62248619 62248619)) (N (L 8138247 26220194844 16239310198804 8138247) (L 7664854567 14176633782296 7664854567 7664854567) (L 8459670569193616 14180391878708 8459670569193616 8459670569193616) (L 32407659185 29980442686 32407659185 32407659185))) (N (N (L 43848327 208131 15972895346736 43848327) (L 5263726380768838660 14593536337978 8316590553594916 5263726380768838660) (L 17071671 27413485596 17071671 17071671) (L 108187 14045636759616 108187 108187)) (N (L 27552717445 198969 7328125834763272 27552717445) (L 28598829 66143870 28598829 28598829) (L 14114132549 24175994920 14114132549 14114132549) (L 62247653 15346759126024 62247653 62247653)) (N (L 28097987217 202101 7329638200133644 28097987217) (L 5516420680164066322 14588952197144 5516420680164066322 5516420680164066322) (L 14919441935 17341512443948 14919441935 14919441935) (L 31871310509 15348102881294 31871310509 31871310509)) (N (L 9857674860046344 21918941214 7331425980283924 9857674860046344) (L 33199842983 16522779082776 33199842983 33199842983) (L 8600134121530564 16521175803956 8600134121530564 8600134121530564) (L 25579375077428 15347303339044 25579375077428 25579375077428)))) (N (N (N (L 71301 126695 15348109172774 71301) (L 41760403 13424502269996 16790411339818 41760403) (L 10981929802819608 30089957404 10981929802819608 10981929802819608) (L 126675 33870610486 126675 126675)) (N (L 27015844487 205077 15350798256184 27015844487) (L 6587436581 66093091 8174891796815914 6587436581) (L 50164894 32253693982 50164894 50164894) (L 65119 28487231552 65119 65119)) (N (L 27821153927 209221 6203875186985992 27821153927) (L 16241060825228 14038120550416 16241060825228 16241060825228) (L 7614145052117128 14181197181992 7614145052117128 7614145052117128) (L 62770887 16383591111688 62770887 62770887)) (N (L 11416121877 13425300239376 8177086793555980 11416121877) (L 30698035 6415395885439000 30698035 30698035) (L 13040392777 16520099960876 13040392777 13040392777) (L 29150799 14522665423892 29150799 29150799))) (N (N (L 5509637 33355371 14523476500522 5509637) (L 25677344399 32259524148 16248977021032 25677344399) (L 25684694683 14042952394780 25684694683 25684694683) (L 59093717 16522786947126 59093717 59093717)) (N (L 37558923 220447 15972899016766 37558923) (L 7663276553 33876428364 8386960908909616 7663276553) (L 11428727301 12803045880862 11428727301 11428727301) (L 58983 33885886540 58983 58983)) (N (L 10884489743 221531 7331012052807688 10884489743) (L 29130283 12801166832656 29130283 29130283) (L 14649955853 14595394670632 14649955853 14649955853) (L 61197001 14523737072652 61197001 61197001)) (N (L 14588969297028 21917368344 6203738553337870 14588969297028) (L 32930883221 16517141916696 32930883221 32930883221) (L 28105347729 16517149256756 28105347729 28105347729) (L 32409244337 29973626916 32409244337 32409244337))) (N (N (L 43330181 129777 16795916888106 43330181) (L 18979 32260048438 6697147352768548 18979) (L 17062429 27400372252 17062429 17062429) (L 6237280849675981850 17344737351738 6237280849675981850 6237280849675981850)) (N (L 10346570253 216367 16386429344872 10346570253) (L 12868139 32271074912 12868139 12868139) (L 8036632797480068 17345803757598 8036632797480068 8036632797480068) (L 8530729332999330 28364553770 8530729332999330 8530729332999330)) (N (L 23798817423 207209 11291505739788 23798817423) (L 8737020433 16522776985616 8737020433 8737020433) (L 29717011085 33881636904 29717011085 29717011085) (L 61707947 16795909023756 61707947 61707947)) (N (L 41759383 27431573532 6485351776406548 41759383) (L 5586648824694721558 20434157592 5586648824694721558 5586648824694721558) (L 108227 33870086196 108227 108227) (L 32303731 29985161296 32303731 32303731))) (N (N (L 43855495 200969 16385212210224 43855495) (L 12392634598532 32263468090 8317827504185380 12392634598532) (L 33325631 32267872284 33325631 33325631) (L 8811378329097370 32264720448 8811378329097370 8811378329097370)) (N (L 14038137640068 203069 11703821554696 14038137640068) (L 14641547789 17337746993168 14641547789 14641547789) (L 14114132489 15417347172392 14114132489 14114132489) (L 64346853 15348101308424 64346853 64346853)) (N (L 7330465535302792 203659 8174200575511564 7330465535302792) (L 32662973107 6344065068055576 32662973107 32662973107) (L 6020685853485730830 7260510700989484 6020685853485730830 6020685853485730830) (L 34020383405 15349176627214 34020383405 34020383405)) (N (L 21649238665 14594742986782 12116681580580 21649238665) (L 8668024526163094 32252165144 8668024526163094 8668024526163094) (L 8600133718083732 17347420143668 8600133718083732 8600133718083732) (L 34021435093 15348377084964 34021435093 34021435093)))) (N (N (N (L 71303 126709 15349182918694 71303) (L 49100427 15416291016748 13492681738288 49100427) (L 48589465 12392604915740 48589465 48589465) (L 114327 13768356040758 114327 114327)) (N (L 27017945737 213273 15972897443896 27017945737) (L 7663276583 42794048 8597654020845610 7663276583) (L 17071665 16515801307166 17071665 17071665) (L 114335 62979136 114335 114335)) (N (L 10877042234502 216397 8174200038640648 10877042234502) (L 12867087 32250023952 12867087 12867087) (L 8177645701662856 33871655976 8177645701662856 8177645701662856) (L 8671741968485542 14519710525452 8671741968485542 8671741968485542)) (N (L 4973805503337735172 32250021392 8319473550413836 4973805503337735172) (L 30700085 11840184145944 30700085 30700085) (L 11827525788405776 7895890987624492 11827525788405776 11827525788405776) (L 16524813913294 14523739169812 16524813913294 16524813913294))) (N (N (L 9705989 66451131 15349183967274 9705989) (L 7824008820894862 33870087732 6696460157996068 7824008820894862) (L 13081846043802 12806265531420 13081846043802 13081846043802) (L 59093705 32260029494 59093705 59093705)) (N (L 40705675 204069 16797532743742 40705675) (L 87595 14596220692558 8388198933241912 87595) (L 28642218693 12803062133790 28642218693 28642218693) (L 118501 17347426959438 118501 118501)) (N (L 10884489737 215393 7331836686534664 10884489737) (L 29130255 13763241607184 29130255 29130255) (L 12502469133 15420568410152 12502469133 12502469133) (L 29153899 14525347691532 29153899 29153899)) (N (L 14592728181380 32263450648 7331012858114062 14592728181380) (L 32930876053 7049676660438040 32930876053 32930876053) (L 32405562057 7190417907938356 32405562057 32405562057) (L 63298281 29975199786 63298281 63298281))) (N (N (L 69127 197891 14524551819312 69127) (L 84643 33870661174 8385997225615396 84643) (L 21723959814172 14183076237340 21723959814172 21723959814172) (L 128733 17345811097658 128733 128733)) (N (L 4830534739116168196 197939 16386969361516 4830534739116168196) (L 14641550885 30107565152 14641550885 14641550885) (L 54366919 32253738014 54366919 54366919) (L 27576901 14518904167432 27576901 27576901)) (N (L 23794621065 203117 14315162738700 23794621065) (L 46487696 33860680720 46487696 46487696) (L 31863442061 66124840 31863442061 31863442061) (L 25028547102764 29972569102 25028547102764 25028547102764)) (N (L 48049811 30115938332 8596688995374100 48049811) (L 25684176563 14039207417880 25684176563 25684176563) (L 11967695381 16520102058036 11967695381 11967695381) (L 64349875 31733923948 64349875 64349875))) (N (N (L 3359904263 212235 15349186064434 3359904263) (L 8034429470852228 33874080826 6486041387098150 8034429470852228) (L 17062196791 33881636892 17062196791 17062196791) (L 25475613 15420568410176 25475613 25475613)) (N (L 14041896524420 209815 14315161690120 14041896524420) (L 31856089771 19344144400 31856089771 31856089771) (L 31325523653 12806265531432 31325523653 31325523653) (L 64342693 15349175054344 64342693 64342693)) (N (L 7088659 213919 8315212942824460 7088659) (L 32664022707 17338554399768 32664022707 32664022707) (L 8389164252632262 12530063273004 8389164252632262 8389164252632262) (L 31869737645 15352397864974 31869737645 31869737645)) (N (L 24872563337 33874066462 11704633152550 24872563337) (L 8739122741 14589757504540 8739122741 8739122741) (L 61011 33870117940 61011 61011) (L 66448053 15349987703844 66448053 66448053)))) (N (N (N (L 75403 125657 14527770435622 75403) (L 7612941 23128243244 16791485081650 7612941) (L 16545323 14041878648860 16545323 16545323) (L 8670640303869078 7473267544726582 8670640303869078 8670640303869078)) (N (L 13764332424324 212253 16385214307384 13764332424324) (L 14107824679 14595415386184 8390121199556650 14107824679) (L 101059 16516875053086 101059 101059) (L 24202299619416 14045649868872 24202299619416 24202299619416)) (N (L 14177456430726 203089 8315212405953544 14177456430726) (L 29123111 7189451003418640 29123111 29123111) (L 61709003 27669332008 61709003 61709003) (L 12673603213496360 14521858017292 12673603213496360 12673603213496360)) (N (L 24333593235 33860650512 6484114020509710 24333593235) (L 30698021 16516873480216 30698021 30698021) (L 28105874065 17347418046508 28105874065 28105874065) (L 32275025102 14526155098132 32275025102 32275025102))) (N (N (L 18106885 66448109 15350794586154 18106885) (L 30241275537 13425310200886 8596416264948772 30241275537) (L 17205014647962 14592978742300 17205014647962 17205014647962) (L 56988313 14181197185082 56988313 56988313)) (N (L 53302923 200999 16247778498628 53302923) (L 31590274699 15421668114516 8390129521055848 31590274699) (L 28641168005 33864319006 28641168005 28641168005) (L 117411 17347428532308 117411 117411)) (N (L 9575653213214728 221537 8388192490790920 9575653213214728) (L 12868137 32250036240 12868137 12868137) (L 5984022775292528652 15420836846632 5984022775292528652 5984022775292528652) (L 29152811 14527763619852 29152811 29152811)) (N (L 6565383 42749980 11428946791444 6565383) (L 16791892478100 17342312510488 16791892478100 16791892478100) (L 8459670569720008 17342319850548 8459670569720008 8459670569720008) (L 63298225 29977296946 63298225 63298225))) (N (N (L 10231303 203659 14526162438192 10231303) (L 84517 26220231734 8175440747327524 84517) (L 8740697655 14595931543580 8740697655 8740697655) (L 128735 15418160365626 128735 128735)) (N (L 23257750155 208179 5779876012365832 23257750155) (L 12868133 66183235 12868133 12868133) (L 54365831 32257366056 54365831 54365831) (L 28625445 29972566024 28625445 28625445)) (N (L 28097979021 205711 5851894561392652 28097979021) (L 32258742416 12527360030744 32258742416 32258742416) (L 8317833031813260 7190004517333036 8317833031813260 8317833031813260) (L 32408721101 15346760698894 32408721101 32408721101)) (N (L 78361 66143772 6486176410133524 78361) (L 33200369319 7895888303269912 33200369319 33200369319) (L 6128138514200037396 16520370494516 6128138514200037396 6128138514200037396) (L 125557 32807665780 125557 125557))) (N (N (L 9808650761 204045 15972895871026 9808650761) (L 27029031 27423184960 8597103728156710 27029031) (L 16543263 12528165343262 16543263 16543263) (L 59095765 14596199980096 59095765 59095765)) (N (L 8135183 219457 5992631513925640 8135183) (L 23801973389 10877015178256 23801973389 23801973389) (L 31327621829 14592978742312 31327621829 31327621829) (L 27577895 14311926571016 27577895 27577895)) (N (L 39660179 215423 8315625259687948 39660179) (L 8527424342803602 20417892376 8527424342803602 8527424342803602) (L 8389164117101710 12804941181996 8389164117101710 8389164117101710) (L 8460567284127916 16247764342798 8460567284127916 8460567284127916)) (N (L 7612489329617032 51150888 16377557605414 7612489329617032) (L 8739122713 24172843036 8739122713 8739122713) (L 60951 7471893155181622 60951 60951) (L 34021427925 15972892200996 34021427925 34021427925))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x78096029858a871a26e2af8e9629c85e2509a27d448e22a06ba28237b884e3df907e99341af88a8a5e21384ae44881ae89d8dda6c584e6025a66e3dd86b106bc84e6c9a25e36a853e37f81ae38e52cb24f80a637c8995445cbaa2eda26e3aac93e0298df226641af2139b2636aa6668968a5e87684ae4a590b643d911647692aa4b28fce3f08baa2ed8d623e6a26e24f80a637c899e29481ae3aaa27906bca521e18aae871843e06b88ae22d883616c86fe88e803e3a3858d06bc43e01aa25e1ff832e3df801206b82461ad512388a8a5e876884e6c9a25e6c5a26e3708bb699ca27699d8fcd432d0ca448667714f8dfe4b290b64a58e3999cca5e2139b1612b8dda139809699ca66f871a1da10fa66e89b66732139b1689b8a5e8768bb6376a66689684ae13884e6025a1c610fa6720078dc23ef9e0299da23a05485b29988a523bf8e82195a27d462d2e646266773a38efa16390821b58bde61f6673871a26e3dda66f89e8abe29c85e260f66671288a5e876884e6c9a25e0bc8fa21e386ce46b90b24b19b1689b8dc22ed8fc5297c84e12b809e297a27a37984e5993cefa3a08e8e89f865688e4a5f027884e6c9a25e12b8a5e871a64e1c087561dba25a8a084aa3e88db61398d6e35c8dda89d8fc24b190b245e91ae28ba22a99986ca20d884288e816616366671e1850d28bc4aa14f878e28b664f027884e66ec4ae1374a5f297a23a027884e1789b1666e4a2f28b800e1b359bb0618ea621384ae89b8abe29c99ba139663b305905166ec84e6c9a25e12b8d6e35c8dda89d99ba14fa22a440c5122b2c02e1624a5f05485ba9998186027884e6c9a25e12b84ee37c8dee89ba28229c8a5d2afcaca32a8abd297cea61cb9ace6af8d0e2b2484f12b860217f85e689ea1c688ea64e98ea26e37c884e13a48532908ac1213e63a89b8df2180a27a17fa1c6179a23a993815239c85961c0a666876a66a896875a8a08db68a0a1da01a843e0548e7212985967819dfe780a66e42c918a15c88522138a5e3ad81b6436d2b629dd2624404a5f10f893e2948a7629789962678c9e31892522f590da3428cfe4998d4263b666f01a843e24f90f24b181b6294899e2ea8fcd99ac06a10f893e05484a621082f215c918a42c90f244481b60cd8a522ea899d999c70239c84a61d5876e896a2822108db63e8857246290b24b18fc198ec5fe87185e688e8152180a27a39c84a61658dba29ca63a998a25a210857246290b24a98eb5998c07224e87561d6a1da8a0843e2ed81b625aa65f43ea65b4b7921198ec5fe8718072180a27a29c8dba24e85e688ea64e0548e72129859612b84ea35d8dee8a08eb64a992ae42c90be462921215c896a20d88422eda25a98ea1d9993c15239c84a616584ae008805602984d6027a26e876893a36e8a7210f81b643c90fa42c90be462921215c896a20d88422eda25a8a0a6473eb86f96c9c4ae6c5a26e6c9801e0158096027a1c6876a64213887021d28766896a28212a82f23e88bb610f833644490b246b86d220d8842160a239990c09e87680968718056007893a12b8d723688de637ba27a8a08a722ed896a48490be43e858a88e815216ea63710f81b56c9db1689b84ae13784e61c087621d2876635c8da2876a25a8a082f22ed84aa3e88fca4b190b246b86d220d8842161a2396c5c4ae0298df21395adb195a27e3d9815287185fe055a1ce0a286b5509d426195866a88ea1ce6b681721605adb3a5a27e3a79e0a15fa642993a22a98d8666893a2669969ada9919b260368f222bb9b15996c4f666e66574aba6534b79169991c90e991822d993ce963a7a6423609426992c0d614466470a7a1ed990e27e7828af66c58f226c9663f3a7817e163663b0c186f94a1d0be4a18d6998de22a509867a988863a18fa1ce89f817298cce961624f0b33f8c5e3534f033c08d723c2662f442823f4bd914908ec23a00b823d98ac1723a38591989ce223a08f41988e22a893862688e661f3e486b9986cd262e68c5e30f661714d851e88565cf34aa5cd984c16617a81d9281ca0627b8c3d983ce963cd660b830a0be30f5e6f79b9e7230f66073a68589980d07641c8d9d97fe5aa11ca5fb108805128bcdfe1404a2328b8c0e28865f724f8bca37a899d97ccc7e0ff65ef31f840197ad26a391d2ee4904e433918d5239065e733d8bbe110a5e349192e245065df33b844234ea5db44f92ee49a65d728d8a7d2fccbfe2fc908d974cd2a26b8a3a2cc8af1973c9ae2be65cb26ba5c73498b422bc65c341b908596fca3a2ad65bb887a24214fa2513cfce961644f3b3cf8d823ce65b745292f644a65b320a923b3208401483d08e101d15a49e93050fcc40630583f121cd20e4ba923921bc872336886d96bce723ab65ab0ea841e11c65a73b18ee636765a3348840a965659f3b28eea367659b1098465965c8d296365933458c463398d3d963c392113658b33a8b2629f4d373158d3505ac16205a8cdd961c3061bd658312784c9) (packedGroup 6 0x4b991ad0bacbb6370843e897884e06ba24e12b9e0677f82ea22d88b224b883689982ee87b82f2896874a1eb86f10bbc4ae3e68fa2896874a1eb86f50bacbb6370893a47790be44692124b383360ce896625a8fca0ba82ee3168a6e2968f9e327925e0f590d644d44df355a282430a27a36d91da87687d2897884e1378d623e8a25a1d28d7689b8bb63aba6664ab44df355a282430a27a36d91da87687d2897884e12b90b2896874a35d84de89b8bb601e8fc63f28a724b3a1c642f85f24aba5ae88e50b3476a1da21384aa0bca1ce42c91ae1b486ce20d883a1e18916899622b3348ac187bcfca0cd90cb43292d5873cd568a090c289e8db6476a1da21392a64b18fca2ea8bb689b893e37c899e294a67d430c4ae37990c21395e0b39b8dfa66dceae4b4cd6a4a992e64a052bb98891ad476c7d2897884e06ba24e12b876213a8dda89d91da42799e61a29b9d476c1ae89387d2897876221399e214da22a1f4a25e1d8884e06ba24e6e6892e899a1ee1ed83e220c47d3355a2821f491da370a26e4309b15476c7d247690c266d528f24f899d476e64287181ae8938932355a28221380a6027a26e876843e2eda671430c5f64a347d3990a1c606ba24e24c8d568a0884e12b9e02782a27a36da64e87392d224f80a635d861a4308a5226792ca2ea8c629a087568968fa23f292ce42f91de22a883620e92ba899a22a47690b614487d61f4a6870388c3d9a0cbaa8a08db6876843e99ce67222d50c34b48d7606ba24e24c8d568a0a27a36da642871884e9a0a25a1d5a1da10f88b647791e242f90c24b392b23ad8d623f06683355a28289e8db62138fa299f92ae42f92ce3f0667f355a28289e8db63ae52d3355a28289e8db6990a1c689b8a724b490c24ac8eb9998ce0e39952d389ba642871a27a355a28236d81ae8938932993a1ce213a66287684ae02784ea1d5a25a3e892d23f04fc724e8fc625a667b485a66f4af92d1998ca7201c893a36d843e2ed88b625aa65a477664f9909b1666d809e99b664302599b617c928d988d2e6475658729481dd873c84e06ba24e37684da89d856267359b706ba24e24c84ae1398dda89d856266d4fc748590c24b48fc56c9d0f64ba91a1355d28e06ba24e12b8d5620d92ba88a91da144802e0358f3e873864a89f52bb06ba24e12b863e18ea27e87381723cf51db06ba24e12b8d82388859289f8172192a1cd42dc50a143802e3608591355d28e4ae85f287181ae37b85f6213a24e12b9b2613a876e1d9875a876a25e896843e01a893212a82f222991d647691de42c90b642f91ae4a5911a50986d20cb87861e38d56357880288a8e3a1438e1a89d5b27871a27a21380a6135809e89b8abe8768a7210f985d4aed28e37b884e06ba24e12b84e2139876e1d9875a0078096876a25e896a1c610f893212a92ba22991d642ca67646ba22a1e394254aec4ae20d85814a3e23a06ba24e988862e4a380d6873528f88e81ae89384ae98886321448e2289f519743492b945ed2e645e4d7712b80a637c84e9213d1968a0870206ba24e12b872e1c78742897a25a876809e13a8d7696187b21eb884d465c70212b8dee13a809e465a1d9213c84e89951971ca9042897518342f9181445d19635a90d24a34e8b3bd8a5f3a18e8a33748af3a08f31213c63688a41af2139b268978a5e876872a21384ae06b910288e88ae8999116139801a14287c2896884221381ae440a23a22ba26612b9116139801a1448e2289f8e7e14287c2896809687181521e1a642297a1da50991b242f85b2463857122bc1ae990a64e22b5117297a1da37ba28221381ae6c58dda28891163688d6e440a23a990a26e01e893a12b850e14480ae035a1ce055a66220fa2661f0a25a0bc8fa20058fc699e90ad998c786297a1da37ba28221381ae6c58dda2889116368a64222ba2661f0a661440c4ae99d84e635b8d724406643990884e12b84a612aa23a896a6761398d6e35c850e1b5858599dc01a00785123608589993c84e12b883620fa23a161858235c801e13966432139b1689b84ae138a64213748af21381ae12b88ae007802e1398d6e14448af297884e6c5a26e993a28222b809699d667b4b992c599de1da2ed8dc201e893a3f392d2430921625aa1ee29482b607748af8718a5e876884e6c5a26e993a2822ed8dc26c9a25e24a843e22ba673477a66742f92ce3f366638968fa250991ae42c92c63f1664f297a1da2139b2689784ae37b84e6138801e025875a871a25a10f82f220e878a24a86c646b90b247588a617885b289ea23a6b6ce8e16254270bc86c546dd0c246d512346291d506be22a1288a5e876884e6c9a25e448a27a509a23a16d81ae0158096029a1c689b8abe10f815236e8a726afa66206da25a43c82f21e3884242c91ae1b141af06ba282448a27a509a23a16d8e7237ba22a1288a5e876884e6c9a25e12b84ee1d6a25a0bc878e21086c646c90be4639ada15c542706ba2824488dee88a884e12b84e689e84ae)) (q (packedGroup 6 0x2081d90f6c4b66b643cb0f68bea0f2677f240a8099d1e7d247c66c72d68abd93cd13247e51c32e691c1891cbea2f987a92f3cb9a2f35b470668b0e09d5ab32e6a6c549dc3829db50bf42f909e6d150bf6c090be49d592f1a288de24d527b320882a40886d63fb877a1dda77e4145277427992d470cfea9e150bf47090be41b842621e887612ea7f61ba927605c86d60eda59a66f90221f8882a126829e0a4858a35c84e21a288de891a4f2149a49d49dc172035a6769928d8a01450bf4709b3a66fa74666f90be49e88d649d527b347971e1a288de49e50bf41b842621d84ba21e8d2e0e7a6ce11c847605c90be66f86ae6ac88d61a2a7bb13da4f16acc68a2379ab295151c34709b399eccc4e9ee5b3b4279b39470c90e10999be470a7471fe9adf4279ae56b5cb9a342a7b14bcc39e34b847611884020fe8212a0351c322e8d1e66f91c249d971e1a2927b9f2a70549dccee347a745470ccee22e8d2e34799be0e7a816a06845a1a2893647c91fe4bd927a47092f249d8d3e3508bea2f98c522c090963c3a80a6b7a5ce6b5681b1ab8c8266fa81a1a284f69099f729a2a3f1a06c68a9099ab320b889a6ac68170e78cee34b8d1e11d8462088a7466b7cd1e6b7868a3c8893647c91fe4bd927a4bc92764258be634f6747405868a13d893647c91fe4bd927a47092769d187a9a04ce1a4145b034279b0196ee4fa15aa5b9a03c33e9f5680b13d87a9a01cb46973519f4b0919da00c56e21f67ff2e6a7b1483cd1e48367fb0d5834601467f734b83b610984719fcc8f642367ef06684419faca3a337520f483844d9f9cc6a0fe67e332b8cb221d67df28e8b8d966cd2e96666db113a6da24d67db04ba5ed9f5c12604680519f4d2f6470524b4bd924a30067cf47588b19f2e72624d670b326a7092f5cc6a2f5520348192019f1d30248dd2c248d67c33b68b6a2b067bf03e83d59eec31e0f467b723fa58d0bdc7a21ea82f61b467b30d48bd59ebc6d61de67ab2e88cdd9e9ce1a39967a305a80519e7cb522be679b2fe83cd9e5c0fa0f3677734790169dd679337684e19e3c41e014678b3148b2a34e67873428bd59c1ccee9c1678347c91fe4bd927a45292769d1844d9dfcdda0d284e59a3cc722e6a68d9dee7060de927e113915f481915d2d9cd022d98d4d9ddc90242367734b891c59dbccee315a7060f4a76b49b91334b891319d9d01e4068d9d9bad2f69ba6703418a702101a7099b5d1f247f92f649e914a49d844e3238d3d670e6d64bc59bf670909e66f67339cc91493cdcae63cd67633458b1e34e675f0888af19d6cb9a3418bd59d5cb9a2f54bcf25b8bcd9c0c3929c06443910893290a67532e68bcd96dd27a49d49b796d83d1051c3b226d8c3d050c14200681459d3c7fe24d674b34881fe11567472fa8d3d9d0c0fa278673f3f68ff6367673b1b588759cdcc820fe672f347a72d9ccd2f649966eb347a6e99cbcd3e49992f69bad14a4bca6e99b7cc829b7672b108821211866f33138b969bc672749d927a47f6723499a71f4bd92f19c6d0220eda7171b588261f667133479016235908d9c3d266964670b3479016241908d966c90e0eda5999c1cc5634f670334888c6106844d9bfd26a96452474b892459beccf69bdcb963118bc297aa5919bccbc20f4a6ef49092ee44b66eb1138bfe42366e745292f64998d3d9b8d2424bb914d9b7c3a60fe515b49e915944fd2ee44f66db452a6d74bd91f19b4d14a4bd91399b3c39e9664f0b3498f099b2c9a627844cb01f84c99b1cd0625b8bd19b0c16698c66bf3a58f31145c4b238a85159a2c4b29af87be30f8e2a9a266bf12c850e46bd01e46b430b3648d9a0c286f99aecd9a36080ce14466b702481e99acc16607666af0bb91619aac28a07666a73a3816617e858d07bc17a33741e7079801e07b516b229899f2679169873cf661ad4acb3888e962b285193ecce8e16147cf12e8fb21f3a1cd9a8d16a4b792ae3ab669f3a0861d9a6ce1a99251e34af91e19a5cf661ae669312e87c2143491311689119a3ccfe2f5668b03885119a0c172162667f39b8eb5356cd5a3ac667324e8a7225a6667337816a2a381e9993c01a08b521b4989219990ca922ac8cdd672d9ce672888a5ff662339c8eb597dc5ea163627726d8051899c93a2ed8965896c62e88e624f12e8d82364a1cf14680321bf5dff12e9dfd781c43e4a65dff00b803e1468d861bf52db1278dc61cf84c54b3ce6e3ab529b053824e06a525f3188c3d476c0a22f28369145c0e214551af38a8c3d44dc0a297d50d33f090d24b650f74b79299435c42e10a8051430d2ea43d50af42b801542fc0d61628d8214650b310a8875355ce0e3d58f312a9c4a21e386c929bcde63be499f4b791dd213cdfa38e47d34b792ad1bcc93e2ab899d137c93a3708bb625a42eb2a98a8a33741af06ba24e12b82ea16584de1398096172a1c5137c2ea06ba24e37985ce89e42eb355a2821f484de008805602580a6027a1c689b82ea87642ef) (packedGroup 6 0x2ee66d39b48449a31e72234f68c32efa8bf391926a34f68bb2b7a7c642468b72ef8e4649a8d39a2cc30211868af0ea8051a2ac46ea29c46210989159e7e79e28968a30608051a27cdea265689b28e8aed23ad06223a920da25ca362b568933258ad5a23cd3a97a8bc1a22c3aa0c36887410a755a20d2ca1e0524f431924da1fcdd6265686fa1b83d5a1ec0a637c84eda1bd13249b8d45a17ca362b4683f33ba86d9e7cc32414678b9d4a7560d589959e0c0a2265677f28e8af19dbc90242566f742e90f99b5d022414667726b8a1999ce76a9c1666b04f80860238bd9985c0860238bd197fc3ba97dc0d230f5b07260a75160ddb0660d65e70eb8051977c71a99a5427346a85d4bdcc6aa0f52ef345a76d4bacd169b552e7345a7813f1cdc23f152e334ba5fd4b7cb9697952cf345a5dd4b0d0169df52bf339a6f54aacd2a9e752a3345a789132cdca132414734b81453ecc4b23ec50b712d90b54a4cda64b3528b12d8fb14a0c4b697d526336ea6712b2c4b62b2525b14ca615495c4aa5094d2312da675114cd221144d473458d451b3c4aa1b346cb12a86c91b4c4aa1b446c712a86c515cc4a615c496324e8961259c93a259496b24e8969131c49e13144d312784d12b5cd1a2b54bc32e58bc12eecb962ee4d433458d41423cd1e423444b3488449115cd2211550933479091422cd1e422509b34790992b8cd1a2b84adf3468add2b4cd1a2b44adb3468ad9133c49e13344c312784c142ed2de42e511b4b79119438d2de43851674ba9165494d2ea4aa4e0b4b08e0948bd2c248b4c034b88c01433d2ee433415b4bb815948ad2ee48a50ef4bd90ed466d2f646651ef47b92a1487d1ee48750e749890e5474d2be474511f4af911d35ad2e635a50af4b990ad382d2923824d6b4a08d69493d28a35a4c9f4968c9d43bd25232750cf4958c9d300d24e300415b43b8159005d0ce00550bb42e8015a1dcdfe140c4a214068730e4844f348844da1bcc5634ecd1634e4bcf3188d062f366df0e78465425cd1e4254b673498b659b6cc7e9b666cf20aa6dd389cd2e9b347cf38987cd137c07a137668312da681992c4b299266c312da6c198ac4b698a664712ea645981c4b69814f3f12d8f3d13bc4ae13b44eb12b84e9263c93e263499b24f89993eecba23ee430f2e9830d138c4ae13844e712b84e5146c4b2146458312d8581353cd26353451312c8511143c4b2143450b12c85092f7cb9a2f74bd32e68bd12f6cb9a2f64a4f2518a4d264c93e264499724f89952bccd2a2bc49c725089c5164c4b6164458712d8585163c4b6163458b12d85892bdcd2a2bd4aef34a8aed2becd2a2be4aff34a8afd884c1ae88446fb12e86f91bfc4ba1bf46f712e86f596cc3a696c446f34b846d118cd2e118446734b846511acd2e11a527731b92759fdc90e9fd66a712da6a59a6c4b29a6663f12da63d440c5e644065ab34ba5a9a1ac39a0fd686731e8e62414447334b8471a18c9b230f685f1128c962b5685b26b8b4a28a4d373158d160f5a76a34d685728e8ac1a14e72a014684f0208131a12c2c6050684734a89ae30f684338c89e9a0fc3fa10083429f5672b34ba729a0ec9fa30f683724383b61f666f320083829bc68332eda0e16c1cfe66c152773498d022d58d4d484cd1620092751f4c7d248468270668271a02cdda3996707345a7059fcc212086805134fcd1634f67ef348837a113679312ba7916c0d9c224d4fe76c0909e3f9888a6bd675f41a9066367672f32c8cda42152274b892259b9e76a0f266db0e7847604b83f546cd2de46c65974188d1e23b90164235b3b33b906210588fa6bbe72e6b7cbea2f9920d6b5cd2e26b8b4a9d75ad331aa8255cbd062347a7f15c9c1ce0144bbf2e58bbd3f9d0a23f9571f1a299bd507c31e9bc535303f827d49ecd229b651c73318c3d470d1524b891c6a02510b48c9109452ccfa9fb4fe73f99b3942fcc664704fe73f990be315909e5c950bf66f90be6c08fe62268d2249e914a6b4972e3fb88261b588120de877a0c4a76d452d0222268cee1028d2241b88e234fa82a49993525c692f63fb88261b5914a1dd877a113809e0dc84e61f78d6e37985124218032342835d49ed0be6c08fe649e972e6bb88d2a0a527b33b840a34888e234fa82a499971e4bd914a9654fe76ce8fe63119b02226927a320909e6b29ad66cc527b3fb8fea6b04fe742f9b026b7889a3f9909e6b2882a1b5927a490c4ae1dd4fe720a83a633b8c8234884463ef8fee3fa8fe65079ac29be8b9634f831249aa6de0ff92ee12482aa0b1812e04992426ae899a2ee894e6af907e2af5adf33b840a3489ade9b9a595a0bc09e0d7680f1dda80e1de50c70059262431682b33b840a9decd229de68274009ad598cc4b698c68233738d9da07c37a0f44bd72e68d0a2f5658f3488906963681b2e583122f068173df82e1a03c09e13967b7348a7b5481cc360fd50bf42890bd443d20644367cb20488065c652334bd92319e1d06e9ce5adb))) (q (q (packedGroup 6 0x43ac10a48790e98efebb28ef873a92c6bb31c687168e54c7731d84822d96baf3c89091aeac9a62c48ad5ae9cfae1bd6ba33198d0a3faa751ae7cf2a26e8aed260cd0628e8b3a3b489822ad6b9b2838dd60238999adecc820d4a75aade8bd99e7cc7a9e765e32f0a5e24526b973148b1234e416f0c0816e0146b93192866a93d6b8f3148d45782cda67826b8b2d486aa3e5691731489a62c48f22351a91649967332f88bfa34ea7321136b874c0930648da5b62b48be234e6b8331a81260d383f5adfc58616481661884aa73e88aa5aded0220e9ab7741483feadcc08e3758a0e2656b6f3a38de617d8efdadac5f202581e9ad9c2aa0b18ab9ad8c31e4846b5fad7a4be91d853a8856b5fad78522154a22dad7e262149a505ad6cd0a343928dacbc9ce74e621f887854e14d856687e621facb855a14aa21dacbeb2e880664f99381dd947e51e16785be923651f92985a694762fbad6a2fa16fa2d1ad6c5d6172a4a5ad5c7820c186fdad4eb5216c85d69246b538bb85a68b56b4f0a282be2bc6b4b007803e0d7655b00680320d764cf0f78131927e49e16f85ce933649f92785da9566b4737984e5a23cc46a236b43443927dacfc19a09f6b3b37b84e1acdc09666e6b333a58585acbc5429196b2b00f8369ac9c51e66f6b2337984e1ac7c0920da6b1b2b6ab173218d39ac4ccea34e676333aa761ac3c22aac2c2260146b0705981ddac0c09e0298bd1a9aea6aa88ea2234f6aff22ea829a9cea7249a6957453819a33ea955abde752abda755abee7569d48306abdc0a20d6440724184069636af30668b2209c6aef96aaaea11c92e233589be2bc6aeb30d83b22bcaae72928051ab8cafa2bd8c3633584716accc626ac63ff18ea3fdab7c0920268bd19fcead29fca5fbab4846e11a83b297e6a87025aa85ab6c15e08d6ad73158d3da7dce3e47b9175a1cc42611a63e3a7da871087c9be0878af18dee3e21c6a3798f8e3861cea3e1ab4c41e0ea8465a2fcce6a2f69d3a748961a22c41ea226acf0de92ed4a7ce3e04290e64a76acb0e0aa5dab1cae62e16ac30e092edaafc0820776abb2c28a362b668af0eca8ad26dc31e313840a26d6ab731b8b7228a541f33d83825076ab3102a7edaabca4e337637b1c5a37926dc39226da871aaae65243e6aa73b78621aa8eaa216f85a6175a2e1aa8eaa28b185b29206aa316785ca8b044ef0278dee13b6a9faa6890a23d9945aa6c8fe239890265b6a970de89b69fb6a93028928daa3cc8a34f4a13425a72234e49f728489f630f4e173858e1230f6a8b3398bc1a9cd22a2a0499f26788b58fae3ea1c7aa71aa1cde618284edaa0c222118643f0e083d18fae3ea90f6a7f2538bbda9ec876981886da9dc01e16263eb1c5a3e9a9cc73e8f86a6f17e83d9a9acc8e322920da99c57a3676a6326b8b4628a6a5f0c692eda8bc31aa8b6a5b3b6a5bda95c0f60f2436f3438eda2ad43630db80220d86a532c9819a4b36a4f0c792eda92cc7a3988a19a91cb6a0b566e3113a6e22f06a43258921e0056a3f02581d9a8ec1720146a372b98b8929bce8e29b6a332429aeda8bc7f60f46a2b0598589a89e592a88e90a4996a1f9f49129a86cb3a2bd684f033a84da85cb262ca9b09a84c08e4a36a0f2518cdda82c20e1126a0796da591a80c0fe09e674b242a749a7fcce634e69fb08f92664a869f79cca591101c40642569f33838dd2367670b3a7817e16251cb472a77245692fe9c26787109a785a0bc6d69e1877a1dd8302a0b69ef10688fa4189aeda7ac09613b69e7377a9e33a08d9da77cc962a069db0808449a75c4e60068511a74d21e45d69cf3788995a72c4220898461963c40a96369c7102844d271c9c630f48eb0e488e9a59e96611269c307f8451976e5da34f69bf96d8d3da6ec3a204e6353080a351a6dc15e07669b30e98401a6bc9ae2bb69ab3248a81a69e5b635069a34068fb9a67c09a264699b30e83f9a65ccd62b0699337a8999a63c202114698b3398c462c7894ea2d69870878051a2fe8be2f069832668de22b06943a50908596fcb3a96f697f9cc8d39a5ec6ee3ee69773038c360ff697337c928da5bd23649c696b0e78401a59cbfa2b569632c2a85da57c9ae2e1695b2528bbda55d13e1106953066a929a53c09a26568fba3e9301a52cb46a38694748989e19e6c9ea2798bb69e669433348ac5a4fcd4a126693b0818271a4dc1fe11248eb10688e9a4cd236455681b3efa819a4bc08e0208abda4accfa44f922a1108c9629f692702481d9a48e6ee0f2691f28f8d9da45d2329c7a915a46d0261b78fb9a45cad2a44cc92422690f326908da42c23e9c7a70b9c2a58da41cd9ea40ca463c98aeda3fc4261b5a7f621d886e41da6814a5ce6e3698e3e3ac92534949295a3ed2362b668f71098471a3cc03e0d668ef05ca631a3ad0ae45868e73c89095a38c9ae2bc68df2908ab9a36c08e26468d73779051a34cdde3be65e728f8cdd0eec3ba97968cf242a829a32c37a102844997ae5ea) (packedGroup 6 0x982e0e663f8d2a34b963679ca076aa7a16a1989e527b9563734b963624860e7644960e165870234a8d2e796a60a184a062839917647babea83786627b3815e09080d6195a01dafacd2a34b9a7e3a08f3a9898f428338f4e8078df636c8e3e83286522779ece777abe70a08239982d8fe796991216585fa1c0a0d636f84c645c90e645882ee982a0b9af4c0ce014660b1c08d2634b8922247878620d885682a86c6002800e7dd849212382460aa83be0419ddd63fccc232f88ba86d88761b5a60a63f890a68358ff9828d2e63f660b34b890223f992586de1b668c890a86d8d2e64061b723d88f234b992585fc666807abc219b9ecd839c49e3098c2a30b8c0a13284c24b6a60a01da0e62ab91367ca5ea3199866e805a69a7b15e33127859613284c2131806201d8db23718dbeaf49f4e1819e7a76a9e32af99ea17d3de1a7d3a1b685fabe72f2ab99af7cd2a3d48f39af4e19a1819e89aa7cd2a821cf663ce5e530a282396a8c8221235a7f34a8f463ce563758d891d644d60e6449e427f38d2634b9f5e12482b60a19fd618b9eb5686cd2eaa74ecf3b38d9d644d60e79085ea7f59912af09eb6643864a803590f34a990d644c5ea34a8d2e6449eb608e82867d759137f1863a7f5590f3a5abdd584cd2a3a58e0e3d0560f58385f2af6961220d990e34a9a8a34b99260839e2a05cabc23cf9e4a18f9e99643d60e17c85f65849a1a20d8c2630a8c2e34b8c0a64388fa2479e6d643cd2a34b99126438f227a69a633d88f39643cd2a34b991232e8ca26435a1b20d8d2e349991a34a9a7e6a88f220839e9a78a99fb05c8f3d584d60e17cabd234a8c263498d2e30296126a89a7e6469a2615e8f220839e9a78a8f4208e8e0e0a482a27a29daa28a9e822779a61584d60eaf685f217dabd267e9611643de822b08b0a64359fb32f8cc268688763498c2e34b8ca23029e6282190861d9876e79499f9821da4e24c882679a5e6334b8921686ccbe34b8ca21d688561b5908679c9aae648890668256136869e6276a8d2a6878d2e64096120a8820e78a561334b8d2a584825608e9e29798cd2a34b82c6584abee78a8172afa5a1b34a9a1e32e8ca27a08ac2686562b1028cee110560f583962aaf49e5334a8d2634b848e12483ee04b82c60b09e6a7a09e5a24c9a4668f8b1268d562b583962a7969e52af48cc232f861a8219e6279a8932af9ac0330b8c0a0ffabe1798d60e7a89e5213684d63308cbe3288c0a1d2876221f9e6278ca7562109a2268b8bb63bc928e79e6bfb20b848daf9c75621f9e622109a11821ddaa7948cc232f8c2e30287661d6876e0ff9e6a21f9e6278c83c621096f958ad60e794abd23308cbe180962a21f9e622109a2e69bccbe3498c2e34b8ca230290861d99a6b1db99fb0ff848d58addaa32f8c2e3288c0a1d5875a1d29e3242183fe67e9e69583ebd23308cbe349860a17fa0865839a6a58a9a6e21fa0aa2109a2558acd2e349991a34a9a7e0aa962a0809ece057abe969ac60a17f960e821abd234a8cbe34b8ca269aabe61d69a6e42182aa64896320809a85af9cd2a3308cbe21fa0aa210abee68796120ae81d28329a1b2c29a1969bddde32f8c2e3288c0a1d5875a1d29f2a421a0b20ff99f969ac5fe583abd234a8d2e7b3828608e59fb0f1971167dd266a7f560faf4abfab01960e69b56373308cbeb00560f69a960e58d99f63498d2eb02ac1234a8cc232f8c2a3498c0a67e961eaf9882633aac0e2e08b8639890521d6a9ee21f9611b03cd2a34b9eef08e9eedb02da6a5838d2a58882862099ede24c9a3d69ad63667d8d2a3098c0a0e48906115915608f9236499ac16b03962269a82aa0ae82867bb8b1e6a0ac0a6966c173498d2eb04c1d21246c0f67e961eaf98cea28d8d3a2f88ad567ecc2630282aa0ae82867bb8b122c29a56b029a7158dcd2a6a296360ae81d20a1ac0e69e59f734a8d2e64495fe0ae81d20a1ac0e643560f34a960e67e82ba074828667dac0f2c29eed69bec06afeabd234a8c263498c0a69f962a0aa82ba074828669b9eee2c19a626a6ac0b3988a29b01ebd2091abf1adec8263feab79a7fcc46a7f6c031b5887daffcfee4216bfb18ba085afbcd2a34b99020809a1daf7ce223d06087182abd234a8d2634babdeaf88492afb82ba074a06e82189326919a3e2c29a39afdc63a8056bf33498d2e1246bef3308cbe34b8ca21d28766208887e421891a81d892e693518738f91ee4616beb0318231af9cd2a349962a5888b0a5876be33498d2e1236bdfaf6a06217f9e51af6c5e617c9e59af5c0d61f76bd378e85f217f9f6e7dd86327ed9f7618b86267ab9f66af3ce229926bcb01b84c1af0cd2a34babc1af1cd2a34b862a190a09a7c1abc305c80d609047a31e8a12e82c854e7f947a31e8a0ce1559fd51e8c5461589ffd1e7c7a22ff879daefc0e20358af1aedce8e17ba681995cdbeaeda6563ac6bbb37e8db2a7dabb53cdce823888f4e3cd6bb701ba581aecca024b24d5b3548d59)) (q (packedGroup 6 0x6419616afc820260a51373149cd51daccc232f876aafc913679888767ef9911651c8e223588ca65159130908186505860e188a62a86d90b6644a0b97efcd2a1aa82ce0a7a1b63cea16a8559ee62b39a8144dcd261da8d2e6a891357dfeaaa06a513730a8c2e1f68d2e1da8d266a89135788d1620bb86c944dd6361da941630a8c2e1dc87761f7990eafc941609081861659e221889ed67c88f7a3b88f6e44d9fbe24c9fe6849a12e7dfa11d7efdfd6832a0ce8309f7f273abb97c8cd2641f90a9788c5ee687c6aa775476b50582421658c2a30b9f5e7df876a7e1892a24c9f8e7dd9e621f7963617b990e7eb9dd67ed8e6e5f9cf929958a6a7e7476b1c0859609094167d7abca45ba66e44791620bb806e5f9876a7ef8dc63e88fc160ac23a7ab57e71c09f1210f82f20cd832e31387023498d2e60797e660a8ce6788aa221b154173308cbe34b9a1e505874a21d9eef2098921505da1e3308cbe505963621e5e337dd89327e154177bb9e3268784d612b8cbe32885e617d85764219f2281f87561b88856961a60a5058051982cd2630b8d2e302848e124811a0ff65877dd892e7e3607f3308cbe30a8c2e34b88761f789217c8ccbe7bb9a1e15e84da12b8c2a3029f223eea8127d3c51200e8d9d7c8cc2a30286d6a04850d7bbde32687883609085961c08cc232f8c2a30b8d2e1d9875a1db887e21d85e624887861f7abc26439ed63498d2e7bba0aa7dd9f2a7b382f21b1849201a843e05391ba0918a7606a5eef24c864a7b75ed7837893284f5e336878d2a3308cbe30a8c2e34b99066949a3e78c87661d6887e21d89220838f221f7abc26439f0578cd80a6878cc232f8ca278c9ed61d2887e17d90866935ed73499a463288c0a9d59a423118cee34b9906694877a1b5aa2267c5e334ff8d2a68f9a5234b990668784da12b8cc232f8c2a30b87621d5887e21d8fba15e892236787de0838f22af08e227c15a2714187dd687da1e6848d266919a5234b99066ce9809687cc2a30b8d2e6879a26468888a5f99e221d887561f65e233498c0a607982aa7b8cea3399826604981a400a759689da1e2228d2e5f9982a9c09801687e1b66018d2a6878d2e6408d26689a82a10296fa68b9ad2688a592499823e083845123bc90623b995d644e03618e9ee563fc64a18f9ee6af0a03523cc8f223d9981583c0ce38885114b6cd2a34b829608e51a334b891d17ecd2e23788da230996d090d91258385961c08d2a63f867a78c92da01884c245d91ee09085fa1889e9a3a39a7e7a28db23ce8f423d38df67b19e8117ed8fe78c92da34a8d2e17e82460959eee08e9a627c145fb16598fe78c92da1c0991201884c245991a2583824278886a66498e9634a8f4237d96120598f3e64387021658062130917647b85f97b1c9de38f45fb17e8c2a30b8d2e7b1892221588261f7592734b88de23699257b1e16281fa15d788c59663f9e324b68702644806213091664689e221a95dd732f8d263289dd5788cd2634b892e24c9fb685aa13e6a88921775ebfe42a424319e86121838d2a34b9ec6057824208e80d60a19f661899f6d4b6de3263f867a5838d2a34b92da184860e7b1815e788824277580d61899dcd7b1cd2a7b5a6267c89ec61899ebd7c8c62eafd5ed7826862e7c15e2334a8d2eaf952db78c98fe4b685fa7a69daa34a8d2e9899e4a18e9e2a05c9f214b6de3263f867a644960e165870218881664b6916245d916645e82ee47b91a27b59e227d39f0618e8642815a16a9618d2a34b86a607f99730819971961cd2e24c89221eda13d7b5c16634a8d2e6439ed6773863a76c823a0a19dbd7b5cf3e3a58d2a3d08df664396127d39ed6813a04681fcdbe38e5ed720d870218e86367b988567b5a07e140800e1b1607f34babed7d3cd2a34b9f23031824178cd8fe64485961c09e327c8a07e17eabea96152db12784ca13084c64b6807636c8dbe7d36587059870218f864a191a60ab019db27bf808236f8e6e1a984c60919176465a5863ac6c0734a8d2e08eabc20a09dcdafac5fa1c09f221658d2a34b863e1928646982abea08e82461a96beb01884c245d919634a8d267bf8dbe39b86a63ac82467bb8a522e08b862728f868399ef5982cd2e9829ebe7b9893224887b67b7660b34a8d2e08e8286af09f657bbcd2a34b824609b9eed81fd8fe81f9e31839cdb237ea9f613160a337e8e3d81fcd2a34b863218f864a8059ec6035815e0905f231278596469a65213284c2131806201d8da236c8dc636f9f4e17e863281f9f228288aae2f2aa917d3df4e8665e3363f867a583860e18f864a792abc278a58ff644960e16587023098c2a3498c2e34b8c0a63fa0e678c916245d917a465a60a17b85ea7a49e6e36fabea792990e7a68e6e24887c21ed87721ddac063fb90a9b01de9232e8ca23e48eb27a08ac2298913679e6beb17a8d2eafa9e2a02f866a7a696127a2a876afbc7862486beb17a8d2a34b817208e82421aa80ae2488f3a1e19e9a3808501) (packedGroup 6 0x809c2421ab55e70909f7609395e63f99641807df5e7d985227e15a1f6879e121529ffd687c54e6875e0701a9e05777e01e8099fd61549ddd809c55e1519dc5807e0b27f9854a77b601728581397dfdf7e1345fdf0a4abf169fda7e3d59dd57d3dfd6777855a8335e233868519786e59e4215a1b0809ead1b7cd2e1b758ff23e9bf1584d61282c9fd6148a01d584d6127f1854680b561314b851e7f952db3e882f21b34f9b386892703385191b7ea9a68685fa70842430908d2e4b686de249850e1428f9a38680ce248ac31249d8fe249874a1b792da0908d2e2488cc232f8876786a03614d863e189a15e85a961281d5e1b34b8636aa69a1a809883a70249271b792da19e8242249ac1a191863618a8f9a80ba0568058562584a0453e6c646b11abc5249de621b7d2da090868a1b7882278846df786878663f84da13584ae4b68242165870234b86de2479636735883615d857a64388aa47791b27f785067d38f9a24986ca3f8ac4e8425fdf1448d8a38680520b986c683b856283f46df30a8c2eb0487da23c86de8458562157a15e77da6baaff5e2378698fe3308cbe1d287b621dabe2b105e1b2099de730a8c2e1f887de657dcd658d58ff09092da19eabee20982424b6867a63fa62634b995e147a056248864680d595f09092da63f867a989a17d63fd8fe143850a38680ce6579ffe687c566771595f153854aaf958ff19eabee1edac1223c9fee153854a65752db165870230a8c2e63f92da687963673587de6439de682ca13e17985ee17a9fe684d9e6a36f8e6e01ba6a21345de768796364b68c2e30a98fe73587de64384b634b891e15e857620d85961c09de613584da17985f682aa0de8359e1a1449f4e249876e9829f75786c7863628e1a141805283382e64a486c646c92ad779dde668796364b68c2e30a98fe73587de64384b634b891e15e857620d878609085961c0abee1dc87767f7a00e17ba0063f69e1a3628e1a141ac0e7ff80864a480524a982e60bb86c5786c5127d380ce374ac0d779d2da30b8c2a63f9a1e58d9cd61f784b634b891e15e857620d878609085961c084be1558552afb87721dd85ee17aa19ab039e1a7799daa3868dd236f806e7d384d23e69e21866c0ce02185123628e1a014a19a7a2a0fe0b98dbe01b86c69ab84d1687d2da63f824230a8c2eb04abda1f888f28459fee1558552657e15ea049df54b6d8fe09085961c08cc232f8d2e248995eaf6ac1623c883621e85ee17a9a1e22aac1e477a6524b69fe684d9e6a36f806e13452dbb0b9eb64b6abc2771853a7f16c2f1488556154abe67af92da7735a1f24a9a1e7e16c178459fee1488556154ac15af6d95e3308cbe179860221e88f26879f8d657d8fe0908cc232f8ca2afba0b282eac2e17dabda24a88f221d875a1d590867ca843e62a58ff0908cc232f8d2e6578826248a0bab0b88f221d874a98998fe837595f34aa0866576c4323c9f8d657cd2a34b995e1aa823ab109f06b14ac1e85a6c53b10995e3e2a1a20908d2e24896361ed85e6815852a8036c4f34aac4b74c8f227426c4334b995e1aa9eeeafc8d2e34aac41b0ac66e7ab595f0908cc232fac22775860217b8826412887a23c9fee857852a156ac2aaa99df523ccd2e17e88f26576c47388850db10c23a7ab866e7e36c3f22d81aab0eca764796c370358509249ccbe30a8d2ea468fba1b98925b0cddf6159a15db0accc232f887a805ac2a80d6c2f82e8cc232fa06221eac2b20f995f17e8d2e657890a7236c27b09a01e77785267f56c27b09851e14c9dc5b09ddce1529fc5b08cd2e7bb6c1f34bac1e23788f62428902657ac126526c1f34bac1e66085fa233ac126566c1f34a88da0839d0db06e0ba845852e1578562b05ebe680d6c133308cbe9ce6c0fb03856a1549ffdb03de121559dc5b02c08604e6bf71558552afd6c073e582c60ff6bff3869f4dafdddbea049fa5afbc7a2affabf682c8522154abedaffc7a27f59fe614b855e7f1a8127716bf71478546152a02ea049dedafbc7a2807a8127776beb0338511af9c50e1428e1a0339e11aa9c0ce1426813033a7033868511989e6261849612643a655989cd2a69fa626995e6569c09fc6153a0459c0c5361479ffd995dfd6833852a80761b734a8d2e6a1820e648617f7f1863e803592709386a5644cf226a0582b09280b20415417198a16923ac43e609476b40588e9090d82a1da941609081863498d2e644860e735992682ea58624cabfa845611f24b892a82c5cd734b8856247591364496367355fbf24a9f85735ccc232f887a86da0c27ef9f8d644c5ee6449a1f687abf1644c5ee50582421658d2a7d797e68219fb55f9dfae39b97e677558ff63f864685f58ff63fa0b960acd2a68f8d2e64194160908186083a11e6448622735abf260a611f34b9906694890a5058242061860e58d9cd6830ebf27e3591317b94160908186830476b5058242061876a6449cd6830da4aaa99a4d735c6aa69259131da8d2a68f8d2e)))) (q (q (q (packedGroup 6 0x66f45fb34b891e17e5e5b83289328494f9f30a8c0a3d28f9d775cf8a77547a31e880961398dee83346df1b79e5a7ff85228115e5b14f85567f146df80ba12e14a9fe517ec5fa23c9de61b7843977dcdee13945fb796843a09085fa79b9f8eaf883ee0f89df67ce9ece7fb854a156a0ba85782b63e286bd7b3c24232f8ca230280966c58766139a752853a16e3798bb64219b3579bde6e858a6a681d85a67fb9e8b025ab4579bc5b6176a0767fb81661638096798cd721395e5b09099be22788866015e2b311aa21779e11e8265a6f69b9f5d6bcc1661605a6f7dd859a7db57eb9cf90515f5cdda584c09613951a323897d5246c82624646df83082b67e345c77d79fae1719f7510ec43a1b7961276c9a6e58497ea46886de6bca11e172a0b96bcccc232f8d2e6bf9fde779ac0169bd6121b79e61584d7ea46886de10eabf20a79e2a7b7892a1759ee65849eb55fadf66468c6de10e97ea69b9eae7e38c2a30b8d2e46889221b587deaf0963569bd7ea1b7843a6bc9db27f7ac028268cc232f8d2e69b9de71d591a221fabc2779892169bdfde0909a6d76cdede24c9ecd6bcebf25fa86de10e82420a782c27b99ede76c96127ad855266f57eb1b7843a6bca11e5faabf16bcc6de7ef57eb0a7892a7b746df10e8d2634b86deafe9ead1b7c242b08a0aa1b788225faac1217e57e75f99e395facc2630a8d2630b8d2e3029f8e79b9fee7a2a0b212546df82aac220908cc232f8d2e1b7887a21dabc21d39af278e9f5e7c49f8e17597e96bcc74e0908d2eafc829e80d892e7969f2a6bc97eb10f97e980dcc2630a8c2e3029e6e7fba03682e9af2ac946df82aac220908c2630a8c2e30286de7e39e6e7fb9e8aafca0b31759df60a7a0ba15299bd82aec223308cbe3498d2e1d2887682a86deafe9f8d82aec2232f8cc21d288763498d2e208848eb10606f1ed8921809ce1a1435f233e886d17a2cd2634b83ee0a4849579ac92221d5aff6bc9e5a16f9e416bcc5d61729fd5579c54e17099bd10ec43a5799a6b3498d2eafe595f00b858964ace1a1ed850d584ccc232fabf20b0ac021d591a221f910281f4cbb3769e9910ed5e66578cba07c824269a843a12b8de65848f6e7a69f22b008756a03561337982427a68c2a302ac021db90513e7df22414443b07c95e632e995e69a9e62090961282c85ca7a29fe601ba0b217288ba09087023498d2e69f8f6e7b59f221dda14637184d245b917299b8a761988fc23f3929a81b8f9e33d888a10e88566bf9af26bb9929584c1f232e995e69a9e6209089327f585d65849e6a7a2c7a266f5e6b34b8f6e7c887761f08921584c24258499bd69ade6269a9e89798de6a24c9e5969addd6afc824269aa026775abf230a8d2630b8d2e302a0ce1d6876e1f7891a1239e4ab015a6b775abf20908d2630b8d2e3029e621f0a02682a8f960b19a6a833cc2a302905182acd2e792891d809cf8637682d67a6c08a1395e8b7a08242afb99bd792ccbe330887e643a07d69bddde66f595f32e82423308cbe69b9e4aafc82c265791a221fa07e440877641f9dd63e29dee66f9e83175a0cd79ec6d62485e4b34990aa82a8f8aafc82c283ba1b677bec0e77b9fe569bcd2a3098d263029e6a69b90aa8098f663e29e827a69e8a2b3abf20b09daa28a856a2779a5969bde4a0909a6e79099be17698327a45a6fafc82ce7a082c276a824234a8c2630a8c0a69b907e4149a7e7a69b162b39e7a28789d26965e4b79aabf20b09daa154853a7909e4a440963532eccba79c892a79a4cbb32ea11e32ea09b82e89328455ea37a891717e1ca6a60f4cbb32eabf17a8d0e60415def77b855a84b4cbb7e182ce0b082461c08cba12f806e7a8ac1e855a11677da15eb0380b2277abca04290e645c5ea30539a7e3e29dd640e8dce01b8246090870283f8dc6134916245b9172462a66e29d8fc206c81aa3588a5222285723bf8e8e8269ea281d60ff85b892a8514cbb7e182ce0b0824232e8c2630a8ca2302a0fe3df9f224148dce8429b162878aba3998d823bf610b7fb892a7f960ff0b082427759f963e299be83bac0e7f960ef3498c2e34b8c0a69a5f870b382c23498c2e34b8c0a1759f867e59a6a833c5e28015f9732f8ca2421a0a97e1c24232e8ca23df85b27e5892a7fb9f8681d5f9732e8ca281b9fe67e1eb6e6c58ab9579d5e67d9de3a83382421789fae60ccf7e1ac57e71759f5d579d5e683381f234b97e62098922b079f8d5fad7ea23498315f9de3a34b9f867d9892a7e39636735891e81f91026439f5e1dd9fb641fabf65f95f670908cba3498ca242aa0267d9a0aa7e582d22b08ff63feaa11837cbb663860cf34b9e327bba58582acc2a3498c0a42a8f8a41460273498f9242a5f673498f7e42a55e778e9f667eda0267dd85ca5796027090a1cd7d9de3a80985d617285b27d79f767db910219a9f65809de3a80995e5815c43e2ed98417e5df9678e8cba3098ca23028f8a3df8f927e98a1a7eb8ac67e789ce29c9b09) (packedGroup 6 0x7b7ca2a2878dd64a353a7031808204e53a37b79eda30f4cf32e58cf243353874e893a601441174e3938601441130448002045602f1e087723eb86fd803cb4aa3860073038d4d7ffcb4e3538c0e3058af27fbccd6118595b33caa7d22fc8be23299597f9c4b2aff5fdf153a0e5773ddceb095fd733baa217f3c382a8b4eff3a38efd23bc8d623b5fc7021a4cd7efcce6a23590737a99057edc166ada5faf02299b97e9c17216044cb243a785127c49e132526301c92617e7cc46339a8b513bc76e13b5f972be8af626faae5497cb9a4974ad32c489a62b45f6f1098d2e41b8d0e3375f5f10984617d3c4760e784029caa7d57c1ca36aea5ee723088e65215ed7910892a24ba4257b3c5121f75ebf3178cfe9d45e932518d962508d8a2d39e91784cb5e7845e933cc8aed7a0cf322bf5df72dd9e11496e21e77d925a91d854a88b5e7323e9e6f4239e632ff844d0dbcb6a0db5e5b12f85daad4485f2178cdd794eb7e1845dc733d9dc5792c8faa635e432ce836d554cb0277b836e54ed5522c28b1e54e55535548b1254d436f24f89460db5e3b33a8b0a28daa72a7f5e3348b9271784c93e250812e31f8a1d77de21e894a4a6149a4f977bc93e250aa49779cc662f45ddf3208b9e25090220e98c3d775c3220c693a5771c32a102a6e13bfc5ee3bf5db3540894e5425cd755a954e253958d4a0c1664a05aa30858a4a2bc5a6b2d1a675641cbca26657e79c196379c8a595505d15e4c2a8e53eccc8a326a779246cc966bb48f323c859e16f9fcd23cdfd6169a0611bcc6f216f85da83546f37f585ce80145c70268de21bc4243171824210e983623c9afe2469fd616985da8189ef6835491b171824210e983623c9afe246859e1739fce7bda005246c24210e85be60d48f309088f23ec94161398d72090843a60d85c6162816669a8919505c2423ec843a60d85c63498d2e025abfa2464fb3090843a60d85c63ec84e6025809e022ac02246df761729e3923cc24223c891a1398fb337b8dda833491b23c824210e9836027808ab008fb123cc24210e98363308cbe1d2887e24688f2505491b32f874a330887e34b89193ecdf6e16c8fb1505ccc232fa07621e9e6e16c9e713ecdf6e16d85a67d79e3a7a29fad3e7c0ea09f45c73e78cc232f85c622e887a23c4f9f3ec8d2a34b8f9e7b9823a0a79f8d3ecc5c63e7a076aa794153e7c5c658d4c2b3868ddaa7545fb7988589171c5c609085fa30aa6c23e79f8eb0a9fb530ac5fa090843a60d85c63308cbe3ec88761b999063a3858a011abde6a88f765f98e8e12d8c2630a91023798e2e3675aa309086b1641c24210e9836605874a1d69f953ecc24210e983623c858679c8e8e178a16117ec2421acabf20ad824210e9836171990617e91026058fb23a3ac12162802e142590734a8d2e0a79a3e6419a52083890a7b945fb090843a60d85c63308cbe1ab82b60b085fa64388761d28756b00590f16085860079e6117ed8163dd9dc5171cd2634b85c6247892273585fa6a8a07d17ec5c67358d2e247824210e9836af091026439f3aafc82b60b098161ac85fa3dd9ded17ecd2a34b9a3e6419a520838f227c145c710e824217e910217187a260d45c717e9102090843a3a3858a05985c569fdb4a3c89b29664c1fe0819991605de8279085da7a445fb34b891e73585f93e7cd2a34b9e5117ecd2e248882681f45c75f9983510ec5c617e9e3210e824260c9f9660585c617e9e32090843a3e798327759e1277b4f9f17185fa78c824260c85c617e9e3210e82427e58f9e605c09677d4f9f66f87a37eb85da7d745fbafc824210e82aa0ae9ece1719e5a0a19db217e9ed62b38f9e77797d61e84f9f34a99be227981517ec5c67b39de617e843a0909e4a69f8f9e21587a283399be1d69ebe7f989327f55f2b12e84b621f5ef7059aa6d7b3c43a0adabf17afc5a6176a09176fcea236745c7171843a0909dbe0ad86ad76fc5c610e824276f9e130ab86ad76fdece171843a09086b21ab82460af828a82a9dce3e28f7e3d99e1276f9fc67ad866a8035dbf3098c0a28a870236f9f9e76f806213391724399ebe277a0467bd866a8685ebf34a8d2e6429a5a042820e02d9ebd784e04e86b866a7bf5dcf3e29dc77739fc67ff85427715dcf7ca9dce14a9e117cac526156a0457b3c5fa0908cc232f8d2e2098922143850a360802e162887969bc2aea135a1f0338131171c43a0908c263029ece20b8826687904a7ca909e1718082033813e04c851a0ac8d6e3608e222868f962ab8f05171da1e20b88264129f2a7b3a0aa09099be3098c0aaf89f761719a6e7e99dbe1a78f7aaf09f9e28a82de2779619687dece82a8826aa9904a6879f4d7d9cd821625f3b3308cbe34ba06e21d5ecf7b3882617e8cc232f8d2e412a6561d29e697b3c82620b87ea7ca909e7b35f2b3498d2e681970e6a6991e6aa838231588e2405aa697c4c93667090957b3cd2634b9ece6489aae6a797122388c560de92ea24d5ecf0908682)) (q (packedGroup 6 0xb2ec392b2e674b2c6acea67d596f08f996e9d2693323488e271661af0808b1ab378d463238c862f88452a4ca1ad65bc1fe65b6cfba429a5db3dc9a6ac56cf33959051b3beb9a023899a37a90519bac8e29ba6ceb2c6a891b39c4521158c9a2fc6ce32caab8db37cb1a350a8924996cdb3e18f6e2af6cd73b88b5a2b049b339489b22866cd320287f670754272c6820231492a22699266ac592325096ccf4999e6308fa71e42490963269e614bac8e247c91fe4baa71e96daa8e2fc6ccb186a1f6183674b9c7823e2428bf29d25a5f4998d41589d62603e9a5db31cba62e886f5b30c7fa24d6cbf0839c4135acd6a3f04ad7a5b8ad5b09c8024b0612728ea125ab5ec26737689b03da899456e5b6456aad6323a7ed483cc560de8906405aa223ec8c8e4836cbb405920db2dcc669d66a6f3988a21a69e9a64c1689b20083d541dd0763c9a899a24d23208f820211584522fea891a26cd2a28e8b3aa9ba899b2cc6925956ca70828f16493686b07fa869396ce5ab2941e302581e1b2bcb527e5427b1a38279b2ac7ea1f66ca73938d9da83cb9ea83666f99b9265b28d66e2c69cd1b25ec967376c9f2b18abe28e8b89b26cb2a2c49675b25cb2a59f66c73b6a6c50c3c6ea0c360cb12ea0c9b24ca3a2bd6c8f3bc9085b22cce62ee6c872e98ba21bf6c8328eaa6e2bf6c7f2c69c41b1ec0ea0ff6a1b28eaa1931bcb9a34a8a3a2ceab9e31b67eb34aa7e9b1dc9862f465bf34a8a3a2ceab9e96f8ed23afa7a9b1cc20e5a4686f2ca80faa1b6c6f03f89e5b1aca3a2cca9adac5d15608f9236499ab162b56c6734aab9e9ea4c6f2608c6d9eacd9e980a7a9b18cc8e34e696728d8202a596b1b455823e48d9266ac66c5f2d68a29b16c9ba4aa6c573248ad19f0cd0e9f069472c4a946ae565db33ba5da58a67a330883a29e8616333aa161b14cf1a4936c4f22498352f0c31e2f06c43009804a0d66c33400a5c1b0bc31ea624bdf9d58bde31892c9b0aca3a0876c272c49d05b08cde24a36c1f0278369641c0a26416c1b47fa5b6ae3681f2539879830ea96a078c8e83067cf0bba7cd4acd1e24ac642324ca421a27cbd2a27a755b05c9a6ae3926648ca961a6fe9be47f660b02799b9969e91a96990855dce60a5dc60630cfa06102acc7e0d380a9b04d20264b59472389945b03c5be7f76c073f7a979b00d6d2affc89a5cf69870dea985afecee21aa8621afdcd2a28e8982ae7a602337821e43567b72428451470cde2377a75123fc39223f91c29ed6bf3024835d9dfcb3e9df4efb3668ef9af9c9862ae6be32d7896e2ae6bdf3df8f01af6c0c60146bc731f8b5e28a6bc32da82e1aead89a1da9885adfc37a0e49761adae5926386b5763898ba25398c99e1dc969e19c9dad1c63e425606310aa061a60e9822ae6b271a496a5a67ca9aa676b13234839249e6b031a29a2d35acd6a4b145fb025816617c85f9ab9c68a6096adf2ca8279aa7cb6a2af50db4368eb1aa6cd7a01467e3248a7e1aa4cb6a0b66a7f36c84d12d8cd022d88d4d08bc0d608b40ab25fa616ab7ab0202a6a731a29821a9bcc1a3376a6b25b8c6289d811e2876a4b25b8a21801cd022cda006a266a2f1a49649a84cb723c269d74358cdda51e94649b69ab2269899a66c20e7c1698f2368451a61c40a236844da25cb0aa2558ff24198fda5ce12282b825e7b6695f40aa861078c5f207868b7378898da13d2caa138995a23ce9e293687f2c3a5d5a1ac69209d4c6f9808cdd2d0cc6e26b8b422876277250a275a13cde218467432c8a741437cde23738a19430d0c243767872539cad47ed1fa24d5c6723888d2719677b1a29a9979ec87e79e8879270c9c238b67233ff8eea42166e32d2a5cd9aec9be03966af025a13d9a9c73a93166a33318afd873cd6e8735e83362894236589467a066772bf8f622bc55db5c180fe576666f9c79095989c0a6a5c660b2539775300cc0232765eb1d8a58702784e9950eb561dd64cf0c186f9911c50a143a44303791ad8e3c17e164636b12b84b618363671c6a541304cc1230587dd887c9fea1f61f737984e9873cd823bd61b73ea907986bc2022b561a3031813185be16e911619b37ba17f17f961185be38e0f1a1f54aed2ba229616b1f086fd1f2cdea026928d1f1c7ca1f18c3d302cc0a337616328d8b0a3c8ab86425615f2c2ab11078c1660784217085a985855c57621e614f2c09f95851cd76288613f37b84e984bcb522bd612726f8afd497cd2a26b925d847c9b238b4ec33b08d9d845cb0a741610b52794a601460ff289a95e28860ef378aa91839cb1e253a5ea34e60d72bd8afe26b8b8d833cb26ac460cb12b8771830e76aab5596f3268451651c8d22319c0922fd94622f996d82ce9322b560ab322a9a9826e4aa169a521824e366169a36981fc9422e78c3d62be06e2c298ad06fc1be072805181dcc6a0d0a86981bcb062c798d1818c6e20c3c39a0c3604f3018c220fe6047304a99980dc4ba12c87dd481cc0e48148bf23188bd) (packedGroup 6 0x49a88e2499823ea71838e0e183727988f0eaa281f248a9b3a700a06233b9aee416905e324949e52894a6526882e3fbacbe9708ea624681a278e9f967108b0ab29895a29e5e3b20b8c82049834a0ff491b7069c6e238988271a9ad2714a592499823ea718372aa281f249a922a6ce9c028188cee2469e3a2c781260d2a5f27096cbf07c8caa2bdacbd4d4d0a271a469b1a69351b8ac1fe9ed6e273fea7fdb88d882b40aba242f9c32b87c94a0c4a951b86cb26b1fa5d270c6e170c49149b84ce1639969670e784769caa9669f56e0f2229c01b82c1960669ae670c9882226843e71a9b5eb699ad23efa97a7146e07b588d41b80c18662081960669ae670c8ef23438abe421894a3efa38da1ac88a620662fa70a62ea1a69c3236a9c1853c8de8585e3b96492667988f0e49a922a339949e5299e3a246a14e710491b2a0a0aa24651fb44c91f9b7fcc7aa116be303d9a05a9aedfa3358cb22d79ab2af880aa0c0ad22070aa6a9fe6dfb3358cb22d78976b7e6df76208cee3359ad6710adf634f6dfb0738ab9b7dc42670092669c79c6e23d8f224189099a50cd0e3bca941b7ccc7a28a6def2b98f39961cdee961653330f89fa1004d5f357850188ee532275a239934c9d69346deb341896e2ad69df066a9de4b36de70e6833eb626de3aa8860e60d6ddf204831e040a8dd9b9e6e634f6ddb09283cdac4c40aac46dd72908235b74cba21be6dcf0e78461b72c0820fd6dc705d8235b70e65e06d6dbf0e8a5f5b6eedba8f75f7f1778dbe7df6dbb90085aa8aa67a30e6a7a1b6dcf921ad671b243a719384ce123858a06b6ccc6626668b30ad828a1185dc7313837a102832aaa5872e77166a70e784027d38296a2c64b310884618e5e3961d0a6a51cfc73e92c6daf1c7a4c5855c12204a8052435a155b6acf26a6b61472dd8e628519259b69cd0e3bca5c1a68cd9e9808fda1b9a9a19a2e68a9116da30e7847a7d768fb3c88206a3e9089b67e6ce96c80860da6d9b35b8e1a4019051b65c36a0ff569b201992d5a5d69642796992b8cbf62b86d939798d9d9c5d0229c56d8f0388511b62c82e9cd690fb5092654bad1f24ba92e69c78be6a4365ef0e8812297b441b1069e724996c4f3b48d9da51cc52269a945985e616a2741d707181d60145dbf222ac4d5a2cb9e2e88cc63329dbd589cdc23f355db576962604080f65a255db57697a1b61cdd6266667b29889d22584fcf2eda26699e8fcdb60cace2cb5f8f0af81e57e2df8e7e28c3d9a2c7ba9a268a739c857190dcee22af63ffa2989218d3e34e90da3fe8d5634f8d3864a19aa3f18d3e34e18fa34592dc02e00781398f0e4b61ce873e1c5a3c192ded821c6874292d6d838e4871e8e66d7f00b801e04c6b532229af98b0eb5217885b68b046cf3e886cd133cdb21336d7b14884cd90fc7fe90f67bf316a7bdb5dcc7e89d80520488a1db53c2222d4ad4da6ec0c6ab669670a6a9231078461a37e9223125fff48c823e102a9652d3cb4e7ff60b308388da114a73282c50cb0e88476086846102ac12e31f8d0625b9ab22d780aa287834289d81c2a374fcb0fea9ba0fc43330bc8bb63e883324328fc90cbc2f20cb6d7337aa94db5bcce633a8cee62f66d39768bea9b46d6b33e9d599b4c40a9b49629b59cd7613a8dda2896d63ad08275b57e1f618699b905bc4020fe80c6021816daa6c4aeaa684e9b56c08ab55cdda13a6d532e98b9a0da6d4f0e7a72a11882de107a7d5961c76e9616d4b3698dfe7b16d470fb81318b5c17216462c78b5a2c50f0cc5a2fe83c227967ff31aa7fd0cdc43e0cd65633a6858d931e4c692d872695864c71c187169316d4348ca71eb46467713d867598ce632b4fc02e14441ab01a843e06a6d3b1d9a13db4dc14e06c6d33926a4be14da469b4bc43e60f62d716f85da175a2fd8b1e2d617385e28b162d792a85ca8b549c746b89c5b4ad0161ea6d273a685856d1ccea2c98d41442ca362c382062b6910a6d16d230c08359b47cb9a2e89005b46cade2b68bf6a445fff0889ffe11f8caa32c8af2b45cc361185f133c888de1a49f11b44c63e24d6d0f11584522fe8bfe3258c9a2b8a7c64266d0b499aa01b41cd921be6ce72158f3d8f2c246b259d218e5e3ca1cfa395b22c82e4bcd2f21079f4db18ce8e9a06b1b0c7aa95ac5ccee34f6a8b238aa89abad4826b7c3a6408882a80d441b10690626b78d45aa2e71e08face5a80c4561148beab1868931a8aa0186bd156ac692362f88add6c1cb1aa24926686b59473fc8c666c148bf65188bd7ffc47e7ff697b311aa890c3c42a0c3638f311ac89656d026a5e4c4b31299594e9c2824e9624f3a7a38d77fc7c22159dfe89385919e6cc5a9e665e333da5e1977c5b29775e4b0eaaae923ec8fa10682022c69e4a9ccab15b3dcc522ca8202b3d6d033fa8bcd3ebc75a3eb9005b3fd26665bc90a65b5e73106a71e08f906279c6ccf238a5923c8accd41dca3a41b9f2a41d65bf388a6bd41dceda2ce907696f908637aac65))) (q (packedGroup 6 0xa0f926649a823e44f844a09280f21109c520c48c629d58d0a71a427359581a25d7825203e9c2603a817600599523ef827270c848649d4273620840a068975e0668272714831e31392de03c894a44e8b427ff9c4109cd8820668cfa10281a25d7837a7afa68e2528312a54914a4539146450844a48b9c4207c8a7e28ca5c9094c1766208016654840a068975e0de8fbe5958252714827270c8cfa06682767afa68e2528312a54914a453922244b9146450844a0f3922e71081f23168a7e9b29c2628ca5c509dd88209c9c3233e8176005995210281a25d7837a717a83e34d926608fa7ee24a9c1909cd656005995205d825271481a25d7837a3ef8bce7098c5a09c83ce0c4aca509cd6560059952620840a068975e0de912a08fa935094d88210281a25d7837a33d831e31383ce44a912e44c823e44f8e4649ba9da03c914a2efa83e710818670c894a7178a3a3408b362ae41776208016654840a068975e0de8fbe595817609c9c520c78c4e0f3912a44b823e44f844a09480f109cd6563ef80162c081a20f09c5e3178cfe1218d4d05dd88210281a25d7837a03e82660969c26112914e44f80f271483c22f39c5e70cae169a340f333d831e110401759581a25d7abe200540ef33d913e39184422ef840e1048dc2a9040177069c6a620ae0e03b9882068975e0059c520c7a86a59590a2717849a2c9ac7e70c822608a8a3a7db8ba67c39dba021a10903bc3e6068975e0059c5231398820c7a86a07c9656528949aa7f9f9e49f8dc2443817670c80ee06181966b99882068975e0c79f9e2528fbea509c6903bc2724b380f203e80ee1038412a90417762096560059c52a7f927e443a86a07c819a09dacb27064017a1a81f23ef965605d9c5e00583c32ca8b26b224017068975e3159882a0f926e49f922644c910e0059c3206682761a39a05005cbaa3ef9882068975e528949a2948bceb299c260c480fa09c83ca0f381920628bfa0dd837e0f080162788daa4878969b29cfbeb2d4177a1a8fbe33fa68e7068b9a34b988252794a6222889a2279c0271a9b5e6b98426970906eb698eca3378176293822a9fe67433c890999b2c1a25d789a226b9c26316a741450d14648b914248981a25d79882a1f9c322f39c2631680fa2c5a6c9a1fccfa066a87da1ad352a1a69dfa77a7b1a1ae86a7066c8b70c8bce7096c533428cdda1adc5e595ae1a62081a25d78cee3158d3a49f9202126a86a700842611aacb222e81a25d78936a77c81268167332269881068d88270681a29bac89a6d75e73109839e11d8465255d0a271741a306883e74d49c5d068c1a22c09c1a71b988233b8d42499926a49f92329c78e4644383e607caa8a65489565958bea700acb2b8282752fae86a706495707c82227108f22b4643e77069c6e0f996562fa9c022be9952238895671a4beb71b988233b81a22c08d42499949e5299e72b2249576b49c520f9965671b9c1a6208cee0688b02350926a391926608f94a2526a0622be9952102a732aa2a6ea1139e6202e905e41683720e189560b18bea0c4a0ff320882e0ff4beb3118cee9bea5da2ef80720538dc2b14495771b98821029c1a33b81a22c08d42499a6ea416905e311926e489949e52894a65268c8220b84029f6a73603aa7d67098312681814a27889e69be8dc22558e364934afb0e784767d743e7706988233b81a22c08d4249a8e4648a8d3210e82462fa99520e78ec66b48afa7148312311a6fa2228bbe3ef9c022529f5e41b83e60f7889e6b9ada670c8b8ea77a0fe3a9903227d8ca64214ec734c90a92bedc1a620ae0e2fa99520e782467069882068a8f622e8afab2c889e6b98ec69f7cfeeb694ec7091988233b8b02350927e4438d3270c8b8eacf80ea97c4beb0919c6e706988233b81a22c08d4249a8e4644f926608f8d3211188e2102acea11384927989c420dc8bea3c39c6a6b49c522be8ec60c483fa3038c7e9f78afd3b1d8821029c6a33ba6fa976914a2ef8fbe061819670c894aa509ae52bedc1a6208cee0688b02350927e48087eab298935068dc1a71b988252794a64d49c5e33b81a25958ec66548492238840a6ceacde6bb9c02710905671aa0626b49c52964926649a823eaa29e62391844e07c8f0eb808372b868afa7e5a2ae303834ab726e1bb868b2a7094ec7b8c81a25959352717ae362ca8b267099c32b1a8ec6499a592b8edc52b409c693b1cf0e7069c6e237882e320a71e4249096418900a7009c6a3fb8d0e414a5c23b18d55b8ddc1a71b88de068acb2b8c882e320839e59598824d49c5e33b949e5298d42499926a49fa71e391910e2229c0271aa0626b4906e7148c46b80ae0609f81f203a83fe0c4834a4b39f963268f0e4246e33068965662093527179c6e33b9c42b1f8d42499ae2f3c8acbf081ad41b29c6a268141a352794a6068ac8b654891b320ac89068d88270693527179c6e6ce9c0271a81a23fbada62279ae5068dc32620840a70693527179c6e71a9ad2714a592) (packedGroup 5 0x5dc6a25581a25d798827068bea7009c6e03b995210980169ba40ef238a829005dc6a03b9c522fa9c02ae8894a42f83563199002342a5c23a99c1a10e81a25d798829c1926e44c926a48a906e2e68c5633b801652794a633782ea28c9c32a738a7a2c29c422929a069fe881204783d2a16837240c8a0503bc1a25d7988299c81a25d7988203b926e9c140ef068975e315988233b80164918bbe25280ee71083760f380ea0df9c2626b8b4a0f0cc7a287437f6208cee068975e3158bbe2529c6a005949e5298c4a2749c32a0f8d0e2cf8a3a49a821e2ae913e06181ce070844258a805210599522e99f6e700437734a988233b81a25d78c562ef894a71a801652794a60de995208883767098c4a70c8d0e2cf8a3a2bd8af20878aba2ad8e1e30681ce0708ee69d7a78e337437700581a25d7837a65482222ff837231598822d2a5ceb7d8f0e11c88ba71b818f99ba70503bdc1a71b83e662081a25d7a9de068975e620a70649a913e499a71e33b8c564918bbe03b806601ca6e603c8c9a24a8bf103bc1a25d7837e0dd926a491a97a6208cee3158bbe2529c263709c6a00594a252683c270c80ee2588b5e061920a2af90ae3bc818e6b943c349992322fe83c2a5843e76208cee068975e31592462ef894aa5e8fbe71a8c4a2c49c32a0f926a44f83e63258442061a9426b9889e70643e7068975e6208b12a0f926648c8ad20f0cf2271b417733d8bc1005c1760059656068975e62093527178cee3158b2a2c9a7067099c3249a8e462f0ae390c5e4f20f241774d4817509dc31e313a5e109ccc669d442533feacb505dc17670c8016068975e6209c5e33b8c56a0f926a3918bc27149c1a9cc9b5e7068d06620888a2279c6a7009ae63bcac3105dc016068975e6209c5e33b8c56a0f926a3918bc27148176595ae2271a417705d8a52068975e6209c5ea0f927e4439656528949a7098b8e03eaaf2094805609c81e6b5c8082024859689ba21287689520c6831607d81faa3a84d109cc1a262096562948b8e0668271094d656620819a2948b8e068975e717a83e49f910e70980faabcab3e09481de09cc49a8ab425359581a25d79c2603e802e00781368718166896417759598820668a527178016068975e05d9c262e380fa8caa282020813600b81dd05dc016068975e6208cee315a83e49a8e462f09c525958c6271a8d0a9d5ae1e9d4401762081a25d796563ef8016654837a102817609480fa70982727178cee))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(5,32259992596),(42,7508385767961233),(59,4475089776818713),(60,9998206727893516),(68,9293627408785417),(69,3283766948358286364),(80,26883465353),(81,8670227179323015),(86,7514610711699920907),(90,8811378329066123),(91,1021823814835203175951503),(93,11970669802961433),(99,2291987938788522521),(104,32260043318),(106,9432438199556618),(107,14315832778760),(111,3500891359399975558),(117,3699789372880132742),(120,14041767813261),(121,27425579149),(123,4511425704497862283),(133,3735817411837107844),(135,14321487258247),(139,11497396838026),(142,27690344591),(143,211743),(144,114357),(148,28642208404),(156,32806906564),(157,2092666194026312209),(158,9575652273691656),(186,4511953607518947994),(187,199475),(189,384501833071900366350083705890),(194,16174088808091),(195,12875144177811),(197,22066474788872),(203,4973807084423358980),(204,1080938399464895293956),(205,4974933052108577284),(216,28501422229),(219,17418427926161),(238,6838365632402564),(240,14320680929416),(242,19248976242696),(246,31854777994),(252,12665898739848),(257,4476538931920413),(262,4475091798226463),(270,58550849),(275,19662099985430),(276,19662099985422),(277,19662099983374),(280,11016497343630),(281,13078217176214),(282,13078217176206),(283,13078217174158),(284,13078081645710),(295,20075359784997),(304,10277415978813956),(305,10280715588489253),(306,17411174394527),(307,10281059184822788),(308,10280715588487684),(311,22280833894933),(312,30648916133),(313,30646815364),(314,30648912516),(315,32928516757),(320,10351222039006726),(322,47795846),(323,60386471),(324,60378758),(325,52260007),(326,30917873286),(348,10492234943190538),(352,25009673866),(353,31455795371),(354,31452124810),(355,16105367230090),(356,31455794826),(369,31865277069),(382,44911245),(413,5444222898795467278),(422,4902736166918562316),(433,10770410850248210),(434,10774259678341171),(435,10774465299375634),(436,10774259677816338),(439,8178123507583017),(444,16247773284397),(445,16654588274322),(446,16655125145234),(447,16655125669522),(463,3320923429688863282),(474,17061146143),(487,10911423485731878),(488,16247770136621),(497,4006810751191576243),(498,16864779537037),(499,33200629415),(500,187205),(531,24753937369128),(532,8318658068945035),(535,2309849960702910756523),(539,25550480554),(540,172869),(555,32275028710),(559,12806291751487),(570,33833363981),(571,12803062398519),(572,15348110280749),(574,1173118888356141088273),(575,4155611589918234),(580,13150432346767),(582,6838228195553937),(585,30917873289),(600,11406618723912196),(601,11406619797654020),(608,16592185695949),(611,15696548434117),(612,14595962014340),(613,15695473642116),(614,15696547383940),(615,20143410272284),(620,15903244784324),(621,1533409160056289817),(624,8671741968469127),(625,1163753641891093769170054),(637,4439755275993715350),(641,4439755275991616150),(644,1173497824663765557310),(648,15970888681608),(651,2827652094680976352807),(659,16108059989642),(663,8354875116201114),(667,8882986295580325),(669,207629),(681,5516526508829599271),(687,16245767637132),(690,16448427742887),(692,11759152459977801),(693,12425591528131598),(694,11759150178276366),(695,11759150178274318),(696,11759772680098830),(699,16383207118022),(700,14321487285390),(701,16383207117966),(702,12871922950798),(703,16383071587470),(723,30253334161),(728,16591649610400),(729,15490927116433),(750,11970670340647492),(751,11969020535539732),(755,32805067465),(756,15147331848340),(757,17418832654996),(758,16796599290004),(759,8600133716494996),(764,26267917777943),(768,295536007888346133676176406),(770,8811240487490714),(772,14936870577318),(778,31317905061),(795,1140123308583853669303450),(797,30252806801),(807,7570346339377648666),(814,31317904009),(828,7516303142908367898),(840,23130361477),(846,24202299093072),(847,47270115416),(848,47270115408),(849,47270113360),(851,15491466895520),(853,62772457),(854,25028546304044),(855,10352115392204294),(858,1081191906308356859938),(861,51734693),(898,7660278695564446758),(900,2153215047963650632836),(901,8213862748890262),(905,13081841319577),(912,48345944104),(913,213845),(918,4367979984651125922),(930,1192254240421764630419610),(938,28506688165),(944,2236405857491958192802),(945,66183265),(947,2236333553466789681826),(958,8882986310260899),(959,8460566472516267),(960,17349582624940),(962,30254932128),(973,16455819415183),(974,63037134),(975,32126883466),(998,31320526473),(999,9579574526485004),(1003,8883328695494309),(1004,8465531026969),(1006,17212950832818),(1009,2111701426682226692),(1010,1995857724602682777732),(1011,2111208019895265796),(1017,34002196509),(1053,2337862350179400251034),(1058,26267917806702),(1059,26267917806654),(1060,26267917802558),(1061,26267916753982),(1062,13449173917031486),(1067,7009925527627107332),(1068,17205419664531),(1069,25012295335),(1070,7154040715702963204),(1071,66431636),(1072,137993),(1073,7298155903778819076),(1074,10947106513543),(1075,7516303143849202714),(1076,27984560441396),(1077,6838640511356036),(1078,9472100768192556),(1079,8354461990884038),(1080,203529),(1081,207625),(1082,5857215541300956164),(1083,7444245549811274778),(1085,203625),(1088,23801450149),(1090,3875720115796497),(1091,221969),(1093,5390323470734230562),(1094,203541),(1095,204565),(1096,162603),(1100,215833),(1101,7472843820673088),(1103,213789),(1106,9997656972077073),(1110,29493690908185),(1111,221983),(1113,201509),(1114,10313426866821148),(1118,199463),(1120,203559),(1121,10386619027722280),(1122,199467),(1125,208749),(1126,211759),(1127,217903),(1128,4040579896491916824),(1131,8142874722520726),(1132,203571),(1133,204595),(1136,16317309628629),(1137,8670640302034070),(1138,41775033887),(1140,204601),(1142,16862759955090),(1144,204605),(1147,208745),(1150,19318913396784),(1152,222017),(1153,13696690890888),(1155,8740407098905),(1156,3416669174379028),(1158,207685),(1159,208709),(1161,215881),(1162,213837),(1164,211791),(1165,217935),(1166,12665898740872),(1168,16792295924899),(1170,7444104811786046486),(1171,276136600307031751799606276),(1172,187241),(1173,10770410850248213),(1174,8174891275718697),(1175,16933634019990),(1176,22279762250253),(1181,30252831392),(1182,1173121188927124502),(1184,16105368540813),(1185,7155734524663464994),(1186,31858448555),(1187,15696548432516),(1188,25028816327212),(1189,1025761566907089049640),(1190,4829585862192536068),(1191,496791068624948602080260),(1192,24202299085329),(1194,8495816743920270),(1196,187197),(1198,10806008076064796),(1199,15594727956),(1200,10915890251715094),(1202,27432946341),(1203,1750498381620848652),(1204,6579273772360041506),(1206,10774465299375637),(1208,1792762621681473227908),(1209,11300861594058266),(1210,5787097014953344031),(1211,3416736282192916),(1212,1995749639655945745041),(1213,1007656715386593971085962),(1249,3824198903642761244),(1256,2272847610314550177806),(1257,26881104521),(1285,19739566448190),(1287,4087235848452633),(1289,1750639056296619025),(1358,7262026318266961),(1364,8918235232387665),(1398,7472851217065993),(1401,11833855724045),(1411,62738057),(1412,30646815373),(1417,4121528611383812),(1418,9999031630833676),(1421,47412180535),(1442,4295746193206367394),(1445,28491950096),(1446,22007295273513),(1479,23102513708),(1481,1894291770786889143430),(1483,51304524859),(1500,1959036363857531794456),(1525,31317904013),(1529,4475088977803801),(1530,1163864611290286013901474),(1541,16247770126381),(1546,4757210232670917124),(1548,62218924),(1549,45121580),(1579,4042487003710003740),(1599,6556817215749663),(1601,32935873173),(1603,25009673893),(1604,16520356617768),(1609,5478632319866641933),(1610,31322895015),(1611,22007295275049),(1617,30793640653),(1622,17212682106551),(1623,31452124807),(1627,55465229841),(1628,7258846925431311),(1636,17344998416911),(1645,1053431718205245118498),(1646,24204364420),(1647,45111336),(1648,196417),(1650,25011709992),(1661,55323175504),(1662,32126883471),(1670,7857129171729937),(1671,11496591528580),(1673,4439682292277390471),(1687,55323179088),(1688,62759630),(1690,8495405637407428),(1691,12185801661065),(1695,17345002135084),(1704,14321486209675),(1708,28642218644),(1716,34013014681),(1717,14252096437905),(1718,11839114384521),(1719,48055961),(1723,2292127782252592666),(1724,25009673869),(1727,15348108695597),(1728,26328300023856),(1729,6676408712721),(1733,51730597),(1737,156429),(1742,8740408147485),(1745,47270107665),(1817,7893819194637855),(1845,7473132550814789),(1900,7473131847715392),(1903,45119005),(1905,2994939356789273),(1907,8494780439924777),(1909,14594715431445),(1911,29847547545),(1913,29583837332),(1915,32401101507),(1917,16588422853265),(1919,25682597543),(1921,9432784885259789),(1922,2057554399915956258),(1924,14114521690769),(1926,1197068967218923350612642),(1928,31320526470),(1930,4475093414866463),(1932,181069),(1934,12458799997573),(1936,17418428455619),(1938,1922197201079376878724),(1940,8319617181244068),(1942,16240650246693),(1944,28398218411039),(1946,8808968038726810),(1947,6891571704803900954),(1948,13081841054353),(1950,8808967902411930),(1952,32266618510),(1954,31854774925),(1956,16522927769233),(1958,30646815369),(1960,5279627789579062276),(1967,32808217284),(1969,6488884845312495625),(1971,4439647107905301638),(1973,13081442861121),(1975,1996074744839839223940),(1977,26220199483),(1979,25684175518),(1981,62215821),(1985,11758256690336270),(1988,4476534773805073),(1992,10774465836246546),(1994,33603536538),(1998,15349590615207),(2003,1995749638349871457425),(2007,12872058743950),(2009,31049471626),(2011,8916104796272287),(2015,1006285604487727158276),(2017,3680996509239752717),(2018,4439155489703537726),(2019,14389797542029),(2021,2198916836179791387780),(2023,6677218756628),(2025,25009673871),(2027,24204364425),(2029,27425327757),(2031,7984500744212),(2033,11083872014982),(2035,9857678894709273),(2037,4475092870118941),(2039,2003297548416342053),(2041,16661581514919),(2043,13971570371726),(2049,16385488820896),(2051,14252096430734),(2053,8212340430670980),(2055,7858781682745385),(2057,61172903),(2059,3357164578509236370),(2061,16929735394966),(2065,16998448837268),(2067,14524547674772),(2069,3825112245460806157),(2072,25146241683),(2075,7895466451964444),(2077,14658763564680),(2079,16934844335766),(2081,62758065),(2084,4257390680574286350),(2086,4257602202076471341),(2088,12674015933009960),(2090,11689678545656332),(2092,896327232426340531738),(2096,1750497148295459348),(2098,24743593620),(2099,24202298038801),(2101,2217904611242115932302),(2103,8881046017030165),(2105,2093089445217868361),(2107,16315023723157),(2111,12458799999112),(2117,8458418553920064),(2119,8671741968487078),(2121,16383072345223),(2123,8495816744968846),(2127,32930613892),(2129,2226459900286328967209),(2131,4476537193404993),(2133,605413898233873640502666377),(2135,24202298039885),(2136,4476537193404990),(2138,8527768477060754),(2139,4257882987718301721),(2143,30648126093),(2150,32929827469),(2152,10464725373572),(2155,10105486972067342),(2157,17351061132474),(2163,17349582638796),(2171,553570147306865314505732),(2173,31856872068),(2180,14311925762056),(2183,16039743163012),(2186,8847524773337740),(2190,1921998196476869644842),(2193,10913279717174822),(2195,53310635),(2201,5840788570236004868),(2205,7085755747341444),(2224,8315216172440100),(2225,16241461893165),(2229,31455794831),(2238,8174891000975405),(2259,16378901381262),(2260,3752634158430305809),(2265,3320924246134513685),(2266,23667754636),(2270,12254120585269),(2275,23380216818244),(2277,8597653223927861),(2287,6486178581737525),(2288,16791486146613),(2290,8459669328920593),(2296,3418733584072218),(2298,16791486152757),(2303,13149889703054),(2312,6274934351622706),(2317,8493754890672780),(2319,9857680237408788),(2320,8142874722520711),(2321,15284770008231),(2343,8316592178887725),(2348,11016496290955),(2349,26881365641),(2353,8597655107201077),(2355,16655125145237),(2356,1921997983236976035849),(2364,164633),(2375,8174891812573229),(2380,595893866128010996590129814),(2384,4404040660925639332),(2390,28494080647),(2392,17273598334602),(2400,10280714513697284),(2401,64309909),(2402,5984198490590290444),(2403,19670830431773),(2404,92324437),(2405,51304494647),(2406,25146769567),(2407,4566173758381447842),(2408,19662508932637),(2409,612899310999563098889480866),(2410,25543124622),(2411,25028545501227),(2412,24603865736),(2413,220001),(2414,1097289300864635915751974),(2415,32274994855),(2416,17418838718651),(2420,27836912270),(2421,5984022775561750540),(2422,3418935574931468),(2423,2106482312537493481997),(2425,4511883240118262426),(2426,30650223253),(2427,13837352907399),(2428,7084723748284552),(2429,4439367835568378503),(2430,3501489495608204420),(2431,4439367835577029255),(2432,8847113526539938),(2433,33733826186),(2434,24204364437),(2435,16524812852395),(2436,12186336434820),(2437,3970782161138690185),(2438,16935246204054),(2439,54878864),(2440,12814615305017387),(2441,28507736741),(2442,31858448015),(2443,2819220700668428),(2444,16454870193831),(2445,4830535839298884612),(2446,16937801314455),(2447,27295045803),(2448,4511953607518925965),(2449,16861283575442),(2450,60378767),(2451,7188488948357770),(2452,203557),(2453,8178122433841193),(2454,203589),(2455,166669),(2456,16524813650120),(2457,1182643179879544151153284),(2458,4403127724816798342),(2461,16589230017678),(2462,5840507096467247620),(2463,12814753958238252),(2464,31452124815),(2465,4439367835572841607),(2466,15284770009767),(2467,32808217236),(2468,30920238759),(2469,62743184),(2470,61165199),(2471,8425237270579340),(2472,16383609769102),(2473,523173793465910716877056657),(2474,6239472839890052),(2475,32930613901),(2476,11842739051140),(2477,14041897835146),(2478,7294592625479815),(2479,32275025067),(2480,32123213453),(2481,8918235099793548),(2483,24603865748),(2484,3415018293959692),(2485,16798747553975),(2486,13833995626641),(2487,13078217176217),(2488,16383071298190),(2489,1750639672488634376),(2491,174873),(2492,2092913037880341012),(2493,4848197706489269252),(2494,7984500718100),(2495,109101653),(2496,61165190),(2497,47270083097),(2498,53303467),(2499,108053077),(2500,26267917779511),(2501,13081847360150),(2502,25146780319),(2503,211839),(2504,8918856801299117),(2505,181057),(2506,11016496292491),(2507,34021169307),(2509,12665898740884),(2510,8809174869568154),(2511,8636282440346274),(2512,13449173917015614),(2513,164663),(2514,3418735867608593),(2515,11263474170355737),(2516,16797136956100),(2517,16797136956052),(2518,16796599294612),(2519,8918925657080994),(2520,24202298038857),(2521,17005177570466),(2522,181017),(2523,26267916753975),(2524,215863),(2525,51304526903),(2526,16522764386865),(2527,14252498297486),(2528,15695473642133),(2529,4547101556937886266),(2530,2254617815286635663541),(2532,31320004773),(2533,5047132827281795089),(2534,1551520861901215186039304),(2535,8600956737515656),(2536,1182643179314186465122948),(2537,16524007018663),(2538,566865534806481813436712090),(2539,8597862075951764),(2540,9857472864203286),(2541,19670824137742),(2542,3428939582058291241),(2543,9856648229432337),(2544,8918235100029580),(2545,196431),(2546,3248653897805617193),(2547,21104677640220),(2548,211767),(2549,3500503712831706249),(2550,7084724688596113),(2551,17413591362221),(2552,15212150875294),(2553,7506937153662100),(2554,8811239547181722),(2556,3501489495608205956),(2557,25146769038),(2559,16797136153241),(2560,17205014639659),(2561,16593392079502),(2562,16524007542949),(2563,4403547941873735842),(2564,61165193),(2565,4349823052134291592),(2566,11979542804607061),(2567,3681346702626024476),(2568,4367839247170372770),(2569,4902736439642692616),(2570,6674118883865),(2571,1197013048693402797697688),(2572,4402949244878872597),(2573,8668230820127903),(2574,2273154701721233337481),(2575,24202295917081),(2576,5916926727877330952),(2577,8670227180917398),(2578,14389256466569),(2579,3681987731756766340),(2580,917636171855085879757956),(2581,8318658069502604),(2582,8177645567419016),(2583,11759150178277958),(2584,4439684908055106198),(2585,16937803682488),(2587,1750497904208129041),(2588,13081841319566),(2589,10351428197436934),(2590,26488166565),(2591,11686650724760081),(2592,4402704618604292756),(2593,15147331842708),(2594,23932512403),(2595,14183645927050),(2596,4902736169602916878),(2597,11758256690334734),(2598,5047131592479484945),(2599,3970782161138690180),(2600,489323741118994167041690756),(2601,10492441101620746),(2602,12528461360270),(2603,6836922120737924),(2604,6238580965450381),(2605,16315023724741),(2606,1173569881087822822414),(2607,7984501533204),(2608,3419218117953556),(2609,51430864984),(2610,19657938711054),(2611,8740400806425),(2612,8883330312688812),(2613,8671673248493752),(2614,14595962014345),(2615,1533938094001367048),(2616,14321487286926),(2617,26267916738110),(2619,32123213455),(2620,12389946037892),(2621,13081841052814),(2622,2292129223755469841),(2623,6697905848408223),(2624,16592989691590),(2625,1145039672863351646028962),(2626,55465242143),(2627,12428825505865230),(2628,26267916753995),(2629,8743236705865),(2630,17212682104501),(2631,4367592540483716258),(2632,11016496293518),(2633,11839786261130),(2634,7514824228755220492),(2635,16245767606917),(2636,7471605118959135),(2638,9575657373964296),(2639,28093788304),(2640,8918441256901260),(2641,3419216906848264),(2642,16589230019214),(2643,15695473642125),(2644,7514824228755220497),(2645,10103210088343569),(2646,11976236618263060),(2647,4169151857939541654),(2649,3771846210603000457),(2650,7612490271502984),(2651,181071),(2652,3808369102938468369),(2653,13699912116360),(2654,23380216818196),(2655,19735533105232),(2656,2032968233056112547972),(2657,19662502640153),(2658,6677217972756),(2659,19662502638606),(2660,16864778488452),(2661,8318658068952716),(2662,11758256690336287),(2663,14596633102989),(2664,4223477350927264418),(2665,51430864976),(2666,17342289703989),(2667,16383207118025),(2668,7612493358772872),(2669,11839114910340),(2670,14175577119369),(2671,43109365848),(2672,19662502638609),(2673,19662099986966),(2674,14246448278667),(2675,16313948932740),(2676,10315903189158404),(2677,605513308098504043514104964),(2678,10068163423644689),(2680,4367909821669803170),(2681,4422058708693517474),(2682,15692245060237),(2683,8740416812575),(2684,4422058708291650722),(2685,10316250283544616),(2686,19735533097489),(2687,47270111824),(2688,6351137682297994766),(2689,112509525),(2690,19664381686806),(2691,17209723291290),(2692,15490523414673),(2693,3681986003142465553),(2694,16593392081550),(2695,159513),(2696,4475093415652895),(2697,8740414975519),(2698,31452124813),(2699,8456638151551025),(2700,4476812074696218),(2701,4331880128471703695),(2702,3500820990655270020),(2703,11841933744778),(2705,4348694951190141064),(2706,8177439544283784),(2707,3418732771947030),(2708,1750498175462418449),(2709,9855477985060881),(2710,8918237114636996),(2711,3416739504468502),(2712,8495405637407368),(2713,2236207379969595496098),(2714,3844293517493483153),(2715,16589363972232),(2716,32229319196),(2717,31452124805),(2718,6697905174951050),(2719,10281059185871364),(2720,7294181519731857),(2721,31856872077),(2722,28398206598670),(2723,47276933720),(2724,4348694953204194444),(2725,1587452352362197524),(2726,6344545321684100),(2727,8495679036007052),(2728,12117487982637),(2729,47795849),(2730,150285),(2731,1182753896725525078029450),(2732,19662099986969),(2733,8178263236616840),(2734,11759152459979278),(2735,14038137640073),(2736,3416739772903956),(2737,4331880128472752271),(2738,3416739779197465),(2739,3416736551678484),(2740,25543392915),(2741,8458432382542400),(2742,14175577119366),(2743,4903334301640432648),(2744,8388202041261710),(2745,33839931932),(2746,21917630518),(2747,1922197203003926977668),(2749,4403268670215762066),(2750,4403268670215775896),(2751,13138447317529),(2752,17342289703985),(2753,14041762306692),(2754,1912738515754086632580),(2755,3735817413582200452),(2756,2290839871045149),(2757,47270113309),(2758,813190148400054809625),(2759,14592727393421),(2760,31856875685),(2761,17349558174257),(2762,14592727389828),(2763,4330647012191279173),(2764,32126884011),(2765,24204364429),(2766,32930617509),(2767,4902736442195976712),(2768,181009),(2769,13449173365449255),(2770,28494080651),(2771,7297072978272909),(2772,8879266691569693),(2773,8881057728334364),(2774,17416687291012),(2775,4185825808144715817),(2776,3418732640877081),(2777,3970394376047501961),(2778,24223134302748),(2779,16524537583269),(2780,31326309001),(2781,1163956555864177715260564),(2782,28636441241),(2783,17341775625751),(2784,7505286945907333),(2785,6903391588219657802),(2786,4349860170331675281),(2787,47270109257),(2788,7330466331664399),(2789,24202299088457),(2790,31328406153),(2791,16592452820682),(2792,66431684),(2793,16860746704530),(2794,8879268049993244),(2795,26267917786686),(2796,14389802781321),(2797,31856088719),(2798,2003297547340237325),(2799,14321487269511),(2800,4348694953204193416),(2801,4186567089708147336),(2802,10277415978813965),(2803,62738063),(2804,3500680253165605508),(2805,4438028557391306375),(2806,3500503231390880388),(2807,17349171307180),(2809,3970676264559777925),(2810,60378761),(2811,15349185595433),(2812,14588969297037),(2813,153024760132162741365794717377156),(2814,8493544428872332),(2815,8456639225281048),(2816,16516873486872),(2817,4566455853583267511),(2818,13763931607686),(2819,3912690524250661),(2820,29772596146217),(2821,3876957477182025),(2822,43109359689),(2823,14592731589266),(2824,16315023723140),(2825,10915890113819158),(2826,14321488044679),(2827,3418735602055705),(2829,47795855),(2830,162573),(2831,591234109119866868740),(2832,24201998485),(2833,62745767),(2834,33876926016),(2835,2236405857767107429538),(2836,4566454200288515226),(2837,11760047562726985),(2838,8495819967505038),(2839,4349647686084168840),(2840,31854777999),(2841,298910405483810527054027113626),(2842,31998188233),(2843,3027142627265470812689),(2844,8880637314080783),(2845,7755433908709509),(2846,7612489329616905),(2848,2310138262135676155022),(2849,28368792755),(2851,8918858814560941),(2852,16383207119502),(2853,8458012549489216),(2854,7257889295340096),(2855,1135548714669354949615756),(2856,3718012876016095296),(2858,8668436843015225),(2859,1140289220733767770250372),(2862,4476807367376410),(2863,14539887831195153),(2864,11263474170355753),(2865,28367743155),(2866,6345304868198532),(2867,4475092473774623),(2868,17341750733337),(2869,4349224717302192780),(2870,16592720464012),(2871,3419216903945745),(2872,47270105617),(2873,16449637537418),(2874,14537822081400337),(2875,4439156453128106121),(2876,8672155492790456),(2877,10104591201091089),(2878,4475093413555743),(2879,47412166161),(2880,34013027017),(2881,16174088808082),(2882,7432001592866913806),(2883,5156593958729039374),(2884,11266635670777895),(2885,13696692466830),(2887,17350251357876),(2888,12390349482628),(2889,33737496747),(2890,5588936221332884502),(2891,7189441868212749),(2892,2143143165754999853604),(2893,4830535838628321796),(2894,32931924612),(2895,60378763),(2896,14539887831195150),(2897,6520192035523716),(2898,6489025786398395913),(2899,1140003061380127834059409),(2900,28367202948),(2901,31320001156),(2902,31320001161),(2903,6345304464234628),(2904,12425587352411148),(2905,3898195767496872068),(2906,8881882334804509),(2907,28507685469),(2909,984109663875323186975876),(2910,5263726725977360900),(2911,20438914697),(2912,6056748940984852495),(2913,16040144767620),(2914,12459740310676),(2915,60395175),(2916,310071218169265385156247110810),(2917,1021989836164703550247044),(2918,1192309670831118025320615),(2919,7471686748287634),(2920,15487022740110),(2921,17418830575277),(2922,8495610722096329),(2923,8597655107168819),(2924,15697218472580),(2925,28097992848),(2926,3176526772429676589),(2927,4439367835569164935),(2928,5857356555278881796),(2929,14183496228486),(2931,11016497345166),(2932,14524821366418),(2933,7262095427051142),(2934,2584130318511991168525),(2935,1533938095213525529),(2936,12117487982656),(2937,24335430291),(2938,8318177032639689),(2939,32275014287),(2940,15970888682632),(2942,14114511200901),(2943,16933231366806),(2945,1750639121656978444),(2948,2217814681019461767318),(2953,29583829657),(2954,19670824137745),(2955,28398210555409)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38206,get4 s38206 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38206 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x8a9aba253ea2c35428c5624f84160c792ce7e79fbe0619db23ef952aa509dbd112cb121125e5b3c89575686de5a8b0473f931873e1cba4c567dc95655d936e68699f64c995325448b1a4eba9a69655a1b67d8c824db895655d804600e93265219dde87b93d208c849268659f74db895667d95758f6e97ea7153af8e093ae33d957d8e2c93e550aba255259f767d94fa77d951967dd51224f952aae8950a33999f69c7a3da8e293d18f6cc8287b9486965953167dd5122c499f6542638ba7b95314dbc9564db4b6711f8b654dbd0a254a5367ae58d424d98b0277b936d8e0ccee339a329554d5762c48b025549dee552495725595758a9cb7677b495722293c68ca93ca23289564c190a28a9634b24f958eae895d155fc93e56aaba255f632b24f802a013804600e9386ae893c58a9e5b6222a5924eb628351cacd2a9795a9899cffa0d65acf41b9acd6bacc66408a07d55ecc666ba557755e909e55d625b3fe8fc56b3cd2e109aa0d3f1cc6a6b34e1f3878fc587bd02287b621f102aa3187bcd2e0eda07d877c40aa55a9c5876ccca32f8c3d842ed6234e4ed7342a7513b0ced63b05fff3778d9d3ebcdee3eb5f8f1799e997c8c09e1395c6f0d4a7e571ac31a8e25c5f490a80d6d2c08a04f5b4350d909e6125b3f4059b37240a1616caea064c15b231188cd66b551fb0e091f96c4c93693ca7bd47ec0fa31687fe47e83d53f8c522953437f3f8837d05dc1760688d6b3708d695caccd62ad543750d972a6be98356bacffa2f6543750d9835613e532414563b1a4ab3d50ddc5e6cf9436613963aad45acf0d48bd950dd43660d5933405a14d590cae29c3543b102a62d50dd84e71a9c5e6cf882e6138cee50d92669648d3e3509b363148b020d49b1204ba976b7c8e626d0543750e9436246993271b88da613840a818823e114a9c607c820e0dc9b2a78e9b4a7988f0eb2b9b4158ed84e590963a7c8993207f840a236845208f889a4999aea6b3563b34c984e124963a9c69c6958edc6a5908c8220b9aea499a71e58e5aeb9649b466cd9b2269fc352094563b6ba9b4a40588ce0e796421a48cee9c490963268f0e69f9b427e3a806a869b126c8963a31492a2066927e4b3910e0c4ac7aacf5f8f11699beb0d86ae9ee5f236139f22590839e320943a50d9f5e6d281f27e3a06220ba736100834a0d480c66cd805296482264999b2a69f8b1ab505f8f71a984d7c8d43a50d891a71ac89a6b351cb0e491cab4a5afb6d29c5e6cf9c6a6be9aea23590160e0984e9c1818e499927e9f49202b4487a96bedb4a7179b3e0ef984e03b888a64c9afa966a7f69c6849a0889ace69faa5e2378bfe0635c6b1ff880a6ba9ace71a99329c69c6fad4984d71adb4a7179b3e03b984d717d0a66d044670e789161195c53238949d710d0a64289b41528c80a5285c33316a795709c8da5275c1b116823958fcc32406a905271e686271541f1ff941d58eea1658f8b1e58e5c034088c3d58ac19a405a58e0e48906453915244fa77258a871a1ca87a56d7cd0ea965ae72ce8abd681c202b3daceab425953654a54a940851e92e5953654a4a214ba471654c522151a4f5620c382b09575f941854e93b56572d78ac1529c7b6b1154a30c8a8dd527c40a313ab19526cc567f34c6f3418c6d10cc0460138432a8353532d1a9ad4b7c40aaa552d79daa43d491c692442cf224425223299ab2d451ca9a88750eb2bc8f413f3c09a999433336e833128bcc6a9d4400b16d91463a985968f690ea2729222903800a9028d3602585ce9008fce66e87628e0400b3a991468f690ea27292229038dba491a41e1658d3602597d6173872e13999ba905a40235b8fce8e087569018fa23f092c64b5917a0bb921a28ba3ee4b7896200280661b3a1de1e189254b7cea6488a40e1658d36173a4022948a627e3a4113f3c07a3f352471658dee139809634d522f01ea265488d1468f691431659b1543ad1468f68ea616590ea90597d634d50eb450a1de451a3da1659b16903806636e92223a989d648b809e66e876234da40a15a90ea699909e1af522f450a1de451a3da1659b1690389d601992223a9a38234d8fcf6c5a40e36e809686699ba90787023f351434509223173a401450d1468f685960228ea634d82ae45051473a98e1d450e4b607650eb091828a0afa34a90480b243aa67944ec2f27c85067057a6a934dcd368a985b68ad4fc78f685b68f94e1f17685a69064dab41f8596af74d3717885b2906459b34da2a6166a29d34dc5c2168a3d9317c5960794c4b2ed807a0bc8fa21c8a1ed2facbb601e8fa21c88fc52f0c6a2b304b43202aa5d2cddb162f64b1711fa5992b8c8e27984adf03582352b4c49a124839ea3d49b723487fe26d4a7b2698b162b7496b3c8a8b9255cf22254d062424444ba43a9fd104cc922b843e740583750f4ec1a24d43cf82ba0a61e3a0190dfd066a464377ae58f2249992329c7a9122b441a30c78bbd005c0160c49c6a62081a25d7831e42f9c51) (packedGroup 6 0xae682d5064ccf60648326110531b083a98d4c5ca362c2a0b14b5e7521db8bd13cbc31ea2f4d3b3429acd328cf2223790952b4cad2a1c42030f982012d9c40a11442030808b0f56a909e56748fb002a4310f9d0a242995c108ccc722d9420355d893e00a8d960138d8a08082320f98d2e2c38b0a32888fa54c95ca8a98f4234ea59a87ba71a9fd9dde319947a0d682a24dd9cd6775a3d534eccea2c2a2a65538c52362803a52f851a4b5847634e93763cb93c94b5ccea2c2a2a65538c523658046b058d3a49992327c181f2198866a8d3a3ee1aa85893cbd58e4b54d7b44ca43d23ec8fa53c4ca355d820208c83e62c388fa3288d7a3c88b0a33a8a36ae18b8642588d651fa1ee31eac165324d7b23e94c5328c20208c83e62c395762c28cea3c88b86853a1622408ca207c8d1bb509a5d328e7f65214b872c28cea2f98bf634ea96ea174b0f2c3953a8a995592c3d56a55d955a8a99536540ab8e49992329c78f22237ac56aeb43e708083e655683e655d8b0a4f8848a57246df04ba5f10f9c23208095768a9953a0f986de3c893f11b7d57608082328a9953a1b749a7158855688046df8a986de3148b0e857926648ca9990f9c3e6269ac162c3c48a55a49a78a986df122954d0f9e2a64f6ac164f5436fae38ae2499423308095760db83e608c8b1a4fb848a57442334278d322e1803a011823255d836e34c93e255684922c343e708095760db8b1a24f89420f9950254a8ceaae8950a4e58c460668d3a49a927e48a910ea1f9db253e8c7a5468e6228980eaa4e43e708095760db8d3200a8d960118d8a07783e62e18f2e572955a2c686de4ed43e708083e624faba20db95762c68942269a34a55a93caa7f926a49f922a443a87e7358c7a3988a2603a9639269c3e6080893eae8ad6e0db95762c68d424999e5ab2f43e708083e655d95d2558955264c94b51b7c19a3c8a325199c8ce9d3436f0db9329122c20e3c8890a86bad0d0dbd5764c9836e4c58b0a33a8a364c4840a82c436f23e931e55d93464c98d320db99324c6436f34ba59a7778499080c2020db93260db848a4c5957624f9342ae89696b339345122c3e60db89462e79f6e4d042030db8d32080848a1249576122820600e836e01182323629eae777851a8d18d963d0a3562c68f2219993f25729a06328954d122c3e655d8d2e320839e81f900a2518b9e7dba1ee2c68d324eb8d42499a71e574952a52d88d6a3942030f989462e786de0809f6e4dc420355d8b1a552936aa7f926608f802a013835e4d283e60db8d32011803a08c934e1228202b3a840a8ce88baa76832a0dc83924d5a7164d646df35e836e00e83e61b780465109576552836e00a804e0d7803a04d8d3201189a6522811652480fa0c7849a87449a73158b1a34c93ae34e926e44c9266346802a013804600e83824d993864e68b96269924a40593c94d9c38231593660c795429ef87fe54253670e09c3290f94f935ec6de31595762c68d3231e8ca287b93ae34e926e44c80160e0a89a50246df0db8d3255d93ae55286de32893e23158b1a34c93ae34e926608f837aa76840a4ed46df3158b1a34e926608f802a013835e34c848a00e81361b7837aa76942610293991b7d3d64de93de03e86dd0f9c8fa53788fa0f94ca32d69ded1b7c31e87443e742794ed0dbc3e623e94ee0db94dd0f9cd3255d93ae0f995b278486de4f2939aae592664e58f222b846df4d9902256c9dde20a83a6784802a3628d7a00e85121f786d613a86de4ff889a4fd46df328893e2518d8a35ea01e1b7ab667738e6556cd57634c93ae0f99e2a67d926608f9de656c6267083a7b578acd320f993ae55da4024f28d424999de73c8890a79855b356c93754d9c02a013804600e83e64d993ca0458d324eb9e2a8ca53670f98d324eb9576899936652d836e779626710294be8d2a3e22349531779cd324eb80164d9c40a2419fd6a42920e8f88c524999366784a3890f9c3e64fb836e4f8554b24f802a0138c66341a75289995496bec92aa93554b3419de50f9d5766be89462e79f6e54aa59a2518b9e7db8d324eb93c652da2824dc9e1257483e6552628352d8d320e087fe8a092eea93831209495858d4c7fea9362c30c7a43d6bedafa34c89462e79f6e42a5afb2518b9e7db952a24f8b7a11d89462e79f6e4f193722279af967de7064d9558f0c6958e51e55b30de840aa825553011803a510c2369fd5003342893e00a804e4008bd12c3cb0e8d4536f11d839e9f650039d490020d64b7b2da81d290d49572de847e3c2427b081827923ec95654a95b267d89564d88c5655495762c6936e510893eae8950a339a9fe23e92664f4a71e965948687b8c7a53ea2c24e560e7311a0e556cc9564db9511510d37656c8b1a4f28c5624f8416a0f888e49a947a44f958e45292ce55a889257481865108feea50558f24f83120c7957a56364032c4939a8a993b58b0c93e2c4a2c2ae89529554d9f64db895624f95124d893264e5951a54a9552)) (q (packedGroup 6 0x588919647b935a38f5167000a0123868f8aafa9dd21549911458c8162bf4f5381c892a1fa8c1e308a0661f6883a1e29bf1356c0823068c0604f81320ac8a19354c9ca27589de81ea99e8204b83018872615184c245c90e6000a0127f788ae825abce7b048af02c8256042481b0238b9aa36899a2948de28238d5a38e475f3318c1a3528b8299d8b8d1c2e08aae6a07a2ed903a82741132e6809ab619146272a08209b8111148c7ea041cc1e301905102fc092b5440031c980021488b9a1c2917243980be3728dbe3718db281ea08e827a08a171ab9a7939dd201b80b64dd810a04189ca0f199067c740bf00080be1d788176979f691d7c5221c291724398d5281e807e1d79e4e205878e81984ba02f9e5a77480b6206815e00084be81785be22b99be7da86121168aa299340bf1d79e4e02f8d560aa9f69355dec2355863a8174d577b0866a1cce69682540bf1c28d5281e807e7b0866a82580be1d79e4e45c90e67748d561cc825a095a0828178f6a1ae473314887324598105355c5222e68ba609187320419f1e0efabf122bddd281e8c1a301a08228789d209b9619206c2460a3810a274a081205df6a1d79e4e1c2916e474916245e852220688160ef9de67c794460f19dd20aa9e5a7b080be19aa876825a08a18ea05e3d786b9206c70a458917a00085223328cc63068ca624ca05e6979ec202f866aa1da0968228f5e3558f3a3a08af235295a91d7c70a45b91d2458917a000852212f818645f875e1e188191d7df6a45f87ea12f875e2e98ba2614a0661bd87820218b9a78a475f12f870a45f916e175985281991e22e88ba61d788ae7c7878610f86fe20d88b122bc4be14880021c2916245e917e45b91d2061881b7da881a24ca05e69782c27b080be19a9e12140a0961878df63d488ad1d7cb9a2e980861d78369614c4f21fa8cce3328b9a2e98c1e30886c21e387de21f98527c780860d79e8b0f79f69614cba60c4843e80b985145fc70a354a07a01f91724398a76000852277480b64dd810a7da9dd2274a0824dd818601f84be2e685d645f82ce69796967b0894eb4d517f18399bd264ccc62e68ca62644d5345c90e645f9e4e7a2917647b85222e69e92774ab9a354a0897a4c06e00085222e68ba602d93761cc81067c783be0d7537709293757a2c002148808e0289dd27c780b60f1873255493770989ec27da9a5e8174993a60899145fd17647b917243985222e6809a354a08aae6ad8677489ca01880b60439376459c3be7799f1d354cdfe38e470b1c28d51000c0021c2cdc636ca09e40ea089000c00245f916630787ea30884f21f8870a354ed7a015806201d9dd27c7800f7909f69000cc1e1fa8c2213c87e21c2a0721e585222e6800e0bb9162000a876140a08a354ad7a01f806281eab9a77440031488b9a00080b6b5e84ce7748dca7a0e08aae6a0791c2c7021c2acc68194d5f4748819003e0721e58c1e1fa8c2213c87e21488cce3328ba22e9872621e86fe819883a1b186ca0038d5d796c0822e78ba6057abd9784de121ad5e432e68ba678ac3de0d75e1319a8f6682554471fa8c1e30884ba12ca0ca80da066804878e5115def17685a68235de72e68ba6afc5dd77cd83c677c4c0b7c983c67764b2f3018c091ccc52601887320f19ea2b5e487325888722cb523f096923d773cd062b0523f298923d76cddb217885b68b85db38bf85b29485cd717085d28005a5f0a7845a12490a61ae5a073e48b8d67dca7285c595b35b8d723cc594729aa17963fea8a49958afb3fa5912bacd2a3068aea337582b738894e746473fb6b873d5d7cd4a2e3563b3cca6be9a756278e5872a1c9872e8e6485f218885d56cc05a099810948fd54e274a65a48fad8156ad0aa40e9085166c59ab6e558f07fac7155dc9d689e533354686924cc499f26784d12b7c15e0a38ae62b752933698dfa4a4925238f52eb23892e955ac07a589556301b9f7d0cdc06a0cd441b231841941dcd0e41d555b316a86d127c07e127555301698293cbcc463cb4c4b3708c49068cc4e068554f36ea679550c89ead4553b0b0ad4554dccea8394a6f17d8a6d44ec72244e54f3291ada948bcdc248b507333bad69409d07240954df7a08201532de9208054bf022ad39522c5fe5f5547f1829e8951ec17ea2354433419945509de42080540b1a4868660d4d839928d829a053ff343a5a541dde4241d53f734aac814fccc5683053ef34c98ad4f8c1d2afe5027409ac054f7c8e263f508b422a7c629e53db33ba3d94f5c39eae0a7f14ebd07265653770f1810d4dcce7248692b63ad536b36b8a7249887d23ae449f372a9d21275367027876266e535b2c88eb14d5e4be150a4694d3cd06b1d53474d1934e96e8562157a22d4d3d346888a4ee159a5054d1d3464d3853214da2614d3d3468908542953534714b853e14ea2514cad03a3f8d32a3f8ad3214b853e929532b4ca975e151855693e532b91aa466158a4753f8c51e14a8fe14c7c1d23b88b6a2de8f96) (packedGroup 6 0x12f80c60449f6a0fb828e356860d0a3c00281a80620fb84be1338606031807e301ad7e050823669a86b9044c00281a8062044a09e03180762e6808ea6489ca3d4807e8228db2817854e45e917618591ee0a346070a582821834113018860604482927da411318184ce165807601fa08a36c874613491724868062044873281e922e273a0820b19f691ccc0621338cce3318b9e2e9808e185a01212c80ce06fa8a1044c6060448061181c73281e8ade181a011185c07e8228062023917647b84ce12f8b9a817863a7b0861626689ca22b461735f8de27968615181cd56018808e000860681a4adf018808e000a06a033881604c48af36c852a4744733133859601d807e8228db21d184d245c921a45b911e0188bb6137922e2728a522e69696050a4b60ef833a066aabe793400f01880860034607205a1a1171c14e06a41130b09f69043cf763d79689018c00281a904a77480628228db2156917a45c917643991ee171810e20680fa79395527b08e3a37d8dfe992a011043e08a7748062156917a45d91ee36c8112820810e828a095044c5c67748062156917a45d91ee36c811281784ce099825a7939ec2181a08eb52828d127cdf6992410f82285c60919dd2018855a45e91724398b821279ec202c810e7da83be126449f044a05e3daa08a1718246774855a2e084ce12f8c1a3018ae6ab18b8a1278a262a5861d171ddd2018855a45e917647b91724398a7636c81128178b821338596171a0821cca09622b810a02c80b67b0abce80448af3da9dd2272881a79388ae29481b20539ec20a9aa3522bc9ca4598b8d1ccddd20188db2156917a45d91ee21345c7277810a02c80b67b0828f804a64a37d8e3d044ddd2018800281a854a45e917647b828e8208112825863e804864681c992a8228db245f4113774828e8208062152917a45d91ee0448dbe8224113774828e820826e018854a45e91724398b9a383811217184b2009a01202d810a27289d2b61a079044ddd20a3a082018854a45e9172439921a19e8b8213384be2e68c1a301a08e185954e81e8dd602681122669ede0ef81d21269f690a3ddd219e828e353807e822428f7748062152917a45c90e619e800281a88ae7b0828e793826204280b68048f361cc428f774854a018917a45c90e622b9ec22e0828e2b7a08a1278e423d6aac5390e08a825863e390449f13385961274adf152806245e917243988ae7b0917647b8db2828a0962b7a012474cdfe38f4f37133859612f9e4e1858f36aeea095353c4ce12f881a47486152e0cb823539dd1127ca522a6849e81e4d4f8178d4e4d64dcf3738f72399535b018854a45e917647b800281aa08236f8731390e69a8044dbf15289de3904b837748dbe2e051d32e689ca275a07a2a5a8b536fc0623dfa08e36f8f8a822855a45e917647b8f663e4a096820917f37e9ec52e0cb821ae517b1338596000a06a9608dc636ca09e411a089354ce0e1714b832e08d4f3529f692e0ddd2000a06a3318c1a3298c068208d4e11f829e7b08af22e0904a822aab62779a5a08399092e0ddd2000a06a1568731206cb9a35444cf2e0881a3ef84ce3328ca660c9085458cbb629c9b193c7cb9e2e984b203380523338cc669b81320a581812e0cf1e2e04f5354e9f693c7c4ce3df86b21334b8377b9435206e09e000904281a48170fb9f691d7cbb67c74733412a089133e05e16f807e822854e66f407f000904a81a400312f800280484b2133a05e24c85be01f8e1a9a69ec2192a096171861260d45c72e88b9e373a9e1131c24609382560979e4e774a08202080ce805407f133a05e15185be12f807e18499bd01fc07e1319f6901fcb9a01f806e81e85c679344c7000a0121cc9dd203384ce81785461c985be8228db2131917647b919645c8a7612c8b9e2e68ba61d7808e2068a02b0885c6014a0822949e4e052826a06c475f1cc9dd2133a05e82284be81e875e793860e579475f000a01212c9e5a02082aa7909f1e20589ca273a0822a8875d205c4ce81785461c985be36c84c645c921a000a01212c8ba22e7ac0e48ba0968278e22a79473382284ce817854616f84be2e699be2e0860e27585c681e44cf20584ce8258cc6306873224a9f6a81c9a5e3d98af2357c2ce1ae4733000a012133a09638884b21fa8ba22e78c1e30187323a08d9e373a8d51cccc1a331881612f9dee60d861ead384ce1cc4817133a08682544cf3c384ce3d48c1a3318afe2058cce332a07221e892a72388e635744cf3d4916277485526a28f1e6aa84ce3e2a089459c2ce7da51633d4800280480ceafa8e1a822855612f9a8a6aa8f923dfa08277b8ace66f9ec21aaaada18744cf1c99dd201884ce45d91ee36c8e393d4cf0e3338cca2e88ba6458a07221e892a3d486fe1e19166357c726000a0123318c1a2bf8aee9a682a6822adb636c855616584c6357916d458cf0e3318c1a4589167459a08a37e8f223c4855636c87266a08f923dfa08277ba08e66f84c61aa9176))) (q (q (packedGroup 6 0x1d5887e8199d9e2e68c223019dd210082621579a125859a4221288461209a466938ef283b9a3a81e8a5a33ca6fd003c0027f28b9a2e9ac1e2e98ba23328cce003887e1bd887a1eb87c2804828e7938076817a06a24c9f1e1ca843e616428f01da05e0009fca12b828e796863a7b0428f0009fca0258076817a06a24c8b9a2e99dd204383667c783c61ca9735043cb9a2e98c22301ad95003cba22e986fa819810e81c883a0a3800e77480027f2809601da05eb55a08a1af85662069a150a3cba60009fca2e6ac1e7938ba22e986fa819810e81c883a7c7843e1c69855043cba22e986fa819807681780027f2810e0a39e4e125a06a1eda012133808a0279dd27c7853210f871a5ff44cf01d8002b579fc9125de4e81980760009fca1fa870613385c50a3e0660009fca025800e774828e81aad560009fca02586150a3c0027f2aa8682380961e18076817ad561eda08a8048566369881a02d8dfe461a875043cba22e986fa819828e2e88ba61bea0660439e4e0039dd20009fca0258076817ad56822856612546bf2e68c1a3018a2628a8a9a989400f0009fcaaa18096b56828e003a06a185c0027f2a13e148400f0009fca3328b9a32994be0038d7682790867c7a07a181cbb66f4410f01d80027f2818604385c7774808ab57410f0618ba22e986fa81980760009fca043a0120a384ce171809eb329365171c07681785ca0619f1e10f982e5ffacca159801a788a089133c0ea0009fca3088c0681a83ea7c783fe10f83c65ae43eb2e68ba6b07410f2e88ba61bea0660fa878e81a828e01da05e14c810e125e08a03a80027f28c1a3018d7681e8a2627599d1043c0027f28b9a376810e411a5ea81e99da1d7a09d0fac07681785320a399c5043c00235d9fc901dc0027f28cce3328ba22e9810e01d874a1be86f601fc7ae21e407704380027f2807e18085fe79380767748cce3328cc62e68ca6819887e0fa87621d99f1e827908610f989a312883a81ea0729898eaa4dd8ac22d795f90fac0027f2807e819828e3328cce21f860282385fe7938cc63298d7681e8ac629c9b6e6e28ca63318d762b1888a617428f0009fca1c6871e7c7a586827410f0009fca01f860282385fe79380767748cce3328cc6329a06a0a3a09e421872e04399e60fa8756819887e68b883a81c937658c9f6a0b3a0822b08a6a69d43eb04380027f2807e180828e3298cca42185fe79388ea7c7410f0009fca01f860281a807677484ae331853a15aa012822a69a3868dda043968a9e9a6968038f390a3e06a01d9dd20009fca01f85fe793805a1658c22301a5867c783fe1ca843e0f196ba5ac875a14e856a819a012822832e9a6911e7b090fe09285c501fc07677480027f28c22301828e13b9f1e866ab3a793876610fa06a0ff83c601f96b10a3e09e0a383330009fca0278c1e30193661398dda414428f0009fca7c7828e81a9b1681e833282297d69e49e4e1d2a06610f8c490ccdf1e0009fca0a3a06a6c5a07a2ed8076774805e3068c223018e322758a260fa83be0fd8496793809651f99ba82387021d2833281944972e69b0e3318ca6061849674d8aba2b182ce3e086bd125c1a662c43eb3068c0601d8e322899dd281e89d63318b9a32995da7da82b60b39e4e8208aba2999d350a3c0767c78c2230187ea0ff807677483c60009fca2e69b1681e8bb65c1807f14e856a8048c2a82240770009fca3078c0601f828e01d807e03180027f2808a0a581320faa04e697a0727c784ae7969e4e81a8cce3328c1e308887a10f849684f875a81987da1e2883a61b449701d807e03180027f2808a0a581320faa04e697a07281a892a7c784ae7969e4e10f86023328ca642198a90fac07603182967f19f6901dc07e0009fca3078c060faa58601d8cba41440770009fca0faa586827807e81a808a12b8cce3328cc62e78b9a2e98ca617f86020609086014872e0338076804a08e793a06a0009fca3318c1e3088ca681e8ac629c9bb21d587de819878e70d43eb7b0807e81a80027f2808a12b8cce3318b9e2e68ba63078c227c783ea16585fe1809e4e060a08e053806a10f805202b80ce80484a2125a13e1d687de819878e0bc98024e290ba14f90fa82281b6ae68a7281e44973328b9a329a09e4219826638853e2ed9e810fac07e0009fca3078c060a3de9a32e811337b905101fc0027f2808a3338cca2e68ca6b4ea09e0039f1e01f9e9a7eb9b16379874a81e9086819887e2ed8c4a72b889250d407f0009fca0039f1e022ad3a8278cca3318b9a32985fe1809e4e421843e6388bb681e80779898eaa2808ac1003c08a2e68ba61d883ea0d94003000800e7c740633de8ef5000df6a044807601fa08a36c8062000a06a0fb828e0b081422728496804852a37fa9f645e449701882c2000a06a0fb814201f8cce3068c223018f1e0238a1a1ae8b6eaa984961ed84710a3c00281a80620fb81127b084ce12fa05e18380820aa863a687a011044c07e01884ce000a06a) (packedGroup 6 0x18c862eb0d9f012b7cba22e98632841a16a85948b738888b522bc8423338cca15b86c221f891222b4aa77c6863218b9f52af39ea5244c5a2054870210f98061a3868a06a88ebb0e88a522bc6327d488ae22dc6267c648afaf38789212c62681448472e88b9ea79481b446832d205c5367fe47cb3888d9d1e2c62e7a9433301b8546130428f0a3894a0618dda0008cc62e68ca619e85a20cc8ac61e29e1629c87ca1399b1a0278bb676d47cb06186191e2c18600085a219e861a0618ca62528cc62b18b9a13999be027855e7cc916284c449f84e865680a433312b8d5200086ce0a3800212b8d520cc849e1d5874718c9f51127c28e12b8d5200085a21d18dc224e81523338cca21f8dda12b8ba22e78c1e308863284188423e8849e39a8d9e38687de814878e67b449f18c84a615c862e46386267c09286127a0511d1c4ae354855e18c9e1d0cccfbe2ed8c0630883120ff8b9a1de843e18a981a5b383321b3c63284e43332e6855e775852e2009dca1f0987d0a3c002054870212b808a32e85960a3860235483321b387462998bb601c80020548b9a10f878a487922e27287ca06a90fa446833a18c83be863a84a7ec47cb1a398191e2d106449929a0ce86327ec9f02125c3be125474701c8152137921e441a6351b3cbb601c843e1b3adc213746cf2e68a668318f72637433312b828e3548cba1808596370893a0008152129833229986ce8369f268318e7e1d58a168298dce2108fa237d911615c46cf00086321b3473318c80011b3c4ae35480023338cca3078c227d4a13a863875624c8a16373887e8418e1a21087de814878e6fc433312b828e3548cba18085960228072252800205481861c08cc632986ce1d583322ae8a163738e1a1cc90fa46c874618ca13a841a0522108aa51d1e0da195a0191ccc1b2091814204e83de0319f720939ea91b3df5218c9f25171c246093813a0319ea50ccc4ae0a38d5232e86020008cce332875621f8332210a0a618ca105131c3de7de43333db9c990a3ccba165808a3ef894a06180023328cc6329861a2b190860a3833239c8a721658dc201c81523ad92a64ad918a29da8a606d888a73d43330618ca62528cc62b180023338cca2e68c1e3089f4a84c875621fa81284087de81288421e39bfe6fe894e2999bf6285a1890a3cca6061894a3318ac62e68c060c48bb60a3843e62f8a6686282ca3e38a16050975e3f2428f2ed8dc229c937249841333079051003c08ab51400301da05e0009fca3328ca6003828e04c876e1d8a06a24c8332182908613143330009fca00381321db833104cc28e003807681780027f28cca329873282385ce04ca06a24c983613190861d685c640ea08a1589a4a1b386be774881a68d46cf82280027f2809612b8b9e2e68ba63068c06033805206f813a07189ca1f28a1a4a48f6282544c701da05e0009fca12b8b9e2e99a4e158852e157a08a8049dd20339e5a06f9ec2131968104cc076817873282385ce7c780027f2828e025800e3338cca2e68ca61d28766819887e82790861e287461b3888a7da8c4a0fb82aa81e8132ae680ce822a0121f6c53660946cf1d180027f2800e1cc8ca63328766421a09e1d2a0667c78b9a74686ce0c788165e647477c78732823807681785ce00380027f2874a8198cca333887e1d9a09e329908650d878a1d7a072136828e12b9dd21d1a08a1f6888a69385328048e1a52996891f6c0027f2809601da05e2e68c4a81ea62645181d2820826e57e478b36d80027f28b9a44e9cae46f8bb64658eba81e8a52989475f24b883a7224747774807681780027f28e32159881a1af9a651ccc28e000947e7f2470b4ae92551b3c076817828e0009fca51fa08e1738db600387022e68c4a22da07a47aa6264658a523ae46172e68ba60d7436710f83c65ac428f01da05e79385ca00380027f2828e00684d602299be60d9dd2159853224c892e822a01281aa0721ed9e210a3cb9a2e9828e0d78365171e06a81980768178c1e308a0121f784cf14b878e67c44970a4a1a10d9c28e01da05e79380027f284ae3338cc62e78ba67c7843e0d9a06a24c96c60f1980a7749f6a14ba012033805204c829206043677939f1e10f8ca600380027f28cc62e6874a1d9a0668278c4a81ea6263aa83662808ac26c58ee23bc98f10d9cb9a0009fca7c78cce793843e003874a8198cca21f87668278c4a81ea6262948eaa3e882f212a806a01da05e1728702774826206e90fa43c91b21b486ce20e878681c83662449f690d9c0768179e4e77482627b080b205390ae4c38b5e0b5428f01da05e79385ca00387020009fca3338cca3088c060ef828e7c7806a10f83661d28766208a06621fa09e0bc832e3e8911244782ee43f86d24a6883a7b0a07220589120fd4367793828e7c7843e01da05e2e68c22301a06a0ff8932628980a15887090a3c0768179e4e172800e0009fca1d8a06a24c98361869e8a0009fca003807681785ca1d8a06a24c98363328cce)) (q (packedGroup 6 0x478abca7f08e221488632367862220d8dde229877e24b9dfe7fa46a73a584b619e87022e88b9e7ac9eba1308e22148863245b8d9e18888364788dde229877e24b9dfe7b845a3172850209a80023a584b619e81863328ca61a98d52168862230a46a7140806e17286a61c0851e130916e478863a0cc9eda7bc8db21c0899e22c892e20d9ee220989151a9c63a7ac4633388ad3e3cf4523388a631140c6a622e8cce0618ca614887661d2826a00084b63a585020cc8cca3318ba22e78b9a18c87527d1853633ca8ee67e85f61369f4a4218d9e6099aa66a48f2a7c39c1a11682a26489e6a2b09f42527882229a97011d4c5ca1d9874a12d8e961408b9a10f87521e587ca610863a2ed9b167ba47cb3328ca617d9086609853618e9ef11e5c63a7c2475310f84b63a5850206187023328cc6329a8ee67e85f620d90861d4a1b286985366088f622b0a19229a98111d4c43e1d487da83e475310f85ca1d4463317285221a994a609a80021d9874a1c0a05a7c6a02210f863267e88361d4e7ce44e463310f85ca18c883601aa05a8089eba44e929a29d91b918cc43e01a85ca1c08cca3298632acc8f3e7ae85f6052824e42198261a2ac3d1a9c5221d2826a00087023338cca21d99fa18c85ca1e5a0327c6a0227ae892e01a843e20e88ea4a646333a584b62e88b9e3888d9e136ab31148c332148a11209a8002172892e60d84b63a58ba22e784da3678e2218da029148c26a00084b63a585020cca12a7cc8cce3328ba22e78ba63078c2210f852213684d63678e2280a853618e9eda05c99fa014ace603187de77a8262578821a79a45233a584b62e88b9ea3bab327b6885618e877a80a8dee1f243331728331140cba22e78e0e3768d9d0ccc3321fa826a0008e9612d8ba22e785023888d9e1368deeb11a7aeacc45030cc826a0008e9612d8ba22e7850236784da376875266f45030cc826a00084b61c08b9e2e98e0e1d4852220d85027c688b624c843e01a91e64788a7646a929a7ae8172a3b84d601480c61a9826277245031488e0e1d48df60cc99be1d4826a00084b61c08b9e2e985f6135857601480ae14080c618c843e7d19f4a76d893236982621a991a643d8e3918ccc061fa8c220ff8c1e5ac863677588561f798021e39f2e0f19de1140c83633c88ae10f91de479918229d863614086321e188562e0452338387520cc87ea09a80023078c2267e8aca33c843e148875a1f78b8133cc63a7a94b83600878e18e9ed12b2c7527c69eba24c806a10f929a6c999251e5c63618e9ee11d4c52e158a04118cdf367819ee10ccc7ea09a80023a584b619e818618c85961e0862216888463888fe21d487ea1dc826a000870220d86d62158aca0cc9f167f09fea10f87966004acb45b91e222d863622b9f3522ddf1a22bc93210f88a51d4c67a1fa826a00084b63a58782168863206186222118e223f8859601b870267e87520cc917229d88ae18e929a10f9f1922bdea624c843e602484b7d28a727cf46331fa86311d4deb218e9fc118cc26a0008e9612d867a1dc8782acc86d62b285a21728cf1168cba22e7a9f109ac63209a8f621d4867a061856e18385a2612843e22d475318c88ae212875a1fa84ba3078c061d485a215b867a0618b8133ccfe266f4b833328ca6421861a50d48b709a863218badee7a948af09a884a18c85a215b88b62e084ba19e818633c874a183843e22b4cf30619fe210f88ae19e8ba22e784da1868e823d38d52367982284a8e2214da0292e0df161d29f312a9ea7e1348dc686948b712f826a18c856e19e81861838f62168984a189843e2a948af3d8984901bc06e01a9f151d4cd52414428f2e68c1a30188ad09ac84a12e86320618cc62e88b9e329826a0a38e821d48aba37888b6367475321284ba18c826a0a38d527d085a215b81862e68c1a30187522999f3e22bec22a2d808e28a47537d084ba3549f4619e8b9a3068c061d4860e1d2a6267cc9f3e28685622739a551d4cf4a6c7428f7d0818632985a2054856e19e8cc61869f4a2b08e7229a983e6c78f567d18da63ac92a64629dbea29426b10f85a20618ca615b867a22b861a3318ac260f884a1c08b9a1d4826a1d2875a9898912861a1920a3a171244ca66651426b01a85a20548b9a244826a2998a6a06aa00285ea19643eab9a9949e1615284c1244cb9a861a18a7fd956229c826285cab9a78047531688186329856e19e88ae1868cc62b0983e2128cca2448b821d48c2b42194352e0e13229aa121244c5a215899bd22bc84a18c843e168818630a84ba3548e8215b867a2e88b9e18384da1d28d9e38888ae189a04122bc8ae14d856280a48af3d29821212c63222b85a215b867a0618ba22e79f2e10f89122e08e8230a860e13684ae2124c2b3d298492e0e0f60618cc6329a1021868adf2b09f85244c8ae18c862e7b48ae6698484b3678e22189a0211d1e1422eda11918cc74618c88491d1c8ae1d1862a24488362b7491315b8cce332891221f86d6) (packedGroup 6 0x7fd44ab0538332802826a00084aa386863e7f044d3170814e09a800273585960cca00ab1884d1053c14e09385027d1843e14d45030cc824e09a800217299be17d853610f9f527d2851e37e8da6140925238e4537608909e609451f2e69f527d29f3e37ea6263aa8a522729295128c63e84142637d2a1b22eda179053c18612887ca093851e053884a10f9821053c24e12881863298cc61f28ac6604814e10f826276d451f147818612887ca093814e212891210f85362e6981a29c894e8628a16603414f32e8596022818632984a233187ca2b1824e0cc981210f9f527d29f3e7c38dba14080724ab92b69968a7625889ca171961e06c82920539ea5147c18632984a233187ca2b1824e1479db677e9e1610f8a72604451f06184a21f28262244851e14dcf8685c451f06187ca2448a723e1a189098c5ca0618ca61288cc61f28ac60938332604843e7d49f4a0989f3e36e8501098c05a09892b629d863e06c9f1a0538e1a9929ea5128c26a00085f6125c24e17299bd093c33209a80023068c1e093849614b853217284a214786a617d8e2e32e9db677a843e41085a2789451f1258752147852e4129fe1128c5ca1258532147867a0618cc62e68ca61289f161d49dc2800ab9a2b19ff229c8622b4b44a3125852e0cc84a218fa139128c5ca125853612883321d287664129f46867a0fa869843e3808fa218c4497172854609381863318b9a329854e125a6263aa87ca2b0a04228085667724497093854e81285467c6806a0cca05206187023318ca680e8ac636e8a7214092ae4ada65a4468a76137a05a10f875a4a681ba60fa0227ae8262135832e77284967d8454f151824e7c6833209a80022e68c1a30785f61a99b1638ba03a3db8a6e41fa05681645470939fc2151854e80a904a810450339b8a723ac44d31929eb112ac4b62e88b9e140424f09384d21c085ca12a8e1a10f8746aa987861d79ffa1589fe21ec87b67f6870a7fa475f1e18546153a12a1ec87b683ea15a1c2c83a24b87091d1c746153854a783474777085667fe44ab093833209a8002afa850e1d184aa1ed9dfe1dc47471d186468024747152864678744ab7fa854a77c424f09a800209384d20cc84aa12dad3e1d19e1e992864a76b47472e78ba6022abd112ac6a615785661d1843e172806a061875a1d9a0ea84a84aa0bca69a1f29eda1d7a1191d1c43e172806a0618746850a1a61d2a69a1f2a10e7c2a18212a82f21d7c14e02c929a24ea6f51d1cca63329086098843e0618cc62e6875e9a687ca2b187da846a1321d18a7275547db10f8b9a1d287da837a0f11f6c43e01a84aa0bc8c4a1729eea05380b24a693c29bd47cb3318b9a329a6263aa89fe2b0475f19e8b9a84a874a83e8c4a63c95fa85d8f962daa6251a9c4b62e88b9e3a386373798d9d093c4d20cc826a0008b9a37d8e1a093855e159a12a867874a1d9a0fa86984aa3e885ca10f863217d9b166108bb685d46338698cca32990868658e6e36d8eae4f092d1093ce1a134833209a80023328ca60939e1e783856277a85ca10f874a1d99de278984aa3e885a217d9e1642193c278245a32e69b166108bb677e45231929ef9093c26a0008d6e02284e62e78ba612d80ce014857642d817217d8e1a3328ca60939ef21589eda1d287661ed9ed2421875e7b8424f3868332093864a867424f09a800235b808a1398b9e2e984b6033805215d90b605285961348332158824e192a139093c7861c0874a1d9824e06a90fa46c864a84192da86e44d30cc826a00084b61c08b9e2e99f5213485a23869f461599db602280ce014817214845a30cc9f52afa9db61599f469a685231929ea5134c4b62e88b9e2e6806e7c585c2153854a7d19db69a68e1aae69ea67cf814e0938dca134917229d81b221285033a3a8210ccc26a000850216883327a984b619e81862e88b9e18e9f1a38885221888ec258e4333168abce7c6863614085a20cc9f3209a800267e87ca7cd45a309a800212d8502168a8ee67e867a0618622af38d5220d859601b833210f863218d850209a800212d867aa3b818667e8622354833201b859620dabce18c87521c086a622c91de994abca7fa885641f877d1d4c51e20546a71a98332140806e09a8002a3b859667e883619e818618884b6354abce18c87021f6851e130875245a47db7f89fea1f2c8561e5d0421df475313087522948f4a873475345c8a761a481b91a9c26a00084b619ea8ee14081861888d5205c8e962e88b9e3068c063678ec22118eee378a60e1df8ae6b3990de854a15a488a14918cc70218c9fc2130916e47888a624ba02a7d8a0321169eed18cebce1d445a314085ca10f85a218c86a67ac9eba1528e22afa9dad1a9c50201b826a000867a0618702053824e4a690fa99486a618885227f0956281246a712d8d521a9884638887537f0854e81046a71c0877e1e08aa67f087b2b11463316885ca140806e09a80023a584b619e81861c08ba22e786a64a690fa43fa652)))) (q (q (q (packedGroup 6 0x1849e520aa84b69fd8dfe38045031408b5219e8f963ca8f2616285ae0aa8dca1d445af19e8b825c79835140cb5216b82c20aa9fae3e58f26162909e14045af2d485ae0ad8dca3e58f2a9b08753144ab364968db266f45af0888b522d382d63d9aa1aab88af6a0188ba32a8cd29c285ae60d9a1aace908637d43231d483225b14df76e788a262a45af16b9a1aace9086225889e61a45af66fa7ca16b893647fa5b622696b6611983e60e8c569d845af16b943500dc2222d48df600d8f663844dd302480860b440372d4822200d8c362b78cd233c8dd23359f2a0ed891611a40372d4822233c8dd237d846211b8cd66b5a3fe00d8e3d38ec22233c8b5211d839e118846e3358ade38e8dd26b7a3fd38fcf660b74e3b049ab820b4ab1e4814e130b780820b647f71fd880a1fb96f51fdd9f21fd96fd380c2220b581ca06f9e4a9ae47f3380880e1fc9749380db52200973537fec4614592a9372c21e28e8dc900dc02600d9ade04f4df70888b522bd92aa335ad15374c2220149e4a7fb821d373d9de6748b1e67544330808cf234a822210c4dcb006802e07a40b702d8dfe4a74dc741b887d33cc94633c4dbf32a8cb20604aef25089462bb820136ccdb236f859e173a49136fe4aa16da48136cc5be176a0991b8c6e242c4da7059858d356ea761394d575dc976d353cd4e94685be9214d4f169859e9264cf32508ade0804c4b2c793d92e7cc4a2e7a3b5312e3662e7c72a1c1a3b12e0ddb216785ce172a2ed2b9cb9ab144adf2d48af12b2c02601283691f5c7d61f08fba7f94aa700c801a0da4737002a4191c8c22284b417b1609fa605e84611c4c7128e9a52e1c8a5251c4c7128eb870e94a47131cd87128e84a77157a4c129bd1ae3858fe129ac03e00881d9267c01eaca49930f780860d6498f37ba9e925ae45e91389ce915492f1d1ad22aab491322a9122a2948eb26f851122dcd0eb2348af58b8b2669c42733418271229cb5e3bc8abd213cef2343ac9d212c20625a475f31fa8591cecee22de81d22da93e21868eaa8939dcd1a6ccd632c81ce2cf82222ae808e0b446570658699185c9c61f7442f162a70a161842e33745df05aa6b516bcfe660b45ab11e839eb62428f1d6a13d06ccdba01c8961042c17208d406f5c290a25c4405730f884a16b829e30f82a60a28296015806e028899228a8616412840101bc2a60a28cc63298ac201b80771809b1501bc29e329828a0a98cc62b0abb60008a520a5824601da69a042806e0549fa27d685aa1d78db2156a581042c06e0549dc276d9e0e16a81b243ea6521ceaa7d01dc29e0a59dba01b829e329828a0a98cc62b0abb60008152294824604285de26489ca7d880b60a782a60919f9a7d68076149828d177c06eaed80020548a520098d527d880b67e69f5a01d9fa214989de0a3c1b243095b1015c5ae0a78c3e0a9828a0a5884e00980567e68a6a7eaabb60a380029a68d52042df621959fb1015c29e30f85ae2e6a62601580777d685aa1778076aed9fa9015c29e0a282a60a5884e0288056091810a43e81ba10f9f0d042c29e0a282a60a5884e0158b9a989824699490e276e88a62638d6e9928109229cb9a9898a2a9a6810b7d8810a7d6484f2e69ede264410b02d8526042a5822728da226345af0a782a630f9f9a30f85ae212828a0a98cc63298aba0a58a1e0a79dba7e489d22999d39212c28a0a79e3516bc29e30f828a78d8c3e16b82960a98a1e3df828a3318ca62ae829e0cc8f8a7e69f9276e86aa2749b0a6959faa2139fa200291021509f6116bcc3e32982a60a28cc681fa1da16b8f7e2b045af1aa9b160a282960a988a622b828e212800216b85ba16aa00122bccc62e88b9a3d78f76375884a263928e3a8802639648a71aa9b160a7829666f884f76e9f5a1568f8a7e8484b2e682a60a28cc63298ac21aa82969a08d722638f8a28a45af7699e8e78f85ae66f855a3e29e85211cfd23ee483b3438ac1205cc6630f47db2029c691eccee21e5c1d22b0475faaa81b11d4c32a0c697911d1c01ea3c470b432a8511a9c73e0f8a3c1191ed5eb7846433848e650c8c32262846332239c89171cdd6374a751170dade52b45a333b92a1159ec6a6ec454f2229b7d151e7d60fd4537414ad5a589451f0f8a885140c60eaa89435134c882a6a44c32e9add112ac9c61f844971cb872a4af433324499f6862426b20883fd093c82e414414f053833209a800212d8ba22e78c1a30785023a38536093849677f851e38b9ffe1e044971e58771093c5361c0824e053806e1348496130917647b833212aa1668568db221344ab1408702093814e01b84d212584c245b91e20cc826a00086421919f527c0843e24b84a914dc14e14d451f2e88ba6147453740e904a1e0451f21587ae1bf4503093814e134867a061862266f44ab229883698a449705384aa7c5824e19e8186125862210f98223de8ee27fd828e6048a667fc44ab053867a13484aa8009f160618cc6329862210f984a3e18ade) (packedGroup 6 0x226974143ce9ca08a8051439c63e47250e371384ca6f24a7b0818a79437c88a72b50c3132a7f607c82223f4a7064999232aae889a6ee4c2b30a9bfd42dc51a30f50afac18611411ecfe6d146871a1a2f53f4dd8a3c89d653f2c80ea954fbb40588fd3ddc2220804f6b34b9ade77789193d4cc8220a90520ffa8121f84f4f32b8cd22ae46df2de81d21aa8b6a0e9882280d8ee24f8861a3aa84d604b86de0b5833e1d58172af580513d1cd9a0144f1f6ce9d8d38fd58256189191f6c7da38f888a7454e3f1f6909e2229d1930ac88a70547db1f68c29384c47696647db1f68e1138ee9fab8a47db1f6886238e8e3d3adcebeb134e3f3c78eb63b19d166b78f4626f8e3d3d1d06e343882a4088c820e98d2e109a59a9fd890e11d9696146869230f86ba82b892a82d4f2b3efada53adceb64278ef69c6999d3add9769c69b924278eb53c7cf1e3d18ec63c78f46745a7de3ca4f474278f463d396967158cee6a48f3723384f61fe8f362f04f4f3d39492523891a6534f4f818882e66784260e790ca4db84769ca8afab6282220d28202014958a55b953e405a9153d1d09e7464f3f13d8f3747c91fe9f4a5b68918d3d3cac89e3f94e3b1f68e3a2184113376811138ec44634c8f1e38e9ade26f90aa38e8f1e1119ade26f9d1a0e9a71622e882e40886d61f7889e50d90220e9844634c8f2a5a584926c1a5b275aabea28e8b3aae74f2b32093e22de8eaa39886de961905126fc9be0909ddd38ecf1e38e9d163caa7de7614f2b2279b3138ed09e7468cee22794367639c563b88e3aa8890165a58c521018b6a1aa9d423c38e623e54f1f3c79bce2269d153c7d09e3b94ef72269bd13b9ceb66f44ebb2de8d764f84eb72269d193a0c89a6f34e6f2bf8201390c196b814e3b33b890a6c19d6a7159016a8884063148f0eb1a9d411f6c7da30acc2a63847db1f68e1372b8bdf4279ca91f6ce022f787da384a71a0d8a71a2439d1a38e88de39b8e426f44e6f9c1927e48087ea64b9a91384cbde38087da39b9d1e9c1926608f8e1139bce6e03b999d39be8ce65d4e13a61999d1f6c8621f684ca24383624279d8a3849d162379bce390c31a202a3c5384c7ea9c1927e4809d1664b889a67647db34387da1b588263fba5c2b698ee671747db34c848e0d88e123909d1e1f69bd5390e8ce65d8e3f2269939384ce127478e3b2269bd5384c7ea9c1a8ce49f9976b049915380d7c637dd09e5f04bdf2f797c67158df66384dff070972537ddd1a1ffa70649f920223389361a29a91372cc36a3d4bdf2188bde3728c292e7c8d61ff8c562e74dcb3728df66ff9c163fbada62279ae137dd09e7629d16373c8d60724dcb5b397765e4889e9f797212f7cbde30ad09e6374bdf2f78c2a705889a6d54c2b9c1926e44c949a4279bcd2f7d6ce5e4889a5ce465749f910e1954b9f1fd8936322a9bd2bace621d7c12e1d748632189d5126fc82a4088c820e9906e1b58fee1f7877a1dd9052386834a376a9a21398eca15e908632c9e79264ca462bd48634279d551fde7121ff9b011ebc7ae17685e28b447af8cb85d6938475314aa22118dd47a21745af4b292d5146c0da3068cde2baadc5145cd02801add633745031539b9d072e70649f9202499a7d21ff8382405ad2a24d863e063403708881ca00d8e3a33c8b523df851a14088321d485163d1ac4616b86361eb909e67945172d482223df875220c8cf22d3aa1aa0192aa14586363db85ae1eb99c637396f21ffa36e940866a95b47af20c96261fdaba68ef47530d6899202482d5140c51a38e8502072463712b863687d47133caac5918deb220228e01140c2229fd83b633c8b523db8f4aab88af64aa8caa3348c0e30c89be26e85021c49051140c7ae4279042abd8fba0d8854e140a3c23b0ab21146ce3a0728f7e0888cf22d48b4e3db8f4aa86aae22bda8064aa8caa3348a463038c3226f89ba146a7f6144886216b87ae410aaf63ee83621d4a3c21408635218d9ce60287f32239a11146c83214685ae67c99ce5bf980a69187f6ab247139fda6467b345af3f89346022a1f5072c03638e81ca3e285ae0888cf22d48b4e0b5863a3d5aa1a2bda8064aa8caa30389be40e904aabd836258987521c484b606fa7091c4cdb21849ac266f971a60b9abab779abd18ec096b5545af0b082aab56a2c61888f560888b522bd8caa334903a30a450312e84ae8f041cb00d8e3a0888cf22d48b4e14086aaae28f2616b84ae35d8b7a18e8f3e18682aa072a6ae06f8e02288aaee0d6821e5298dfe32a8cd21f08bde42187f22e78712134832218ba33e1cba3411fcc752153c54e61a475361697366e29b966e1ac2e6e4463b38e8036140ab8a3c985ae35d8b7a12b86aa0888cf22d48b4e9fd8dfe38080ea0aa8992022861aabbaa9a84face6218821e0478caa2f790861d49b9e20c8b9e0c8863a1fc87f518ee39e18ea33d1d4c75222698e25b598ba52898c91d4d9e65d09b6261a9bdead89bd116bc6aa0888cf22d48622)) (q (packedGroup 6 0xdf9052222889e53594da5999af61a494a27268b260668f9e7e79fbeb8192ce370895e07d81fa3258c9a10390c62a090924ad8f123ab43af13fa59249f9202226922267885163da84fe96492669c7a59649f92024889a2a0b985163fb8f6a13fa592499a71e23790164258f1a9c4905a4179056326927e4809222226839e44384267ca8f7622783ae21c8fe6b69962e22b8f9d21ce59249a8e463118cf62ef893a35a94324cbada6a9495550ebc69258b42e713f85162b8801621c90fe14584fe2b8801621c82e622293890b9cbaa1458fee2b88016209870213f88721239022964926a3918c4633d883641b86d61de87760c4809e4af8bbe0d78dc20b983020eb9e7a1f79102434a42290e50d31b18fa243491bd21ccf6a964926a3918c462378cf62ea912e0d8947a4af888a2ef8dc246aa59a243a7f612682860a482a208882468a5a1d68f38f3a01c8a66274a3d23c8887144be59249f920223784ca222977a44b89362049a2944bc68a4dd4ae313fa59249f920249b91324a689bf488970d13fc51613f89be469464b1928ae144ac2222be51236708ca126fd596448912a26f916d44ad9a2005a5a208f91f24889a99448d122320843a20b959e565891a4f686920059a9a1ae87fa13da0ae911a4ed13fd7ce13f99a270988126a644ff46985165588f690bec8de405929a1ff941e0e0888a44a912e44c921a9f4a71e3918dc2b4a87a613f82f9558d7ce564959a4988016448c4ca45b4f6b5119d92571912266b840a2368f6a8f8801626f929d448dd9257195ca448891a5aa888a73184ca0058cf63cd9aa9448dd925f7912200584ca4a755530c4830e0fe83fe124953f0b081260aaa7d615dacc9185c82a0e78d2e32084767d38616107aa81104c4124244f772be8f7624654bf40883a63d454a76b789bd101d01610154a33fb88b63bc8cca41a8e1636786ba1369e51526cfc21f754932269745523c89a6d9547b0ca831e5cf54472269be943fc89ab009bda43f993d4fac89e6b253e722299654f6d69e5679596246538b72d977a43f99654ddc88a68a535b222889a6e0533f222889a6dd53372269be14b1c34a4b143a30e8811a100530f2538a7d4b7c43e29f484741b901a1b988454b5c88a72f52c71358781442c88a5e0508b2229c09327c8263fba82d145c5164584c4f45fadbd2c5e4b201449733b38abe2b08972a47451742a8b163138c765a99d9a20b851666a840a238ab26b8a81fe455919e6a986ba42280162488c9d422c82e31c8d2640883a61b587de13c8fc219c8cca333a801145e06220b96a656e95c27668c7234984269c6ada20e7847a16a8016ac981f2a5a834a40580c643c9d723ce910a3c89fb275792761459d4a4159089492e81a1dc509b1fe868a9554fc330f91aeb634c9f1fea545313cc9e76697da31d8c4e0c7a71a66a88e24b592dd39ec89a5934e072269bed327c8362e59d9a5f695be56d80163478c4e23590164a683821ff941e44a912e44c921a9f4a71e4928e4637087a6b4a8e0622682fb3e88c4e3478cf62e581763f0905e4b1909a0bb8e7a1b482fa32752633478b960e08c4e405929a44a924a23587fe9f4ad2a381941e1e98fa244b8e469c78cf622692629c452db24d92d32049a094a4cd1e33d8b96577933e4cd965a313929a0e087fe50788d6405929135ae59249a8e4631192be35a8bbd4a5d7e276590fe66c4f6b66b97de43f9d9126dc8d64a5840a26da3e25f446170e78c82408882a3daa6ceb67936e2e98306185476b4b49b3a1da9c614b4d9a665596369644b172228b16730517345aa592499a71e45c9762965977d45cc88a45c52bb2229cc94a7c88a7314c772269be52c5cbaa42a8c72532929e4088b160e9882a6b78c7612084029f68126046acee7579aa6752868a253889a90b9be61ac8e2b43583a61b5a0621f78052afa857638aa1da21f4b1742a929e2c592ba4b497da238840a0c78c4eaa592d72049aa54b4d0aa4a78b1666a52bb5f899b270988126ab529f00590aa4a79d9a22692baa4291f24889aa54aed4ca56e99aa2469be54a7dd9a00590aa23590165f689b64a699aa44a8b4e9c7a8e675c529b313a2c14a5d0162358d1e33d8b964f993ea5bb8c4e0e0941e8b087fe4a4d12a44b889a9f4a71e4928e46b4a87a642390963818fa239d81754a1d6ee2049921498d05e05d4eef71c9d9657395d2311a592499926e08f9132968a2c266c891a5f84ecf3bb8ecd496c89e71052538358caa9705223233868ab30521b33da7b29bb81a118ec61218e8619481d09e449406f01b87fa5d651ef3cd9a2d3e7c31210f8f9e83f51e71fe87ee67751df34f926608fa5a2474c89a64f51cb22291ab2269b79469c89a6f651872268501460c89a6d8517f333846145ec88a226973145dc88a59a517372e9122701516f2229cb545ac88a72e5167088a77d458c88a7305147234a3e1449c88a5df51230e0a351446c89a65051172269bdd43fc37a6bea82943ec88a65a50f7) (packedGroup 6 0x427a06213c9e7a669857a15d92be9ea8312141a6ce83f805204984911f5c82e0e990221b587de9c59ade3208cca1b590224148e563928f563db87d65a2857a71746ef1bba592427995649f9202488992123acee22da86aa4f88b7a3e58e623aa46ef42799a50fec1fa42781fa05683964ae909e0fe882e38143fb38190a60fe83a69c588ba40886d61f7843a66c840a3208fc23068cc6765a592499823e2d9a9c24c681f25ab8ade75d43fb42999b21029d964519c710f2d01e4068ec10e5c1fa42781fa0f297e242983960fe882643d43fb05686ee0fe43cb0e587ea05683ca71481fa429839605688ea209911923ac15a1bb99a50f2c7ea70999b10e5c1fa427839607e83ca23a912603b90a645a48eb0e592b91c4cfc21f843cb0e5815a43e439707e909e07e815a0e589aa964926608f86ee0f2840a03b88e2590aa8a1138f0e0dc90f607c90221b587de07f931a57797b61c488ea4aa43cb5bb9022964926e44c831e3cb8fbea199286662992204083c926ac1fa056839642999a623897d252788126a744fb040a1e50e5c4fa0e5492b03b90f51bbcd3226d976203b995513ecd324a543fb26d9c610e5d0a6765415b07e909e05642f723388c2702418b4799a022019b5905dc39e0fea6a693b415b07e90a60569186056817606283960bd888a33d81fa05d8c820e7882e964859a408927e443926a39194e253a88de1a49a2e1bb905e41684fa7258e62a198fbe4afa38e3e7894a2c69a6a72844fb964927e44392721c08cf62ca8f9e35a90123c689aa38d84fa38246ef1c094e253a892a964927e44392669c78d1e33d8b96aeb909242390ee7288f0e3c48f1a4038a3235a93521bb492b96492669c78cf63268436424908e3c48f1a4038d691bbdc962ca8f9d166c88a47b9c050bdc82e320888a0bd439705691690e2c39e34ba9ca43c8c4e01442fb066a5890bdd66a53b94e64bc418b4ae815b05d839e3208baa056902220aa71a243a7f6a0d87e21bbad9a992415b166815a381911639e9182964927e48088d62268bc2679415b166817632081fa8188a822b8815a311a59249b927e489910e06294b659694ae1a484f268282f60e29c362c98672acf82fa70a438b20b839e3208ee22ce892a08a8226014834a2a142f738c8e6270a80fe2ca867227a827e70d894a064c1863b89ae5062c17696492669c7927e480910e1c0839e33d9016235a712425905e4168f0e0628bc250394121a48f1a35a8f9e2ca8b26699ac6a69d418b4889631056c4265a895a271895a66a784f61fe88d6405870220d922247c91f69f4a71e44f92c21e7a7120e283961b08c9a324905641681920bd91ba431887e07d818a15b81592b8cae2964926649fa71e4808b222fc90162358bc24258f226a14bf37118b1ab8b4b2359696924058ca12b8d6a26a79d6e71887fa4059f112a1e92e83f4a8333d9d9671c96ae257cf366ab492b28e8b3aae7aa1a2bc8f2630c97e9166c1761668afa44a9e7222e895e24a889a3819b624059bde8589bc124ac20211d839e320882e4bcad8a24a936e0c4a98a551495f257889a6ec495f0808c8220b955e4bc492b0808476320882e4bca96a3638d9a56b949650195720a58f423c89099166c1fa05d912a2be859a22bceba13c459b08081f211d8c822ea882e4bc936ea5a8d7e00984ae12d93a60a5899a1668b7a50a942250f942e112cf22112417707e90a605d46732c880feacf44ff204992d0bec0eaa98418f3988c7a69a417707e909e0be91860be912607e82fa4ae84fe964926e44c922649a8e46499a71e311870233d8baa0c78f2e22281a23ef893a25291725389022209a866725a7865508b7a59a8b2a03e9c329b9a79a2ff892a0638bf237e905e416817513fd16a0bec2fa13f8e06445a59249992329c791829fda59a07c849a088889a104dbc22378f221048ca113fc2fa13f889a51b946a498974113fd7e27659bee202aac90bec2fa9c69c729c697629c69c62237a59249f92024b6868a68242fb9c684fe1c08cf619c82fa4a497d221ccf365c446735f883821ffaa4e76544ff1c084fe0be97d2964927e480851748897110bec3820be44ff9c68eed0bec7fea9395a656882f913cc89e50d440f1ff87fa5c541fb14590a207e43af2a181e50b9d0b69fd41fb1458cf63da84fe07e83ae0b993e6a7b91a90b9c2e633d81fa13f8c461458f6a0eb91de005882a0e99ade320a592499889a227993e51694625199aca887964265b905e4168f1a5928d6a0c4830e9b3953e0ff43af07e82e613f85163da8cf61c08fee0eb801640883a6529891e2228f5265994d653683128879642417905a3c68d690ebc51607e84fe3daa59249f92023118cf6a88922264741fb0b984fe1458f6a2378baa34b839e0eb80164089ade20a9dde18581fa472a592499919a41b8426243a7f61f881f213c889a21eaa2e15b867107ecbaa6b78d2e777861620a90220e78c82964927e443926a48a92669c78c462378cf63fb84ca))) (q (q (packedGroup 6 0x2a0c3be31990021048a4f427801526ac84621dc88a4279cb5211c88a45aa70649f920213f9a2d104eba23fa8d0a3198b9a34b90220ed88261f98e1680d8dd6281a75e4ffa78905fc3be05682f61038c662e68d2e1098846104906e34e8d0a3fa90beae8817e7caaaf6abe908602882fe21d8dc647082ea297a9ce18da7664974413226a706499a71e48c89aa293a7f607c82221044a4f3739b6126ae71a26a87fe4b449ab9c1927e4808dce64b9a0922fcd3a05f484710983be05682f61038c662e68d2e211889a227911651494566b1906e3428fea42faba2b698cde421aaf61d180a23ba8eca0bfa9ce9d9925e29340376a88035211c15a0bd840e9c6957e05f86ef1bb9c6105fcffa1098b9a34b906e05f8d0a22f46ef1ff9a9e620a74664b440f103884630a86ee22294ce53486165dd46ef1bba70649f9202103888a13f9a21211c40e211888a22694ce53497762469b71211c8d610387fe0e086ee2e7888a315a706499926e9f49132b4a83d614c9a211bbc6ee103c40e21889aa2118a822b88e129fd82222a197b12b8d75644a9c3e2a1cf222e1a14d2a0dc4e38497bd211c9aa2a1884610388622269bca2a09b5526aca86103886240589aa2269bca5ce912a6cd9bb92a1c84641b84261c084ca7ca8f762a190e25d5a70649f920213f99fd2a1c84641b84267ca8f7637d89ab235884607289a34279d79211cef69c69c562118e3e5f1484723581ca75f440f1038a521f6889a6f2440f29487da75f8feeb69889e6cb42f710382f51f9d02220990511d3cb9a4708e89103d0a64289d990bdc40e05689a28d287e62118b9a3198d0a42faba2028874e0e784760d0a72a26482f66b789a9264c39e11da72a34b842641b912a4328cde3d18a4d1d3c74e18ed35a42faba20c48fea3198b9a34b863a40883b6209909e4148e162818dd6399474f42f83123fa8d0a3198b9a34b817eabdaafa0bf874e264948d05fd06e1099f2a05f4a8342790c1211d09e76247e78d29d824b595ae05f93351d3d022243a8369a287e505fcd2e34284262e6906e33790beae880a23fa8c66211a5c20d1a9ce29791c29d98d9e0518e52014905205f874e37149a3103815a42a89a24ae49eb6b79dde26ac82a4bd463b18e9109268c42627a8ef644589a20e784763848afa79c912a432ac369caab8222e820226a8a8252e9b666839c4a01488061a28b0a0d083d29b69c2d2a0c89a080839e11dab829ca94766f199ea0148b0a13da076a59a3f926aec365599c3a69e805213d868a81d82968fc49a34458c662e6907234b89aa40883b6966890e9fd8c3e07c82220a782922688fc21f887ea2a08a865ee8b0aa258adfa5b8d412a1e7064999232a259d752a0dbb65eb9a7a0c68c56851a6e60409d3d27ae71a76389b676597e29c1927e4809c724889aad271dc3613d9a7526dc39e11d8352b62497b2bc820123fc7fe2049a0122bc97a2f6440f08c815a23f909e294850610392b918ec95a422440f1039a7e22b440f3198d062e68b6a34b840e26a90220eda59a243a7f618e829226c89c61f887e6410aaf926cce62a9249ab76589aa524831a6fb49ab71c8993524895b1ffaac1103d54a109a71a0948ffa0c482722f3894a7658cee5738c6e256840eab097e1256d76670b9c4a6838102a5142f734b89160bda4469fca3f652e84f650648ff05690aa4a78d0e2948d2e109906e1418b9a3fa88bfae882ea970476b2d789b11bbc88a72946df1f69d7d18ec2223729165141c7da760431720480f60c5992d0fee92200d4397403908d0c9d24a1dd420b15e8576367805240a9a2507ecf26264415b07e90a608281fa056909e461415b0fe81fa0568396082909e0c9911622688e2102a3e2460882a6b7a592499823ea718372320947213c838e3ef95529be438f20a9ade4088c824eb90523958e4a3e28f6e367857a18e438704b8b76b7c43274279119082c1fa42983260e5843a1c083fa07e8cf62ea85064089dde42786ee10288e21daa9ee590a5926bb8f0e4998c92417905a08faa8aa7181f20e3838613c820a1b7aa1a59aa74a728420b07ca59249a922a3c394ea5388cf62ea9c9e0829ca2a019c969e1a98a2c792dd1dad09e45a46ef056832643e45070c983fa05681fa141909e22f86ee1da9c051bbc40a1daa3e272e450705683260fe81fa427876a65a432707e90a607e8396427a06220b843a320815a0c990226b783a61b59dde1f78fc23328cce1f584f279e857a15da73e14180520d284d61dc43270fe81fa05683961bb909e0c988fe3119fd6964acfe59648ff42788fd0c9c1fa0e5909e05683fa13c86ee238840a818870233d8baa23f8c465909fd69649aee3c38e7652d94aa52b94b2499905a23a823eaa29c36a7181f20dc838e0e1820a7118b5278e9f95082e59249a922a33d8b0a3c5820a35a832610f924e256a5d523fc40a7189a9e40587fa23f46ef1bb882e10e9dde32083a640886d61f78fc21f58ff63ef8cce3328cc63299ade) (packedGroup 6 0x6ba45c33198ff2b3c45ab094817e446451f2da87b1145d11a44584fb24a8e05114c64aaa2425305f81ca42a8c6610e8ffa1459022ade88261f9a8661238f8a3958f8614782de0b881f206182520c484fa9b4840a114914e44f844213c81d241c4453102a8ca468845113ec48e2099022a1996ee648928613e9989094cffa3198252a538bd9166d6e6661991a164c102204a1e5147cb9a97fa669145c1ca3fe90aa145835220b9a7e896a8820e1c12e398a9760e1451705f851e0bd8cee0c597e25d892ea145451f76586ee5f4406f23f806d104ce620e143d30d3934d0c5c0eea0a88d271c42f75bb995637399b10b9c37a2d041cb0568ef605f815a42a81ca75f999e3c79cad072c1ca209902210e86d675f8cee1f68a5234482e632083a67779ade1f78fc23068cc633387d63fd999e102931675a8b52a40ac650b9d99e5f180ee76341cb75f8cee715999e76392ea4889a9105fc1ca428817d08cc8d61fd417f056817e07282f60b982320c590a631d43170d485a908cc2e608c90a631d90a69c697daac98ffa7afa68e0c496a60f4831623587fe0e087f624d8c9a47c91f69f4913eb4a914a27143d325b83d20c5c31668243d323591fa75242e74299d8508cd0a676641cb05f815a07282320b983d26b4888a2268ae10f4c88a2f742e721d8d2e12682e62e68c663428fea42faba240080a222283d2abeaaf61d1ac42b4880320bf8462104902230f823614689ba41aa75e16494424708df2077a3ea686861e6ad441342f8312104888a2d94413222889a25697310f4d0be0c48c664008412293888a25689a90b9c8765a587da6d1888a5dd927e4438b261a4ab3e03d9a2108cc1ca08c817e05682e64618cee43791760f4ab7a16643d343791761478ffa3198b9a34b895e40883b620990aa3f0a8661f888ba222912668b9c961a488122ca83d1147c5c269f851d170cdce449451f2358a8a9659c9e68b9b460f2e7262f042e745a81cb08c817e05681ca41b83ca320839e14785c22e68d0a293842634b82e5170c51e427889a6f3a71a005451f0f2839e320906e1098d2e1708b9a34e8d0a3fa90beae8834e7caa5c247082ea297a9ce9d98a0630f9052146851e7d745c30f2839e5a589a21f69b46499926a49fa71e44f910e9c4889a326914a42787da2c989b26f343cb41b842634b849a17083ca126a59a5a59c4e5d5a70649f9202237869224d881267f43cb126906e1098d2e0f285c32e68c6634e8d0a3fa90beae888be337ac421d180a2abda8ae00c9f5e08d851a2918c3e9d991c297043cb235969626887da6d1927e4808bc23739705072c23205f8d2e056897e2e68c662a081ca0e783ca21c871217094b622684f26d88ffa0d4a25a20b9a7e211a0fe1e09c3640790aa136abb2491963e71148730e78c662e68d2e5968713408890e20a87110f2c39e33b88720f2889a3cd99e50f2c8d64058ffa0d4a25a818882e69f88469ffa0fe24f8caa32b90aa13c877a1e092ca1368a8a83283ca855a76642588563c38ea12a2d3064c2a5b64809b462f09a7521cce7a4d0933a0e78ffa0d4a25a8189a7e211a7fe83f968e30c8caa42a808e64c969299d80c6ac241cb08c815a05f8a82126a59a072965a5d8a70649f920223786924b641cb05f815a08c8a820728cee3738871072c8d607295dd2a0c97e2a091160e78ffa0d4a25a20b9a7e211a0fe24f901e42a96a213ca0ca1e09d5a136abb2491963e75b4a83126a59a71888d65a897d21ff869224d91f29f498826a7497f3bd969625f839e75f8a829c69c552a0c7da6d1927e443926a44f92669c78b269c4889a3269bd245289b31a48f9d25fc49a966863b75f9c5637397c508cc15a08c897e262863a6b4935918ec63a4b5498b2229cb125fc2324ae495f2229c05211cc663fe8352896882e211492fadc9051211da7eadd423305f815a08c884622f889a4279be90b9d0220b9484705f889a5ab9d966fb8cee9c6895e71c474f2e69442341a602b6446372d689b116bd01e9d9a60297945072c28adeaae440f25f8bd908cd6961419d8233e889a6f5a71a7168f366a5417f056817e08c90a20bdd0a6458423342890a676190a24298c7611f8d2e4298c724288cfe10982321d38f0aa848b9a5328b4e3fe85ae9e29ebe35f898a9fc8636496a84e0af861d05fc2f634b815a103817e211892e2a08a8a2228b220e784769ca89ea2d9c89a6d34b232a0884645e4a8b2a0aba224f88461e1888a2269732512847624593d52a0dad2211888a26ad2065de492f1038846461840e21189b644948473198b9a34b8426211906e34e8d0a3fa90beae88cde02888be26aaaf6abeac420bf889a2278dc6970971a15e91c22a2892e9d9925e26549ab42faba2028842641b8d3a0e7847643283429ca9f2a0144847226884626d8e1244a99e66d89bc2488901644848472118cee43da71a23797625c487fa3cf9221211d11626d97d105fc15a0bd840e05f888a226884626a8dce2a08ae34279b79)) (q (packedGroup 5 0x2269fd6101acfa3148f0e227945e6b29ba6b699bae8778b0a5929bbe072c2169b840ef0c481ca07e80eeaff41fb52482e62569b65072c1ca2269935072c89a25696dd062ce8201bc43a3fb806e072902207e8b9a3198d0a42faba2ade87e640085c60c4835606282aa222825203b9779094d7820949a310aaccee22299025b88812315a6e64bb81020dc8a06658418b2098fee1b5818a71741fb01b81ca33b81fa66694a6262a9ee72a41fb01b81ca66681fa03b97c107ed7caa0a88ba2318c9e72c41cb01b81ca07e90be0c49ad233b82aa4ba80ee26f80150aac2aa25697dd0aada0e5d98253204aacd07ed0be0c49ad2005895a5ba41cb01b8cee666840aa4c92e600592226a3406f3fb957e01b9d7a3198d0a42faba21f985c60d5888a2278fe672d818b2098fee1b5a5c2b6987763b2a9ce12b8e52a68406f75e99a27199ad201b97ce102837a9de9279046c17e056811a06290aa07281fa09482f60aa84fa0e9840a33b90222268e062389b066f0925e38e9ba90aac15a05f811a06282aa42a42f70728e790aac1ca44642530728ef507ed116072d022124882607e82520728c663fe81261f9a8663e281420aa82f65c497a61a880fe87842f703b837a6ab9d4e20495590aad6ae03b95dd094c1fa209902212481ca3fe8126a19814209496ee648928603da1e5094c14257595fe164960507ec49207e88264089d7e5a89d963fe8126238a8665f49a9e751837a20486a26c441fb20990226658ffa049a8660508599072d6961f6999e0668b2650e418b046817e062911a4458cee226964e6d888d2968823e49992a26ea8e06101acde6d18f0e1599bc1062c17e0468492056818a04981ca667418b07e825210288e2adf844e08f926618e8c663fe82aa33b80ee34f8d425778c522c9818a5e942abadf840a238844e454a77244c916a5a897d271887fe405a7be1e99d461b08bce756a1de0c4a7e29d542530bd99a507ed9b25f8831676541cb102969675f86de0668b2698b418b2f397a9049c82e3208ffa0d49a7e89683f2811892d046c17e0728b9a31990aa094851616a840a06290220e99ade20a864a170911633b889a46184f20e38eba67986aa0468fd66ec83420d3a5864c5abee29b9bc23678b5208581f9046c3a6192882a6b78c669b383860ff830e049811a0aa82929f590d615d8dbe0608a42a27418b16a82521bb818a33b92ea22699e64889b61062c40a0629a9e3ee9c611bbc252381464b0808d2a) (packedGroup 4 0x18b2da885105fcb1a3c88d19056cf22141411b0e784769ca854503bc9422518e6d01bc06e42980ee046815aade817e3fa8c7505fc11a40880ee01b815a0e9a61a20a8cfe2e68c723499ebe41485c627bae11056c17e01b815a4289d9a23897daaac823e47c84fe6a9415b42899a9046c06e03b8cfe046ae264288c75046c11a01b90a200597da76688d210187fe439ab11046c06e428817e66a40ef01b90a20569d8501bc11a427811a05f815a01b80ee06281fa094888a2269b7a0aa93e90b9ca061904253474889a40890be0c48fea3428c66abeac42ae8893e02887460ee8252222ad222e69732409889e5c6ada69708dc6a73ab6e96785ee394a95e5bc90527cea655094c37aa0a92ee22eaca907ec18a01b81fa22682524cf82ab3198d0a3fa902220a90521719adeae8893e42f9026b69a5c29e08e5296741fb42fac42ae8893e02887460eead223fa8d0a319aafa12382aa4cf90beae880a23fa8d0a3198b9a40981f90aac89a094c89e6b141fb24fada69708dc6a73a59e17ba95e9de9f7503bc17e046815a01b818a46990be03b91d222291aa511801623890be0d08ceeae880a224f83123fa8392)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,22859012653),(3,6520469196968582),(5,63007798),(13,2226586952567652951185),(21,2272956330990003364495),(24,8882779749196492),(27,33309),(29,31861334693),(31,4510191842663158938),(45,970258039749507813892),(47,28367202957),(59,62490254),(65,32810051256),(66,14179201261190),(67,7436571093831812),(68,16935783854245),(70,1995748864086720455825),(73,28635906201),(76,16798747567800),(83,14524141822477),(86,4475093413304846),(93,137146870862381667653452482764838),(94,6556135951777430),(95,4475093413274126),(98,4349788698435721355),(99,32400839364),(100,8493686171195917),(104,11969020128410137),(108,11407237199202829),(114,2198898610675049374340),(128,105667),(130,78678242767141770455531385930720388),(140,4476807770038297),(147,8672154281405081),(152,4403831274281687125),(154,3897561276940363912),(156,32805067460),(158,9575657380258312),(163,32930351748),(170,8916308533795481),(185,1163919969466951375596676),(190,5984198490590296593),(200,14588946967061),(201,3139267522481819267157),(204,8318039591262733),(205,9716666117399565),(217,5351946941897225),(219,2291705568179814943),(221,4476537196813897),(223,34020880053),(226,305056484940397169600084120196),(229,26267917805118),(232,7612490269926023),(235,14389661999245),(242,12424558449283601),(243,3807524265697766960),(244,14872049169029),(249,115395),(250,28367211157),(254,1140002808615391243607178),(257,8742151929373),(259,8599858837792901),(260,16588423639697),(262,4475091799012895),(267,4511848055746156715),(268,8812683995214993),(274,4475092473778702),(276,28398206607903),(281,6556821669885081),(290,8740413677087),(293,13041431093),(295,8388405106339883),(296,8388404270621223),(298,595841864648240012911013526),(304,28368791731),(305,7436155152044594),(307,6407961430483495),(308,33871659573),(319,22007295267353),(320,33871718452),(326,4511425703008870543),(327,8494579525966481),(328,8318030710626353),(333,2273352646795541418549),(339,17342319854132),(360,24202294082065),(363,598288106006883776978568346),(375,2309849960703174191757),(385,4547099896499693589),(389,3825890849644688017),(396,17342289439261),(397,16590036112008),(401,6345304457676864),(405,6361902446186609169),(409,21998971150361),(412,4902630614204955153),(417,3753196970935853580),(422,3736204304238584453),(425,8597240910524981),(431,8177301155289736),(435,8388405077500459),(440,17205419666067),(450,469829719989945189635007108),(456,8495816744976017),(460,28364561969),(461,16240655489578),(462,4348696605969439377),(463,16792295131189),(467,1144938071127784680146074),(468,1700095637231528856072),(471,15970754441873),(474,8142460926920849),(482,7434092065084948),(485,4259152931316128401),(491,8319476780027949),(498,8319551822711436),(502,14581570246685),(505,16798747553461),(508,12790426521629),(517,8670639901215894),(518,7153549304070679044),(526,8917891906114700),(529,16933627179670),(530,2292126612278770705),(531,1196976371906698034880652),(535,4006951489216804523),(536,28507678796),(553,4564869458144076428),(555,8600752596816532),(557,17419646114477),(559,17414665104031),(570,8495817416858257),(574,8315629299851309),(580,1965825230067750410),(596,26267914632251),(597,16591648800401),(602,4259575142562191433),(604,586208273880610171956577420),(606,14320815146638),(611,16860476164749),(612,313731750881862328265608864388),(615,28501420683),(617,3176313734648058376),(621,14661583712913),(634,2051432108820063134346),(651,16797136160921),(659,66415670),(666,23124058253),(667,1092918144646534040464425),(669,2180036227688785266697),(670,22967089926673),(673,8740413413953),(681,28501420679),(690,28501427861),(692,7894381188948110),(697,8918855859934362),(698,16589229732497),(699,62496963),(707,58820192),(709,917636171855085878971524),(715,17209454072986),(717,8599858830199444),(734,16588959996561),(736,16241463466029),(743,4475089783119897),(752,11263474170352145),(762,8050397439509),(770,3807240723739467801),(786,896255068865249950230),(791,27418237485),(795,2226677025043123094682),(808,26267916738113),(828,32397664910),(838,2291705569792269838),(845,16240655538221),(846,17414667204255),(851,6486041952284717),(852,16455825729186),(853,1959036858785806447640),(854,16111004374693),(855,32267133601),(862,14818676701934100),(864,23130361487),(873,16105367230093),(874,16868134969901),(876,16241463478317),(881,17411173078170),(884,7329364547280005),(895,3699788614818142854),(896,28494047256),(900,12875145753233),(903,16240656597037),(906,79968711078174108040297605635574916),(910,2291247826794722321),(912,896327230292134994446),(941,4367980190407951522),(942,16588955802257),(944,4367980190405057186),(947,4367838968524921506),(949,17418833472196),(953,17345809524765),(970,17413591358069),(971,7984500718105),(979,17276559788172),(1003,17350247147173),(1008,8670640303853206),(1009,16796192172697),(1010,9855271826630673),(1011,2309849960702234670221),(1012,16521182633556),(1016,8175442374248489),(1041,8740412866065),(1049,12186470390404),(1053,8918235369272986),(1067,2180396942353668053636),(1082,4313690220284972174),(1098,14250072158865),(1102,21043878585877),(1104,51726893),(1119,14521326185614),(1160,42966740521),(1163,22280832846357),(1167,2003438906652758532),(1172,313789921306550875672969814158),(1201,8597655512232581),(1210,11302923857330719),(1219,3063819837078197801484),(1223,2227127560925300990606),(1226,8632839211403305),(1228,32263446577),(1233,8175442374234153),(1235,14872049166469),(1236,16593392080073),(1237,2143142813759340562441),(1241,24875453077),(1242,3842323395139597),(1243,13837352645265),(1244,11442424793552939),(1259,32812922551),(1271,12806283623967),(1272,16588953962641),(1275,7261737586039324),(1276,3417152224506388),(1277,4511988654049408142),(1279,1197068966794989406087842),(1282,45113873),(1289,34020367043),(1296,60140237),(1311,62212749),(1314,31319214733),(1318,2272956331815585277078),(1327,16793101742740),(1335,63014542),(1340,16592989691593),(1357,7984500742729),(1358,6521293828852868),(1363,11407237869474308),(1370,8049860569109),(1373,2180467588098120782405),(1374,28639849108),(1379,17344994754063),(1386,8812617433202908),(1417,16792291452981),(1418,1173118358319320021521),(1423,2282522471245507560610),(1424,4475987439157791),(1429,4259152724754768524),(1482,8318658068973723),(1546,8881057159219776),(1555,595945812159322562687480470),(1568,21320097878553),(1579,8740414963217),(1599,24275037994510),(1620,3753480931387678761),(1622,63037157),(1665,7895689151472272),(1670,16240656586797),(1687,25682068111),(1695,28642208409),(1715,17415606728351),(1736,3736063566748918414),(1738,100450901),(1743,8740413413943),(1744,45111324),(1746,13766081188486),(1751,17418428455620),(1792,7825802248416918),(1804,9856644067895313),(1819,7506939974070934),(1913,28359862925),(1942,14521590422153),(1992,30646815381),(2019,15691842144905),(2114,896327513966534466572),(2166,17281662946454),(2198,28639849113),(2201,19670836723226),(2217,32399263377),(2250,51161116),(2272,51167837)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x1f69cf618d9ce1068c06e0689ce2252aa6d3d4d09e6e7497725d8f43427862925dc06e18c82e614043fb18a82e633b806e4d793625e783fa9fda59a07c821208682220a1978e3c8815a346978a2c497865e6a6c625d896e01483621baa8890fec06e0b99736223976900dcb520fe8c360ea80350fec2229ca83f93cdcc7a471462b3cf8c560b9a70649b913218a8f2f01b9b9a7f3801518acf3e9c1926648c82e633b806e3b19b9a74b888e721a7f6243a59a07c829e0888f3a1909d06aae8d1a73caad6b40806e0b99b9a2239c860c69d160d88f2e8f4a3ba7d48fbe18a9f6eb69a70a8ea4f1f40589029d04dd701b9d192ffc06e6934a5b01b9cf50b9ca5a4278f420b94a5b3d482e51c8c06e70742e73cd87220b98bfe296806e2fbd09e7214a5b427806e29690be0c48bee3759c212fbd7e60054a5b3fb909e296806e2fb9c220c78dd74849a512ffc7224278f3d0b9c7224278d2e01b83b60b98bfe7214357a629c790b9d0222e690beae88dfa0d58dd60b94bff3cd909e3cf8fee427806e74b8a5b01b9d16418a70649a8e4644f841633b8d1601b8b9603c81a243381862528a5aa509cf11c8c06e3c487223da9c892fbc06e70597e674747233c48f1e1c889e701b9c891c8c06e74c9062105a70649b913248992669c78c5633b8d1601b972e23d8bfe2fd8bee424abae43b8f0e7428a321c893525a09ce22ca9c3203e831e2799d1a38c8df93dac06e70797e674c4f47243a8fd3cdcf364278f463d4c06e3c49d329c192669f4a71a01b9c1e6209a4d19fc902707467719f86753d1cf36427806e60d8f1701b8f153cdcf363d0cf1e3cf84ca01ba706499a7d274b9a4a62080153cfc06e5e54f3701b9836224806e7214f1f01b9d293c5c8927224f1301b979933fcc6a33f49432509e492d0ccba2d0476b31e8769082c4b6082417711d8175264dace26445af30785ad14dc70214d415b33a815927ac3a627a46176b7861502dc54202d473b1aa87393c2c5ba4dc4b3f11dad4d146cc26146469b28e8b3e087a7ea108841e1a680513bdcc4631596cd36fcc7e36f4eef6b49d153bac312b624ecb54695162464e9b53e94f62464e6f2388e6d3a4e8c69654b170e7ade62c5416f0e7816e9b745ef3b885661b68b6a17b4e8b5fe806e6604e832aa8fcd39ecb1a73a4e773d08f95166dfa6166858139bd1f24ba823e9c78c8e3229e6d399dd3201b98f938fe9ee5fc4e373119135382c4b6a8e92e1381cb9a3198fc137ecffa31987e5318cc623f04df70d48c6a3f1a75a252a87e71e4dcf2ca8b26733440f318840d22bcc6222b4dcb70482065944dbf20883a60d2812a0ff4d9b405965135adda60539dd9200c8020409882a8783d5226c05e2264d270c490be0c84d1f418989933fc3de9854cfb40883a620a87dd33dd8da33cc06e7424c9f74a8c9701b98f131dd97e01b97f531cdcfa9659c0d231e036af488c5313d09242590624059c05312d97601b97ed30bd65e01b95e930ad66e01b95f12fccdfe2af48ef65f890670743c37469ce22539cf5099d3de23b9949096c9760f0424b092a292099a371092c25a092a3252f7ce8e17d8de63564b872e18b1e2c29cd125ec97a4ea4bdb0a0a9b925ec06e54349470eaa921250c94225189792e1dcda2c19d012d9cc220ff4b4f17c9af12d0cdda139a792006809e09a9e212c8cd6e35c995e144458b16585892b8c16617caa3d2b7cc523124a8b17faa3d2a0d5f601b967d29ec0ca97d4a07022a13d076c59607649ef32c9729138c4e266e8d72a9d49c732ba22926fd8c601b9cf126cccb2a6544730e7847126ada4a01b9821268dd2201b98e911ac49a11a498b1248e1d25fcb8a8498b8d257ce0e3ce8f326568e92a38a661256c2b6387492f142850e00b9f65205cb9a20545d329c85d124aea7262948ff00b801e04f468b23f868a1a3967d23fd62e1a49a49161c59616148e767e8e9689390e9234c86a3ed86fd233c08a68748c70ee87dd050c13a0508c82b6f48a72179af1227c4b6980a561226c3c60cb488b57d8692629487705485ba06d45eb17aaa290fbc3ee126487337986027a645d301cadc225841bb01c85d229c81b299781b9214ce0ea0247f70b28b8d1f5c7d662288e661c47d723088ce61b41ff1f581fe08396751f5d972580430b0c28cdd1ecc196069968d1e9ce9a41e4747165a5c2421a56236c471316586b51bbc90a505a2651b7dcde2539cf105bc16e11b46db1aa81d2aa4464b241acb9190cf22741463b28eade9145e60214545efa4b821a04f45c736e99b5170c2020888cf253745ab0cf86daa22459b1088471164e6da0d0a275159c6aa074abc1153d74e2539751151ccf633e8861145ea6621e41c32bb9f95062c1c206244d3134854d141c1d222944fb019923d13cc286a6d41b329c81b1068ccf6068444f019954d0f4cc6a0f443f32d194f10e3d01e58f438730ba7a10c5c5d24da430f1aa931d09ac3a609a42f70d5934d094cf2229e41fba228119) (packedGroup 6 0x402901a1e0893e6c58caa32b8cb23b08a029d9838e0d2851615e88ba3a88f0e425930696d9b4639e8d410d2c036056806e71e9c7e6d19e3237d42fb103a71a056a06233b806e7469c1e19fa5926ca901605f909649a927e4239d0a3c3922a4438c920d2a806a8683c20be9cf50d2d52a0e781f208a8226014834a83f9a4e03a812a1a3aade738440f00d89e505fc20605f43fb01b815a5a0825320b8c8217092f1051c18610f8abe2529f9d042cb1a1a38206b814037042909e05183fa104825200d810a20d815a0e79ad20d49ab23988dfa2118ffa896882e83f901a103877a28086fe1f3803e0778a5a0668b268c1a31e8b6853e2ff43fb042909e01b8252042841633b8d167469d322e5a592418926623da71e43b9092aeb8a323c3935274243273ef831214d83fd094c10a427814600d815a33b806e094932253d8c52168926a39184ae12e882e0a88326541425305682520a8c35220b8ffa8969a7ea20425301b810a0a8810a0fe806e38d8cee34f926a104926e4898e460948432042446f1a3867110cc06e38d8416056839e320909e10caa5260a9ce20c4a38e2c9a0fe3ef80eaa1087e510cd09e29643fb4278dd5094c06e094810a0a8d09e0fe9d31094c15a01b8e3633b82a234f926648c810a34b9dde0948a3a2ceab9e10c845aa868af23c98c0e9cf8f561f944330428b3a28e815aae788220e790221f8abbe1444413042909e1044253042806e427841274c9ce20949d09104c03601b96810e8ec9ab2842a301b8e3633b82a20e894863a495310e8c15a20b8c8220d86310a8c03627a815905bdcf6a629ce100dc15a042803605b89b60e78476ae0a72a01b84120a8859105bc15a00d810a04b936e9b68b7677d847620d861620b8e622b28a2202889169fc40370568476042816e26d8036080839eae086160e8a7f220d89150e8c06e0a8c88e513416f223815a11d810a0a8803605b8cee01b9b526e19b8eae592669c7a5966e842a3056806e0a883a23a68432a62950a541891910cd50253f89190e8c16e056810a20d846611d839eb62834a320882e0e8850a1008b6a01b8cb23358cda10ca98224682ae12b93fa4ca84210a8c15a11d839e3ba416f1858159042c10a01b8655051c8362238501042c9763b1815a0a8816e042883601b891611b83120d2833e0f79dbe20b8fee1089ad23208d2e1ae8146414a79e3078c32252a44628a93462c09f9e69041473208e5e3949032051442312e9241051c39e34ba07e9d788b64a381463298ba278641470e78d2e81f89f6051a84630fad764b88e0aab684221869082146446f3fb815a20b8c8220d839e34ba0fe1deac861f18d2e056839e320883620b8fee1deac860b9a0fe04a80ea1e0a0ca2458cee01b905230c901a1bf804e96a81f276f84da967a75e42188b6ad68a1a2c08d42499927e9c7910e11ba82631c47c740ca8390feccee1c883fa37542a305b815a20b8c820e78d2e34c9dde4089ade36f8ec63fb837e1f98e5e39486ba9d793fe0a89dbe96795aa32987c61d594991f1d0ae18842a33208fee1f98e5e6b79dde394a75e0df882e09a87821de94be27e8cba1f1a59e32995a905bc15a20d839e34b8cee01bac96350926649aa71e44f8e4605b8ec66b48fee38d846e21383120a8484f1058cee01b844276f81864528c721f6a95aa50446f5a1a59659442a320b8c8283f87821de808a04e80321bf8ba2406adbd05bcd3233b810a01bac96350926649a90aa44f92320568c823fb87e60df85aaade9ade4088d2e777806eb25882e105839e33b8d3205b83120d28442b619dbe061884e2e382a23f08e1a3298cca78642a31ae87e21f7845a1d5895e65481c25859a5268f825268d416f32087e616aab7a6b7902234b9dde20b826a1e094beb3ba4b602288521168052050897e0348cc67d0a18e85c8af28648bb63f4410b056882e32088360e78d2e01bad8a10080863b18fee11ba5ee0a8810a95084ae20d815a24586ba05b93327b9a429042cc8220b839e100ad8a021ade634b9dde4089ade1f9838a1ae8b169c08bda04287de1d5ade111bc83627a8916320882e0e78402b62846e031ac0927acc8220b839e100ad8a408808634bac0a05080c645f4977056806e3b286572239b99119c47611946370889b2118cc91605b46170e784769ca8d2e27a9dde185462b33b8b2a19592a10fecc463a4431b34bac3645fa4450a8cba240682a205042e7407a8610a8cc823f6901a613415b05682e60a8831a315a70649b91327f3806e4279c1d0c6c2e601b8319056cd32056849a96682e60a8806e42786310c6d09e5e642e70c68f3e31582e69c1926e44c8f2d0c6cd32056849a96682a23cf831a01ba706223926e59791323f29a110a8c2e601b8f526e6429338187e1056cf42056806e0a48f12315a70649b91327f39c1d0a4c2e601b9b9d068c9ae3cda949056c62a0fe89769fda59a07c82a20888292427806e74ca70649a8e4633b806e33c815a3c88d1a2c481a2)) (q (packedGroup 6 0xa94816e326a776005411b036812a0668b26964926a48a92669c7810a00d8226046824634c806e1328fee54680160649016240908e425a0aa3c38ea6494419305681f209f823504ac226092811b0208036109815a01b8a521f6a592499a71e089906e3439ace042ac6a3c3812aaba90169db410b089909e33b80da05f806e74140db020815a0e7806e0468026012932211da6da9f6882e0da408300d8426056839e34b8cee01b822a03680822e68c6a0428dce350926a48a822641b8d3a3428ae628c8a46292825a066819229f8ffe3f7894a2f483420d39f2a3678052ac389ba46b9f5e33f80e5096c0820898036036810a092c06e4279cf1079cfea064410b2e6806e28e9f6e042408302081974278225020c06e745808273781966e69cf20caa989065c22a00d815a036808201b8cee092a7f67378d328f282462e38196109822641b9f2a0e7a8f622e8e3634f926a48a92669c78fee20ba06273c92c606681c23c38a124249016324930e7054197091806e60d86b607981961a1424b08a803605680da02081f20928cee01b8e3634f927e4438d328f282360918b8e096822609f828273ca98a11b832a673428301b9d1509fc42641b9f2a3fb882e81892c6ac3425b3628d963cc8aed092c06e737408300d80da089842641d806e08a80da00d815a0898d0e6b3906e109a7ea3068ba60928a521f68cee38d839e02093f69fda8f63c388ba2849016005408341b8426343a7ea2e98a3a2cb9ace33b8d3e49a8e46056839e07c8236b698ef23ef9fbe2ee90422529f2a0c48ac6ac380820ff424b28e8d0e34c8b022caa3ca2bc94f66d78edaac3809aa15423733b806e60d940a39040db08a82a2427822a091806e0e88d322e28236545803610982a241b8d2e2b98d0a33b8d4249a8202056839e01b8f3a190a45aae890be252831202883420f7a95289f80da05f9ce9036ca425108a8e01485ae09280da205423734c822a0918b8a01b83a200d815a0e78d2e3ce86428638c8208d882a408890e12a423701b8e3608a82460e88036056839e33b823607c8dcaa3d901622e828108dc06e1908cee3509266b509d0508ac22642781fb00d815a01b81fa44a967d07ec06e54581fa0898d0a00d815a2e6806eae890be08a80a20d0899259f422b07e815a0f482260808036109806e42f83420a4967d089c06e042d52204241fb01b9516046419331a8bd63b58312252a92900dc03601b94c22fb8109046c10a056806e0be811a44a827905bcc820e7a7f620a902224387e208a92be3efa702414412b26b8d0e2cca5d29fa822a0898ba6014812a096411b042811a01b8279046c192080810a0be815a09f806e1858afa79c811a07c88ba05b831207e823642780166cf9cf108dcc46056861604b810a33b806e2d78f22293901642592fa4c08e464678bbe25285062889836398867669241fb4279d05064c2fa09f8cee01b81922678aa607e8c2a59d82360dda7f636641fb04282fa05686162be9e7207c88ba05b806e07e8e3633b844a70490164278283ab5864228441fb4279cdd064c2020568cee01b811a5a596765918c2a0caab9649a8e46a5e8fbe0648d9a0dd411b320839e11d8afa79c81fa04683f621580220a5828219142fb0568c8209f810a00d839e01b94c630b9c826da8476185832a1199bf232c8cce336841e046836aac782fa18d869a0d59c750beccd671f82fa71dadfa6cf9c790bee98a71ea7c272142930e784761c2427f042815a01b825209ed09e59f416f0569696384827d042c06e74c827a0428ec60568cee01b840e10982fa05b8ee60a4867e7079b9e547952654a901631b9cf66d1819a2c9926649aa71e48a88a24239096324905e416a0aa3c685c629f419324394bd05bccee01b8c46964926649aa71e44f8e466e7832a4af88a22ef8fbe60d894a05b867e70790164238c9a45284420649cf505bc06e6e7832a2ea815a320882a408890ea0d94bea1990521baab1eb36816d0bec27a0a8ccee01b817e742427b01b9d320a882790a4c39e34b882a408890e0a442a300d815a01b89e644a968109ec10a09e8ec509fc06e70587da6cf9cfd09ec15a01b827a11d968109ec036279815a0e7806e3899f5e96688ba07c96827429c1e3c89b3e4059a4e4259cf64c0919e3ae867660d41472c682063c8a9fe49992329c78ada3248f1d042c3fa3b182fa056803601b9c8e8189532042827a0a89ce674785a2ad0814509ecc82398aa6204a81220148226292a949051c06e0519ce5042c06e056882e3208cee743827a2c69d1e3508ffa0a8927e4438109051cb2a01b9a5203f862a11b868e60d9cfa09f8b3a3b8814509ee59249f910e01b9d0e2c6827a0d29ce509ecb1a964927e443926a391806e056882e320839e0428fbea5e831283f9a5203a8279042ce6201b8b1a33ba86630c9a52042827a06680eab179cf90d2da5203f82790bec15a20b8c820e78d2e33b806e0be8b9a0d488463fea25ab899a7e0a882e683f88ae) (packedGroup 6 0x32098ea1fc926649fa71e48081c26259062232a5964238016402a5b29b3808626a86a21ae84aa7dc98d6a118141070c06e96680164889821064c06e5fc847a11d98ea42a8a821fc927e480819222288de24d98220f2880601141931f884ca01b97f211e98ea11d8a821fc926e48992669c78c820e793b26259062232a5964239092005900a2f98bf63c3882a26a86a21039ad23fb85aa63792c69b58ce638c86ba064817e11698d60708b02b1b98b6b1aa846331a0d51f8c06e5fc87e222198951fcc06e9649b46b3898de631ad0262d47e311d8a8201b847a63a89aa0f2889601143cb01b9ad29c698de005a59223583c91f3c67e41447c7000859e1699fd11d1c74605980811eac2ae6b6479b1b587751dae2aa173a2b507ec1fa14e856a943474f3038c3630c949908dce96186402b00a82350a8c02a0a8473700a8971082c02a08241d700a81d51c9c02aac3470b00a88c51c1c02a227438b00a83891bac02a38a46b700a8ecd05dc02a05d45af00a85ad1a9c02a1d3469b00a8dfd1a1c02a3ad467f00aa76519dc02a2cf421700a821519cc02aa9a466700aa8ad0e1c02a0e1465700a8e59192c02a31b464700a93fd06fc02a06f43bb00a83b9190c02a435463b00aa5f918dc02a9cf463300aa7d518ac02a980461f00aa59d186c02a367405300a8051184c02a2da8d062e6abf5171cd7e3be45c30449f21100cc06308840112ec4ba93885a694e44bb17685b6923419706585da178a2cd119c02a2fc441722598a90f9c5da178a2c90e4d1ae1f7435b32090510c2e0bea0c9f25080c4c20c2419793785d68c84137178a2ad045cbc6344404b045804a54840fb3b784c9012c116065948203e804a541952e4e48c4600d9fd64f3404b012811651384ae12e8fea119404b045939203e80364f38196520944e34c804a00984b212e835a349848e04da3861e6a37d065c11651380fa34c84ae012802612e9ade4e4835a00d8195045c1164278415065c48e8de40fb03e897a428952104dd392513804a009835a4d79dc654890be54140fb03e8979045c06e4ef40fb01b90a24ef40ef12d84ae8daaaa213240831848db2132404f35e92fd011db9a01b986500ed7f25b498f648388e200593f2209831242f877a63786d6339819500ac03a00a806e4ed403b546802b429802a170803a011808203b95124f49396242837a01340ef00e9531020c03a54c803a544803a4d8804600e820200a85c234a9dde4f49396521890a0e4804f54a8ade5099501011c03a00aa2a653e403b00aa2a601b939a01b93ca00e806e080802a1708d2a2c38c524d29dde8e0937aa88938d00ec03a2c3802a01b85c203b937900ac02a0f98b0d00ec06e4f2402b00a85c642795d100ac5c6080893e020806e00a9b5e4f1402b020806e18685c600a909e4d0402b020806e4e7808201b802a00e804e01193862c98082187811600a803a171862a04d893e18c80fa253a26e87a83d21a4a24918cc08201b85c64e6862b080893e063408302093d200d9395020c61e31585c624f80ee4c9952aae89426542950283380824e540ef31588e24568fb24c190923c38aee03b8b0207c98fe351461f045936201b9349186cbaa8ca45c74ed806e5464117045952a045806e4f14117428893eae8820234a9dde2c3861a045806e4f494861719509045d0a21868b0e0808d2a777802a013804600e81164dea32aa8993c9186d0a22c3820234a9dde00a804e011803a00d931204593964f2a32a235a59249f92022f09381171ea2654c45a32e0859318684c915edc8271d894e71e45371879a1a132451b28f8a5e2ad45173fd81121e0450f2ddaa6d0e0cc463398d3e49f9202499a71e9f488d60e045071258935132db4201b98350e0c38240587fe199ab461ea44ab2c688de05f8c8a321884a2fda8f911bc9f22828c3d119c6a68fa43f767283f601b87f1112dcee01b98c1110cd0a9c84433545841701b93b1104d3fa01b937d103d8a66198882625420b0828dc50fecd0a41f8ef22658a2d0fdd80a22098050f4c2ce3529a050f0c5428af43a316da3590e3c38e17685d68ad438f8a785e28f9437723e859e1cd43570d585be176a4310d5e3de173a3e50d4c00a25a434b8aa85be8a742fb05ca70a9818cdd0a8cb9a34181cea7542938b1a6b236c42830e0880109fc96e1da41cb07282022d28aed096e3be1c9872a1c1a391092cdba17442373328cbe385a75d08acc8a19242272cc863907ee502959854289741e71e083061dd419763d97f2a7b9895064c7e282ea0b63f0416f63d996e5fc415b28ea67504ac50e1428d8600c86f5046d7f662198fa48396d5042eafa42caaf503cc35231a8ffa036c7821de87562cd408349b913249a913e499823e102831e0dea8cab7680f100dc03601b82264279d2d00dc19600d808201b81fa3b180dab409cf1036c15a6d18b2606681e649a40370898036427828100dc226427812a036a592499a71e311810a00d815a01b811a6e6832a))) (q (q (packedGroup 6 0x84821a18383da0428d0e0aa8cb232b845a08542ab042821a2ac860e3798b6a25ca815086c21a4508b6a08682222af828a27e889e35b8d7239d42a301b8036749421b084821a12b897a02980520428d063aa8df207486163438d7603681421688287a1988ea3a5867d042c4ae34b810a0088ba610783aa0878286185851e25e81d23348a3e35d8df2168a2d61b8a06211685ee15985ae11b42870428022087841e2e982222da8d2e45084e62af851a35b8dda0a28e75087cde6139860d042c2120868b6a12b80521a680a62af8f7e2da84ae086869a0848052029808a25e8abe0f68eda0428cd60b882861168aba334821721e820b3c5819302d98a9050c76e3eba889042c4ae014869a0298ab9036c7621d2a88902dc886626404f36b89d602d403b34189822d48a3a087ab9e34a862a18482a2af9402b3198ffa036401700a80166e698a600e888e721403b00a9d2a00a98a600e97960d38036013aafe65e404f00a8016629803a41b803665e804e3428fea3198109013d7960de98a66e69d16125aa4d00ec16e005c02a62982aa00e997a327834e102804e005920e241a3e23bb9795013db3a7218242082a8ce5e5403b00a98a600d831900ac2aa10c806e0508a820c688de064803a62583425b48c56085802a34f927e480806e5b484fe608402b315843a01b8ce633a98de63c98c642f831200a8016013a59500ad4423fe8c662e683b637e802a3858645085c06e0d096d241888de5fc8e3e106915a3398cea2c0930663c98de631909231990be0bdad023c3834662d8b126358216b24434301b82525fca9ee3388ce6b8998dd00ec2aa0d080160508a8223781920c6806e3278fee0df96d21ff803a22f8382637437f01b9ad26378ce61ea43430c68d3242a806e0aa831a23781929c6843a3fb820a5b487f200e420b4088fee20986d61de8776027837e32083a6818835a04487de28b8fc23338209064c2aa0c6819201b840e1f8801620297f239b8341202c1422a0806e0aa890e966a7f624a82220a798d63ce8f2295747e301b816e5b4892a2e747ab01b8c46964aa2249997f29c787e1064c04601b880a05b96d1050c2aa064806e1ea926665b81425b487f320498211eac31a34c87f242a41930c682aa091806e237819201b91fe96d87f263c459716587a9293c59636945c716585c51e5c596acd45c316585c10bec5960be459b1658599132c79613247371cd84c9082c20a13242931658291292ecd613240f316580f1075c1d6132451f14784c9036c5960364a471658f45290c5963a045ef17b84c9138c5961384a331658b2128bc5962d049fb165961124bc59624b43af16583ad27dc59698249eb165a9251c1c5961c148a716588a51b6c6da132456715984c91bac6ea13246b71ad84c923ac8ea13243db16583d9279c59635649bf3ae84c9177c596177498f165898d10bc59610b417b16581791cec73a13249bb1658a6926dc5966bc44f316584f1268c596360499316593650c3c30e132497f165ac6125ecb7a1324977165906525cc5967a6496b165a879257c596a03493f165a791246c596b6d4903165ad2523ec5969c248f74f884c9231c596a3448bb165aa7922dc5964a241bf06f84c922bc59632e489f16597d5222c596643484f165a9b5212c5967eb4847165ab21200c5967e944ef16584ed1e7c5969a04717165a6b51b7c5969b046c3165a63d1acc59634846af165a605187c61e132460b18284c9180c60213244d713584c917cc5f213245ff17f84c917dc5f613245e717984c9071c1c613244e716584e51aac5961ab462316586b1160c59616046171aa84c9183cee2132458f1658f0115dc5963c141eb16581e9141c59616344f718884c9136c4da132445318384c9110c57613243fb22d84c90f2cef2132434f42889a10cac3b6a57431b13d89a1074c1d213242ab74b806e63d416f13d89a2011831a42a83ca132816e0ca98a663d88e239b840e0aa98de964926611485050aac31a6298e6e23880460aa80161fb834324a89350cac04a0c6806e33b9d2ea7b9c8641b832a74582aa42f834e0d08d0a3fa8442005908622dacfa10183fa73c8f0e072a1150cac06e33ba9ee721906e011804a3208c46964832a7f5a5da49a84964af80163918fbe0e9882a4088bbe9b593ae22d86de3949cf21878a6629ca13695aa13227d416f0f284ca26880462a0816e01b840a33b9d2ea7b9c861859d16311832aa9492be3ca9cf1185d06e26880460aa8fea00588b658a89bd05bc44662987f205b92650f2c0460f288a201143cb22598a50c6c31a0f284f665e803626844f74288c9d0f2d8a60c6c06e05098f5064c88a24d417749f92021414143064806e4ec97f20e7814257d83ca42a8c82094861626a804600587fa235892a0c684f605d90421f892fe9dc879e1b08716103871e225842693fa47e13285e637147e3405806e9658ca2625912a63543cb4288c95050c14232741c392c8051050c2460e78d2e01b90a2) (packedGroup 6 0x638800e04489ca098818205b8cca329800e4218822632814e0cc830a085c2ca98741838609e9e06c8dba29c814e3c2830a1798001044ccca3299086044821609881821789e9d085cb9a63841133328ca642183f6044818309885e205bde2e2ed9e75044cb9a37540bf3338cc62e9811e0a68182014400f0858a06085808a87d80be05b83ea2268c06085ad5a0228c1e18182c604b812213a811200383150fddf5610f9e9d0b1cc1a3018216b568a1a0fd82c6a4f43f70fa8216b56860602f816e226831778d9faa7e487d60c542173018c1a289903a0fa82163018c1a289904a2e6832219187d66e442170858c06306893e28942173018c1a289903a0fa85d2085862a0c8c3227d5872a85043231cb87427cc42170fa8c063068a1e30885d297c83223328ca6085908635282a1085c3ea308a5f217d80020858cce3328ba22e9887a21f890e1bd43231238b72121421701b8ba22e68ba61be83f60c888166e482160c788427cb432301b8b9a22383225da880e7cc489b2e69f26795830a838874210f9861174cc06306904a28942b33d68e4e5a2416f2e68ba6b0780be3068c0605b8a262878f8e24f85e6180824b0008d5e077c9ca06dde367ea9f927c3815210f824905bc0be2728c1a301808ab5688722128a1a17984ea0b28002368816e06d9e367ea9f927c3815210f85d106dc1b6126416f02284ea3018c1e048816e54e811105bc84a02f8c1a301ad5a286887228182ca05b81b72db86b905bc5e60009e367ea9f9229c81b502fcc1a30180be05b948a17f884a289416f0258c1a301ad663068c06b568a1a0ac882202581de078800212b9e5aaa1a6aeb5f889a9ab88a205b84561d08789226ccca32990862e69f260c28899181ccca32990862e69f46869a1761d08605228c62e7c2489b83887426f448232088b5a005485f16c859e79541b72e69e367e49fba7c3815206d48233318c1a3298c062ad8aba2878a1a22b8609205c6465cd47b378d9f827c3843e1ca8629067c19e1ec98c916fde5616f9e3d202c80a17585ca926480b8bc85be8b241e71e081e60c1873e115477f1dfa3c211547f315a89a51e0c78258984551fadfaa1769f5918eead21c986391f9d99256396090f9c3e61eb855615aa1be178a2191f8c9de274a319002c00a85b47db1d5a4cd1f5df927c38bb67ee47cf93685da95e441f3088c1a2e9841d0e8e09217683a11eac7aa16d85da92247ab94d85a693747a787f85b688643a30e8a0911d3e32216ca5351c3cde602784e51bac6ea8ba85e294e46eb16d85b28cb419f1ec819e57e46e394f85a693a46db7a385d680046c723e885e07b43e70f9a30e175a4c107bc8fa24081ee16046a716da4611a0e2a28a2866a8ae46732e98725115c6463d442e3235893647c91fe9c7a5b6aa3a711083ca362c288da08382e2115aa022fe8ad5191c06e18ac0464279869184e88a01441fb03a81f917bcc261d345c326485c1068cd2a06842833168281013c06601340b701b80b516bc12eaf144172288415114c70e22643ab3ed83a90cac4b20ca423712d823503cc82e03c4423aa88451012c422012456720886e913dc42225744df8b184f5081c20633d4497000846f16785b683444677b28652806445b14aa225110c06e2289b9d10eeaa23df853510cd8ba01b9ce1107c0e6014440f25e8eaa23d43d703488f50eac86a1e943830e09fd2173a0010e0c5be176a0d10dfc09a076437b01baae50dcc8da2378e890d3c34e17385da880434f89585be886434b0d385ca0d2434f0d285d68f7434705c88ba200434346282ee1b186ca0048d6215c432b05780d6014431b7699daa337427f3018b6508dce0e08d421f09f821e19c86a50c3c6d620887710bdd67a00d95ed0b9ca4209c42e308f926645592368578be2a25412b1f081290aac3de12641b701c84de2ed921e44181b601b87da74442870f8848d087cfd62f3421b2978de215d4217615806e6da419322c806e22a414336ea621042d8a200d9d11036cde613940d300580cb0428b6a032861607482d61b6847625e8df208684ae34b80da23f8eaa04f866634180d21478a3e19f8815036c0ca18381d2185897a35d85a2427810a2da82d603a86da11d847e37c894a34b896e28289f2283830e3c380da110818a3298ce20508fbe239832a0a887d663b8ef634f926649aa71e3918c4e2ee98e5050c4ae3a58f0e34b88e61f387e60b987ea0dc82a21f598ee3bd8d3e499926e9c7913231383d65b640db0428b6a032861607482d625e896e047860e168909e37c821a12b805203681420a140cb4278b6a03291420648216a2c947e27b421703291423dfaa9d064c0ca4508b6a12b83b20ea8f7e11940cb08581920a880c9064c47e2d88c160428b6a11f895649d8d021188f4a3aa9729032cb6a12b810a064a7f62be80ca11f821d032c9460b682de7d780ca1a642172da810a0868215087d8aa1a098fa62196d62e798ed086c09602282d5085c21e1398dda3e5410b)) (q (packedGroup 6 0x6ac8421e39c05066de66060a119047cc1a3018a1a0858a25030cc0600380121d8876e1d5813202ecdda13d405b0169e8e1739e55016c5ca178a0d1004c01237b80c227e80c23018c1a02e8a1e289805a208819a795885e1788002047a0d1066c0c200480ba3018c1a2878a2637b88223e387120b39e36178819a7ea40fb16d85b27a340c300380121d98c2202ea5f2016875a1c08cce33280c203ea19a000887e82b9f268299dda30288425da96fa01b87fa06a8451030c00e004876630880ba97c805a20880c217985f682b9f2682fa0d27958c0a29c843e5b240c3333800e004876630880ba97c8c063068a1e016875a332800221f80c218081de0b3a93d030e0ae7c9a0a67958c0a210843e5b040bb016800e00487661d687023338cca02e887282b9f2682fa0a601e80c217d860a000887e79581b3210843e08d40c30048dee25c40bb0048dee25c805a00380121d9875a1c0882227280ba00085e603ea0ae7c9a0be829a0d2795843e01a8a7206c98126279216204911e0cb40bb272800e004805a02287661d68fbe1c0882212b8cce3328b92129856e21f81b68669e5a82b9f26768a0be829a0d27b282f201e893a2108dba055a8a646391b299690ba49586d2259896203080ba1e48fa62ec8bae2958c0210d823506dccca333856e21f870227285a20959e5e7999e2e79d9e8e210807a08d806e10d9c7a06d825e0b08c2d097cb9a01b9c822e982765da8122014814a24442573338cca15b887e1c081520959f3e85ea11a83c843e01a8e7221085726229806463881220642573338cca15b887e1c0807206082c67d2a132840824b2108237622980620487fa0cb81ab0d09111060cdba29c8f0a06c405b00380121d9875a12b8cce3328ba619e805a060800221f81aa796823611b810a0928a1600380021d9875a2088256210a0f28409ed283da0ea298825e24c9671095c00e19e8cca333875a21f8766208825624ca11a848a97284c8a625984257684868e597424b12b9e5a092862e7bc424b092824f18b9ed1092cc1a3078c223018842092862e4e8424b24c85626844237167860906accca333800e004875a060887e000805a05387662e68c1e3089e5e7999e2e2108932720988a684831e0c585625da87de7a181229c04183016800e05380121d98dee03e9e6678b81827a3897217d418379d807a2728ba23068c061738dba0608a1a79f82362989e9625887d299f418324c8a167a1856226a980a2dd8b6e6919e3600d8491047cf72adb405b0048c06306903a2894013047805a00480fa000a0e2003859e18284da7d5809612b8c1a3088c060608a262879e260ac81aa1d2a5f2850855e0f189325bf41ab0008cce3328ba621fa10e210862e7c2832a816853268a4183047805a00480fa000a0e212b9e5a228411f00488223068c0652285fe28982ae317405b00480fa016830a047947e125411f3328b9a329860a060405b00480fa000809600384ae3328c1a3298c06016859e18284da421862e7ba9e5a2878ba63068c06796832a2899dfa80e82b206a405b00480fa000809600384ae3328ca6167860a136805a4218bb6047824a7968789092cba63068c062898a1e76d82b25a982567a9832a7c681ab14c9aa5047cba63068c060428a1e0ae87d503ec8227ed405b004800e12b8cca2e68ba6329860a17c84da42180fa0429696016811e28581aa23381bf3078c0609341ab3068c1e3d88e2e5a2411f3328cc62e88c1a3018a1a1958f563a8410b04781bd03ecb9a3068c062898a1e0ac8dd6637405b6a386a27454013003882227284ae3068c0603e8a26287810a0928d6a0049e560a68d523dcab6e1cc9e95004c3ea1c08b9a053805a7c9a0be48b843e485921e62882ee447910662483360ce888600481aa03d98190fade9e053a0e1092c8222e6810a2188c0630680fa2898dda2878f8e092a1827a78a72066a1b1092c00e3018c1a03e8a1e2898f8e208870227283ea0928dda06643eb78b956a79d429b2e68ca63328183421816f37598e1042cc0630680fa2898dda287800e20889ca042830a3e3818205b88220038c0630680fa2898dda287810a0c28f8e066824b04485e60924183042830a7a7819a0448182098419b3bf860216c8001042c67a0a640fb00389ca066887204280fa0c2829b0a6814e7a740fb2e698a20fa989222198e203e98dd0facb9a33398a221c8de60228cca0bb814e24c9e661d284e617d887d0bbc8362e698a21c09e568389f2682f922e01a920a48582ee447913a0cea0a61d286d682b87fe61f410b003819a21c8b9a0fd829a0428dd50c5c14e799856214b9e863e69e45042c00e06688720fd829a2e68822151806e33384ae3328ba23078c0642790a2adb810a7479d120008c4a217a9ee1879c82394887e1d290510a6c30a053816d066c00e2088cca2e68ca6421829a01b83f67469cf605b8cca32990862e6806e746814e0c2819a0cc82ca5a042c77a3843e7d2429b3328ca64218b9a) (packedGroup 6 0x1840133298cce2e6800e3aa8cca3318ac64218112179800221f801101dc84262340632109891004cb9a0038eaa018806e73d9c8a60a8011018cb9a0038eaaad5989a004c84283c400f004903a004800e2e6a626331806201d80c20f2883a3fba6ad01dc00e45080120038b9a3eb8c1a301806228a9042029a62612b8cce3328ba63078c2201d80be796810a2b881d6071887e048870a32790a6126891639984627b582667e240bf0038b9a9898cc63298a4a32740630048b9a003a6262d58b5e2808a9a4108c22018876e97c849a7e09dba7e89e367c3856a0d9406300390422e991da0038b9a9898b562d78a022a68c2297c849a1ec401300380a62e6a6263338cca01880f627fad561d8874a45083fa02f8076000887e0478132829815200441332e6800e989806203d9142029ad561d8874a04781d23988689047c00e45080be00089fe01d8b9a029a62637c84ae2e88ca61f287363548e1a047814e791863e7a5411f8299f26795a0da39fa5dd03dc00e450800e0188b9a98984ae3338cca3318ba63068c2232983fa03d8a0235d874a01d811e4298a4a1479e5a2b881d60fb815a118800221f80ce1198e6624787e60de88260999ee1047c00e2e6a62633283fa32740772e6a6263318ca601d85fe2b040f70038df22e6a6263068c2230186be28a8b5e2d58d7697aa0fe1269f0e76e9e3610f982657e80f65b540630418b9a003a62612b8ba201880c20664063018811e04c800e1f28b4e00387ca5228cca32990863018ba60188ba204781321be8b9aae687da09a89fe9898cc63078496132a8661a2a0ae3028f125b5413300386d635d411f0188b9a003a6263328c22b318756041ab9a97c80c20fe811e04c807617f87c9047cb9a003a62612b8ba2047819b39486b5047c00e2e6a62627f811d04ce0ae30297125d887fa5e6411f3298cc61328c1ea19868902fc5f217d87c9018cc0601880be19e80c2047813217d80022e6800e98984ae2e886b6ae68d523868199047cb9a003a626030806218384ae2e886b602f80a62e98c1a3078c221f78e1a35d877a1a285ae0d740630478b9a003a62633280c20fe8cce83a806217c8012000887e054c06e08540630038c1e3018061047c00e3078c060188b9a003a62633280c20fe80be0298cce2e98a9a17c81d2000887e24c968262a9c8a2238842140a0f61de826e0d784c677840c3450800d02fc00e02f91422e6a6263338cca0fe80c2838a0ae829a0d21cb85f609340c33078c0601d80c102fc00e4508ea602f8cca32990860038cce047a0a604187ca17c800221f8215047c00e3078c06030c5fe01840bf3298ea60038b9a9898cc602f85fe5958a4a1ae40bf01b8cca32990860038c1e301a0a600480631f29051004ccce33285f2000887e2109899003c9ca3338cca208800e1c080121d88756030811e02f806206a815282fa0a606e8a7279585f2093c00221f88427229a2e06487fa0d091d506edcf601b98c9054c9ca208800e00487621d580c204780be01881aa06e85f20008152077da4e01b9825054c562157893273d815283ca0fa7788a62285a0f506ec9323a99cf6693856215781ba79da17677e8a160cc41bb2988a7279f9e862859da506ae0ae846a0ea054800217c9e6629c9cf669d806e1a881b9054ccce332856e210887eac09c8902fccca0038012030876e329908612b8ba218787623948105018c00e004876e1d88c1ea1980c2018800217d800e00487623078c221d581aa1f7a5be86a811e030806200085f6834800e00487621d581aa3078c221f7876e30190529a68521018cc1e308800e00487621d581aa1f7878604780c2136876e027870220889ca12b856e01881de84c860a02f8d521b34063838a0be829a0d23e88dc2210860a0d086ca795920a46d815201c89624648a6615ca0c639a8061077c00e00487561d881aa030876e1c08c1e1e1809e30181de4148c1e30887de386a64a09341df24c8b9a2e988420d091ce0d783be20741ab047800e03080121d587623338cca077800221f81aa182a0d284ca10224c82172109c89077c11e00380c200487561d885f6834a132840893207784ce81241df3068c06809aaa628940bf3068c062898a1a02f80ce7f19f8106ac4ae208800e00487621db8756030811e06a856e1648c1a301a0262898a1a2498f7a87341ab3078c06414856e1648d520668a1606a86ce82b41ab077862606a9e45077ccca333856e21fa0a60f388421c8986d06accca333856e21f8932189a02280ea03e2108a6671e419b127819a3328cce15b887e21081aa01b89320f3986d06ada126fc83ce1e3855e772419b82984a2808411f00380c213680121d5876e1d8809e20889ca12b8cce3328c1e3088ca617f85e6180800221f908604781aa1f7819a84ca1027a3a04a210878e6fe99ee0cc853a2859e1506acb9a2e98c1a3018e1a5a2960e3d786ba8098a1e0b3a9b20d7419b3078c221f7819a06d818279781aa79141b783ca03a)))) (q (q (packedGroup 6 0x1e416fb3e8c8e08a403300b8032b418505054c30233740471158045053dd2662a8e66a338c75050c96e0634133110841618a4123691806e60740e303880de700a445040c4ae12d8081036c102036411f2a8858d044c27a5a0410f1b885b6176a495042c25a1dc8455041cf923df819503dc8ee74c40e703d807603987a5040c102942852689a4103156845903ec55a14aa23103dc5da16984be12e855a88f40e715086a5036e4ca91b854288240cf4508abd01fc776115407b14f856a87e407791ea4e2150a21901cc16607a406316f85ca1759fd1015d3be01b9521004cc8220a902214583a683f9ade1b5830e33e808a25c80ce159400b408882a0e98c823398c46964926a391a38e0c98bbd000c00e01580020aba4b62a2400301585fe5228096018800209f810e13b81bd000cb9a015800a0ad85fe01c800e3aa8cc6329801216d8002078891a2ad40130159de6522807200480622e6800e3aaa17a84ca1967859f4a27583c65e8400b01585fe01d8062100805617f80720048b9a17e800a380407713b80f5015c0122e68056428816d015cb9a0038eaa004807201e8cc63298ac6218807632d8c1a3078c223018b8e2df80562bf88523018c1e0038b9a3aa80720048cc63298ac62188076018807a2e382ce1fd840241490aa3fb8e020d8a16e7e48a7278d407b2e68cc63298ac62188f9201dc33279d9e8e2989e7d01ccf7e1888601004c07a004406b0ad8711004c01201a86022e6800e3aa8cc632980722ae8daa01d80023dfab6d01cc07200486023e082ce1c44073004806a01c80621808b9a0038eaa1ec87d63fb820901ec012379a17d01cc012180807200780960f6806a00486022e6800e3aa8cce332800221f807641f8fad01dc5b279d807678b407300480da180406b004870e18040132e68ba6004806a0048b9a0038eaa3328cc6329807a1d6908601c8ac601f9e767cf843e63283320f49f9101fc432ad5894e296407301c84ae02585fe16d8002440816601f8972107828a2b8407f059910217f809612b8d721e78596107407b2e6806201e80120308fad01ecca633290860c886466e740772ed9e9d01cc0120188b9a0038eaa84c8072098875a01d9f4a1ca82c618a407726385fd01ccb9a2e9806b02787560da4013004a102018a1322e6800e3aaa17a3318ca601f8ac63078c2201a800244087de812878e01c82c6a07987501cc5e63078c06170406b8409e8e2e6800e3aaa17a3318ca62b18cce332856e210887e7ea83d20cca18a72489ce8658f8a726401301f8076004a586018800e0418e1a3e2a809004d10200080fa3328cce21f8cc63298b9a0038eaa2b18062004806a01e9e7501acb9a0038eaa03980727cfa0f2846806a092407339c8dba01c8a724368875039cb9a0038eaa01b843e7cf9f2e2108579004c01237b8702b4780c3427801501dc0763318ca62e6800e3aa807e2b18cce33280c2179800221f810242180e679d9e5e210a785040c09e2e68ba61db8369039ccca33385e621f80023078c2201887de3318ca62e6800e3aa8ac642180e606da119039c07229c8101030c0763078c2201887de3318ca62e6800e3aa807e2b18cca03080e604284ee1e390861788b9a0038eaa79d9c362539c29040ca5a21d9106465814101dccc63298b9a0038eaa01f8ac60188cce33281020048dee28189727e38702000887e01d9e767cfa0f2846806a06c407701e8a723078c221f781127cca0ea10f8075044c11201b843e7039f1a1e39f2d044d81262787fa61e407b2e69e6678b9e5e01e884215e806e08d41033318ca62e6800e3aa807e2b180623338cca09f8112179800221f810279d9e6678b9e5e0c688420f18d55040c07e3318ca62e6800e3aa8ac604480123ef8cce33285e621f80020188c1e30887de04781027cf9dfa0f1a119040c5e6000806229c81822e68122604989e61e81021fe9de9048c06e151831e703a6f268e411f329827e3318b9a0038eaa2b1811e29c96ca01b9789047e0f277ea03a846884214e96f9044c06209f8c1e30887de3338cca3318ca603080e6042878e04485e278b83c60c641132e6800e3aa96be5d4854e0699e75042c5e279940e71789e5d030c5e2791407f03085fe02584ae3338cca2e98c1a308887e01f91020598d72014897225d80e5030c5fe52280623078c0603084ee41440f73078c06018948a41440c3030800252280622e6800e3aa80f609f810a85ea1327d2a1028659e1627583c6210976d042c5b617f40f717fa19a1de8849030c5fe02584ae44081664a0880235c8972107406301885fe1e5874a02584e635c807e51f8cca329a19a421820901fccce33285ea21f40630188b9a2e99042b078b9a0038eaa01880be3338cca2e88ba6004811213086f6179807d02fc84618040632e6800e3aa8cce33287621d2876600486022f7800221f80620fd806e2e685b22249e7678b8bb672040633338b9a0038eaa332856e21f8b9a16c9e7678b9e9e7978bb6) (packedGroup 6 0x2718cbe3328cae0f682fa22d802e0b582da21a810a0f7813ead2400f2aa8aae0038012062914200a82b61ab8e1d00fc4b291183ba3f0402b1ab8081004d1422ab809a0a48aae00a800e026a6120048bca076802a429803e057898a06a810a3fe885a99140132ab809a003a61201a802a3ea8dea0049005003caae054800e0e086aa05481fe003cb9a0038ea907fcaae0e082b61fa41532ab8a8e2aaa7ea337824225a86f2054824225a845634b823a22581fe7bf85da7ad421b1aa85e5079d8ce5b2828261e418f0638b4626b8e62b7c808e18e81e61178941079c18e2d189ae398adf202383f2079adfe19c81a1079c63a40881e61c9a3fd079d02e40d867e37c81e5081ce6e13f41eb48880a1077d0964248be6aa341d3109890e9ce40372e1803506ac47211a41a7069806e62e909e62d41a7737909e738416b204869605a419f13f80a105dc8de964869205d419b01bace257e4107238806e57e9b0633d40a3077909e26a405b0a898a9014ccae10884de3a3909e0ea810a014805a41380a29d48105028d09e10883aa137810a3368cae0189afe03b821a02888b607a86ae1b183462b4835e00b813ea91410b1df9042042417362181a639996d662a869608c416b2388e6e24d415b600806e67c4037627803611241530ad87a1043c3a21ea8ace043414f0e6833e0ff41478b685e294441230428052016411f0e78179039c3b6166406b427808214d80e601a8e1e039d09e03941174ac8191039c3ca14d81d21ae8081014c4ee01484223a38dde41f857623180626bf8f7a03989ca6418f4e04884ee01484223a3858a13b805241f84223a38dde15d88c605c899e045aa4600440e713b80521088e8e41f88c63de8dde15d80626bf80e66418f4e04781232f1842d047c0e601484ee1088e8e41f88c63dba2fa410880a04587f2603806e68d411713b80521088e8e41f88c63de811625f83da0b683dead240e74108122039811601484ee1088e8e41f88c63dba2fa20287f2047412313b80521088e8e41f88c63de8dde15d80626bf8bca2f18f4e10b411f13b80521088e8e41f88c64298fbe0c480e6024812200d92be606411713b80521088e8e41f88c642982aa0d240e713b80521088e8e039812e041eb4a16240e713b80521088e8e41f88c6377857625faa45024c4920d2405341f80e602484ee7bd858e17188c604788f21f18aae2ac8e86146816a0c080521f188f2410902e40f903a3538a7a94787f226a40e741f9ef613b88f21f1810603981463638dde15d90a6410902e40fa1b6045814e1a680121058455053c4ee1f188f20bf83060e48a6e21b81a624841173638d8604541473638d8641f8dde04185762ac8092990816a0c0805240b903e045e44206a410741f8e863af85de4298115039d07e7bd84ee37785762a487c62ac88f23db809241080e618686363ea8fd60548369039c4b23f88411008c2ae5229142288401342980223fe909e3ef820a039806e7468e6631d9d26053aa264af979a707831200440e73998c7657e98ee62b98e1008cffa3ef90a6427802208281069c682a2632819e39998aa63b98e26218cea54d8b261a78c46235901610ca10a28481f23c3a8060814023429909e0a8909e00898a9033c82e0d64023429820a10584569c681061a78e6662193be63b80223b48f6e3af867e03398261fe82e23108c56414882e5b540cf03398ed008d0a604198ee0828416115a71a6218e661a78022033cffa6388c460b887fa0694023429810663b8e6600a80220338b3a025c4aa33d402300a90a604198ee0828416115a71a6218e6602580e6213882e69f8022638835a0518c320568cf5041c2f601b95f9039d0a600a8ae212686aa0dd407f1b685da1789e3d016c73e01f403303984b900ac02a1aa804a02080321b78f95012c6aa137402b2c0802a04184dd00acf9202081660e086f227a8c5e26e83ae1df87822a787460ea8cde219802a209819900cd04a008402b1bf8d9214140230128022227878207980923e2909e1bc80820e0802aafc836a0a482520828776020879a21580f6927402b3928e5605987062278782024804a079805200a84561cf803221982e61c5402b05987761c582723418a4221981ed008c022395802a139893e027877a1b5821d008ce5600a84e624f8022027877900acf8a1374023395804a39284e624f8022027824200a822a3e2821e234805a21986e61868e9e3378f86450909e2af90a634440f70dc80f508ac22a18885a108acf8a168421f0878f8a188821f22285a1085c3e2126407b01eab5e085875288142171569355080c6667d741fb0ab86a9034c48e034849907ac03e23e81ee1ab842a33741e32e1806e4fb41d71d385e216da2e5071cc3a98e41af07e81ad06fe4d288441bb06e854a29d41bb954855292a41b732c88a506cc1b290c85ca8ad41b3178876906acf6e3d289c21a141a760980366a7419b1b08202293418388d85ba870413f087898604f407bad78556)) (q (packedGroup 6 0x756816a75840130018012871804e8c540131f889ce870400300880ca18591423df801a028847e11d82b60b382c20a78f663e28a2201a81a62229102004a7f600081ae00d806e81b81e5000c022185914200682ce3df82b60b08f8a01a888a109829e9fd84e223e80ca000847e11d8d2e264909e00782a2337905605c40233df801a02882b60b0829e18585363e280760f9892e1eda7f6039401b3df801a185838e185802200b8f923e288fa12d801a0288d2e07e828a26d816601e80269fd9f5e10982021ab88323088dd2073809a00a402f268892e9fd83b605e40272be811d008c01a3878615006c61645080ca00682be51f948a7ed80220d481a5006c616450801a02f884a138893e3e48069006cf8a00682960208f7e08482a60328002185914234b8a22069802623e88021ab842600accde007d0a6427957a344401b0068f8221c82d1006c4ae185801e1d9802e0b2808a006802a01080666d2401f185801e35c897200bcf920b4401f185801e37b89e634d401f12b861600784e6376801a00b401f185801e1628d3500bc1c600a401b18584ae006802d020c61645084ae27d870e1d5876202784ee13980ba35c8082024802f00b83b208084629cb8209024c09e12b802a3058c3a17040830a982961e7806b2888026069406730d8c1645088ae286405f339a8c1014ca321ef87ba3188995012c6b228c928d011dd0201b98d1010c39e00ac946070400700186aa450802a0af82ae0ad8a22069804201189d2912404700186aa00a82be0ada451010c0061aa802a0ab82b687c402b00186aa00aa1ca0b0a2b100ac0428ba800613880428ba91028b78052011a32e03a80428ba91028b78006450a31a1aa80028c0804a8c2853a1e3815a304862217b8a2606987e200a404b1d887668a6a3362fa8a6201a40470108bde8ba4043001914215b86ea21ca1ca010a31e288805d010c00601286a9001c5fe179a2ea01080068a38046872808a13a8d6eafa8081011c5e617fa2ea001a28e055804235da31a24e84a6180a32e02c8066011a302210a8a6463919242e91e20bca29a961a3361c78191011c5fe00180468a34083194a2dd01ae31e012c2ce8ac40070108d7617f806a1ae85fe001802b3e4a31d001c5fe0108d7601a802a8b786028cba31a36e85e68ba8e722988eb24a992ae462a65a113a1ca02280c6012813aa2989ca001896101ac2a60a5a31e288a1ca017c7e2069404317f80428b7802a017a28e0a7a2b1017c5fe1c085e68ba86028cb8156017a302210a8a646491e2064405f17f8047010a2de179a2ea011a69238886628cc404317985fe010404b17f85e68ba8652012a28d00ac6aa17f821a8ba802a011c0828c4402b1aa85fe086a2ea180a32e39c84ae00f806a8c0884200a805e8cd918e961a8a68a6814a07d871a8a38046035822e135861101ac6aa04a87021358069017d1b21298e7200aa336961a29a1c682f249586d21e18d66aa9ac36142a1ca8a380ae017815642e4083197865a8ccabce8a3406b1aa85fe086a2ea180a32e0a3a33636d806a8c4883e06491ea465a5ad01ae6921f08e22b0da332198a28d010e2ea194a28e1938041014c74a8c2853a028404b20f80438c49a5e8ac403f044806e03095f900cd27e480819d00ac71e36d81163ab4013185829e004402707586ea27389de060a271004c8fa2bd400f0038cb23338cc2336802a0048aae3af914210b8421004c02a00390a600489b21378b5a25a8df2029899a13780f203481b1004c02a0038cc23338cb24299142020802600f8011009c02a450804a00a914200380320098cb2336809a0e18082014804213c8355014c42611d8179012c6de020404300a91420038a9a00c8026010a49e0288162429804a0c086320d382de0a181ba17685ce8d7866e92b404b020804a2198109012c0823308cce32c81ed010c0823358cc233381b500fc42607b403300381620df402b450800e00a816202681da3e2800e00a81620268f7e00982ae0ad909e0288cc2333803201e820a19080de038923a40f8c66956878100cc0a23308cce32c9036413803e00c81ee1b1813210980da20980f500acf7e012800d009c02a3df84ae12d802a009804212c800e33585362a68f8a3d989761658af60438032500404b26c8b6a246402b0408aae03b40131238355003c00e45080122da8a960124013003914200480521aa909e3e28f7e10e88fa2b080a23298d0601a802a28c80fa01d406b028a92e018c6b201d402b450802a26681320288f7e3e286aa018882e04b83e5018c0a210e84b63df98163e28f661aa806201a858202480fa24b807503ec2c20e340771eb807617680f901dc7ae01d85e20f0a1bd024d0221b588260ee949901ac57e082406312d858a161867ead2810a1b586e624ba11e18640536bf84de01882e9004c00e2718f7e004402b31eadb1004c00e2718cbe3328cae45090a610880120be88b621a810a0488092085adce0144013450800e10880ee) (packedGroup 6 0x30800601b8e660049d260168c76102800e00fa8ce242979a320801a70790220e9800a0698c52ac58016499800208f9e629ed8f0eb1281f234a8b524aaaa1a3069cf62c78fc2ae4400b001806e0049d260168c76399a8ce5e6801a70783a6408890a102800aac5926608f9e629ed8016b1281f2068400b001806e0049d260168c76399a8ce5e6801a70783a6408840a2f98c461bb800a746401b001806e0049d260168c76399a8ce5e6800e00f9fd61018c52b1281a61d78e62005400f001806e004805a31d840a7498cee3998e3a05f9046242996eb8a81a633d9cf6499915eb1a930a3c381dd002d25e33d40073998016006800e008800633d800e621901662a805612a8a86328a91600f98ca4c181a696d80aaada400762a80160078c7600398860028056009803e00a98ca1a48b9e5b5839ea2a800618a87ee22082e26268c46109864a63840070e7ade6001ad8a021872500ac02600f800e62198aa2359b4649f92022f080a1009c0160078c7600380560008676008401f0039886005800a62a80561118e66aeaa90a499801263b811a05ba592638812604c801e00998ca6d18b1e00f8aea069402700e860e089819a069401f003988639998aa005801263b800a111811aa42926696498e2049813205b8cf60418b0a26f98c9003c00e31d801600298aa4088e6642998ee00798e2311a59259092663c3aa8a07c802a5b5a6ce20a83124af805e3c88fbe33da866009401f00796d600ac0a262a800e31d801639990a608198ed007c00e31d801639998aa00290a663b8e6e0e9882a71b862a5a680a1003c01600280560038cf606381a6005800e33d90a6408800a9668e66347989a62a88c263b8056028837a00784d2209a42620496d696ca6ce32085aa0218389007c01600293c262a93ba0008f7e3d98f8a3e486aa00f819a2ca9266915a45a914a71e0e59e09003ce66003803e00598aa12a801b42998ed003c00a966801662a80b639983d642998ca2a198ed002c01662a800a621800e49f920207a400f006800e31d847a63b98aa399847600f84aa33da5926d1ace263898ca05081a5003c01e002988639998aa63b8e6e07a400b006802a00f848263b800a06998aa015802e33d80322c08b1e63c98ca28eac2a003ab9e144813233e86d602d4033028802e33d801a00a803e12098ee39998aa11d8c7639b882a00281a6106836eae3989a3c39266aa281f264b98f220192aa18a8c1a1b585ed00bc01a00a803e12098ee399847631d800a0698b12122402b39998aa00a8cf600784aa63b402b004824600281a6399801a62a98ee1248c52b388b2a499926e49fa71e489910e028a89203f81f29fd989a34788ca254908e3c38bf613489e2ade98f2009ea1aad5400b009800a0048491002d0220098c7600683a662a805612098ee00298e202a925e632820e33d400b00a862a006848263b812e002894a14398f100ac01a12098ee04b882a0098c7631f8e6662a8056ade8dbe05398e25908f0e3c881ca33d402740880263c3801a11e98ee11d803e31f83a639998aa23784aa33d89aeb7f925e876802a63881d2964989a499a71e2544027006847a63b847600f83a639998aa408802600aadfe025402b18a801a11e98ee11d803e39998aa2e681766384027006847a63b847600f8c7e0e98e6662a805616a8dbe12a8cf626ba8461c9a6a1006c01a00798ee008d6d662a9886399837a2e7401f42998f1006c012006848e126801e2918131007e7f60888cf663b8e6662a8a8663c83d6632401b004848e12698aa02d96d663b98aa3998c5642a83d66328cea00c8d3d004d0a6005400f103803a1ce400720b9239000c6163df8f8a3e48022003800201a82c234d400300a9102185800e0088f923e28f7e091800205180060b08136915400728881a600485e200ba579000c02a440861600380223e48f8a3d98f7e00181a628882c20a58002006a2b6299a44d006c5e21a040030038f923e28a2204b90a60088f7e003aa9e0008616427801a73d400700a91021858f7e0038f8a3d9801e00185e295f8026945829619aa375007c9ca185802a13888fa0088f7e003aa9e3e48f8a3d989de27689ce00782c20a589722bd8d7237b858a23f8fc6429882e033a0460c48036112805e218403727281e22c1804500ac6160088f7e0038f923e280fa1eb819628881a627789ce007400f3df8616450802201f981614d800e3e280a200a803601d83e624b8052012403700886163df914203e402b45085360238061008cf923e28f663df86160a28022003802a026807100acf7e1858f663e28f920a280224508959008c1fa0618a22069803600a85fa008800500dc1fa28881a6061803617e800688e85b600b403728881a61f3802e17681bd00bd57695c402b00a89de273a20e176a27100ac026176a4d6939a21613ea361009e286274a575008c9de273a27216da235007e1c2178a271006da765ea998e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s9108 : Store4 := (N (N (N (N (L 69253 45591 69253 69253) (L 14430743 56911 14430743 14430743) (L 27550217 95290 27550217 27550217) (lf 94903)) (N (L 43848327 23793335047194 43848327 43848327) (L 6484940155332744 119481 6484940155332744 6484940155332744) (L 23801976485 15348108648484 23801976485 23801976485) (lf 16545335)) (N (L 44899979 180312 44899979 44899979) (L 7824008820896910 214327 7824008820896910 7824008820896910) (L 25146779283 12254120535076 25146779283 25146779283) (lf 90785)) (N (L 23794622093 64342693 23794622093 23794622093) (L 60378758 219519 60378758 60378758) (L 16792295924884 6485353923890212 16792295924884 16792295924884) (lf 8389164252632262))) (N (N (L 75399 111255 75399 75399) (L 40185479 65922739 40185479 40185479) (L 31452124810 27702369356 31452124810 31452124810) (lf 48589465)) (N (L 6562313 128733 6562313 6562313) (L 15899 65922747 15899 15899) (L 12117892221068 15349182918694 12117892221068 12117892221068) (lf 32311)) (N (L 23257750149 124645 23257750149 23257750149) (L 42286745 212309 42286745 42286745) (L 14969395 13079022697510 14969395 14969395) (lf 28642216581)) (N (L 47000211 61197991 47000211 47000211) (L 27545125 6414433812757528 27545125 27545125) (L 6697699689188502 7330466055086116 6697699689188502 6697699689188502) (lf 21273105))) (N (N (L 43324037 45641 43324037 43324037) (L 41758343 16868812368052 41758343 41758343) (L 11818533 15346490689544 11818533 11818533) (lf 13081846043802)) (N (L 20573393541 108187 20573393541 20573393541) (L 49102491 51303210046 49102491 49102491) (L 16537103 13078211099656 16537103 16537103) (lf 50165407)) (N (L 21378702987 32542149860 21378702987 21378702987) (L 24338844293 215393 24338844293 24338844293) (L 14969381 13080364874800 14969381 14969381) (lf 54366919)) (N (L 22295061 65919723 22295061 22295061) (L 14967333 27688737816 14967333 14967333) (L 8668436978551958 6486041387098150 8668436978551958 8668436978551958) (lf 109267))) (N (N (L 51714693 56994457 51714693 51714693) (L 9857679021583380 126647 9857679021583380 9857679021583380) (L 28598829 29978869816 28598829 28598829) (lf 30261)) (N (L 13763258682500 58042572 13763258682500 13763258682500) (L 19662099985422 210207 19662099985422 19662099985422) (L 46488209 12665895809038 46488209 46488209) (lf 97969)) (N (L 14175577117830 61196965 14175577117830 14175577117830) (L 30648912516 213919 30648912516 30648912516) (L 24340417173 16242534570040 24340417173 24340417173) (lf 31325522569)) (N (L 28628560517 61707947 28628560517 28628560517) (L 27554341 88108 27554341 27554341) (L 14969369 8175441015762982 14969369 14969369) (lf 7755433910044820)))) (N (N (N (L 71301 61011 71301 71301) (L 14433815 62772430 14433815 14433815) (L 25144153739 27432884296 25144153739 25144153739) (lf 48590489)) (N (L 43851399 114397 43851399 43851399) (L 7612490269928596 111289 7612490269928596 7612490269928596) (L 31856089771 15349182394404 31856089771 31856089771) (lf 32315)) (N (L 53302923 180304 53302923 53302923) (L 7824008820894862 219447 7824008820894862 7824008820894862) (L 32664022707 12666437398564 32664022707 32664022707) (lf 25549693088)) (N (L 23794622089 60132005 23794622089 23794622089) (L 30917873286 20438855696 30917873286 30917873286) (L 16792295917716 7329778860313636 16792295917716 16792295917716) (lf 21274189))) (N (N (L 75403 126615 75403 75403) (L 48050839 125557 48050839 48050839) (L 31455794826 104524 31455794826 31455794826) (lf 94873)) (N (L 9804456457 113307 9804456457 9804456457) (L 30235 65918651 30235 30235) (L 16241464267940 15349185540144 16241464267940 16241464267940) (lf 16543263)) (N (L 27560059533 120551 27560059533 27560059533) (L 42286737 212315 42286737 42286737) (L 13919781 12667242704938 13919781 13919781) (lf 30791797381)) (N (L 7400970914441363 60657319 7400970914441363 7400970914441363) (L 14967335 24199063576 14967335 14967335) (L 8668436978558118 8174890991509540 8668436978558118 8668436978558118) (lf 21271057))) (N (N (L 51712645 45593 51712645 51712645) (L 48053911 60983 48053911 48053911) (L 11818509 15348101308424 11818509 11818509) (lf 17205419664554)) (N (L 27017941637 128667 27017941637 27017941637) (L 49100435 220433 49100435 49100435) (L 29120015 11703822603276 29120015 29120015) (lf 50163359)) (N (L 21378702983 62247653 21378702983 21378702983) (L 30783396517 220075 30783396517 30783396517) (L 14969365 12668316446770 14969365 14969365) (lf 15833181032070)) (N (L 22309397 62248651 22309397 22309397) (L 12864009 77848 12864009 12864009) (L 14970421 7330466323521574 14970421 14970421) (lf 108179))) (N (N (L 43330181 56988313 43330181 43330181) (L 9857679021583368 64874167 9857679021583368 9857679021583368) (L 11815437 28369829950 11815437 11815437) (lf 30253)) (N (L 37558923 114383 37558923 37558923) (L 19662099983374 218399 19662099983374 19662099983374) (L 91699 13078212672526 91699 91699) (lf 97953)) (N (L 9575653213215756 64346853 9575653213215756 9575653213215756) (L 28199 210303 28199 28199) (L 32930876053 16792290388024 32930876053 32930876053) (lf 104011)) (N (L 28635902613 31871060172 28635902613 28635902613) (L 27544073 25011713076 27544073 27544073) (L 48590517 8386959566732326 48590517 48590517) (lf 8600134121530516)))) (N (N (N (L 75397 60951 75397 75397) (L 40185491 62770382 40185491 40185491) (L 31590275755 27701320776 31590275755 31590275755) (lf 48589465)) (N (L 43855495 113363 43855495 43855495) (L 7612490269928584 16937801330872 7612490269928584 7612490269928584) (L 23264578189 15972892200996 23264578189 23264578189) (lf 16545311)) (N (L 20193805 118501 20193805 20193805) (L 7824008685366414 210235 7824008685366414 7824008685366414) (L 16654588274322 12116950016038 16654588274322 16654588274322) (lf 28642218693)) (N (L 28089589385 64869095 28089589385 28089589385) (L 12865061 21244165136 12865061 12865061) (L 5588619561984091158 8174203796737060 5588619561984091158 5588619561984091158) (lf 21274185))) (N (N (L 19632032900 8670640303869078 19632032900 19632032900) (L 41758355 64342741 41758355 41758355) (L 88621 105550 88621 88621) (lf 5660817893911712794)) (N (L 20573393543 128735 20573393543 20573393543) (L 41760403 33752208570 41760403 41760403) (L 16241464267916 15972895346736 16241464267916 16241464267916) (lf 32287)) (N (L 14038137640068 124647 14038137640068 14038137640068) (L 42283665 211297 42283665 42283665) (L 13919765 16240655521834 13919765 13919765) (lf 15695473642116)) (N (L 76309 61198025 76309 76309) (L 27550247 24467500056 27550247 27550247) (L 8668436978558102 7331015810904100 8668436978558102 8668436978558102) (lf 28105874121))) (N (N (L 39131781 56994505 39131781 39131781) (L 48049799 126707 48049799 48049799) (L 28596779 15349175054344 28596779 28596779) (lf 17205419664538)) (N (L 27017945737 8811378329097370 27017945737 27017945737) (L 49100427 211225 49100427 49100427) (L 16535055 12665895284748 16535055 16535055) (lf 25684700831)) (N (L 27824824975 64344805 27824824975 27824824975) (L 24204364420 221537 24204364420 24204364420) (L 30700085 16791485081650 30700085 30700085) (lf 31325523653)) (N (L 24333593235 62248619 24333593235 24333593235) (L 27550245 24469072926 27550245 27550245) (L 7664855577 8174891259944998 7664855577 7664855577) (lf 11970669802988564))) (N (N (L 51726981 111257 51726981 51726981) (L 9857679021582344 64868023 9857679021582344 9857679021582344) (L 28596773 29980442686 28596773 28596773) (lf 27181)) (N (L 44898955 114335 44898955 44898955) (L 7821947101064334 220447 7821947101064334 7821947101064334) (L 25146780339 12253580518420 25146780339 25146780339) (lf 94897)) (N (L 9575653213215752 62245573 9575653213215752 9575653213215752) (L 47795846 211867 47795846 47795846) (L 12668723873940 15968461967422 12668723873940 12668723873940) (lf 8317833031813260)) (N (L 14592727393412 31871060140 14592727393412 14592727393412) (L 14967305 92212 14967305 14967305) (L 48590517 7331017421516848 48590517 48590517) (lf 8599858840176788)))) (N (N (N (L 71303 126681 71303 71303) (L 41759383 64349875 41759383 41759383) (L 25009673866 102472 25009673866 25009673866) (lf 94901)) (N (L 52252295 113355 52252295 52252295) (L 7612490269927560 63035 7612490269927560 7612490269927560) (L 31855040141 15348109172774 31855040141 31855040141) (lf 16543263)) (N (L 23257750155 120549 23257750155 23257750155) (L 21650813585 222127 21650813585 21650813585) (L 16655125145234 12666705834022 16655125145234 16655125145234) (lf 30791801541)) (N (L 40708755 61198023 40708755 40708755) (L 14962213 73744 14962213 14962213) (L 5588619561984085014 6486041118662692 5588619561984085014 5588619561984085014) (lf 21273161))) (N (N (L 39129733 45653 39129733 39129733) (L 48049811 64334517 48049811 48049811) (L 12868139 108628 12868139 12868139) (lf 25145726619)) (N (L 27017941639 114331 27017941639 27017941639) (L 41760395 51303214142 41760395 41760395) (L 16241464264844 15972897443896 16241464264844 16241464264844) (lf 50165431)) (N (L 8135183 124651 8135183 8135183) (L 21650550928 213345 21650550928 21650550928) (L 30698035 12668048011312 30698035 30698035) (lf 15696547383940)) (N (L 13906453 31333140680 13906453 13906453) (L 27554343 25004373016 27554343 27554343) (L 8668024526163094 8175440747327524 8668024526163094 8668024526163094) (lf 43603))) (N (N (L 43326085 111317 43326085 43326085) (L 9855475836790792 126695 9855475836790792 9855475836790792) (L 12868109 15972884860936 12868109 12868109) (lf 17205419660442)) (N (L 10464723799172 58043085 10464723799172 10464723799172) (L 19662099985430 214297 19662099985430 19662099985430) (L 25105 16239308101644 25105 25105) (lf 97977)) (N (L 10877042234502 61196997 10877042234502 10877042234502) (L 30646815364 215971 30646815364 30646815364) (L 30698021 13081438616632 30698021 30698021) (lf 31329718981)) (N (L 28628560531 65918635 28628560531 28628560531) (L 14961161 80926 14961161 14961161) (L 14970393 7331016079339558 14970393 14970393) (lf 8600134121530564))) (N (N (L 37556871 63003 37556871 37556871) (L 21649239701 125673 21649239701 21649239701) (L 28596749 15346766466084 28596749 28596749) (lf 97855)) (N (L 40705675 92319824 40705675 40705675) (L 7824008820896918 210231 7824008820896918 7824008820896918) (L 32664021683 12665897381908 32664021683 32664021683) (lf 94881)) (N (L 19499129481 62245541 19499129481 19499129481) (L 60386471 215423 60386471 60386471) (L 16792295924900 6203878945082404 16792295924900 16792295924900) (lf 8318658068973708)) (N (L 8139287 122479 8139287 8139287) (L 27554353 93238 27554353 27554353) (L 48590489 8175442357940272 48590489 48590489) (lf 61017)))))
set_option maxRecDepth 524288 in
private def p9108 : Prog := (q (q (packedGroup 6 0x8a866d089c23e0898699091c7120f0424309c81960e1423b14783a103ac51e0e3407313082b501bc10a03a806d010c1160b8814a051804201c4237122835508cc36a1cc422f13284ce0ea842e0e7406702a8399017c05e019801a1318411088c30214c82d9087c3fa0c9801e03e41e712284d2148854906fc03e061407b14c82f9013c04e070406f0c4872100bc02e1a7821e08c822e01b402f00b868608e822208d806f1ac869601e866900bc02e19a822608f86961ac824619c806e120402f00b81ae12384be1ac822a08f869615d866901bc26209a8696090868d003c4ae0e74007003800601b41b714981bd02dc1e6012407f06d813a02d403f10e8316052814600f801e01f42cb0f983e203e42b70ad82c90e3c4320fd42030808521085c6ce1b781da1b041b70f48485015c3d601541770d481b61bd416f05b849a14d8215059c51a10b838d035c166035408713c8085024c59a0d683ae05d809e024425b096847e09441771ce83ae0d6840a05d43db12d85210a0c2820b642cf0bb82cd04dc05204d43a310b874904dc2ee04d40d70a080d50e4c3920fc40bb0f683a1015c05602e4037034803603e449f12e84b61d1445701284550d5c49613e402b00a809902bc03e02b432b0b8816e14d828d0b2c03606c41bf0ca83560b2404b06e81be01284d5085c1c201282d9021c08608544830dc86ad11fc4be06c443f13a84f5105c49212784f5104c2060cb417313081b1024c43e05c408f023809200640d704280d5103c40e1054133040813106ac02206a4083020820d0f2c2f610443c7043819211f424f0d28705080c42e0fc41f71c9873e0d041e708081e501ec07a09341e707981f5080c4d206f41e7080862e0798649080c1ea08041f7190862607d8659080c202188404701181b901cc01e01c41fb13484a107bc3c607e84e619581ce07b848107ec3c6190864607581fa18f83ca18844e707281e207986520f28629120c3c619383ca18943cf01081b90f2c04213481c10f1c3c6197865607a86450f1c3c619681f219043c707881fe192424713a824613943b314085610a2c50e0a240cf03386060f28611033c3c60f3860901fc0ce01f80190e6c1260d98196061402700984ae0ec839904ec13a16a445706d868d114c07a02641c7155848105fc452115832d058c4d6071402b00a80320fc40a304680a202cc11a0618182048859101dc07602c40ff0588181038c0fe038411b056811a05f45131448289133c4ce1328419084c006084424f09387190bac20a1284133037813104bc05204b40e303887510b5c3660b541330ba813115dc07a0844557155859915ac57e15a41770d68175104c412103835e1cd432b161858215d85be0ca457b12e83990e9c3a610643bf04581490e8c3a20ef44171058145145c10e05243df14583dd155c3ae1ce832b16b834d0b5c16209e82d60ca832215584e5062c162062411f04a811d15cc35a0fa455f1cf848111dc27a05b438f0e38745047c11e00643ff10c83fd0b3c5260b3442b16c8429110c5ba162442b16584410e2c42a11b8389100c10e05f43fb0c185a5035c3e603543f30f883f10f0c3e20fe43bf11d83c10c9c1160c9418711e818505ec47a05e417f11e817d060c47a06042d70da82d5090c2420ef418b11e81890ffc14605280ee1c1434b11e8741029c2ee1cb40a302880a600643431538342149855d053c54e055834a15c84020ff814d159c26e06d86890b4c54e0b443eb05485790f7c3de03683e904ec58e159412f04e840204b42cf0d482cd0e2c3e20e2472f04087510b3c1b60b343f70f883f50b5c47a049816206242d30d1855d05bc2d210582d5053c14e05b472b11484560ca470f11e872910dc06a10d4707018805a006457f16e857d16bc43e1cb42970a586850d3c34e1c143f703d83f511fc47a16b442310883d611f45af0d8870d15ec72603f85aa05b858e15e458316b85811d4c4261c98132168856f16b856d1d3c52e14a84a11d2c3e211b83f50fbc3e20fd438b0e283ed1d1c3e20fb417702781751c8c43a05145b711e8366049817d15cc48216685ba15c85b61c845a710e85a51d0c15e02881791cfc59a1cec5ba16d473709e82d91ccc53204982fb09e82fa0b6472f1498356157472b0da81261c3472710984811c7c43a0c5871d142c3de10783ea14287091c8c40a05b471f064810e05145a7045814515dc5a615d44d714b84d5139c08208444d71358419131c16a059801900ec03a13181b1138c4e213984690efc71e06b848a12383bd1c7c00200181c212582111c6c4ea084471700e84c60e6444f00e84c60e743bf070800e08443bb0ef844e0ee471300e84c606b45c301181c10ebc5ba15c43ab0eb83aa106455315585521284593057801910dc436052450b167850716c8591102c40a1574467142849614143270c1843a052414f157857616985c1050c14e10481410c8c32611983211c3c16205f470b10784811c1c10605b47030348289) (packedGroup 6 0x73838207b400b001819e0e0801200780060dd80360f8843a0018032003801607b800a00a815e059818211b853e0fb822a0e2813e07540070008012009803a01085e601485ee0d7835a02786620018675010c5c615c85c900ec5fe009803200783e210b85e60bb8039009c02600480320d7822e01081e1009c032007800200985fe17b85fa0b9810606f403b18c8455005c16a0058075001c00602b403300083160de837e0db8302151854200e80320128726166857e04085e9012c352174403b0d680331a8863618e86ba076804a1a4402b0f380b5003c43200e805d002c00e0028031003c02a077400b11b872a05f828a081800a026800e12d803d00ec03a01c81720fc800a0a2872900cc43211b872a00c83c203c8702105800d00cc06e0e5803200f406f026800e12e803d017c43200e822a0f0872a03c81861c0404310c823a03581160e0828e0138532116805e0104057011804e14c8446116845e15282e20cb81d204b40470a1816d00bc0f610c851e0b1802e0b040370c280f6147802603a82c60b083760e0803605f403f094825e08284f500dc20a0c7827e147842e0ac81a2069824a0e883c201982121d384da152402f0ac8245007c61e00b8092007402f173801e00f861e1078046039850a07282ae0a780e200b805606683161a9868600d867d015c1c6176402f187801e01181ca038803e00b85e5011c5fa00fc01e004861e1c2859a0eb8152107803e0d385fd00fc30e167850609e835e0f2847614c8322052807a06d812a070849606b820607a402301c8022050402f0c5843a066805a08785320fe801600280d2047805607040130048601007c00217b4013000814e17b400f07e825d000c00200b801e003810e064843a00485fe0dc8565007c0c2000401311e80460838049003c5ce000802e01b82da064810e003817a056824d003c47a043843a0648316016871e0b6801e0b281620d283fe0b680be03180ca02a810e0648316063871e007843a0f1847a03e803e004808611c800e10e83da11f807e14b813a152407f020848e07c807d004c43a126852a004408702f80c6032801e0b2808a00380ce02882560218469028c01e09681aa09a400f0ee844e003815d022c3da11f84e2020852e0b3408312884a601f406f064810e01b824e0b6407f031815d00bc2b6000c02e00085fa1798726168856e037808900bc02e173407708181b1013c53201382e100bc00200b84261c985a215b807608f85fe04c85f901dc02e000807e1c985a215b842600085fe04c81f617d402f020836208f80fe00b8076176408300085d60cc85dd01fc1960d9830204640671c58215004c3e6004405714b81e5000c00201585e617c84260c3806609b85cd015c00217985f210987260c3859a15f8066173805604085fd015c726166873a110859e0d9812608c82221808276055854e0d182d20c685620ec840609984fe186842a01f80560ed861602e860d019c20209085fe0d88262180402f01181ba0488189000c00200b85fe17385e6109813500bc21a0b58336180400300081960c385fe01980fe0d880b200b807711985e21408175019c3360c385de00bc2ee00b4003065821a07f870e0bd8366028839a0198126020800201d85320b885c208d8225098c55e0d0404f0f8842e01340230088171047c11e0b7425713b855908fc1961c3423b0bf819a09c822f0d78385084c552084421715e825d084c2ea0cb418310c8181079c49a079402f086802d035c0ee03540270c4843a14780f608e8296050840e009418303c8181009c026152410709d8105052c2120af41130818259016c1120168149084c3de0ae404f10684d601341e30c1811614c807a0784013004810a0e9420f118817907ec452095412f08281f9022c2f204b407f022807d04dc13615a8101080c19609c81ff0d982f60e141f301a84dd07ac1a204741b712c81b503fc19603f41e30a0821d077c25e094849e10f411b1c3811906bc21206b41bf077829206f82a20aa868201c86a9077c6a6098829a0a7867e01c86b506fc6a60a9867906cc322144832d061c49206c411b046812606182fa08f85c1018c19a0188141030c19204381be10040770308075073c07207341d708b84dd074c4ae12a8745015c05610841cf00e84c208041cb0aa82a614241b71308549059c46e059410704181b501fc3d201f418311b8391057c182057821607581de1b5418306081ea07881f21ba41831b086be07f86c9057c1ca07481cd020c082060815e08342fb049832903fc36202a80fd0b6c31610e8192145418f063810e10d429714784320a5413b111844a133405704e80550b3c4ce15241cf07386fd0adc10e064836606f85b5024c0921c2429703d83c10a3c2fe0ef423b03d823909ac26a1be86ee07286d909ac26a1b481d61b1426b07381e21b9410304082cd098c2961a9423f126853a0a382d907ac6f207a86e104dc10204d40b301181ba00080b108ac4321d142270898666)) (q (packedGroup 2 0x3d801a0238111002c012007800a001827200c83860cf85e60fa85ed002c00609c803210b80360188142051805a002806a042808e01983c2146802200f400b0018272025803210e80620508146096810a0818705001c002001819e10e8032004801e00d800a045835e01180560138446) (q (packedGroup 1 0x28006066800f15c85e5002c012001827200c83860d7800e00280da0cf85e60fa80a617a400f004800a007800609c803210e805a03c80ee) (packedGroup 0 0x85ee001833a17e801e003830a086802d001c5f200085ee))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9108 : (runProg 5 (evenMask 217) (s9108,get4 s9108 0) p9108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h30 h56 h62 h64 h78 h84 h87 h124 h127 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 21 1 [20,23,17] (by decide)
  have Xab:=zu 24 1 [26,28,8] (by decide)
  have Xac:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xad:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xae:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xaf:=zu 25 0 [24,27,29] (by decide)
  have Xag:=zu 21 0 [20,17,29] (by decide)
  have Xah:=zu 22 0 [20,30,6] (by decide)
  have Xai:=zu 25 0 [27,29,17] (by decide)
  have Xaj:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xak:=zu 21 0 [23,29,53] (by decide)
  have Xal:=zu 25 1 [24,17,9] (by decide)
  have Xam:=zu 27 0 [25,19,11] (by decide)
  have Xan:=zu 21 1 [20,23,53] (by decide)
  have Xao:=zu 24 1 [26,28,56] (by decide)
  have Xap:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xaq:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xar:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xas:=zu 25 0 [24,29,17] (by decide)
  have Xat:=zu 21 0 [20,29,5] (by decide)
  have Xau:=zu 22 0 [20,6,54] (by decide)
  have Xav:=zu 25 0 [27,29,9] (by decide)
  have Xaw:=zu 27 0 [26,25,19] (by decide)
  have Xax:=zu 21 0 [17,29,5] (by decide)
  have Xay:=zs 24 (by decide)
  have Xaz:=zu 25 1 [17,9,57] (by decide)
  have XaA:=zu 21 1 [20,17,5] (by decide)
  have XaB:=zl 24 1 [25,26,16,8,56] (by decide)
  have XaC:=zl 26 0 [27,24,30,10,58] (by decide)
  have XaD:=zs 21 (by decide)
  have XaE:=zl 21 1 [20,23,29,5,53] (by decide)
  have XaF:=zu 25 0 [24,29,9] (by decide)
  have XaG:=zl 26 1 [27,24,30,10,58] (by decide)
  have XaH:=zu 21 0 [20,29,53] (by decide)
  have XaI:=zu 25 0 [27,29,57] (by decide)
  have XaJ:=zu 27 0 [26,25,11] (by decide)
  have XaK:=zu 21 0 [17,29,53] (by decide)
  have XaL:=zu 24 1 [25,26,28] (by decide)
  have XaM:=zl 25 1 [24,27,29,17,9] (by decide)
  have XaN:=zu 27 1 [26,25,59] (by decide)
  have XaO:=zl 20 1 [21,22,16,28,4] (by decide)
  have XaP:=zu 21 1 [20,5,53] (by decide)
  have XaQ:=zl 24 1 [25,28,16,8,56] (by decide)
  have XaR:=zl 26 0 [27,30,18,10,58] (by decide)
  have XaS:=zu 21 0 [20,23,29] (by decide)
  have XaT:=zl 21 1 [23,17,29,5,53] (by decide)
  have XaU:=zu 25 0 [24,29,57] (by decide)
  have XaV:=zl 26 1 [27,24,18,10,58] (by decide)
  have XaW:=zu 21 0 [23,29,5] (by decide)
  have XaX:=zu 23 0 [22,19,7] (by decide)
  have XaY:=zu 25 0 [29,17,57] (by decide)
  have XaZ:=zu 27 0 [26,19,11] (by decide)
  have Xba:=zu 21 0 [29,5,53] (by decide)
  have Xbb:=zu 24 1 [25,28,56] (by decide)
  have Xbc:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xbf:=zu 19 0 [23,3,51] (by decide)
  have Xbh:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xbj:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xbk:=zu 7 1 [6,5,23] (by decide)
  have Xbl:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xbo:=zu 3 0 [7,11,19] (by decide)
  have Xbp:=zu 5 1 [7,1,21] (by decide)
  have Xbr:=zu 19 0 [18,17,51] (by decide)
  have Xbu:=zu 3 1 [1,7,11] (by decide)
  have Xbw:=zu 6 1 [7,4,14] (by decide)
  have Xbx:=zu 17 1 [21,25,1] (by decide)
  have Xby:=zu 9 0 [11,13,41] (by decide)
  have Xbz:=zu 19 0 [17,23,27] (by decide)
  have XbB:=zl 11 0 [10,9,15,27,43] (by decide)
  have XbC:=zl 3 1 [2,1,7,19,35] (by decide)
  have XbD:=zl 14 0 [15,12,6,30,46] (by decide)
  have XbE:=zl 6 1 [7,4,2,22,38] (by decide)
  have XbF:=zl 17 1 [16,19,25,1,49] (by decide)
  have XbG:=zu 9 1 [11,1,41] (by decide)
  have XbH:=zu 19 0 [17,27,51] (by decide)
  have XbK:=zu 20 1 [21,28,4] (by decide)
  have XbM:=zl 11 1 [10,9,15,27,43] (by decide)
  have XbO:=zl 14 1 [15,10,6,30,46] (by decide)
  have XbP:=zu 7 1 [6,3,23] (by decide)
  have XbQ:=zl 18 1 [16,22,26,2,50] (by decide)
  have XbT:=zu 3 0 [7,11,35] (by decide)
  have XbU:=zu 5 1 [7,21,37] (by decide)
  have XbV:=zl 8 1 [9,10,12,24,40] (by decide)
  have XbW:=zu 19 0 [18,23,27] (by decide)
  have XbZ:=zu 3 1 [1,11,35] (by decide)
  have Xcb:=zu 6 1 [7,2,14] (by decide)
  have Xcc:=zu 17 1 [21,25,49] (by decide)
  have Xcd:=zu 9 0 [13,25,41] (by decide)
  have Xce:=zu 19 0 [17,23,3] (by decide)
  have Xcg:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xci:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xcj:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xck:=zu 18 0 [19,22,26] (by decide)
  have Xcl:=zu 9 1 [11,25,41] (by decide)
  have Xcm:=zu 19 0 [17,3,51] (by decide)
  have Xcp:=zu 20 1 [21,28,52] (by decide)
  have Xcr:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xcs:=zu 5 0 [7,13,37] (by decide)
  have Xct:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xcu:=zu 7 1 [6,3,39] (by decide)
  have Xcv:=zu 19 0 [18,17,23] (by decide)
  have Xcw:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xcy:=zu 3 1 [2,7,11] (by decide)
  have XcA:=zl 5 1 [4,7,1,13,37] (by decide)
  have XcB:=zs 9 (by decide)
  have XcC:=zu 19 0 [18,23,51] (by decide)
  have XcF:=zu 3 1 [7,11,35] (by decide)
  have XcH:=zu 6 1 [7,14,38] (by decide)
  have XcI:=zl 17 1 [16,19,21,25,1] (by decide)
  have XcJ:=zu 9 1 [8,11,25] (by decide)
  have XcK:=zu 19 0 [17,23,51] (by decide)
  have XcM:=zl 11 0 [9,15,3,27,43] (by decide)
  have XcO:=zl 14 1 [15,12,10,6,46] (by decide)
  have XcP:=zl 7 0 [6,3,15,23,39] (by decide)
  have XcQ:=zl 18 1 [19,16,22,26,2] (by decide)
  have XcR:=zl 9 1 [8,13,1,25,41] (by decide)
  have XcS:=zu 19 0 [23,27,3] (by decide)
  have XcW:=zl 11 1 [9,15,3,27,43] (by decide)
  have XcX:=zu 5 1 [4,7,21] (by decide)
  have XcY:=zu 15 1 [14,11,7] (by decide)
  have Xda:=zu 19 0 [18,17,27] (by decide)
  have Xdd:=zu 3 1 [2,11,35] (by decide)
  have Xdf:=zu 6 0 [7,14,22] (by decide)
  have Xdg:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xdh:=zu 9 0 [11,13,25] (by decide)
  have Xdi:=zu 19 0 [18,27,51] (by decide)
  have Xdk:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xdl:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xdm:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xdn:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xdo:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xdp:=zu 9 1 [8,11,41] (by decide)
  have Xdq:=zu 19 0 [17,27,3] (by decide)
  have Xdt:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xdu:=zu 7 1 [6,5,3] (by decide)
  have Xdv:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xdx:=zu 19 0 [23,27,51] (by decide)
  have Xdz:=zu 54 0 [62,38,22] (by decide)
  have XdA:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XdB:=zu 30 0 [28,26,62] (by decide)
  have XdC:=zl 47 0 [46,45,43,63,15] (by decide)
  have XdE:=zl 38 1 [39,36,34,46,54] (by decide)
  have XdH:=zu 27 1 [25,11,59] (by decide)
  have XdJ:=zu 30 0 [26,22,62] (by decide)
  have XdL:=zu 33 1 [37,41,1] (by decide)
  have XdN:=zu 39 0 [37,47,7] (by decide)
  have XdP:=zl 28 1 [29,30,24,20,12] (by decide)
  have XdR:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XdW:=zu 29 0 [28,25,13] (by decide)
  have XdX:=zl 45 1 [47,41,37,61,13] (by decide)
  have XdZ:=zu 35 1 [33,51,3] (by decide)
  have Xeb:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xed:=zl 54 1 [55,52,62,38,22] (by decide)
  have Xee:=zu 27 1 [26,11,59] (by decide)
  have Xeg:=zu 30 0 [28,22,62] (by decide)
  have Xeh:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xej:=zu 39 0 [38,37,47] (by decide)
  have Xel:=zs 57 (by decide)
  have Xen:=zu 30 0 [26,14,62] (by decide)
  have Xep:=zu 33 1 [41,49,1] (by decide)
  have Xer:=zu 39 0 [35,47,7] (by decide)
  have Xet:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xew:=zl 34 1 [35,32,38,50,2] (by decide)
  have XeA:=zu 29 0 [28,21,13] (by decide)
  have XeD:=zs 36 (by decide)
  have XeE:=zl 53 1 [52,55,49,61,37] (by decide)
  have XeF:=zl 41 1 [40,43,45,57,9] (by decide)
  have XeH:=zl 54 1 [55,50,62,38,22] (by decide)
  have XeJ:=zu 30 0 [28,14,62] (by decide)
  have XeL:=zu 33 1 [35,37,41] (by decide)
  have XeN:=zu 39 0 [38,35,47] (by decide)
  have XeO:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XeP:=zu 57 1 [59,49,41] (by decide)
  have XeR:=zu 30 0 [22,14,62] (by decide)
  have XeT:=zl 33 1 [32,35,37,49,1] (by decide)
  have XeU:=zu 51 1 [50,59,35] (by decide)
  have XeV:=zu 39 1 [38,37,35] (by decide)
  have XeX:=zl 28 1 [29,30,24,12,60] (by decide)
  have XeY:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XeZ:=zu 30 1 [28,26,14] (by decide)
  have Xfb:=zu 35 1 [34,33,51] (by decide)
  have Xfd:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xff:=zu 29 0 [25,21,13] (by decide)
  have Xfi:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xfj:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xfk:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xfo:=zu 30 0 [26,22,14] (by decide)
  have Xfq:=zu 33 1 [37,41,49] (by decide)
  have Xfs:=zu 39 0 [37,35,47] (by decide)
  have Xfu:=zu 57 1 [59,41,25] (by decide)
  have Xfv:=zu 28 1 [24,20,12] (by decide)
  have Xfy:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xfz:=zl 51 1 [50,49,55,35,19] (by decide)
  have XfC:=zl 28 1 [29,30,20,12,60] (by decide)
  have XfF:=zu 35 1 [33,43,51] (by decide)
  have XfH:=zl 41 1 [40,43,45,33,57] (by decide)
  have XfJ:=zs 30 (by decide)
  have XfK:=zl 47 0 [46,45,43,39,15] (by decide)
  have XfM:=zl 37 1 [39,33,45,53,5] (by decide)
  have XfN:=zs 54 (by decide)
  have XfP:=zu 12 0 [13,14,44] (by decide)
  have XfQ:=zu 15 1 [14,11,31] (by decide)
  have XfR:=zl 26 1 [27,24,30,18,10] (by decide)
  have XfS:=zu 23 1 [21,31,7] (by decide)
  have XfT:=zu 12 0 [13,28,44] (by decide)
  have XfU:=zu 15 1 [14,7,31] (by decide)
  have XfV:=zl 26 1 [27,24,30,18,58] (by decide)
  have XfW:=zu 27 1 [26,25,31] (by decide)
  have XfX:=zu 15 1 [11,7,31] (by decide)
  have XfY:=zu 22 0 [18,30,6] (by decide)
  have XfZ:=zc 6 (by decide)
  have Xga:=zc 11 (by decide)
  have Xgb:=zu 11 1 [10,9,15] (by decide)
  have Xgc:=zu 27 1 [26,31,11] (by decide)
  have Xgd:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xgf:=zu 21 1 [23,17,53] (by decide)
  have Xgg:=zu 35 1 [33,39,3] (by decide)
  have Xgi:=zs 25 (by decide)
  have Xgj:=zs 39 (by decide)
  have Xgk:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xgl:=zu 28 0 [29,24,20] (by decide)
  have Xgm:=zs 43 (by decide)
  have Xgo:=zu 22 0 [23,30,6] (by decide)
  have Xgq:=zl 51 0 [50,55,59,35,19] (by decide)
  have Xgr:=zu 25 0 [29,9,57] (by decide)
  have Xgs:=zu 39 1 [38,35,47] (by decide)
  have Xgt:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xgu:=zu 29 0 [28,31,25] (by decide)
  have Xgv:=zu 23 0 [22,21,31] (by decide)
  have Xgw:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xgy:=zl 39 1 [38,37,35,47,7] (by decide)
  have Xgz:=zu 55 1 [53,39,23] (by decide)
  have XgA:=zu 30 0 [31,28,22] (by decide)
  have XgB:=zu 21 0 [23,17,5] (by decide)
  have XgE:=zl 37 1 [36,39,45,53,5] (by decide)
  have XgF:=zu 53 1 [52,55,21] (by decide)
  have XgG:=zu 26 1 [24,30,18] (by decide)
  have XgH:=zl 57 0 [56,59,61,49,25] (by decide)
  have XgI:=zu 27 0 [31,19,11] (by decide)
  have XgJ:=zl 30 1 [31,28,26,22,14] (by decide)
  have XgK:=zu 35 1 [39,43,51] (by decide)
  have XgL:=zu 25 0 [24,27,57] (by decide)
  have XgM:=zu 54 0 [52,62,22] (by decide)
  have XgN:=zu 28 0 [29,20,60] (by decide)
  have XgO:=zu 33 0 [35,37,49] (by decide)
  have XgQ:=zu 22 0 [20,18,6] (by decide)
  have XgR:=zs 37 (by decide)
  have XgS:=zu 25 1 [24,27,57] (by decide)
  have XgT:=zu 39 1 [38,55,7] (by decide)
  have XgU:=zu 55 1 [54,53,23] (by decide)
  have XgW:=zl 33 1 [32,35,37,41,1] (by decide)
  have XgX:=zu 23 0 [22,31,7] (by decide)
  have XgY:=zu 37 1 [36,53,5] (by decide)
  have Xha:=zu 26 0 [27,24,58] (by decide)
  have Xhb:=zs 40 (by decide)
  have Xhc:=zu 55 1 [63,39,23] (by decide)
  have Xhd:=zu 30 0 [31,26,14] (by decide)
  have Xhf:=zu 21 0 [23,5,53] (by decide)
  have Xhg:=zu 35 0 [33,39,3] (by decide)
  have Xhh:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xhi:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xhj:=zu 53 1 [55,49,37] (by decide)
  have Xhk:=zu 26 1 [30,18,10] (by decide)
  have Xhl:=zu 57 1 [56,59,61] (by decide)
  have Xhm:=zu 27 1 [26,25,11] (by decide)
  have Xho:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xhq:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xhs:=zu 25 0 [24,9,57] (by decide)
  have Xht:=zu 39 0 [37,35,7] (by decide)
  have Xhu:=zu 28 1 [30,20,60] (by decide)
  have Xhv:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xhx:=zu 37 0 [39,33,53] (by decide)
  have Xhy:=zu 51 1 [55,59,35] (by decide)
  have Xhz:=zu 25 1 [27,17,9] (by decide)
  have XhA:=zu 39 1 [37,47,55] (by decide)
  have XhB:=zu 55 1 [54,63,39] (by decide)
  have XhC:=zu 21 0 [20,23,5] (by decide)
  have XhD:=zs 34 (by decide)
  have XhE:=zs 49 (by decide)
  have XhF:=zu 23 0 [19,31,7] (by decide)
  have XhG:=zu 37 1 [39,53,5] (by decide)
  have XhH:=zl 52 1 [53,54,60,36,20] (by decide)
  have XhI:=zl 26 0 [27,24,30,18,58] (by decide)
  have XhL:=zu 30 0 [31,14,62] (by decide)
  have XhM:=zs 45 (by decide)
  have XhN:=zl 35 0 [34,33,39,43,3] (by decide)
  have XhO:=zu 24 1 [25,28,8] (by decide)
  have XhP:=zl 38 0 [36,34,46,54,6] (by decide)
  have XhQ:=zu 53 1 [55,37,21] (by decide)
  have XhS:=zu 57 1 [56,61,25] (by decide)
  have XhT:=zl 27 1 [26,25,31,19,11] (by decide)
  have XhV:=zu 31 0 [29,27,23] (by decide)
  have XhW:=zs 47 (by decide)
  have XhX:=zu 22 0 [23,20,54] (by decide)
  have XhY:=zs 51 (by decide)
  have XhZ:=zu 25 0 [27,17,9] (by decide)
  have Xia:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xic:=zu 33 1 [35,37,49] (by decide)
  have Xid:=zl 22 0 [23,20,18,30,6] (by decide)
  have Xie:=zu 37 0 [33,53,5] (by decide)
  have Xig:=zu 39 1 [35,47,7] (by decide)
  have Xih:=zu 55 1 [53,51,39] (by decide)
  have Xii:=zl 29 0 [28,25,21,13,61] (by decide)
  have Xil:=zl 23 1 [22,21,19,31,55] (by decide)
  have Xim:=zu 37 1 [45,53,5] (by decide)
  have Xin:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xio:=zu 26 1 [27,24,18] (by decide)
  have Xip:=zu 41 0 [45,33,9] (by decide)
  have Xir:=zu 30 0 [28,22,14] (by decide)
  have Xit:=zu 35 1 [34,33,3] (by decide)
  have Xiu:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xiv:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xiw:=zu 53 1 [61,37,21] (by decide)
  have Xiy:=zu 27 0 [25,31,19] (by decide)
  have XiA:=zu 21 1 [23,5,53] (by decide)
  have XiC:=zu 39 0 [38,37,35] (by decide)
  have XiD:=zl 53 1 [52,49,61,37,21] (by decide)
  have XiE:=zu 28 0 [29,24,12] (by decide)
  have XiG:=zl 47 0 [46,43,39,63,15] (by decide)
  have XiH:=zu 22 0 [23,30,54] (by decide)
  have XiJ:=zl 51 0 [49,55,59,35,19] (by decide)
  have XiK:=zu 25 0 [17,9,57] (by decide)
  have XiL:=zu 39 1 [38,35,55] (by decide)
  have XiM:=zu 55 1 [54,53,51] (by decide)
  have XiN:=zu 29 0 [28,31,21] (by decide)
  have XiP:=zl 20 1 [21,22,16,28,52] (by decide)
  have XiQ:=zu 23 0 [22,21,7] (by decide)
  have XiR:=zu 37 1 [36,39,5] (by decide)
  have XiS:=zs 26 (by decide)
  have XiT:=zl 39 1 [38,37,47,55,7] (by decide)
  have XiU:=zu 55 1 [51,63,39] (by decide)
  have XiV:=zu 30 0 [31,28,14] (by decide)
  have XiX:=zu 21 0 [23,17,53] (by decide)
  have XiZ:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xja:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xjb:=zu 53 1 [52,61,37] (by decide)
  have Xjc:=zu 26 1 [24,30,10] (by decide)
  have Xjd:=zu 41 1 [45,57,9] (by decide)
  have Xje:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xjf:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xjg:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xji:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xjj:=zu 35 1 [39,51,3] (by decide)
  have Xjk:=zu 39 0 [38,35,7] (by decide)
  have Xjl:=zu 54 0 [50,62,38] (by decide)
  have Xjm:=zu 28 1 [30,24,20] (by decide)
  have Xjn:=zu 33 0 [35,41,1] (by decide)
  have Xjp:=zu 22 0 [20,18,54] (by decide)
  have Xjq:=zu 37 0 [36,33,53] (by decide)
  have Xjr:=zu 51 1 [49,55,59] (by decide)
  have Xjs:=zu 39 1 [37,35,47] (by decide)
  have Xjt:=zu 55 1 [54,51,63] (by decide)
  have Xju:=zu 29 0 [31,25,21] (by decide)
  have Xjx:=zu 23 0 [21,19,31] (by decide)
  have Xjy:=zu 37 1 [39,33,53] (by decide)
  have XjA:=zu 26 0 [27,30,18] (by decide)
  have XjB:=zl 55 1 [54,53,51,39,23] (by decide)
  have XjC:=zu 30 0 [31,26,62] (by decide)
  have XjE:=zu 35 0 [33,51,3] (by decide)
  have XjF:=zl 38 0 [39,36,34,46,6] (by decide)
  have XjG:=zu 53 1 [55,49,21] (by decide)
  have XjH:=zu 26 1 [30,18,58] (by decide)
  have XjI:=zu 57 1 [56,59,41] (by decide)
  have XjK:=zl 30 1 [28,26,22,14,62] (by decide)
  have XjM:=zu 22 0 [23,20,18] (by decide)
  have XjN:=zl 35 1 [34,33,43,51,3] (by decide)
  have XjP:=zu 54 1 [55,52,38] (by decide)
  have XjQ:=zl 33 0 [32,35,41,49,1] (by decide)
  have XjS:=zu 22 0 [18,30,54] (by decide)
  have XjT:=zu 37 0 [39,33,5] (by decide)
  have XjU:=zu 25 1 [27,17,57] (by decide)
  have XjV:=zu 39 1 [37,47,7] (by decide)
  have XjW:=zu 55 1 [54,63,23] (by decide)
  have XjX:=zl 29 0 [28,31,25,21,13] (by decide)
  have Xka:=zl 23 0 [21,19,31,7,55] (by decide)
  have Xkb:=zu 37 1 [33,45,53] (by decide)
  have Xkc:=zs 53 (by decide)
  have Xke:=zu 30 0 [28,26,22] (by decide)
  have Xkg:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xkh:=zu 38 1 [39,54,6] (by decide)
  have Xki:=zu 53 1 [49,61,37] (by decide)
  have Xkj:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xkk:=zu 57 1 [59,61,49] (by decide)
  have Xkl:=zs 28 (by decide)
  have Xkn:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xko:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xkp:=zu 22 0 [23,18,30] (by decide)
  have Xkr:=zu 51 0 [50,35,19] (by decide)
  have Xks:=zu 25 0 [27,9,57] (by decide)
  have Xkt:=zu 39 1 [38,37,47] (by decide)
  have Xku:=zl 54 1 [55,52,50,38,22] (by decide)
  have Xkw:=zu 33 1 [35,37,1] (by decide)
  have Xkx:=zl 22 0 [23,18,30,6,54] (by decide)
  have Xky:=zu 37 0 [45,53,5] (by decide)
  have XkA:=zu 39 1 [35,55,7] (by decide)
  have XkB:=zu 55 1 [53,51,23] (by decide)
  have XkC:=zl 29 0 [31,25,21,13,61] (by decide)
  have XkG:=zl 23 1 [22,21,31,7,55] (by decide)
  have XkH:=zl 37 1 [36,39,33,45,53] (by decide)
  have XkI:=zl 53 0 [52,49,61,37,21] (by decide)
  have XkJ:=zu 26 1 [27,30,18] (by decide)
  have XkK:=zu 41 0 [33,57,9] (by decide)
  have XkM:=zu 21 1 [20,17,53] (by decide)
  have XkN:=zu 35 1 [34,39,51] (by decide)
  have XkO:=zs 50 (by decide)
  have XkP:=zl 38 1 [39,36,46,54,6] (by decide)
  have XkR:=zu 57 1 [59,49,25] (by decide)
  have XkS:=zu 27 0 [25,31,11] (by decide)
  have XkV:=zu 21 1 [17,5,53] (by decide)
  have XkW:=zu 35 1 [33,43,3] (by decide)
  have XkX:=zl 50 0 [51,54,58,34,18] (by decide)
  have XkY:=zu 25 0 [24,27,17] (by decide)
  have XkZ:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xla:=zu 28 0 [29,24,60] (by decide)
  have Xlc:=zs 33 (by decide)
  have Xld:=zu 47 1 [39,63,15] (by decide)
  have Xle:=zu 22 0 [23,6,54] (by decide)
  have Xlg:=zu 51 1 [50,55,59] (by decide)
  have Xlh:=zu 25 1 [24,27,17] (by decide)
  have Xli:=zu 39 1 [38,35,7] (by decide)
  have Xlj:=zu 55 1 [54,53,63] (by decide)
  have Xlk:=zu 29 0 [28,31,13] (by decide)
  have Xln:=zu 23 0 [22,19,31] (by decide)
  have Xlo:=zu 37 1 [36,33,53] (by decide)
  have Xlp:=zu 26 0 [27,24,30] (by decide)
  have Xlq:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xlr:=zu 55 1 [51,63,23] (by decide)
  have Xls:=zu 30 0 [31,28,62] (by decide)
  have Xlu:=zs 35 (by decide)
  have Xlw:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xlx:=zu 53 1 [52,61,21] (by decide)
  have Xly:=zu 26 1 [24,30,58] (by decide)
  have Xlz:=zu 41 1 [33,57,9] (by decide)
  have XlA:=zl 57 0 [56,61,49,41,25] (by decide)
  have XlB:=zl 27 0 [26,25,31,19,59] (by decide)
  have XlD:=zl 30 1 [31,28,26,14,62] (by decide)
  have XlF:=zl 35 1 [34,33,39,43,51] (by decide)
  have XlG:=zu 39 0 [38,47,7] (by decide)
  have XlH:=zu 54 0 [50,62,22] (by decide)
  have XlI:=zu 28 1 [30,24,60] (by decide)
  have XlK:=zu 33 0 [37,41,49] (by decide)
  have XlM:=zu 37 0 [36,33,5] (by decide)
  have XlN:=zu 51 1 [49,55,35] (by decide)
  have XlO:=zu 25 1 [24,17,57] (by decide)
  have XlP:=zu 39 1 [37,35,55] (by decide)
  have XlQ:=zu 55 1 [54,51,39] (by decide)
  have XlR:=zu 29 0 [31,25,13] (by decide)
  have XlS:=zu 21 0 [20,23,17] (by decide)
  have XlU:=zu 23 0 [21,19,7] (by decide)
  have XlV:=zu 37 1 [39,33,5] (by decide)
  have XlW:=zu 26 0 [24,30,18] (by decide)
  have XlX:=zs 56 (by decide)
  have XlY:=zu 30 0 [31,22,14] (by decide)
  have XlZ:=zu 35 0 [39,43,51] (by decide)
  have Xma:=zu 24 1 [25,26,8] (by decide)
  have Xmb:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xmc:=zu 53 1 [55,61,37] (by decide)
  have Xmd:=zu 57 1 [56,59,25] (by decide)
  have Xmf:=zu 31 0 [30,29,27] (by decide)
  have Xmg:=zu 22 0 [23,20,30] (by decide)
  have Xmh:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xmi:=zu 54 1 [55,50,38] (by decide)
  have Xmj:=zu 28 1 [24,20,60] (by decide)
  have Xmk:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xml:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xmm:=zu 22 0 [18,6,54] (by decide)
  have Xmn:=zu 37 0 [39,53,5] (by decide)
  have Xmo:=zs 52 (by decide)
  have Xmp:=zu 25 1 [27,9,57] (by decide)
  have Xmq:=zu 39 1 [37,55,7] (by decide)
  have Xmr:=zu 55 1 [54,39,23] (by decide)
  have Xms:=zl 29 0 [28,31,25,21,61] (by decide)
  have Xmt:=zu 21 0 [20,17,5] (by decide)
  have Xmw:=zu 23 1 [21,7,55] (by decide)
  have Xmx:=zu 37 1 [33,45,5] (by decide)
  have Xmy:=zl 53 0 [52,55,49,61,37] (by decide)
  have Xmz:=zs 41 (by decide)
  have XmB:=zu 30 0 [28,26,14] (by decide)
  have XmD:=zu 21 1 [20,23,5] (by decide)
  have XmE:=zl 35 0 [33,39,43,51,3] (by decide)
  have XmG:=zu 38 1 [36,34,6] (by decide)
  have XmH:=zu 53 1 [49,61,21] (by decide)
  have XmI:=zs 27 (by decide)
  have XmJ:=zu 57 1 [59,61,41] (by decide)
  have XmK:=zu 28 0 [29,30,24] (by decide)
  have XmM:=zu 22 0 [23,18,6] (by decide)
  have XmO:=zl 51 0 [50,49,55,59,19] (by decide)
  have XmP:=zu 25 0 [29,17,9] (by decide)
  have XmQ:=zu 39 1 [38,37,55] (by decide)
  have XmS:=zu 33 1 [35,41,49] (by decide)
  have XmU:=zs 23 (by decide)
  have XmV:=zl 37 0 [36,39,33,45,53] (by decide)
  have XmX:=zu 39 1 [47,55,7] (by decide)
  have XmY:=zu 55 1 [53,63,39] (by decide)
  have Xna:=zu 21 0 [20,5,53] (by decide)
  have Xnd:=zl 23 1 [22,19,31,7,55] (by decide)
  have Xne:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xnf:=zl 53 0 [55,49,61,37,21] (by decide)
  have Xng:=zu 26 1 [27,18,10] (by decide)
  have Xnh:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xni:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xnk:=zu 35 1 [34,51,3] (by decide)
  have Xnm:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xnn:=zu 27 0 [26,31,19] (by decide)
  have Xns:=zu 25 0 [24,27,9] (by decide)
  have Xnt:=zu 39 0 [38,37,7] (by decide)
  have Xnu:=zu 28 0 [29,20,12] (by decide)
  have Xnw:=zu 33 0 [35,37,41] (by decide)
  have Xnx:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xny:=zu 22 0 [20,18,30] (by decide)
  have Xnz:=zl 36 1 [37,38,32,52,4] (by decide)
  have XnA:=zu 51 1 [50,55,35] (by decide)
  have XnB:=zu 25 1 [24,27,9] (by decide)
  have XnC:=zu 39 1 [38,47,7] (by decide)
  have XnD:=zu 55 1 [54,53,39] (by decide)
  have XnF:=zl 20 1 [21,16,28,4,52] (by decide)
  have XnG:=zl 33 1 [32,35,37,41,49] (by decide)
  have XnI:=zu 37 1 [36,33,5] (by decide)
  have XnJ:=zu 26 0 [27,24,18] (by decide)
  have XnK:=zl 39 1 [37,35,47,55,7] (by decide)
  have XnL:=zu 55 1 [51,39,23] (by decide)
  have XnM:=zu 30 0 [31,26,22] (by decide)
  have XnN:=zu 35 0 [33,39,51] (by decide)
  have XnO:=zl 24 0 [25,26,16,8,56] (by decide)
  have XnP:=zu 38 0 [39,54,6] (by decide)
  have XnQ:=zu 53 1 [52,37,21] (by decide)
  have XnR:=zu 26 1 [24,18,58] (by decide)
  have XnS:=zl 57 0 [59,61,49,41,25] (by decide)
  have XnT:=zl 27 0 [26,25,31,11,59] (by decide)
  have XnV:=zl 30 1 [31,28,22,14,62] (by decide)
  have XnX:=zl 21 1 [20,17,29,5,53] (by decide)
  have XnY:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xoa:=zu 54 0 [50,38,22] (by decide)
  have Xob:=zu 28 1 [30,20,12] (by decide)
  have Xod:=zu 33 0 [37,41,1] (by decide)
  have Xof:=zu 22 0 [20,30,54] (by decide)
  have Xog:=zu 37 0 [36,53,5] (by decide)
  have Xoh:=zu 51 1 [49,59,35] (by decide)
  have Xoi:=zu 25 1 [24,9,57] (by decide)
  have Xoj:=zu 39 1 [37,35,7] (by decide)
  have Xok:=zu 55 1 [54,51,23] (by decide)
  have Xol:=zu 29 0 [31,21,13] (by decide)
  have Xom:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xon:=zu 23 0 [21,31,7] (by decide)
  have Xoo:=zu 37 1 [39,45,5] (by decide)
  have Xop:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xos:=zu 30 0 [31,22,62] (by decide)
  have Xot:=zu 21 0 [17,5,53] (by decide)
  have Xou:=zu 35 0 [39,51,3] (by decide)
  have Xov:=zu 24 1 [25,26,56] (by decide)
  have Xow:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xox:=zu 53 1 [55,61,21] (by decide)
  have Xoy:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xoz:=zu 57 1 [56,61,41] (by decide)
  have XoB:=zu 31 0 [30,29,23] (by decide)
  have XoC:=zu 22 0 [23,20,6] (by decide)
  have XoD:=zl 35 1 [33,39,43,51,3] (by decide)
  have XoE:=zl 50 1 [51,54,58,34,18] (by decide)
  have XoF:=zl 39 0 [38,37,35,55,7] (by decide)
  have XoG:=zl 54 1 [55,52,50,62,38] (by decide)
  have XoI:=zu 22 0 [30,6,54] (by decide)
  have XoJ:=zu 37 0 [33,45,5] (by decide)
  have XoL:=zu 39 1 [35,47,55] (by decide)
  have XoM:=zu 55 1 [53,51,63] (by decide)
  have XoN:=zl 29 0 [28,31,25,13,61] (by decide)
  have XoO:=zu 21 0 [20,17,53] (by decide)
  have XoQ:=zl 23 1 [22,21,19,31,7] (by decide)
  have XoR:=zu 37 1 [33,53,5] (by decide)
  have XoS:=zl 53 0 [52,55,49,61,21] (by decide)
  have XoT:=zu 26 1 [27,24,30] (by decide)
  have XoU:=zu 41 0 [43,33,9] (by decide)
  have XoW:=zu 53 1 [49,37,21] (by decide)
  have XoX:=zu 27 0 [26,25,31] (by decide)
  have XoY:=zu 57 1 [59,61,25] (by decide)
  have XoZ:=zu 28 0 [29,30,20] (by decide)
  have Xpb:=zu 22 0 [23,18,54] (by decide)
  have Xpd:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xpe:=zu 39 1 [38,37,7] (by decide)
  have Xpf:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xpg:=zu 33 1 [35,41,1] (by decide)
  have Xpi:=zu 23 0 [22,21,19] (by decide)
  have Xpj:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xpl:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xpm:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xpn:=zu 55 1 [53,63,23] (by decide)
  have Xpo:=zu 30 0 [31,28,26] (by decide)
  have Xpp:=zu 21 0 [23,17,29] (by decide)
  have Xps:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xpt:=zu 53 1 [52,55,37] (by decide)
  have Xpu:=zu 26 1 [27,18,58] (by decide)
  have Xpv:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xpx:=zu 21 1 [23,17,5] (by decide)
  have Xpy:=zu 35 1 [33,39,51] (by decide)
  have XpA:=zl 24 1 [26,28,16,8,56] (by decide)
  have XpB:=zl 38 1 [36,34,46,54,6] (by decide)
  have XpC:=zl 53 1 [52,55,49,37,21] (by decide)
  have XpD:=zu 27 0 [26,31,11] (by decide)
  have XpE:=zu 57 1 [61,49,41] (by decide)
  have XpF:=zp true [55,61] [16] 1 0 (by decide)
  have XpG:=zp true [55,61] [32] 0 1 (by decide)
  have XpH:=zp true [13,55,61] [] 0 0 (by decide)
  have XpI:=zp true [19,55,61] [] 0 0 (by decide)
  have XpJ:=zp true [55,61,62] [] 0 0 (by decide)
  have XpK:=zp true [28,55,61] [] 0 0 (by decide)
  have XpL:=zu 59 1 [63,51,27] (by decide)
  have XpM:=zp false [17,23] [46] 0 1 (by decide)
  have XpN:=zb 26 2 (by decide)
  have XpO:=zp false [15,17,24] [] 0 0 (by decide)
  have XpP:=zb 62 4 (by decide)
  have XpQ:=zp false [17,18,27] [] 0 0 (by decide)
  have XpS:=zp false [18,27] [46] 0 1 (by decide)
  have XpT:=zb 41 1 (by decide)
  have XpU:=zp false [15,18,30] [] 0 0 (by decide)
  have XpV:=zp false [17,23,39] [] 0 0 (by decide)
  have XpW:=zl 57 1 [56,61,49,41,25] (by decide)
  have XpX:=zp false [3,17] [46] 0 1 (by decide)
  have XpY:=zl 62 0 [63,60,54,46,30] (by decide)
  have XpZ:=zb 47 2 (by decide)
  have Xqa:=zp false [15,23,30] [] 0 0 (by decide)
  have Xqb:=zp false [18,23,27] [] 0 0 (by decide)
  have Xqd:=zp false [15,27] [46] 0 1 (by decide)
  have Xqe:=zb 14 0 (by decide)
  have Xqf:=zc 7 (by decide)
  have Xqg:=zp false [15,27,53] [] 0 0 (by decide)
  have Xqh:=zp true [21,55,61] [] 0 0 (by decide)
  have Xqi:=zp false [18,27,51] [] 0 0 (by decide)
  have Xqj:=zp true [35,37,55] [] 0 0 (by decide)
  have Xqk:=zu 59 1 [63,43,27] (by decide)
  have Xql:=zp false [17,27] [46] 0 1 (by decide)
  have Xqm:=zb 26 4 (by decide)
  have Xqn:=zp true [7,11,61] [] 0 0 (by decide)
  have Xqo:=zp false [17,18,39] [] 0 0 (by decide)
  have Xqp:=zp true [37,55,61] [] 0 0 (by decide)
  have Xqr:=zp false [23,27] [46] 0 1 (by decide)
  have Xqs:=zb 44 1 (by decide)
  have Xqt:=zp false [15,20,27] [] 0 0 (by decide)
  have Xqu:=zp true [11,25,61] [] 0 0 (by decide)
  have Xqv:=zp false [17,23,51] [] 0 0 (by decide)
  have Xqx:=zp false [3,23] [46] 0 1 (by decide)
  have Xqy:=zb 7 5 (by decide)
  have Xqz:=zp false [5,15,20] [] 0 0 (by decide)
  have XqA:=zc 10 (by decide)
  have XqB:=zp false [15,24,27] [] 0 0 (by decide)
  have XqC:=zp true [11,55,61] [] 0 0 (by decide)
  have XqD:=zp false [18,23,39] [] 0 0 (by decide)
  have XqF:=zp false [15,30] [40] 1 0 (by decide)
  have XqG:=zb 14 4 (by decide)
  have XqH:=zb 62 0 (by decide)
  have XqI:=zp true [25,28,55] [] 0 0 (by decide)
  have XqJ:=zl 59 1 [58,57,51,43,27] (by decide)
  have XqK:=zp false [17,51] [46] 0 1 (by decide)
  have XqL:=zp false [15,18,23] [] 0 0 (by decide)
  have XqM:=zp true [7,14,61] [] 0 0 (by decide)
  have XqN:=zp false [17,18,51] [] 0 0 (by decide)
  have XqO:=zp true [38,55,61] [] 0 0 (by decide)
  have XqP:=zl 60 1 [61,62,56,52,28] (by decide)
  have XqQ:=zp false [23,51] [46] 0 1 (by decide)
  have XqR:=zb 47 0 (by decide)
  have XqS:=zp false [15,20,53] [] 0 0 (by decide)
  have XqT:=zp true [11,26,61] [] 0 0 (by decide)
  have XqU:=zp false [17,27,39] [] 0 0 (by decide)
  have XqW:=zp false [3,27] [46] 0 1 (by decide)
  have XqX:=zb 11 0 (by decide)
  have XqY:=zb 47 5 (by decide)
  have XqZ:=zp false [15,24,57] [] 0 0 (by decide)
  have Xra:=zp true [14,26,61] [] 0 0 (by decide)
  have Xrb:=zp false [18,23,51] [] 0 0 (by decide)
  have Xrd:=zp false [15,30] [46] 0 1 (by decide)
  have Xre:=zb 14 5 (by decide)
  have Xrf:=zp false [9,15,24] [] 0 0 (by decide)
  have Xrg:=zp true [25,55,61] [] 0 0 (by decide)
  have Xrh:=zp false [23,27,39] [] 0 0 (by decide)
  have Xri:=zp true [35,55,61] [] 0 0 (by decide)
  have Xrk:=zp false [18,23] [46] 0 1 (by decide)
  have Xrl:=zp true [7,55,61] [] 0 0 (by decide)
  have Xrm:=zp false [17,23,27] [] 0 0 (by decide)
  have Xrn:=zp true [41,55,61] [] 0 0 (by decide)
  have Xro:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xrp:=zp false [27,51] [46] 0 1 (by decide)
  have Xrq:=zb 47 1 (by decide)
  have Xrr:=zp false [15,23,27] [] 0 0 (by decide)
  have Xrs:=zp true [11,28,61] [] 0 0 (by decide)
  have Xrt:=zp false [17,27,51] [] 0 0 (by decide)
  have Xrv:=zp false [3,51] [46] 0 1 (by decide)
  have Xrw:=zb 11 2 (by decide)
  have Xrx:=zp false [5,15,53] [] 0 0 (by decide)
  have Xry:=zc 8 (by decide)
  have Xrz:=zp false [15,27,30] [] 0 0 (by decide)
  have XrA:=zp true [14,55,61] [] 0 0 (by decide)
  have XrB:=zp false [18,27,39] [] 0 0 (by decide)
  have XrC:=zu 59 1 [57,63,51] (by decide)
  have XrD:=zp false [17,18] [46] 0 1 (by decide)
  have XrE:=zb 26 0 (by decide)
  have XrF:=zp false [9,15,27] [] 0 0 (by decide)
  have XrG:=zb 62 2 (by decide)
  have XrH:=zp false [17,18,23] [] 0 0 (by decide)
  have XrI:=zp true [26,55,61] [] 0 0 (by decide)
  have XrJ:=zp false [23,27,51] [] 0 0 (by decide)
  have XrL:=zu 3 0 [11,19,35] (by decide)
  have XrM:=zl 18 0 [19,16,26,2,50] (by decide)
  have XrN:=zu 6 0 [7,14,38] (by decide)
  have XrP:=zl 13 0 [12,15,9,5,45] (by decide)
  have XrQ:=zl 3 1 [2,7,11,19,35] (by decide)
  have XrR:=zu 19 0 [18,3,51] (by decide)
  have XrS:=zl 6 1 [4,2,14,22,38] (by decide)
  have XrU:=zu 15 1 [11,7,47] (by decide)
  have XrV:=zl 4 1 [5,6,12,20,36] (by decide)
  have XrX:=zc 3 (by decide)
  have XrY:=zl 17 0 [16,19,21,25,1] (by decide)
  have XrZ:=zu 5 1 [4,7,37] (by decide)
  have Xsa:=zu 7 1 [3,15,23] (by decide)
  have Xsb:=zu 11 0 [10,3,27] (by decide)
  have Xse:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xsg:=zu 7 0 [6,5,39] (by decide)
  have Xsh:=zl 15 1 [14,13,7,31,47] (by decide)
  have Xsi:=zu 5 0 [7,1,13] (by decide)
  have Xsj:=zu 7 1 [6,3,15] (by decide)
  have Xsl:=zc 5 (by decide)
  have Xsm:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xsn:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xso:=zu 9 0 [11,25,41] (by decide)
  have Xsr:=zu 7 0 [5,3,23] (by decide)
  have Xss:=zc 4 (by decide)
  have Xst:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xsw:=zu 5 0 [1,13,37] (by decide)
  have Xsx:=zu 7 1 [6,15,39] (by decide)
  have Xsy:=zl 17 1 [16,19,21,25,49] (by decide)
  have Xsz:=zl 5 1 [4,7,1,21,37] (by decide)
  have XsA:=zl 7 1 [5,3,15,23,39] (by decide)
  have XsB:=zu 11 1 [9,15,27] (by decide)
  have XsC:=zl 12 1 [13,14,8,4,28] (by decide)
  have XsD:=zu 19 0 [18,23,3] (by decide)
  have XsE:=zl 6 1 [7,4,2,14,38] (by decide)
  have XsF:=zl 9 0 [8,11,1,25,41] (by decide)
  have XsH:=zl 20 0 [21,16,28,4,52] (by decide)
  have XsI:=zl 7 0 [6,5,3,15,39] (by decide)
  have XsJ:=zs 10 (by decide)
  have XsL:=zc 0 (by decide)
  have XsN:=zl 5 0 [4,7,1,21,37] (by decide)
  have XsO:=zu 7 1 [5,3,39] (by decide)
  have XsP:=zu 3 0 [1,7,11] (by decide)
  have XsQ:=zs 18 (by decide)
  have XsR:=zs 6 (by decide)
  have XsU:=zl 3 0 [2,1,7,11,19] (by decide)
  have XsV:=zu 18 1 [26,2,50] (by decide)
  have XsW:=zu 6 0 [7,22,38] (by decide)
  have XsY:=zs 14 (by decide)
  have XsZ:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xta:=zs 7 (by decide)
  have Xtb:=zu 9 1 [8,25,41] (by decide)
  have Xtc:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xtd:=zs 5 (by decide)
  have Xte:=zu 7 1 [6,5,15] (by decide)
  have Xtg:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xth:=zu 5 1 [4,21,37] (by decide)
  have Xti:=zu 7 1 [3,15,39] (by decide)
  have Xtj:=zu 11 0 [9,3,27] (by decide)
  have Xtk:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xtm:=zl 3 0 [1,7,11,19,35] (by decide)
  have Xtn:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xto:=zu 6 1 [7,4,38] (by decide)
  have Xtp:=zu 9 0 [8,11,13] (by decide)
  have Xtq:=zs 1 (by decide)
  have Xts:=zu 7 0 [6,3,23] (by decide)
  have Xtt:=zu 9 1 [1,25,41] (by decide)
  have Xtu:=zl 15 1 [14,11,7,31,47] (by decide)
  have Xtv:=zu 5 0 [7,13,21] (by decide)
  have Xtx:=zu 5 1 [1,21,37] (by decide)
  have Xty:=zl 7 1 [6,5,3,23,39] (by decide)
  have XtA:=zu 19 0 [18,17,3] (by decide)
  have XtB:=zu 6 1 [4,14,38] (by decide)
  have XtC:=zu 9 0 [13,1,41] (by decide)
  have XtE:=zu 7 0 [5,3,39] (by decide)
  have XtF:=zl 9 1 [8,11,1,25,41] (by decide)
  have XtH:=zu 5 0 [13,21,37] (by decide)
  have XtI:=zu 7 1 [6,23,39] (by decide)
  have XtJ:=zl 2 1 [3,6,10,18,34] (by decide)
  have XtK:=zl 5 1 [4,7,13,21,37] (by decide)
  have XtL:=zs 8 (by decide)
  have XtM:=zu 11 1 [9,15,43] (by decide)
  have XtO:=zu 13 0 [12,9,29] (by decide)
  have XtP:=zl 3 1 [2,1,7,11,35] (by decide)
  have XtQ:=zl 9 0 [8,13,1,25,41] (by decide)
  have XtV:=zc 1 (by decide)
  have XtX:=zl 5 0 [4,1,13,21,37] (by decide)
  have XtY:=zu 7 1 [5,15,23] (by decide)
  have XtZ:=zu 6 0 [7,4,22] (by decide)
  have Xub:=zl 11 1 [10,9,15,3,43] (by decide)
  have Xue:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xuf:=zu 6 0 [4,14,38] (by decide)
  have Xui:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xuj:=zs 4 (by decide)
  have Xuk:=zu 7 0 [6,5,3] (by decide)
  have Xul:=zu 9 1 [11,1,25] (by decide)
  have Xum:=zu 5 0 [4,7,13] (by decide)
  have Xup:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xuq:=zu 7 1 [3,23,39] (by decide)
  have Xut:=zu 14 1 [15,6,30] (by decide)
  have Xuu:=zl 4 0 [5,6,12,20,36] (by decide)
  have Xuv:=zu 7 0 [6,3,39] (by decide)
  have Xuw:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xux:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xuz:=zl 5 1 [4,7,1,13,21] (by decide)
  have XuA:=zl 7 1 [6,5,15,23,39] (by decide)
  have XuC:=zu 6 1 [2,14,38] (by decide)
  have XuF:=zu 19 0 [27,3,51] (by decide)
  have XuG:=zu 7 0 [5,23,39] (by decide)
  have XuH:=zl 1 1 [3,5,9,17,33] (by decide)
  have XuJ:=zl 5 0 [4,7,1,13,21] (by decide)
  have XuK:=zu 7 1 [5,3,15] (by decide)
  have XuL:=zs 3 (by decide)
  have XuM:=zl 5 1 [4,1,13,21,37] (by decide)
  have XuO:=zu 11 1 [9,3,27] (by decide)
  have XuQ:=zu 13 0 [12,5,29] (by decide)
  have XuR:=zu 19 0 [18,27,3] (by decide)
  have XuS:=zl 6 1 [7,4,14,22,38] (by decide)
  have XuT:=zl 9 0 [11,13,1,25,41] (by decide)
  have XuV:=zu 15 1 [14,11,47] (by decide)
  have XuZ:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xva:=zu 7 1 [5,15,39] (by decide)
  have Xvb:=zu 18 0 [19,22,50] (by decide)
  have Xvc:=zu 6 0 [7,2,22] (by decide)
  have Xvg:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xvh:=zu 6 0 [14,22,38] (by decide)
  have Xvk:=zu 7 0 [6,5,23] (by decide)
  have Xvl:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xvm:=zu 5 0 [4,13,21] (by decide)
  have Xvn:=zu 7 1 [6,5,39] (by decide)
  have Xvp:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xvq:=zu 5 1 [7,1,37] (by decide)
  have Xvr:=zu 7 1 [15,23,39] (by decide)
  have Xvs:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xvt:=zu 3 1 [2,7,35] (by decide)
  have Xvu:=zu 6 1 [7,2,38] (by decide)
  have Xvw:=zu 14 1 [10,6,30] (by decide)
  have Xvx:=zu 7 0 [6,23,39] (by decide)
  have Xvy:=zl 9 1 [8,11,13,1,41] (by decide)
  have XvA:=zu 5 0 [7,21,37] (by decide)
  have XvB:=zu 7 1 [6,15,23] (by decide)
  have XvC:=zl 7 1 [6,3,15,23,39] (by decide)
  have XvD:=zc 2 (by decide)
  have XvE:=zu 11 1 [9,15,3] (by decide)
  have XvF:=zl 9 0 [8,11,13,1,25] (by decide)
  have XvH:=zs 20 (by decide)
  have XvI:=zu 7 0 [3,23,39] (by decide)
  have XvJ:=zl 9 1 [11,13,1,25,41] (by decide)
  have XvK:=zs 2 (by decide)
  have XvM:=zl 5 0 [4,7,1,13,37] (by decide)
  have XvN:=zu 7 1 [5,3,23] (by decide)
  have XvO:=zu 3 0 [2,7,11] (by decide)
  have XvP:=zl 17 1 [16,21,25,1,49] (by decide)
  have XvQ:=zl 5 1 [7,1,13,21,37] (by decide)
  have XvS:=zu 11 1 [15,3,27] (by decide)
  have XvT:=zu 13 0 [9,5,29] (by decide)
  have XvU:=zl 3 1 [2,1,11,19,35] (by decide)
  have XvV:=zl 6 1 [7,2,14,22,38] (by decide)
  have XvX:=zu 15 1 [14,7,47] (by decide)
  have XvY:=zu 20 1 [28,4,52] (by decide)
  have XvZ:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xwc:=zs 17 (by decide)
  have Xwd:=zu 7 1 [5,23,39] (by decide)
  have Xwe:=zs 11 (by decide)
  have Xwf:=zu 3 0 [7,19,35] (by decide)
  have Xwg:=zu 18 0 [22,26,50] (by decide)
  have Xwi:=zl 11 1 [10,9,3,27,43] (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u65 := (zi 0 1 (by decide))
  have u94 := (R u30 (zs 29 (by decide)) 30)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xbd:=bk65.1.1.1.1.2.1
  have Xbe:=bk43.1.1.1.1.2.2
  have Xbg:=bk65.2.1.2.1.1
  have Xbi:=bk65.2.2.1.2.2.2
  have Xbm:=bk65.1.1.2.1.2.2
  have Xbn:=bk107.1.1.1.1.2.1
  have Xbq:=bk65.2.2.2.2.1.2
  have Xbs:=bk65.1.2.1.1.2.2
  have Xbt:=bk107.1.1.1.2.1.2
  have Xbv:=bk109.1.1.1.1.1
  have XbA:=bk65.1.2.2.1.1
  have XbI:=bk65.1.1.1.2.1
  have XbJ:=bk43.1.1.1.2.2.1
  have XbL:=bk65.2.1.1.2.1.2
  have XbN:=bk65.2.2.1.1.1
  have XbR:=bk65.1.1.2.2.2.1
  have XbS:=bk107.1.1.1.1.2.2
  have XbX:=bk65.1.2.1.2.1.1
  have XbY:=bk107.1.1.1.2.2.1
  have Xca:=bk109.1.1.1.2.2.2
  have Xcf:=bk65.1.2.2.1.2.2
  have Xch:=bk65.2.2.1.2.1.2
  have Xcn:=bk65.1.1.1.2.2.1
  have Xco:=bk107.1.1.1.2.1.1
  have Xcq:=bk65.2.1.1.1.2.1
  have Xcx:=bk107.1.1.2.1.1
  have Xcz:=bk109.1.1.1.2.1
  have XcD:=bk65.1.2.2.1.2.1
  have XcE:=bk107.1.1.1.2.2.2
  have XcG:=bk109.1.1.1.2.2.1
  have XcL:=bk65.1.2.1.1.2.1
  have XcN:=bk65.2.2.1.1.2.2
  have XcT:=bk65.1.1.2.1.2.1
  have XcU:=bk107.1.1.1.1.1
  have XcV:=bk65.2.1.1.1.2.2
  have XcZ:=bk65.2.2.2.2.2.2
  have Xdb:=bk65.1.2.1.2.2.1
  have Xdc:=bk107.1.1.2.1.2.1
  have Xde:=bk109.1.1.1.1.2
  have Xdj:=bk65.1.2.1.2.2.2
  have Xdr:=bk65.2.1.2.1.2.2
  have Xds:=bk65.2.2.1.2.2.1
  have Xdw:=bk43.1.1.1.1.1
  have Xdy:=bk43.1.2.2.2.1.1
  have XdD:=bk113.1.2.2.2.2.2
  have XdF:=bk107.1.2.2.2.1.1
  have XdG:=bk113.2.2.2.2.2.2
  have XdI:=bk109.2.1.1.1.1
  have XdK:=bk113.1.1.1.2.2.2
  have XdM:=bk113.2.1.2.1.1
  have XdO:=bk43.2.1.2.2.2.1
  have XdQ:=bk109.1.2.1.2.2.1
  have XdS:=bk107.1.1.2.1.2.2
  have XdT:=bk113.2.2.1.1.2.2
  have XdU:=bk107.1.2.1.1.2.1
  have XdV:=bk107.2.1.2.1.1
  have XdY:=bk113.1.2.1.2.2.1
  have Xea:=bk113.2.1.2.2.2.1
  have Xec:=bk43.1.2.2.1.2.2
  have Xef:=bk109.1.2.2.2.2.2
  have Xei:=bk113.1.2.1.2.1
  have Xek:=bk107.2.1.1.2.1.2
  have Xem:=bk109.1.2.2.1.2
  have Xeo:=bk113.1.1.2.1.2.2
  have Xeq:=bk113.2.1.1.1.2.1
  have Xes:=bk43.2.1.2.2.1.2
  have Xeu:=bk109.2.1.2.1.1
  have Xev:=bk113.1.2.2.1.1
  have Xex:=bk113.2.2.1.1.2.1
  have Xey:=bk107.1.2.1.2.1.2
  have Xez:=bk107.2.1.1.2.2.1
  have XeB:=bk107.2.2.1.1.2.2
  have XeC:=bk113.1.2.2.2.2.1
  have XeG:=bk43.2.1.1.2.1.2
  have XeI:=bk109.1.2.2.2.2.1
  have XeK:=bk113.1.1.1.2.1
  have XeM:=bk113.2.1.2.2.1
  have XeQ:=bk109.2.1.1.2.2.2
  have XeS:=bk113.1.1.2.2.1
  have XeW:=bk107.2.1.2.1.2.1
  have Xfa:=bk113.1.2.2.1.2.1
  have Xfc:=bk113.2.2.1.1.1
  have Xfe:=bk107.2.2.1.1.1
  have Xfg:=bk107.2.2.1.1.2.1
  have Xfh:=bk113.1.2.2.2.1
  have Xfl:=bk107.2.1.1.1.1
  have Xfm:=bk113.2.2.2.1.2.1
  have Xfn:=bk109.1.2.2.2.1
  have Xfp:=bk113.1.1.1.2.2.1
  have Xfr:=bk113.2.1.2.1.2.1
  have Xft:=bk43.2.1.2.1.2.2
  have Xfw:=bk109.2.1.1.1.2
  have Xfx:=bk113.1.2.1.1.1
  have XfA:=bk43.1.2.1.1.2.1
  have XfB:=bk107.2.1.2.2.1.1
  have XfD:=bk109.2.1.2.2.1
  have XfE:=bk113.1.2.1.2.2.2
  have XfG:=bk113.2.1.2.2.2.2
  have XfI:=bk45.2.1.1.2.2.2
  have XfL:=bk113.1.2.2.1.2.2
  have XfO:=bk43.2.1.1.1.1
  have Xge:=bk109.2.1.2.2.2.2
  have Xgn:=bk65.2.1.2.2.1.2
  have Xgp:=bk109.1.1.2.1.2
  have Xgx:=bk113.2.2.1.2.1
  have XgC:=bk107.1.2.1.1.1
  have XgV:=bk45.1.2.1.2.2.1
  have XgZ:=bk113.2.2.1.2.2.2
  have Xhe:=bk109.1.2.1.2.1
  have Xhn:=bk107.1.2.2.1.1
  have Xhp:=bk43.2.2.1.1.2.1
  have Xhr:=bk113.2.1.1.1.2.2
  have XhJ:=bk107.1.2.1.2.1.1
  have XhR:=bk43.1.2.2.2.1.2
  have XhU:=bk107.1.2.1.2.2.2
  have Xib:=bk107.2.1.2.2.2.2
  have Xij:=bk107.1.1.2.2.1.2
  have Xiq:=bk113.2.2.2.2.1.2
  have Xis:=bk45.2.1.2.2.1
  have Xix:=bk43.2.1.1.1.2.1
  have Xiz:=bk107.1.2.2.2.2.1
  have XiF:=bk65.2.1.2.2.2.1
  have XiI:=bk109.1.1.2.2.2.2
  have XiO:=bk45.1.2.2.2.1
  have XiW:=bk109.1.2.1.2.2.2
  have Xjh:=bk43.2.2.1.2.1.2
  have Xjv:=bk45.1.2.1.2.1
  have Xjw:=bk113.1.1.2.2.2.2
  have Xjz:=bk113.2.2.1.2.2.1
  have XjD:=bk109.1.2.1.1.2
  have XjJ:=bk107.2.1.1.1.2.2
  have XjL:=bk107.2.2.1.2.1.2
  have XjO:=bk113.2.1.1.2.2.2
  have XjY:=bk43.1.1.2.1.2.2
  have Xkf:=bk45.2.2.1.1.2.1
  have Xkm:=bk107.1.2.1.2.2.1
  have Xkq:=bk45.1.1.2.2.1
  have Xkv:=bk107.2.1.2.2.1.2
  have XkD:=bk109.2.1.1.2.2.1
  have XkE:=bk107.1.1.2.2.1.1
  have XkL:=bk45.2.1.2.1.2.2
  have XkQ:=bk43.1.2.1.2.2.2
  have XkT:=bk107.1.2.2.2.2.2
  have XkU:=bk109.2.1.2.2.2.1
  have Xlb:=bk43.2.1.2.1.2.1
  have Xlf:=bk109.1.1.2.2.2.1
  have Xll:=bk45.2.1.1.1.1
  have Xlm:=bk113.1.1.2.1.2.1
  have Xlt:=bk109.1.2.2.1.1
  have XlC:=bk107.1.2.2.1.2.1
  have XlE:=bk43.2.2.1.1.2.2
  have XlJ:=bk43.2.1.1.2.2.1
  have XlT:=bk113.1.1.2.2.2.1
  have Xme:=bk107.2.1.1.2.1.1
  have Xmu:=bk43.1.1.2.2.1.2
  have XmA:=bk113.2.2.2.2.1.1
  have XmC:=bk45.2.2.1.1.1
  have XmF:=bk113.2.1.1.1.1
  have XmN:=bk109.1.1.2.1.1
  have XmR:=bk107.2.1.1.2.2.2
  have XmT:=bk113.1.1.1.1.2.2
  have XmZ:=bk109.2.1.1.2.1
  have Xnb:=bk107.1.1.2.2.2.2
  have Xnj:=bk45.2.1.2.1.1
  have Xno:=bk43.1.2.1.2.2.1
  have Xnp:=bk107.1.2.2.2.1.2
  have Xnq:=bk109.2.1.2.1.2
  have Xnr:=bk113.2.1.2.1.2.2
  have Xnv:=bk43.2.1.2.1.1
  have XnE:=bk45.1.2.2.1.2.2
  have XnH:=bk113.1.1.2.1.1
  have XnU:=bk107.1.2.2.1.2.2
  have XnW:=bk43.2.2.1.2.1.1
  have XnZ:=bk113.2.1.1.2.1
  have Xoc:=bk107.2.1.2.1.2.2
  have Xoq:=bk107.1.2.1.1.2.2
  have XoA:=bk107.2.1.1.1.2.1
  have XoH:=bk107.2.1.2.2.2.1
  have XoV:=bk45.2.1.2.2.2.2
  have Xpa:=bk65.2.1.2.2.1.1
  have Xpc:=bk109.1.1.2.2.1
  have Xph:=bk113.1.1.1.1.2.1
  have Xpq:=bk107.1.1.2.2.2.1
  have Xpw:=bk109.2.2.1.1.1
  by_cases h96 : (∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
    have u126 := (R u128 (R u124 (R u96 (zu 63 1 [61,59,31] (by decide)) 96) 124) 128)
    have u120 := (R u128 (R u124 (R u96 (zu 63 1 [59,55,31] (by decide)) 96) 124) 128)
    have u112 := (R u128 (R u124 (R u96 (zu 63 1 [59,47,31] (by decide)) 96) 124) 128)
    have u81 := (R (R (R (R XpF u56 56) u62 62) u120 120) u126 126)
    have u97 := (R (R (R (R XpG u56 56) u62 62) u120 120) u126 126)
    have u14 := (R (R (R (R (R XpH u56 56) u62 62) u78 78) u120 120) u126 126)
    have u20 := (R (R (R (R (R XpI u56 56) u62 62) u84 84) u120 120) u126 126)
    have u48 := (R (R (R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u62 62) u112 112) u120 120) u126 126)
    have u63 := (R (R (R (R (R XpJ u56 56) u62 62) u120 120) u126 126) u127 127)
    have u46 := (R u48 (R u45 (R u14 (zu 45 0 [44,47,13] (by decide)) 14) 45) 48)
    have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
    have good : Claims4 f s9108 := ⟨⟨⟨⟨⟨Xbd,Xdy,Xbd,Xbd⟩,⟨Xbe,(R u63 (R u23 Xdz 23) 63),Xbe,Xbe⟩,⟨(R u20 Xbf 20),(R (R (R (R XpK u56 56) u62 62) u120 120) u126 126),(R u20 Xbf 20),(R u20 Xbf 20)⟩,(R u124 (R u96 (zu 27 1 [26,31,59] (by decide)) 96) 124)⟩,⟨⟨Xbg,(R (R (R u45 XdA 45) u46 46) u47 47),Xbg,Xbg⟩,⟨Xbh,(R u128 (R u124 XpL 124) 128),Xbh,Xbh⟩,⟨Xaa,XpM,Xaa,Xaa⟩,(R u63 XdB 63)⟩,⟨⟨Xbi,(R (R u48 (R (R (R XdC u16 16) u46 46) u47 47) 48) u64 64),Xbi,Xbi⟩,⟨Xbj,XpN,Xbj,Xbj⟩,⟨Xab,(R XpO u16 16),Xab,Xab⟩,(R u128 (R u96 (zu 31 1 [23,15,63] (by decide)) 96) 128)⟩,⟨⟨Xbk,XdD,Xbk,Xbk⟩,⟨(R (R (R Xbl u81 81) u84 84) u87 87),XpP,(R (R (R Xbl u81 81) u84 84) u87 87),(R (R (R Xbl u81 81) u84 84) u87 87)⟩,⟨(R Xac u94 94),XpQ,(R Xac u94 94),(R Xac u94 94)⟩,XdE⟩⟩,⟨⟨⟨Xbm,XdF,Xbm,Xbm⟩,⟨Xbn,XdG,Xbn,Xbn⟩,⟨(R (R Xad u81 81) u87 87),(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Xad u81 81) u87 87),(R (R Xad u81 81) u87 87)⟩,(R u124 XdH 124)⟩,⟨⟨(R u20 Xbo 20),XdI,(R u20 Xbo 20),(R u20 Xbo 20)⟩,⟨(R u45 (R u14 XfP 14) 45),bk109.2.2.1.2.2.1,(R u45 (R u14 XfP 14) 45),(R u45 (R u14 XfP 14) 45)⟩,⟨(R Xae u94 94),XpS,(R Xae u94 94),(R Xae u94 94)⟩,(R u63 (R u23 XdJ 23) 63)⟩,⟨⟨Xbp,XdK,Xbp,Xbp⟩,⟨(R u96 XfQ 96),XpT,(R u96 XfQ 96),(R u96 XfQ 96)⟩,⟨(R u30 Xaf 30),(R XpU u16 16),(R u30 Xaf 30),(R u30 Xaf 30)⟩,XdL⟩,⟨⟨Xbq,XdM,Xbq,Xbq⟩,⟨(R u20 Xbr 20),(zp true [11,14,26] [] 0 0 (by decide)),(R u20 Xbr 20),(R u20 Xbr 20)⟩,⟨XfR,XpV,XfR,XfR⟩,(R u48 XdN 48)⟩⟩,⟨⟨⟨Xbs,(R u48 XdO 48),Xbs,Xbs⟩,⟨Xbt,(R XpW u126 126),Xbt,Xbt⟩,⟨(R u30 Xag 30),XpX,(R u30 Xag 30),(R u30 Xag 30)⟩,(R XdP u94 94)⟩,⟨⟨Xbu,XdQ,Xbu,Xbu⟩,⟨Xbv,(R (R u63 (R XpY u47 47) 63) u64 64),Xbv,Xbv⟩,⟨(R u23 Xah 23),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u23 Xah 23),(R u23 Xah 23)⟩,(R u96 (zu 30 1 [31,28,14] (by decide)) 96)⟩,⟨⟨Xbw,(R u113 (R (R XdR u81 81) u97 97) 113),Xbw,Xbw⟩,⟨Xbx,XpZ,Xbx,Xbx⟩,⟨(R u30 Xai 30),(R Xqa u16 16),(R u30 Xai 30),(R u30 Xai 30)⟩,XdS⟩,⟨⟨(R u14 Xby 14),XdT,(R u14 Xby 14),(R u14 Xby 14)⟩,⟨(R u20 Xbz 20),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u20 Xbz 20),(R u20 Xbz 20)⟩,⟨Xaj,Xqb,Xaj,Xaj⟩,(R u109 XdU 109)⟩⟩,⟨⟨⟨XbA,XdV,XbA,XbA⟩,⟨(R XbB u16 16),(R u124 bk107.2.2.2.1.2.1 124),(R XbB u16 16),(R XbB u16 16)⟩,⟨(R u30 Xak 30),(R Xqd u16 16),(R u30 Xak 30),(R u30 Xak 30)⟩,(R u30 (R u14 XdW 14) 30)⟩,⟨⟨(R XbC u84 84),(R (R (R XdX u78 78) u112 112) u126 126),(R XbC u84 84),(R XbC u84 84)⟩,⟨(R (R XbD u16 16) u47 47),Xqe,(R (R XbD u16 16) u47 47),(R (R XbD u16 16) u47 47)⟩,⟨(R u96 XfS 96),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u96 XfS 96),(R u96 XfS 96)⟩,(R u128 (R u96 (zu 31 1 [30,23,63] (by decide)) 96) 128)⟩,⟨⟨(R XbE u87 87),XdY,(R XbE u87 87),(R XbE u87 87)⟩,⟨(R (R XbF u81 81) u84 84),Xqf,(R (R XbF u81 81) u84 84),(R (R XbF u81 81) u84 84)⟩,⟨Xal,(R Xqg u16 16),Xal,Xal⟩,XdZ⟩,⟨⟨XbG,Xea,XbG,XbG⟩,⟨(R u20 XbH 20),(R (R (R (R Xqh u56 56) u62 62) u120 120) u126 126),(R u20 XbH 20),(R u20 XbH 20)⟩,⟨(R u20 Xam 20),Xqi,(R u20 Xam 20),(R u20 Xam 20)⟩,Xeb⟩⟩⟩,⟨⟨⟨⟨XbI,Xec,XbI,XbI⟩,⟨XbJ,(R (R (R Xed u87 87) u120 120) u127 127),XbJ,XbJ⟩,⟨XbK,(R (R Xqj u56 56) u120 120),XbK,XbK⟩,(R u124 Xee 124)⟩,⟨⟨XbL,Xef,XbL,XbL⟩,⟨XbM,(R u128 (R u124 Xqk 124) 128),XbM,XbM⟩,⟨Xan,Xql,Xan,Xan⟩,(R u63 (R u23 Xeg 23) 63)⟩,⟨⟨XbN,(R (R u48 (R (R (R Xeh u16 16) u46 46) u47 47) 48) u64 64),XbN,XbN⟩,⟨XbO,Xqm,XbO,XbO⟩,⟨Xao,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Xao,Xao⟩,(R u96 (R (zl 31 1 [30,29,27,23,15] (by decide)) u94 94) 96)⟩,⟨⟨XbP,Xei,XbP,XbP⟩,⟨(R (R XbQ u81 81) u87 87),(R (R Xqn u62 62) u126 126),(R (R XbQ u81 81) u87 87),(R (R XbQ u81 81) u87 87)⟩,⟨(R Xap u94 94),Xqo,(R Xap u94 94),(R Xap u94 94)⟩,(R u48 Xej 48)⟩⟩,⟨⟨⟨XbR,Xek,XbR,XbR⟩,⟨XbS,Xel,XbS,XbS⟩,⟨(R (R Xaq u81 81) u87 87),(R (R (R (R Xqp u56 56) u62 62) u120 120) u126 126),(R (R Xaq u81 81) u87 87),(R (R Xaq u81 81) u87 87)⟩,(R u124 (R u96 (zu 27 1 [31,11,59] (by decide)) 96) 124)⟩,⟨⟨XbT,Xem,XbT,XbT⟩,⟨(R u45 (R u14 XfT 14) 45),bk109.2.2.1.2.1,(R u45 (R u14 XfT 14) 45),(R u45 (R u14 XfT 14) 45)⟩,⟨(R Xar u94 94),Xqr,(R Xar u94 94),(R Xar u94 94)⟩,(R u63 Xen 63)⟩,⟨⟨XbU,Xeo,XbU,XbU⟩,⟨(R u96 XfU 96),Xqs,(R u96 XfU 96),(R u96 XfU 96)⟩,⟨(R u30 Xas 30),(R Xqt u16 16),(R u30 Xas 30),(R u30 Xas 30)⟩,Xep⟩,⟨⟨XbV,Xeq,XbV,XbV⟩,⟨(R u20 XbW 20),(R (R Xqu u62 62) u126 126),(R u20 XbW 20),(R u20 XbW 20)⟩,⟨XfV,Xqv,XfV,XfV⟩,(R u48 Xer 48)⟩⟩,⟨⟨⟨XbX,(R u48 Xes 48),XbX,XbX⟩,⟨XbY,(R u63 bk43.2.2.2.2.2.1 63),XbY,XbY⟩,⟨(R u30 Xat 30),Xqx,(R u30 Xat 30),(R u30 Xat 30)⟩,(R Xet u94 94)⟩,⟨⟨XbZ,Xeu,XbZ,XbZ⟩,⟨Xca,Xqy,Xca,Xca⟩,⟨(R u23 Xau 23),(R Xqz u16 16),(R u23 Xau 23),(R u23 Xau 23)⟩,(R u96 (zu 30 1 [31,26,14] (by decide)) 96)⟩,⟨⟨Xcb,Xev,Xcb,Xcb⟩,⟨Xcc,XqA,Xcc,Xcc⟩,⟨(R u30 Xav 30),(R XqB u16 16),(R u30 Xav 30),(R u30 Xav 30)⟩,(R Xew u97 97)⟩,⟨⟨(R u14 Xcd 14),Xex,(R u14 Xcd 14),(R u14 Xcd 14)⟩,⟨(R u20 Xce 20),(R (R (R (R XqC u56 56) u62 62) u120 120) u126 126),(R u20 Xce 20),(R u20 Xce 20)⟩,⟨(R u20 Xaw 20),XqD,(R u20 Xaw 20),(R u20 Xaw 20)⟩,(R u109 Xey 109)⟩⟩,⟨⟨⟨Xcf,Xez,Xcf,Xcf⟩,⟨(R Xcg u16 16),bk107.2.2.1.2.2.2,(R Xcg u16 16),(R Xcg u16 16)⟩,⟨(R u30 Xax 30),(R XqF u16 16),(R u30 Xax 30),(R u30 Xax 30)⟩,(R u30 (R u14 XeA 14) 30)⟩,⟨⟨Xch,(R u109 XeB 109),Xch,Xch⟩,⟨(R (R Xci u16 16) u47 47),XqG,(R (R Xci u16 16) u47 47),(R (R Xci u16 16) u47 47)⟩,⟨Xay,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Xay,Xay⟩,(R u128 (R u96 (zu 31 1 [30,15,63] (by decide)) 96) 128)⟩,⟨⟨(R Xcj u16 16),XeC,(R Xcj u16 16),(R Xcj u16 16)⟩,⟨(R u23 (R u20 Xck 20) 23),XqH,(R u23 (R u20 Xck 20) 23),(R u23 (R u20 Xck 20) 23)⟩,⟨Xaz,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Xaz,Xaz⟩,XeD⟩,⟨⟨Xcl,(R (R XeE u120 120) u126 126),Xcl,Xcl⟩,⟨(R u20 Xcm 20),(R (R XqI u56 56) u120 120),(R u20 Xcm 20),(R u20 Xcm 20)⟩,⟨(R u96 XfW 96),(zp false [18,30,54] [] 0 0 (by decide)),(R u96 XfW 96),(R u96 XfW 96)⟩,XeF⟩⟩⟩,⟨⟨⟨⟨Xcn,XeG,Xcn,Xcn⟩,⟨Xco,(R (R (R XeH u87 87) u120 120) u127 127),Xco,Xco⟩,⟨Xcp,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Xcp,Xcp⟩,(R u96 (zu 27 1 [25,31,11] (by decide)) 96)⟩,⟨⟨Xcq,XeI,Xcq,Xcq⟩,⟨Xcr,(R u124 XqJ 124),Xcr,Xcr⟩,⟨XaA,XqK,XaA,XaA⟩,(R u63 XeJ 63)⟩,⟨⟨(R u14 Xcs 14),XeK,(R u14 Xcs 14),(R u14 Xcs 14)⟩,⟨Xct,(zb 28 0 (by decide)),Xct,Xct⟩,⟨(R XaB u81 81),(R XqL u16 16),(R XaB u81 81),(R XaB u81 81)⟩,XeL⟩,⟨⟨Xcu,XeM,Xcu,Xcu⟩,⟨(R u20 Xcv 20),(R (R XqM u62 62) u126 126),(R u20 Xcv 20),(R u20 Xcv 20)⟩,⟨XaC,XqN,XaC,XaC⟩,(R u48 XeN 48)⟩⟩,⟨⟨⟨(R (R (R u65 Xcw 65) u81 81) u97 97),(R u107 XeO 107),(R (R (R u65 Xcw 65) u81 81) u97 97),(R (R (R u65 Xcw 65) u81 81) u97 97)⟩,⟨Xcx,(R u124 XeP 124),Xcx,Xcx⟩,⟨XaD,(R (R (R (R XqO u56 56) u62 62) u120 120) u126 126),XaD,XaD⟩,(zl 28 0 [30,24,20,12,60] (by decide))⟩,⟨⟨Xcy,XeQ,Xcy,Xcy⟩,⟨Xcz,(R (R XqP u126 126) u127 127),Xcz,Xcz⟩,⟨(R XaE u94 94),XqQ,(R XaE u94 94),(R XaE u94 94)⟩,(R u63 (R u23 XeR 23) 63)⟩,⟨⟨(R XcA u78 78),XeS,(R XcA u78 78),(R XcA u78 78)⟩,⟨(R u96 XfX 96),XqR,(R u96 XfX 96),(R u96 XfX 96)⟩,⟨(R u30 XaF 30),(R XqS u16 16),(R u30 XaF 30),(R u30 XaF 30)⟩,(R XeT u97 97)⟩,⟨⟨XcB,(R u124 XeU 124),XcB,XcB⟩,⟨(R u20 XcC 20),(R (R XqT u62 62) u126 126),(R u20 XcC 20),(R u20 XcC 20)⟩,⟨XaG,XqU,XaG,XaG⟩,XeV⟩⟩,⟨⟨⟨XcD,XeW,XcD,XcD⟩,⟨XcE,(R u124 bk107.2.2.2.2.1.1 124),XcE,XcE⟩,⟨(R u30 XaH 30),XqW,(R u30 XaH 30),(R u30 XaH 30)⟩,(R XeX u94 94)⟩,⟨⟨XcF,(R u109 XeY 109),XcF,XcF⟩,⟨XcG,XqX,XcG,XcG⟩,⟨(R u23 XfY 23),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),(R u23 XfY 23),(R u23 XfY 23)⟩,XeZ⟩,⟨⟨XcH,Xfa,XcH,XcH⟩,⟨(R (R XcI u81 81) u84 84),XqY,(R (R XcI u81 81) u84 84),(R (R XcI u81 81) u84 84)⟩,⟨(R u30 XaI 30),(R XqZ u16 16),(R u30 XaI 30),(R u30 XaI 30)⟩,Xfb⟩,⟨⟨XcJ,Xfc,XcJ,XcJ⟩,⟨(R u20 XcK 20),(R (R Xra u62 62) u126 126),(R u20 XcK 20),(R u20 XcK 20)⟩,⟨XaJ,Xrb,XaJ,XaJ⟩,(R Xfd u46 46)⟩⟩,⟨⟨⟨XcL,(R u124 Xfe 124),XcL,XcL⟩,⟨(R XcM u16 16),bk107.2.2.1.2.2.1,(R XcM u16 16),(R XcM u16 16)⟩,⟨(R u30 XaK 30),(R Xrd u16 16),(R u30 XaK 30),(R u30 XaK 30)⟩,(R u30 (R u14 Xff 14) 30)⟩,⟨⟨XcN,(R u109 Xfg 109),XcN,XcN⟩,⟨XcO,Xre,XcO,XcO⟩,⟨XaL,(R Xrf u16 16),XaL,XaL⟩,(R u128 (R u96 (zu 31 1 [27,23,63] (by decide)) 96) 128)⟩,⟨⟨(R XcP u16 16),Xfh,(R XcP u16 16),(R XcP u16 16)⟩,⟨(R (R (R XcQ u81 81) u84 84) u87 87),XfZ,(R (R (R XcQ u81 81) u84 84) u87 87),(R (R (R XcQ u81 81) u84 84) u87 87)⟩,⟨(R XaM u94 94),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R XaM u94 94),(R XaM u94 94)⟩,Xfi⟩,⟨⟨(R XcR u78 78),(R (R Xfj u120 120) u126 126),(R XcR u78 78),(R XcR u78 78)⟩,⟨(R u20 XcS 20),(R (R (R (R Xrg u56 56) u62 62) u120 120) u126 126),(R u20 XcS 20),(R u20 XcS 20)⟩,⟨(R u124 XaN 124),Xrh,(R u124 XaN 124),(R u124 XaN 124)⟩,Xfk⟩⟩⟩,⟨⟨⟨⟨XcT,Xfl,XcT,XcT⟩,⟨XcU,Xfm,XcU,XcU⟩,⟨(R (R XaO u81 81) u87 87),(R (R (R (R Xri u56 56) u62 62) u120 120) u126 126),(R (R XaO u81 81) u87 87),(R (R XaO u81 81) u87 87)⟩,(R u124 (R u96 (zu 27 1 [25,31,59] (by decide)) 96) 124)⟩,⟨⟨XcV,Xfn,XcV,XcV⟩,⟨XcW,(R u63 bk45.2.2.2.2.1.2 63),XcW,XcW⟩,⟨XaP,Xrk,XaP,XaP⟩,(R u23 Xfo 23)⟩,⟨⟨XcX,Xfp,XcX,XcX⟩,⟨XcY,Xga,XcY,XcY⟩,⟨(R XaQ u81 81),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R XaQ u81 81),(R XaQ u81 81)⟩,Xfq⟩,⟨⟨XcZ,Xfr,XcZ,XcZ⟩,⟨(R u20 Xda 20),(R (R (R (R Xrl u56 56) u62 62) u120 120) u126 126),(R u20 Xda 20),(R u20 Xda 20)⟩,⟨XaR,Xrm,XaR,XaR⟩,(R u48 Xfs 48)⟩⟩,⟨⟨⟨Xdb,(R u48 Xft 48),Xdb,Xdb⟩,⟨Xdc,(R u124 Xfu 124),Xdc,Xdc⟩,⟨(R u30 XaS 30),(R (R (R (R Xrn u56 56) u62 62) u120 120) u126 126),(R u30 XaS 30),(R u30 XaS 30)⟩,Xfv⟩,⟨⟨Xdd,Xfw,Xdd,Xdd⟩,⟨Xde,(R (R u63 (R Xro u47 47) 63) u64 64),Xde,Xde⟩,⟨(R XaT u94 94),Xrp,(R XaT u94 94),(R XaT u94 94)⟩,(R u96 (zu 30 1 [31,28,26] (by decide)) 96)⟩,⟨⟨(R u23 Xdf 23),Xfx,(R u23 Xdf 23),(R u23 Xdf 23)⟩,⟨(R (R Xdg u78 78) u112 112),Xrq,(R (R Xdg u78 78) u112 112),(R (R Xdg u78 78) u112 112)⟩,⟨(R u30 XaU 30),(R Xrr u16 16),(R u30 XaU 30),(R u30 XaU 30)⟩,(R Xfy u97 97)⟩,⟨⟨(R u14 Xdh 14),(R (R Xfz u84 84) u120 120),(R u14 Xdh 14),(R u14 Xdh 14)⟩,⟨(R u20 Xdi 20),(R (R Xrs u62 62) u126 126),(R u20 Xdi 20),(R u20 Xdi 20)⟩,⟨XaV,Xrt,XaV,XaV⟩,(R u45 XfA 45)⟩⟩,⟨⟨⟨Xdj,(R u124 XfB 124),Xdj,Xdj⟩,⟨(R Xdk u16 16),(R u124 bk107.2.2.2.1.2.2 124),(R Xdk u16 16),(R Xdk u16 16)⟩,⟨(R u30 XaW 30),Xrv,(R u30 XaW 30),(R u30 XaW 30)⟩,(R XfC u94 94)⟩,⟨⟨(R Xdl u84 84),XfD,(R Xdl u84 84),(R Xdl u84 84)⟩,⟨(R (R Xdm u16 16) u47 47),Xrw,(R (R Xdm u16 16) u47 47),(R (R Xdm u16 16) u47 47)⟩,⟨(R u23 (R u20 XaX 20) 23),(R Xrx u16 16),(R u23 (R u20 XaX 20) 23),(R u23 (R u20 XaX 20) 23)⟩,(R u128 (R u96 (zu 31 1 [30,27,63] (by decide)) 96) 128)⟩,⟨⟨(R Xdn u87 87),XfE,(R Xdn u87 87),(R Xdn u87 87)⟩,⟨(R (R Xdo u81 81) u84 84),Xry,(R (R Xdo u81 81) u84 84),(R (R Xdo u81 81) u84 84)⟩,⟨(R u30 XaY 30),(R Xrz u16 16),(R u30 XaY 30),(R u30 XaY 30)⟩,XfF⟩,⟨⟨Xdp,XfG,Xdp,Xdp⟩,⟨(R u20 Xdq 20),(R (R (R (R XrA u56 56) u62 62) u120 120) u126 126),(R u20 Xdq 20),(R u20 Xdq 20)⟩,⟨(R u20 XaZ 20),XrB,(R u20 XaZ 20),(R u20 XaZ 20)⟩,XfH⟩⟩,⟨⟨⟨Xdr,XfI,Xdr,Xdr⟩,⟨Xgb,(R u128 (R u124 XrC 124) 128),Xgb,Xgb⟩,⟨(R u30 Xba 30),XrD,(R u30 Xba 30),(R u30 Xba 30)⟩,XfJ⟩,⟨⟨Xds,(R u48 (R (R (R XfK u16 16) u46 46) u47 47) 48),Xds,Xds⟩,⟨Xdt,XrE,Xdt,Xdt⟩,⟨Xbb,(R XrF u16 16),Xbb,Xbb⟩,(R u128 (R u96 (zu 31 1 [27,15,63] (by decide)) 96) 128)⟩,⟨⟨Xdu,XfL,Xdu,Xdu⟩,⟨(R (R (R Xdv u81 81) u84 84) u87 87),XrG,(R (R (R Xdv u81 81) u84 84) u87 87),(R (R (R Xdv u81 81) u84 84) u87 87)⟩,⟨(R Xbc u94 94),XrH,(R Xbc u94 94),(R Xbc u94 94)⟩,XfM⟩,⟨⟨Xdw,XfN,Xdw,Xdw⟩,⟨(R u20 Xdx 20),(R (R (R (R XrI u56 56) u62 62) u120 120) u126 126),(R u20 Xdx 20),(R u20 Xdx 20)⟩,⟨(R u96 Xgc 96),XrJ,(R u96 Xgc 96),(R u96 Xgc 96)⟩,XfO⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p9108 ok9108)
  · have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
    have u1 := (zi 0 0 (by decide))
    have u49 := (zi 48 0 (by decide))
    have u60 := (R u124 (zs 59 (by decide)) 124)
    have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
    have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
    have good : Claims4 f s38206 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 57 1 [61,41,25] (by decide)),(zp false [17,53] [40] 1 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Xcr,(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Xcr⟩,⟨XaZ,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),XaZ,XaZ⟩,⟨(R u43 Xgd 43),(R (zp true [26,28,55] [] 0 0 (by decide)) u56 56),(R u43 Xgd 43),(R u43 Xgd 43)⟩⟩,⟨⟨XrL,(zb 5 4 (by decide)),(zp false [24,53] [40] 1 0 (by decide)),XrL⟩,⟨XrM,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),XrB,XrM⟩,⟨(R u23 XdJ 23),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u23 XdJ 23),(R u23 XdJ 23)⟩,⟨Xge,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Xge,Xge⟩⟩,⟨⟨XrN,(zb 31 5 (by decide)),(zp false [3,17,23] [] 0 0 (by decide)),XrN⟩,⟨Xgf,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Xgf,Xgf⟩,⟨Xgg,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Xgg,Xgg⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨XcZ,(zb 62 3 (by decide)),(zp false [5,24,51] [] 0 0 (by decide)),XcZ⟩,⟨Xgi,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Xgi,Xgi⟩,⟨Xgj,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u96 96),Xgj,Xgj⟩,⟨Xgk,(zp false [6,54] [40] 1 0 (by decide)),Xgk,Xgk⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u128 (R u124 (zu 59 1 [57,63,27] (by decide)) 124) 128),(zp false [18,51] [40] 1 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R XrP u16 16),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R Xrz u16 16),(R XrP u16 16)⟩,⟨(R u30 Xgl 30),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u30 Xgl 30),(R u30 Xgl 30)⟩,⟨Xgm,(R (zp true [26,38,55] [] 0 0 (by decide)) u56 56),Xgm,Xgm⟩⟩,⟨⟨(R XrQ u84 84),(zb 13 2 (by decide)),(zp false [27,57] [40] 1 0 (by decide)),(R XrQ u84 84)⟩,⟨XrR,(zp true [35,41] [32] 0 1 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),XrR⟩,⟨(R u113 Xgn 113),(R (zp true [14,25,61] [] 0 0 (by decide)) u62 62),(R u113 Xgn 113),(R u113 Xgn 113)⟩,⟨(R (R Xeh u16 16) u64 64),(R (zp true [35,41,61] [] 0 0 (by decide)) u62 62),(R (R Xeh u16 16) u64 64),(R (R Xeh u16 16) u64 64)⟩⟩,⟨⟨(R XrS u87 87),XpT,(zp false [3,23,27] [] 0 0 (by decide)),(R XrS u87 87)⟩,⟨(R u23 Xgo 23),(R (zp true [7,21,61] [] 0 0 (by decide)) u62 62),(R u23 Xgo 23),(R u23 Xgo 23)⟩,⟨Xgp,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Xgp,Xgp⟩,⟨(R (R Xgq u56 56) u60 60),(zp false [5,17] [46] 0 1 (by decide)),(R (R Xgq u56 56) u60 60),(R (R Xgq u56 56) u60 60)⟩⟩,⟨⟨Xdp,(R (zp true [7,61] [32] 0 1 (by decide)) u62 62),(zp false [6,9,57] [] 0 0 (by decide)),Xdp⟩,⟨(R u30 Xgr 30),(R Xqu u62 62),(R u30 Xgr 30),(R u30 Xgr 30)⟩,⟨Xgs,(R (R Xqh u56 56) u62 62),Xgs,Xgs⟩,⟨(R (R Xgt u87 87) u127 127),(zp false [9,39] [40] 1 0 (by decide)),(R (R Xgt u87 87) u127 127),(R (R Xgt u87 87) u127 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u128 (zu 61 1 [63,53,45] (by decide)) 128),(zp false [20,39] [40] 1 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨XrU,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(zp false [17,20,23] [] 0 0 (by decide)),XrU⟩,⟨(R u30 Xgu 30),(R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78),(R u30 Xgu 30),(R u30 Xgu 30)⟩,⟨(R u124 Xfe 124),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u124 Xfe 124),(R u124 Xfe 124)⟩⟩,⟨⟨XrV,(zb 18 2 (by decide)),(zp false [33,57] [40] 1 0 (by decide)),XrV⟩,⟨(R XaO u87 87),(R (zp true [41,61] [16] 1 0 (by decide)) u62 62),(R XaO u87 87),(R XaO u87 87)⟩,⟨Xfq,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u96 96) u127 127),Xfq,Xfq⟩,⟨Xeo,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Xeo,Xeo⟩⟩,⟨⟨Xdu,(zb 48 0 (by decide)),(zp false [3,39,57] [] 0 0 (by decide)),Xdu⟩,⟨(R u23 Xgv 23),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96),(R u23 Xgv 23),(R u23 Xgv 23)⟩,⟨Xgw,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u84 84),Xgw,Xgw⟩,⟨Xgx,(zp false [5,39] [46] 0 1 (by decide)),Xgx,Xgx⟩⟩,⟨⟨Xbe,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Xbe⟩,⟨(R Xap u94 94),(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),(R Xap u94 94),(R Xap u94 94)⟩,⟨Xgy,(R (zp true [25,28,62] [] 0 0 (by decide)) u127 127),Xgy,Xgy⟩,⟨Xgz,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Xgz,Xgz⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,XrX,(zp false [23,33] [46] 0 1 (by decide)),bk1.2.1.1.2.2.1⟩,⟨XrY,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(zp false [17,27,53] [] 0 0 (by decide)),XrY⟩,⟨(R u23 XgA 23),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R u23 XgA 23),(R u23 XgA 23)⟩,⟨Xfw,(R (R XpK u56 56) u62 62),Xfw,Xfw⟩⟩,⟨⟨XrZ,XrE,(zp false [3,5,33] [] 0 0 (by decide)),XrZ⟩,⟨XgB,(R (R XpG u56 56) u62 62),XgB,XgB⟩,⟨XgC,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84),XgC,XgC⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,17] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Xsa,(zc 9 (by decide)),(zp false [5,17,20] [] 0 0 (by decide)),Xsa⟩,⟨Xay,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Xay,Xay⟩,⟨XgE,(zp true [21,25,41] [] 0 0 (by decide)),XgE,XgE⟩,⟨XgF,(zp false [6,20] [40] 1 0 (by decide)),XgF,XgF⟩⟩,⟨⟨Xsb,(R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78),(zp false [9,24,57] [] 0 0 (by decide)),Xsb⟩,⟨XgG,(R (zp true [11,41,55] [] 0 0 (by decide)) u56 56),XgG,XgG⟩,⟨Xfd,(R (zp true [25,38,61] [] 0 0 (by decide)) u62 62),Xfd,Xfd⟩,⟨(R (R XgH u60 60) u62 62),(zp false [17,18] [40] 1 0 (by decide)),(R (R XgH u60 60) u62 62),(R (R XgH u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,bk43.2.2.2.2.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨bk45.1.1.1.1.2.2,(R (R (zp true [19,61] [32] 0 0 (by decide)) u62 62) u84 84),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk45.1.1.1.1.2.2⟩,⟨XgI,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),XgI,XgI⟩,⟨Xfl,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Xfl,Xfl⟩⟩,⟨⟨Xse,(zb 9 0 (by decide)),(zp false [27,30] [40] 1 0 (by decide)),Xse⟩,⟨(R (R Xbl u84 84) u87 87),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(zp false [18,39,53] [] 0 0 (by decide)),(R (R Xbl u84 84) u87 87)⟩,⟨(R (R XgJ u87 87) u96 96),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R (R XgJ u87 87) u96 96),(R (R XgJ u87 87) u96 96)⟩,⟨(R XdX u78 78),(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),(R XdX u78 78),(R XdX u78 78)⟩⟩,⟨⟨Xbw,(zb 33 2 (by decide)),(zp false [3,17,39] [] 0 0 (by decide)),Xbw⟩,⟨(R Xar u94 94),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R Xar u94 94),(R Xar u94 94)⟩,⟨XgK,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),XgK,XgK⟩,⟨XeM,Xrv,XeM,XeM⟩⟩,⟨⟨XcB,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [5,30,51] [] 0 0 (by decide)),XcB⟩,⟨XgL,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84),XgL,XgL⟩,⟨XeN,(R (zp true [21,35,61] [] 0 0 (by decide)) u62 62),XeN,XeN⟩,⟨(R u23 XgM 23),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u23 XgM 23),(R u23 XgM 23)⟩⟩⟩,⟨⟨⟨(R u65 Xcw 65),(R u124 XqJ 124),(zp false [18,54] [40] 1 0 (by decide)),(R u65 Xcw 65)⟩,⟨(R XbD u16 16),(zp true [25,47] [16] 1 0 (by decide)),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R XbD u16 16)⟩,⟨(R u30 XgN 30),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u30 XgN 30),(R u30 XgN 30)⟩,⟨XdO,(R (zp true [26,41,55] [] 0 0 (by decide)) u56 56),XdO,XdO⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 14 2 (by decide)),(zp false [30,39] [40] 1 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Xdq,(zp true [37,38] [32] 0 1 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),Xdq⟩,⟨XgO,(R (zp true [14,26,55] [] 0 0 (by decide)) u56 56),XgO,XgO⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [37,41,55] [] 0 0 (by decide)) u56 56),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Xsg,(zb 44 0 (by decide)),(zp false [3,23,51] [] 0 0 (by decide)),Xsg⟩,⟨(R u23 XgQ 23),(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),(R u23 XgQ 23),(R u23 XgQ 23)⟩,⟨XgR,(R (R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96) u127 127),XgR,XgR⟩,⟨(R u124 XeU 124),(zp false [5,20] [46] 0 1 (by decide)),(R u124 XeU 124),(R u124 XeU 124)⟩⟩,⟨⟨Xcl,(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Xcl⟩,⟨XgS,(zp true [11,26,37] [] 0 0 (by decide)),XgS,XgS⟩,⟨XgT,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),XgT,XgT⟩,⟨XgU,(zp false [9,54] [40] 1 0 (by decide)),XgU,XgU⟩⟩⟩,⟨⟨⟨XcD,(R XpY u64 64),(zp false [20,53] [46] 0 1 (by decide)),XcD⟩,⟨(R (R Xsh u78 78) u96 96),(zp true [26,41] [32] 0 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Xsh u78 78) u96 96)⟩,⟨(R u30 XeA 30),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u30 XeA 30),(R u30 XeA 30)⟩,⟨XgV,(zp true [28,35,37] [] 0 0 (by decide)),XgV,XgV⟩⟩,⟨⟨Xsi,(zb 20 3 (by decide)),(zp false [39,57] [40] 1 0 (by decide)),Xsi⟩,⟨(R Xaq u87 87),(R (zp true [47,55] [16] 0 0 (by decide)) u56 56),(R Xaq u87 87),(R Xaq u87 87)⟩,⟨XgW,(R (zp true [14,38,61] [] 0 0 (by decide)) u62 62),XgW,XgW⟩,⟨Xfx,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u127 127),Xfx,Xfx⟩⟩,⟨⟨Xsj,(zb 50 3 (by decide)),(zp false [5,6,54] [] 0 0 (by decide)),Xsj⟩,⟨(R u23 XgX 23),(R (zp true [7,38,61] [] 0 0 (by decide)) u62 62),(R u23 XgX 23),(R u23 XgX 23)⟩,⟨XgY,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84),XgY,XgY⟩,⟨XgZ,(zp false [5,53] [46] 0 1 (by decide)),XgZ,XgZ⟩⟩,⟨⟨XbJ,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),(zp false [9,17,24] [] 0 0 (by decide)),XbJ⟩,⟨Xha,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Xha,Xha⟩,⟨Xhb,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Xhb,Xhb⟩,⟨(R u128 Xhc 128),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u128 Xhc 128),(R u128 Xhc 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,Xsl,(zp false [23,53] [40] 1 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Xsm,(zp true [28,41] [32] 0 1 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),Xsm⟩,⟨Xhd,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Xhd,Xhd⟩,⟨Xhe,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Xhe,Xhe⟩⟩,⟨⟨XbU,(zb 27 3 (by decide)),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),XbU⟩,⟨Xhf,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u127 127),Xhf,Xhf⟩,⟨Xhg,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Xhg,Xhg⟩,⟨Xfa,(zp false [3,20] [40] 1 0 (by decide)),Xfa,Xfa⟩⟩,⟨⟨Xsn,(zb 57 3 (by decide)),(zp false [5,17,51] [] 0 0 (by decide)),Xsn⟩,⟨Xhh,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78),Xhh,Xhh⟩,⟨Xhi,(R (zp true [21,25,62] [] 0 0 (by decide)) u127 127),Xhi,Xhi⟩,⟨Xhj,(zp false [6,24] [40] 1 0 (by decide)),Xhj,Xhj⟩⟩,⟨⟨(R XbB u16 16),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(zp false [9,30,54] [] 0 0 (by decide)),(R XbB u16 16)⟩,⟨Xhk,(R (zp true [11,47,61] [] 0 0 (by decide)) u62 62),Xhk,Xhk⟩,⟨Xeb,(R (zp true [25,41,61] [] 0 0 (by decide)) u62 62),Xeb,Xeb⟩,⟨(R u124 Xhl 124),(zp false [17,23] [40] 1 0 (by decide)),(R u124 Xhl 124),(R u124 Xhl 124)⟩⟩⟩⟩,⟨⟨⟨⟨Xcn,(R u124 bk107.2.2.2.1.2.1 124),(zp false [18,24] [40] 1 0 (by decide)),Xcn⟩,⟨Xde,(zp true [21,35] [16] 1 0 (by decide)),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Xde⟩,⟨Xhm,(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u84 84),Xhm,Xhm⟩,⟨Xhn,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u96 96) u127 127),Xhn,Xhn⟩⟩,⟨⟨Xdd,(zb 9 4 (by decide)),(zp false [27,39] [40] 1 0 (by decide)),Xdd⟩,⟨Xda,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96),(zp false [20,23,53] [] 0 0 (by decide)),Xda⟩,⟨(R (R (R Xho u87 87) u96 96) u127 127),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84),(R (R (R Xho u87 87) u96 96) u127 127),(R (R (R Xho u87 87) u96 96) u127 127)⟩,⟨(R u45 Xhp 45),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u96 96),(R u45 Xhp 45),(R u45 Xhp 45)⟩⟩,⟨⟨XcH,(zb 35 1 (by decide)),(zp false [3,18,27] [] 0 0 (by decide)),XcH⟩,⟨(R XaT u94 94),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R XaT u94 94),(R XaT u94 94)⟩,⟨Xhq,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Xhq,Xhq⟩,⟨Xhr,(zp false [3,54] [46] 0 1 (by decide)),Xhr,Xhr⟩⟩,⟨⟨Xso,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),(zp false [5,39,53] [] 0 0 (by decide)),Xso⟩,⟨Xhs,(zp true [11,21,41] [] 0 0 (by decide)),Xhs,Xhs⟩,⟨Xht,(R (zp true [21,37,61] [] 0 0 (by decide)) u62 62),Xht,Xht⟩,⟨(R u23 Xdz 23),(zp false [9,20] [46] 0 1 (by decide)),(R u23 Xdz 23),(R u23 Xdz 23)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,bk45.2.2.2.2.1.2,(zp false [20,23] [46] 0 1 (by decide)),bk1.1.2.1.1.2.2⟩,⟨XcO,(R (zp true [25,55] [32] 0 0 (by decide)) u56 56),(zp false [17,18,20] [] 0 0 (by decide)),XcO⟩,⟨Xhu,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Xhu,Xhu⟩,⟨XeW,(R (zp true [26,47,61] [] 0 0 (by decide)) u62 62),XeW,XeW⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 17 0 (by decide)),(zp false [30,53] [46] 0 1 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Xdx,(R (zp true [37,61] [32] 0 1 (by decide)) u62 62),(zp false [24,27,57] [] 0 0 (by decide)),Xdx⟩,⟨Xhv,(zp true [14,28,35] [] 0 0 (by decide)),Xhv,Xhv⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u127 127),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Xsr,Xss,(zp false [3,27,51] [] 0 0 (by decide)),Xsr⟩,⟨(R u23 Xau 23),(zp true [7,28,37] [] 0 0 (by decide)),(R u23 Xau 23),(R u23 Xau 23)⟩,⟨Xhx,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Xhx,Xhx⟩,⟨(R u124 Xhy 124),(zp false [5,24] [46] 0 1 (by decide)),(R u124 Xhy 124),(R u124 Xhy 124)⟩⟩,⟨⟨(R Xst u78 78),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(zp false [6,17,51] [] 0 0 (by decide)),(R Xst u78 78)⟩,⟨Xhz,(R XqT u62 62),Xhz,Xhz⟩,⟨XhA,(R (zp true [25,26,61] [] 0 0 (by decide)) u62 62),XhA,XhA⟩,⟨(R u128 XhB 128),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u128 XhB 128),(R u128 XhB 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u128 (R u124 (zu 63 1 [61,59,47] (by decide)) 124) 128),(zp false [20,57] [46] 0 1 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [26,55] [32] 0 0 (by decide)) u56 56),XpV,(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u30 Xff 30),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R u30 Xff 30),(R u30 Xff 30)⟩,⟨Xef,(R (zp true [28,38,61] [] 0 0 (by decide)) u62 62),Xef,Xef⟩⟩,⟨⟨Xsw,(zb 23 1 (by decide)),(zp false [51,54] [46] 0 1 (by decide)),Xsw⟩,⟨XhC,(R (zp true [47,61] [16] 0 0 (by decide)) u62 62),XhC,XhC⟩,⟨XhD,(R (zp true [14,47,55] [] 0 0 (by decide)) u56 56),XhD,XhD⟩,⟨XhE,(zp false [23] [40,46] 1 0 (by decide)),XhE,XhE⟩⟩,⟨⟨Xsx,(zb 51 5 (by decide)),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Xsx⟩,⟨XhF,(R (zp true [7,47,61] [] 0 0 (by decide)) u62 62),XhF,XhF⟩,⟨XhG,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),XhG,XhG⟩,⟨XhH,(zp false [5,57] [46] 0 1 (by decide)),XhH,XhH⟩⟩,⟨⟨Xbn,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [9,20,24] [] 0 0 (by decide)),Xbn⟩,⟨XhI,(zp true [11,35,41] [] 0 0 (by decide)),XhI,XhI⟩,⟨(R u109 XhJ 109),(R (R (zp true [25,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R u109 XhJ 109),(R u109 XhJ 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨XcV,(zb 3 2 (by decide)),(zp false [23,57] [40] 1 0 (by decide)),XcV⟩,⟨(R Xsy u84 84),(R (zp true [28,61] [16] 0 0 (by decide)) u62 62),(zp false [17,51,53] [] 0 0 (by decide)),(R Xsy u84 84)⟩,⟨XhL,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78),XhL,XhL⟩,⟨XhM,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96),XhM,XhM⟩⟩,⟨⟨Xsz,(zb 29 3 (by decide)),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Xsz⟩,⟨(R u30 Xba 30),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u30 Xba 30),(R u30 Xba 30)⟩,⟨XhN,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u84 84),XhN,XhN⟩,⟨Xfh,(zp false [3,24] [40] 1 0 (by decide)),Xfh,Xfh⟩⟩,⟨⟨XsA,Xry,(zp false [5,20,23] [] 0 0 (by decide)),XsA⟩,⟨XhO,(zp true [11,14,28] [] 0 0 (by decide)),XhO,XhO⟩,⟨XhP,(zp true [21,26,41] [] 0 0 (by decide)),XhP,XhP⟩,⟨XhQ,(zp false [6,30] [40] 1 0 (by decide)),XhQ,XhQ⟩⟩,⟨⟨XsB,(R (zp true [14,55] [32] 0 1 (by decide)) u56 56),(R XpO u16 16),XsB⟩,⟨Xaj,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u127 127),Xaj,Xaj⟩,⟨XhR,(R (zp true [25,47,62] [] 0 0 (by decide)) u127 127),XhR,XhR⟩,⟨XhS,(zp false [17,27] [40] 1 0 (by decide)),XhS,XhS⟩⟩⟩⟩,⟨⟨⟨⟨Xbm,(R u128 (R u124 (zu 59 1 [58,63,51] (by decide)) 124) 128),(zp false [18,30] [40] 1 0 (by decide)),Xbm⟩,⟨(R XsC u78 78),(R (zp true [21,55] [16] 0 0 (by decide)) u56 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R XsC u78 78)⟩,⟨(R (R XhT u84 84) u96 96),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R (R XhT u84 84) u96 96),(R (R XhT u84 84) u96 96)⟩,⟨XhU,(R (zp true [26,37,55] [] 0 0 (by decide)) u56 56),XhU,XhU⟩⟩,⟨⟨(R Xdl u84 84),Xrw,(zp false [27,53] [40] 1 0 (by decide)),(R Xdl u84 84)⟩,⟨XsD,(R (R (zp true [31,62] [32] 0 1 (by decide)) u96 96) u127 127),(zp false [20,33,39] [] 0 0 (by decide)),XsD⟩,⟨(R u30 XhV 30),(R (zp true [14,21,61] [] 0 0 (by decide)) u62 62),(R u30 XhV 30),(R u30 XhV 30)⟩,⟨XhW,(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u127 127),XhW,XhW⟩⟩,⟨⟨XsE,(zb 38 0 (by decide)),(zp false [3,18,53] [] 0 0 (by decide)),XsE⟩,⟨(R u23 XhX 23),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84),(R u23 XhX 23),(R u23 XhX 23)⟩,⟨XeD,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),XeD,XeD⟩,⟨XhY,(zp false [5,9] [46] 0 1 (by decide)),XhY,XhY⟩⟩,⟨⟨XsF,(R (zp true [7,55] [32] 0 1 (by decide)) u56 56),(zp false [5,51,54] [] 0 0 (by decide)),XsF⟩,⟨XhZ,(zp true [11,25,28] [] 0 0 (by decide)),XhZ,XhZ⟩,⟨XeV,(R (zp true [21,41,55] [] 0 0 (by decide)) u56 56),XeV,XeV⟩,⟨(R (R Xia u87 87) u127 127),(zp false [9,27] [40] 1 0 (by decide)),(R (R Xia u87 87) u127 127),(R (R Xia u87 87) u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,bk109.2.2.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Xct,(R (zp true [25,61] [32] 0 1 (by decide)) u62 62),Xqo,Xct⟩,⟨(R Xet u94 94),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R Xet u94 94),(R Xet u94 94)⟩,⟨(R u124 Xib 124),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u127 127),(R u124 Xib 124),(R u124 Xib 124)⟩⟩,⟨⟨Xbi,(zb 17 4 (by decide)),(zp false [33,39] [40] 1 0 (by decide)),Xbi⟩,⟨XsH,(zp true [38,47] [16] 1 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),XsH⟩,⟨Xic,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Xic,Xic⟩,⟨Xfp,(R (R XqO u56 56) u62 62),Xfp,Xfp⟩⟩,⟨⟨(R XsI u16 16),(zb 47 3 (by decide)),(zp false [3,33,53] [] 0 0 (by decide)),(R XsI u16 16)⟩,⟨(R u23 Xid 23),(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),(R u23 Xid 23),(R u23 Xid 23)⟩,⟨Xie,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u84 84),Xie,Xie⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,30] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨XsJ,(R (zp true [11,61] [32] 0 1 (by decide)) u62 62),(zp false [6,39,54] [] 0 0 (by decide)),XsJ⟩,⟨(R XaM u94 94),(zp true [11,28,37] [] 0 0 (by decide)),(R XaM u94 94),(R XaM u94 94)⟩,⟨Xig,(zp true [25,28,41] [] 0 0 (by decide)),Xig,Xig⟩,⟨Xih,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Xih,Xih⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,XsL,Xqr,bk1.2.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [26,61] [32] 0 0 (by decide)) u62 62),(zp false [17,24,27] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R u30 Xii 30) u62 62),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R (R u30 Xii 30) u62 62),(R (R u30 Xii 30) u62 62)⟩,⟨Xem,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Xem,Xem⟩⟩,⟨⟨XsN,(zb 24 2 (by decide)),(zp false [53,57] [40] 1 0 (by decide)),XsN⟩,⟨(R u30 Xat 30),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R u30 Xat 30),(R u30 Xat 30)⟩,⟨Xij,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u127 127),Xij,Xij⟩,⟨bk49.1.2.1.2.1,(zp false [3,6] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨XsO,(zb 53 3 (by decide)),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),XsO⟩,⟨(R (R (R Xil u84 84) u87 87) u96 96),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R (R (R Xil u84 84) u87 87) u96 96),(R (R (R Xil u84 84) u87 87) u96 96)⟩,⟨Xim,(zp true [21,25,26] [] 0 0 (by decide)),Xim,Xim⟩,⟨(R Xin u56 56),(zp false [6,17] [40] 1 0 (by decide)),(R Xin u56 56),(R Xin u56 56)⟩⟩,⟨⟨Xbt,(R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78),(zp false [9,23,24] [] 0 0 (by decide)),Xbt⟩,⟨Xio,(zp true [11,38,41] [] 0 0 (by decide)),Xio,Xio⟩,⟨Xip,(R (zp true [25,37,61] [] 0 0 (by decide)) u62 62),Xip,Xip⟩,⟨Xiq,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),Xiq,Xiq⟩⟩⟩,⟨⟨⟨XsP,(zb 5 0 (by decide)),(zp false [24,33] [40] 1 0 (by decide)),XsP⟩,⟨XsQ,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),(zp false [18,23,30] [] 0 0 (by decide)),XsQ⟩,⟨(R u23 Xir 23),(R (R (R XpH u56 56) u62 62) u78 78),(R u23 Xir 23),(R u23 Xir 23)⟩,⟨Xis,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u96 96),Xis,Xis⟩⟩,⟨⟨XsR,(zb 31 0 (by decide)),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),XsR⟩,⟨XaA,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),XaA,XaA⟩,⟨Xit,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),Xit,Xit⟩,⟨Xei,(zp false [3,30] [40] 1 0 (by decide)),Xei,Xei⟩⟩,⟨⟨bk1.2.2.2.2.1.2,XqH,(zp false [5,23,27] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Xiu,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Xiu,Xiu⟩,⟨Xiv,(zp true [21,28,47] [] 0 0 (by decide)),Xiv,Xiv⟩,⟨Xiw,(zp false [6,51] [40] 1 0 (by decide)),Xiw,Xiw⟩⟩,⟨⟨Xbh,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R XqL u16 16),Xbh⟩,⟨Xaw,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78),Xaw,Xaw⟩,⟨Xix,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Xix,Xix⟩,⟨(R u124 XeP 124),(zp false [17,33] [40] 1 0 (by decide)),(R u124 XeP 124),(R u124 XeP 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,XpW,(zp false [17,53] [46] 0 1 (by decide)),bk1.1.1.1.2.1⟩,⟨XcW,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),XcW⟩,⟨Xiy,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Xiy,Xiy⟩,⟨Xiz,(R (zp true [26,28,61] [] 0 0 (by decide)) u62 62),Xiz,Xiz⟩⟩,⟨⟨XsU,(zb 5 5 (by decide)),(zp false [24,54] [40] 1 0 (by decide)),XsU⟩,⟨XsV,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Xqi,XsV⟩,⟨Xen,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Xen,Xen⟩,⟨XfD,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u96 96),XfD,XfD⟩⟩,⟨⟨(R u23 XsW 23),Xga,(zp false [3,17,27] [] 0 0 (by decide)),(R u23 XsW 23)⟩,⟨XiA,(zp true [7,14,35] [] 0 0 (by decide)),XiA,XiA⟩,⟨XfF,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u84 84),XfF,XfF⟩,⟨bk49.2.1.1.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Xbq,XpP,(zp false [5,27,39] [] 0 0 (by decide)),Xbq⟩,⟨(R u30 Xaf 30),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u30 Xaf 30),(R u30 Xaf 30)⟩,⟨XiC,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96),XiC,XiC⟩,⟨XiD,(zp false [6,54] [46] 0 1 (by decide)),XiD,XiD⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u124 (zu 59 1 [57,51,27] (by decide)) 124),(zp false [18,51] [46] 0 1 (by decide)),bk65.1.1.2.2.1.2⟩,⟨XsY,(zp true [25,26] [16] 1 0 (by decide)),(R Xqg u16 16),XsY⟩,⟨(R u30 XiE 30),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R u30 XiE 30),(R u30 XiE 30)⟩,⟨Xft,(R (zp true [26,38,61] [] 0 0 (by decide)) u62 62),Xft,Xft⟩⟩,⟨⟨(R XsZ u84 84),(zb 13 3 (by decide)),(zp false [27,57] [46] 0 1 (by decide)),(R XsZ u84 84)⟩,⟨Xbz,(R (zp true [35,61] [16] 1 0 (by decide)) u62 62),(zp false [23,27,30] [] 0 0 (by decide)),Xbz⟩,⟨(R u113 XiF 113),(zp true [14,26,28] [] 0 0 (by decide)),(R u113 XiF 113),(R u113 XiF 113)⟩,⟨(R (R XiG u16 16) u64 64),(R (zp true [35,47,61] [] 0 0 (by decide)) u62 62),(R (R XiG u16 16) u64 64),(R (R XiG u16 16) u64 64)⟩⟩,⟨⟨Xta,(zb 41 2 (by decide)),(zp false [3,23,30] [] 0 0 (by decide)),Xta⟩,⟨(R u23 XiH 23),(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),(R u23 XiH 23),(R u23 XiH 23)⟩,⟨XiI,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),XiI,XiI⟩,⟨(R (R XiJ u56 56) u60 60),(zp false [5,18] [40] 1 0 (by decide)),(R (R XiJ u56 56) u60 60),(R (R XiJ u56 56) u60 60)⟩⟩,⟨⟨Xtb,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Xtb⟩,⟨XiK,(R (zp true [11,25,62] [] 0 0 (by decide)) u127 127),XiK,XiK⟩,⟨XiL,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u127 127),XiL,XiL⟩,⟨XiM,(zp false [9,51] [40] 1 0 (by decide)),XiM,XiM⟩⟩⟩,⟨⟨⟨Xdb,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94),(zp false [20,39] [46] 0 1 (by decide)),Xdb⟩,⟨(R (R Xtc u78 78) u96 96),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Xtc u78 78) u96 96)⟩,⟨(R u30 XiN 30),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78),(R u30 XiN 30),(R u30 XiN 30)⟩,⟨XiO,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u96 96),XiO,XiO⟩⟩,⟨⟨Xtd,(zb 18 5 (by decide)),(zp false [39,51] [40] 1 0 (by decide)),Xtd⟩,⟨(R XiP u87 87),(R (zp true [41,61] [32] 0 1 (by decide)) u62 62),(R XiP u87 87),(R XiP u87 87)⟩,⟨XdL,(zp true [14,35,47] [] 0 0 (by decide)),XdL,XdL⟩,⟨XeS,(R (R Xrn u56 56) u62 62),XeS,XeS⟩⟩,⟨⟨Xte,(zb 48 2 (by decide)),(zp false [3,51,53] [] 0 0 (by decide)),Xte⟩,⟨(R u23 XiQ 23),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u96 96) u127 127),(R u23 XiQ 23),(R u23 XiQ 23)⟩,⟨XiR,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84),XiR,XiR⟩,⟨XdT,(zp false [5,51] [40] 1 0 (by decide)),XdT,XdT⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R Xrf u16 16),bk43.1.1.2.1.1⟩,⟨XiS,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),XiS,XiS⟩,⟨XiT,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),XiT,XiT⟩,⟨(R u128 XiU 128),(R Xqd u16 16),(R u128 XiU 128),(R u128 XiU 128)⟩⟩⟩,⟨⟨⟨Xdr,(zb 0 4 (by decide)),(zp false [23,39] [40] 1 0 (by decide)),Xdr⟩,⟨Xtg,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),(zp false [17,27,57] [] 0 0 (by decide)),Xtg⟩,⟨XiV,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78),XiV,XiV⟩,⟨XiW,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u127 127),XiW,XiW⟩⟩,⟨⟨Xth,XpN,(zp false [3,5,39] [] 0 0 (by decide)),Xth⟩,⟨XiX,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u127 127),XiX,XiX⟩,⟨Xew,(R (zp true [19,25,26] [] 0 0 (by decide)) u84 84),Xew,Xew⟩,⟨bk49.1.2.2.2.2.1,XpX,bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Xti,(zb 57 0 (by decide)),(zp false [5,17,23] [] 0 0 (by decide)),Xti⟩,⟨XiZ,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),XiZ,XiZ⟩,⟨Xja,(zp true [21,25,47] [] 0 0 (by decide)),Xja,Xja⟩,⟨Xjb,(zp false [6,20] [46] 0 1 (by decide)),Xjb,Xjb⟩⟩,⟨⟨Xtj,(R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78),(zp false [9,27,30] [] 0 0 (by decide)),Xtj⟩,⟨Xjc,(R (zp true [11,41,61] [] 0 0 (by decide)) u62 62),Xjc,Xjc⟩,⟨Xjd,(R (zp true [25,38,62] [] 0 0 (by decide)) u127 127),Xjd,Xjd⟩,⟨(R Xje u60 60),XrD,(R Xje u60 60),(R Xje u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xtk 1),bk43.2.2.2.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),(R u1 Xtk 1)⟩,⟨bk45.1.1.1.1.2.1,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk45.1.1.1.1.2.1⟩,⟨Xjf,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Xjf,Xjf⟩,⟨XdF,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),XdF,XdF⟩⟩,⟨⟨Xtm,(zb 9 1 (by decide)),(zp false [27,30] [46] 0 1 (by decide)),Xtm⟩,⟨(R Xtn u84 84),(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u96 96),(zp false [18,51,53] [] 0 0 (by decide)),(R Xtn u84 84)⟩,⟨(R (R (R Xjg u87 87) u96 96) u127 127),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R (R (R Xjg u87 87) u96 96) u127 127),(R (R (R Xjg u87 87) u96 96) u127 127)⟩,⟨(R u45 Xjh 45),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u96 96),(R u45 Xjh 45),(R u45 Xjh 45)⟩⟩,⟨⟨Xto,(zb 33 3 (by decide)),(zp false [3,17,51] [] 0 0 (by decide)),Xto⟩,⟨Xji,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u84 84) u96 96),Xji,Xji⟩,⟨Xjj,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Xjj,Xjj⟩,⟨Xfr,(zp false [3,53] [40] 1 0 (by decide)),Xfr,Xfr⟩⟩,⟨⟨Xtp,(zp true [7,14] [32] 0 1 (by decide)),(zp false [5,33,39] [] 0 0 (by decide)),Xtp⟩,⟨(R u30 Xas 30),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R u30 Xas 30),(R u30 Xas 30)⟩,⟨Xjk,(zp true [21,37,38] [] 0 0 (by decide)),Xjk,Xjk⟩,⟨Xjl,(zp false [9,17] [40] 1 0 (by decide)),Xjl,Xjl⟩⟩⟩,⟨⟨⟨Xtq,(zs 60 (by decide)),(zp false [18,54] [46] 0 1 (by decide)),Xtq⟩,⟨(R Xci u16 16),(zp true [25,47] [32] 0 1 (by decide)),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R Xci u16 16)⟩,⟨Xjm,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Xjm,Xjm⟩,⟨Xes,(R (zp true [26,41,61] [] 0 0 (by decide)) u62 62),Xes,Xes⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 14 3 (by decide)),(zp false [30,39] [46] 0 1 (by decide)),bk1.2.2.1.2.2.2⟩,⟨XbH,(R (zp true [37,55] [16] 0 0 (by decide)) u56 56),(zp false [23,27,54] [] 0 0 (by decide)),XbH⟩,⟨Xjn,(R Xra u62 62),Xjn,Xjn⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [37,41,61] [] 0 0 (by decide)) u62 62),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Xts,Xqs,(zp false [3,23,53] [] 0 0 (by decide)),Xts⟩,⟨(R u23 Xjp 23),(R (zp true [7,26,55] [] 0 0 (by decide)) u56 56),(R u23 Xjp 23),(R u23 Xjp 23)⟩,⟨Xjq,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Xjq,Xjq⟩,⟨(R u124 Xjr 124),(zp false [5,23] [40] 1 0 (by decide)),(R u124 Xjr 124),(R u124 Xjr 124)⟩⟩,⟨⟨Xtt,(zp true [11,25] [32] 0 1 (by decide)),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Xtt⟩,⟨Xal,(zp true [11,26,41] [] 0 0 (by decide)),Xal,Xal⟩,⟨Xjs,(zp true [25,26,41] [] 0 0 (by decide)),Xjs,Xjs⟩,⟨(R u128 Xjt 128),(zp false [9,57] [40] 1 0 (by decide)),(R u128 Xjt 128),(R u128 Xjt 128)⟩⟩⟩,⟨⟨⟨Xdj,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),(zp false [20,54] [40] 1 0 (by decide)),Xdj⟩,⟨(R Xtu u96 96),(zp true [26,47] [16] 1 0 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),(R Xtu u96 96)⟩,⟨(R u30 Xju 30),(R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78),(R u30 Xju 30),(R u30 Xju 30)⟩,⟨Xjv,(R (zp true [28,35,61] [] 0 0 (by decide)) u62 62),Xjv,Xjv⟩⟩,⟨⟨Xtv,(zb 20 5 (by decide)),(zp false [51,53] [40] 1 0 (by decide)),Xtv⟩,⟨XaD,(R (zp true [47,55] [16] 1 0 (by decide)) u56 56),XaD,XaD⟩,⟨XeT,(zp true [14,41,47] [] 0 0 (by decide)),XeT,XeT⟩,⟨Xjw,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u127 127),Xjw,Xjw⟩⟩,⟨⟨XbP,(zb 51 1 (by decide)),(zp false [5,9,30] [] 0 0 (by decide)),XbP⟩,⟨Xjx,(R (zp true [7,41,55] [] 0 0 (by decide)) u56 56),Xjx,Xjx⟩,⟨Xjy,(R (R (zp true [19,41,62] [] 0 0 (by decide)) u84 84) u127 127),Xjy,Xjy⟩,⟨Xjz,(zp false [5,54] [40] 1 0 (by decide)),Xjz,Xjz⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),(zp false [9,17,27] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨XjA,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u96 96),XjA,XjA⟩,⟨(R u45 XfA 45),(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),(R u45 XfA 45),(R u45 XfA 45)⟩,⟨XjB,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),XjB,XjB⟩⟩⟩,⟨⟨⟨XbL,Xga,(zp false [23,53] [46] 0 1 (by decide)),XbL⟩,⟨Xbx,(R (zp true [28,55] [16] 0 0 (by decide)) u56 56),(zp false [17,33,51] [] 0 0 (by decide)),Xbx⟩,⟨XjC,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78),XjC,XjC⟩,⟨XjD,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),XjD,XjD⟩⟩,⟨⟨Xtx,(zb 29 0 (by decide)),(zp false [3,9,30] [] 0 0 (by decide)),Xtx⟩,⟨(R u30 Xax 30),(zp true [7,11,14] [] 0 0 (by decide)),(R u30 Xax 30),(R u30 Xax 30)⟩,⟨XjE,(R (zp true [19,25,37] [] 0 0 (by decide)) u84 84),XjE,XjE⟩,⟨XfE,(zp false [3,20] [46] 0 1 (by decide)),XfE,XfE⟩⟩,⟨⟨Xty,(zb 57 4 (by decide)),(zp false [5,17,53] [] 0 0 (by decide)),Xty⟩,⟨XaL,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78),XaL,XaL⟩,⟨XjF,(zp true [21,26,35] [] 0 0 (by decide)),XjF,XjF⟩,⟨XjG,(zp false [6,24] [46] 0 1 (by decide)),XjG,XjG⟩⟩,⟨⟨(R Xcg u16 16),(zp true [14,35] [32] 0 1 (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),(R Xcg u16 16)⟩,⟨XjH,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),XjH,XjH⟩,⟨XeF,(R (zp true [25,41,62] [] 0 0 (by decide)) u127 127),XeF,XeF⟩,⟨(R u124 XjI 124),XpM,(R u124 XjI 124),(R u124 XjI 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,bk107.2.2.1.2.2.2,(zp false [18,24] [46] 0 1 (by decide)),bk65.1.1.1.1.1⟩,⟨Xbv,(zp true [21,37] [16] 1 0 (by decide)),(R Xrr u16 16),Xbv⟩,⟨(R u124 XaN 124),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84),(R u124 XaN 124),(R u124 XaN 124)⟩,⟨XjJ,(R (zp true [26,35,55] [] 0 0 (by decide)) u56 56),XjJ,XjJ⟩⟩,⟨⟨Xbu,(zb 9 5 (by decide)),(zp false [27,39] [46] 0 1 (by decide)),Xbu⟩,⟨XtA,(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u96 96),(zp false [20,24,27] [] 0 0 (by decide)),XtA⟩,⟨(R (R XjK u87 87) u127 127),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R (R XjK u87 87) u127 127),(R (R XjK u87 87) u127 127)⟩,⟨(R u109 XjL 109),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96),(R u109 XjL 109),(R u109 XjL 109)⟩⟩,⟨⟨XtB,(zb 35 2 (by decide)),(zp false [3,18,30] [] 0 0 (by decide)),XtB⟩,⟨(R u23 XjM 23),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u23 XjM 23),(R u23 XjM 23)⟩,⟨XjN,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),XjN,XjN⟩,⟨XjO,(zp false [3,57] [40] 1 0 (by decide)),XjO,XjO⟩⟩,⟨⟨XtC,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(zp false [5,39,54] [] 0 0 (by decide)),XtC⟩,⟨(R u30 Xai 30),(R (zp true [11,21,55] [] 0 0 (by decide)) u56 56),(R u30 Xai 30),(R u30 Xai 30)⟩,⟨XdN,(R (zp true [21,37,62] [] 0 0 (by decide)) u127 127),XdN,XdN⟩,⟨XjP,(zp false [9,23] [40] 1 0 (by decide)),XjP,XjP⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,bk109.2.2.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Xdt,(R (zp true [25,55] [32] 0 1 (by decide)) u56 56),XrH,Xdt⟩,⟨Xfv,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78),Xfv,Xfv⟩,⟨(R u124 XfB 124),(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),(R u124 XfB 124),(R u124 XfB 124)⟩⟩,⟨⟨XcN,(zb 17 1 (by decide)),(zp false [30,54] [40] 1 0 (by decide)),XcN⟩,⟨Xbf,(R (zp true [37,62] [16] 1 0 (by decide)) u127 127),(zp false [27,39,51] [] 0 0 (by decide)),Xbf⟩,⟨XjQ,(R (zp true [14,28,55] [] 0 0 (by decide)) u56 56),XjQ,XjQ⟩,⟨bk49.1.2.1.1.2.1,(R (zp true [38,41,55] [] 0 0 (by decide)) u56 56),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨XtE,XqR,(zp false [3,30,39] [] 0 0 (by decide)),XtE⟩,⟨(R u23 XjS 23),(R (zp true [7,28,55] [] 0 0 (by decide)) u56 56),(R u23 XjS 23),(R u23 XjS 23)⟩,⟨XjT,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84),XjT,XjT⟩,⟨(R Xfz u84 84),(zp false [5,27] [40] 1 0 (by decide)),(R Xfz u84 84),(R Xfz u84 84)⟩⟩,⟨⟨XtF,(zp true [11,35] [32] 0 1 (by decide)),(zp false [6,17,53] [] 0 0 (by decide)),XtF⟩,⟨XjU,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),XjU,XjU⟩,⟨XjV,(R (zp true [25,26,62] [] 0 0 (by decide)) u127 127),XjV,XjV⟩,⟨(R u128 XjW 128),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u128 XjW 128),(R u128 XjW 128)⟩⟩⟩,⟨⟨⟨XcL,(R u128 (R u124 (zu 63 1 [59,55,47] (by decide)) 124) 128),(zp false [23,24] [40] 1 0 (by decide)),XcL⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [26,55] [32] 0 1 (by decide)) u56 56),Xqv,(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u30 XjX 30),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u96 96),(R u30 XjX 30),(R u30 XjX 30)⟩,⟨XeI,(zp true [28,41,47] [] 0 0 (by decide)),XeI,XeI⟩⟩,⟨⟨XtH,(zb 23 2 (by decide)),(zp false [51,57] [40] 1 0 (by decide)),XtH⟩,⟨(R u30 Xag 30),(R (zp true [47,61] [32] 0 0 (by decide)) u62 62),(R u30 Xag 30),(R u30 Xag 30)⟩,⟨XjY,(R (zp true [14,47,61] [] 0 0 (by decide)) u62 62),XjY,XjY⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,5] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨XtI,(zb 53 0 (by decide)),(R Xqz u16 16),XtI⟩,⟨(R Xka u56 56),(R (R Xrl u56 56) u62 62),(R Xka u56 56),(R Xka u56 56)⟩,⟨Xkb,(R (R (R XpI u56 56) u62 62) u84 84),Xkb,Xkb⟩,⟨Xkc,(zp false [6,9] [40] 1 0 (by decide)),Xkc,Xkc⟩⟩,⟨⟨XbS,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [9,20,27] [] 0 0 (by decide)),XbS⟩,⟨XaC,(R (zp true [11,35,61] [] 0 0 (by decide)) u62 62),XaC,XaC⟩,⟨(R u109 Xey 109),(R (zp true [25,35,55] [] 0 0 (by decide)) u56 56),(R u109 Xey 109),(R u109 Xey 109)⟩,⟨bk49.2.2.2.2.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨XtJ,(zb 3 4 (by decide)),(zp false [23,57] [46] 0 1 (by decide)),XtJ⟩,⟨(R Xdo u84 84),(R (zp true [28,61] [16] 1 0 (by decide)) u62 62),(zp false [17,51,54] [] 0 0 (by decide)),(R Xdo u84 84)⟩,⟨(R u23 Xke 23),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),(R u23 Xke 23),(R u23 Xke 23)⟩,⟨Xkf,(R (R (zp true [31,35,62] [] 0 0 (by decide)) u96 96) u127 127),Xkf,Xkf⟩⟩,⟨⟨(R XtK u78 78),(zb 29 4 (by decide)),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R XtK u78 78)⟩,⟨Xaa,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Xaa,Xaa⟩,⟨Xkg,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84),Xkg,Xkg⟩,⟨XfL,(zp false [3,24] [46] 0 1 (by decide)),XfL,XfL⟩⟩,⟨⟨XtL,XsL,(zp false [5,20,39] [] 0 0 (by decide)),XtL⟩,⟨Xbb,(zp true [11,14,47] [] 0 0 (by decide)),Xbb,Xbb⟩,⟨Xkh,(R (zp true [21,26,55] [] 0 0 (by decide)) u56 56),Xkh,Xkh⟩,⟨Xki,(zp false [6,30] [46] 0 1 (by decide)),Xki,Xki⟩⟩,⟨⟨XtM,(R (zp true [14,61] [16] 0 0 (by decide)) u62 62),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),XtM⟩,⟨Xkj,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Xkj,Xkj⟩,⟨XfO,(R (R Xrg u56 56) u62 62),XfO,XfO⟩,⟨(R u124 Xkk 124),Xql,(R u124 Xkk 124),(R u124 Xkk 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u128 (R u124 (zu 59 1 [58,63,27] (by decide)) 124) 128),(zp false [18,30] [46] 0 1 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u30 XtO 30),(R (zp true [21,61] [16] 1 0 (by decide)) u62 62),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R u30 XtO 30)⟩,⟨Xkl,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Xkl,Xkl⟩,⟨Xkm,(R (zp true [26,37,61] [] 0 0 (by decide)) u62 62),Xkm,Xkm⟩⟩,⟨⟨XtP,(zb 11 5 (by decide)),(zp false [27,53] [46] 0 1 (by decide)),XtP⟩,⟨XcC,(zp true [35,37] [32] 0 1 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),XcC⟩,⟨(R (R Xkn u16 16) u64 64),(zp true [14,25,26] [] 0 0 (by decide)),(R (R Xkn u16 16) u64 64),(R (R Xkn u16 16) u64 64)⟩,⟨(R Xko u64 64),(zp true [35,37,41] [] 0 0 (by decide)),(R Xko u64 64),(R Xko u64 64)⟩⟩,⟨⟨(R XbE u87 87),(zb 38 3 (by decide)),(zp false [3,20,33] [] 0 0 (by decide)),(R XbE u87 87)⟩,⟨(R u23 Xkp 23),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R u23 Xkp 23),(R u23 Xkp 23)⟩,⟨Xkq,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Xkq,Xkq⟩,⟨Xkr,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Xkr,Xkr⟩⟩,⟨⟨XtQ,(R (zp true [7,61] [16] 0 0 (by decide)) u62 62),(zp false [5,51,57] [] 0 0 (by decide)),XtQ⟩,⟨Xks,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Xks,Xks⟩,⟨Xkt,(R (zp true [21,41,61] [] 0 0 (by decide)) u62 62),Xkt,Xkt⟩,⟨(R Xku u87 87),(zp false [9,30] [40] 1 0 (by decide)),(R Xku u87 87),(R Xku u87 87)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,bk109.2.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk1.1.2.2.1.2.2⟩,⟨XcY,(R (zp true [25,62] [16] 1 0 (by decide)) u127 127),XqN,XcY⟩,⟨(R XeX u94 94),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R XeX u94 94),(R XeX u94 94)⟩,⟨Xkv,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Xkv,Xkv⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 17 5 (by decide)),(zp false [33,51] [40] 1 0 (by decide)),bk65.2.2.2.1.1⟩,⟨XbK,(R (zp true [38,55] [32] 0 1 (by decide)) u56 56),(zp false [33,51,53] [] 0 0 (by decide)),XbK⟩,⟨Xkw,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Xkw,Xkw⟩,⟨XdK,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u127 127),XdK,XdK⟩⟩,⟨⟨(R Xcj u16 16),(zb 47 4 (by decide)),(zp false [3,39,51] [] 0 0 (by decide)),(R Xcj u16 16)⟩,⟨(R u23 Xkx 23),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R u23 Xkx 23),(R u23 Xkx 23)⟩,⟨Xky,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84),Xky,Xky⟩,⟨bk49.2.2.1.2.2.2,(zp false [5,33] [40] 1 0 (by decide)),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(zp false [6,51,53] [] 0 0 (by decide)),bk43.1.1.1.2.1.1⟩,⟨(R Xbc u94 94),(zp true [11,28,41] [] 0 0 (by decide)),(R Xbc u94 94),(R Xbc u94 94)⟩,⟨XkA,(zp true [25,28,47] [] 0 0 (by decide)),XkA,XkA⟩,⟨XkB,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),XkB,XkB⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,XtV,(zp false [23,30] [40] 1 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [26,61] [32] 0 1 (by decide)) u62 62),(zp false [17,24,57] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R u30 XkC 30) u62 62),(R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78),(R (R u30 XkC 30) u62 62),(R (R u30 XkC 30) u62 62)⟩,⟨XkD,(R (zp true [28,47,55] [] 0 0 (by decide)) u56 56),XkD,XkD⟩⟩,⟨⟨XtX,(zb 24 3 (by decide)),(zp false [53,57] [46] 0 1 (by decide)),XtX⟩,⟨(R u30 XaH 30),(R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u62 62),(R u30 XaH 30),(R u30 XaH 30)⟩,⟨XkE,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u96 96),XkE,XkE⟩,⟨bk49.1.2.2.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨XtY,(zb 53 4 (by decide)),(R Xrx u16 16),XtY⟩,⟨(R (R XkG u87 87) u96 96),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R (R XkG u87 87) u96 96),(R (R XkG u87 87) u96 96)⟩,⟨XkH,(zp true [21,25,28] [] 0 0 (by decide)),XkH,XkH⟩,⟨(R XkI u62 62),(zp false [6,17] [46] 0 1 (by decide)),(R XkI u62 62),(R XkI u62 62)⟩⟩,⟨⟨XbY,(R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78),(zp false [9,23,27] [] 0 0 (by decide)),XbY⟩,⟨XkJ,(R (zp true [11,38,61] [] 0 0 (by decide)) u62 62),XkJ,XkJ⟩,⟨XkK,(R (zp true [25,37,62] [] 0 0 (by decide)) u127 127),XkK,XkK⟩,⟨XdG,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),XdG,XdG⟩⟩⟩,⟨⟨⟨Xbo,(zb 5 1 (by decide)),(zp false [24,39] [40] 1 0 (by decide)),Xbo⟩,⟨(R u23 Xck 23),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),XqD,(R u23 Xck 23)⟩,⟨(R u23 Xeg 23),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u127 127),(R u23 Xeg 23),(R u23 Xeg 23)⟩,⟨XkL,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96),XkL,XkL⟩⟩,⟨⟨(R u23 XtZ 23),(zb 31 1 (by decide)),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u23 XtZ 23)⟩,⟨XkM,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78),XkM,XkM⟩,⟨XkN,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),XkN,XkN⟩,⟨XkO,(zp false [3,30] [46] 0 1 (by decide)),XkO,XkO⟩⟩,⟨⟨bk1.2.2.2.1.2.1,XfZ,(zp false [5,23,39] [] 0 0 (by decide)),bk1.2.2.2.1.2.1⟩,⟨XaB,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),XaB,XaB⟩,⟨XkP,(R (zp true [21,28,55] [] 0 0 (by decide)) u56 56),XkP,XkP⟩,⟨XeE,(zp false [6,51] [46] 0 1 (by decide)),XeE,XeE⟩⟩,⟨⟨Xub,(R (zp true [19,25] [32] 0 1 (by decide)) u84 84),(R XpU u16 16),Xub⟩,⟨XaJ,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78),XaJ,XaJ⟩,⟨XkQ,(zp true [26,28,35] [] 0 0 (by decide)),XkQ,XkQ⟩,⟨(R u124 XkR 124),(zp false [17,39] [40] 1 0 (by decide)),(R u124 XkR 124),(R u124 XkR 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zs 58 (by decide)),(zp false [17,54] [40] 1 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨bk45.1.1.1.1.1,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u84 84),(R Xqt u16 16),bk45.1.1.1.1.1⟩,⟨XkS,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84) u96 96),XkS,XkS⟩,⟨XkT,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),XkT,XkT⟩⟩,⟨⟨Xue,(zb 7 0 (by decide)),(zp false [24,54] [46] 0 1 (by decide)),Xue⟩,⟨(R (R XcQ u84 84) u87 87),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(zp false [18,30,51] [] 0 0 (by decide)),(R (R XcQ u84 84) u87 87)⟩,⟨(R u23 XeR 23),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u23 XeR 23),(R u23 XeR 23)⟩,⟨XkU,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96),XkU,XkU⟩⟩,⟨⟨Xuf,(zb 33 0 (by decide)),(zp false [3,17,30] [] 0 0 (by decide)),Xuf⟩,⟨XkV,(R XqM u62 62),XkV,XkV⟩,⟨XkW,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84),XkW,XkW⟩,⟨XkX,(zp false [3,39] [46] 0 1 (by decide)),XkX,XkX⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 62 5 (by decide)),(zp false [5,27,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨XkY,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),XkY,XkY⟩,⟨Xej,(zp true [21,35,37] [] 0 0 (by decide)),Xej,Xej⟩,⟨XkZ,(zp false [6,57] [40] 1 0 (by decide)),XkZ,XkZ⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u128 (R u124 XpL 124) 128),(zp false [18,53] [40] 1 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R Xui u16 16),(zp true [25,28] [16] 1 0 (by decide)),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R Xui u16 16)⟩,⟨(R u30 Xla 30),(R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78),(R u30 Xla 30),(R u30 Xla 30)⟩,⟨Xlb,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Xlb,Xlb⟩⟩,⟨⟨Xuj,Xqe,(zp false [30,33] [40] 1 0 (by decide)),Xuj⟩,⟨Xce,(R (zp true [35,61] [32] 0 1 (by decide)) u62 62),Xrh,Xce⟩,⟨Xlc,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Xlc,Xlc⟩,⟨(R u128 Xld 128),(R (R Xri u56 56) u62 62),(R u128 Xld 128),(R u128 Xld 128)⟩⟩,⟨⟨Xuk,(zb 42 0 (by decide)),(zp false [3,23,33] [] 0 0 (by decide)),Xuk⟩,⟨(R u23 Xle 23),(R (zp true [7,25,55] [] 0 0 (by decide)) u56 56),(R u23 Xle 23),(R u23 Xle 23)⟩,⟨Xlf,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u84 84) u96 96),Xlf,Xlf⟩,⟨(R u124 Xlg 124),(zp false [5,18] [46] 0 1 (by decide)),(R u124 Xlg 124),(R u124 Xlg 124)⟩⟩,⟨⟨Xul,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Xul⟩,⟨Xlh,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Xlh,Xlh⟩,⟨Xli,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u127 127),Xli,Xli⟩,⟨(R u128 Xlj 128),(zp false [9,53] [40] 1 0 (by decide)),(R u128 Xlj 128),(R u128 Xlj 128)⟩⟩⟩,⟨⟨⟨Xbs,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),(zp false [20,51] [40] 1 0 (by decide)),Xbs⟩,⟨(R Xdg u78 78),(zp true [26,35] [32] 0 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),(R Xdg u78 78)⟩,⟨(R u30 Xlk 30),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R u30 Xlk 30),(R u30 Xlk 30)⟩,⟨Xll,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u96 96),Xll,Xll⟩⟩,⟨⟨Xum,(zb 20 0 (by decide)),(zp false [39,53] [40] 1 0 (by decide)),Xum⟩,⟨(R Xad u87 87),(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),(R Xad u87 87),(R Xad u87 87)⟩,⟨Xep,(R (zp true [14,35,61] [] 0 0 (by decide)) u62 62),Xep,Xep⟩,⟨Xlm,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u127 127),Xlm,Xlm⟩⟩,⟨⟨Xbk,(zb 48 4 (by decide)),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Xbk⟩,⟨(R u23 Xln 23),(zp true [7,35,41] [] 0 0 (by decide)),(R u23 Xln 23),(R u23 Xln 23)⟩,⟨Xlo,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),Xlo,Xlo⟩,⟨Xex,(zp false [5,51] [46] 0 1 (by decide)),Xex,Xex⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),(R XrF u16 16),bk43.1.1.2.1.2.1⟩,⟨Xlp,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Xlp,Xlp⟩,⟨Xlq,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Xlq,Xlq⟩,⟨(R u128 Xlr 128),(R XqF u16 16),(R u128 Xlr 128),(R u128 Xlr 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,Xss,(zp false [23,39] [46] 0 1 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Xup,(zp true [28,35] [32] 0 1 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Xup⟩,⟨Xls,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78),Xls,Xls⟩,⟨Xlt,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u127 127),Xlt,Xlt⟩⟩,⟨⟨Xbp,Xqm,(zp false [3,5,51] [] 0 0 (by decide)),Xbp⟩,⟨(R u30 XaW 30),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u127 127),(R u30 XaW 30),(R u30 XaW 30)⟩,⟨Xlu,(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),Xlu,Xlu⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,18] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Xuq,(zb 57 1 (by decide)),(zp false [5,17,27] [] 0 0 (by decide)),Xuq⟩,⟨Xlw,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Xlw,Xlw⟩,⟨XfM,(R (zp true [21,25,55] [] 0 0 (by decide)) u56 56),XfM,XfM⟩,⟨Xlx,(zp false [6,23] [40] 1 0 (by decide)),Xlx,Xlx⟩⟩,⟨⟨(R Xdk u16 16),(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),(zp false [9,27,57] [] 0 0 (by decide)),(R Xdk u16 16)⟩,⟨Xly,(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),Xly,Xly⟩,⟨Xlz,(zp true [25,41,47] [] 0 0 (by decide)),Xlz,Xlz⟩,⟨(R XlA u62 62),(zp false [17,20] [40] 1 0 (by decide)),(R XlA u62 62),(R XlA u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨Xbd,(R u124 bk107.2.2.2.2.1.1 124),(zp false [18,23] [40] 1 0 (by decide)),Xbd⟩,⟨bk45.1.1.1.2.2.1,(R (R (zp true [19,62] [16] 1 0 (by decide)) u84 84) u127 127),(R XqS u16 16),bk45.1.1.1.2.2.1⟩,⟨(R XlB u60 60),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),(R XlB u60 60),(R XlB u60 60)⟩,⟨XlC,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u96 96),XlC,XlC⟩⟩,⟨⟨Xcy,(zb 9 2 (by decide)),(zp false [27,33] [40] 1 0 (by decide)),Xcy⟩,⟨(R XbQ u87 87),(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u96 96),(zp false [20,23,27] [] 0 0 (by decide)),(R XbQ u87 87)⟩,⟨(R (R XlD u96 96) u127 127),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R (R XlD u96 96) u127 127),(R (R XlD u96 96) u127 127)⟩,⟨(R u45 XlE 45),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96),(R u45 XlE 45),(R u45 XlE 45)⟩⟩,⟨⟨Xcb,(zb 33 4 (by decide)),(zp false [3,17,53] [] 0 0 (by decide)),Xcb⟩,⟨(R XaE u94 94),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R XaE u94 94),(R XaE u94 94)⟩,⟨XlF,(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),XlF,XlF⟩,⟨XdM,(zp false [3,53] [46] 0 1 (by decide)),XdM,XdM⟩⟩,⟨⟨Xdh,(zp true [7,26] [32] 0 1 (by decide)),(zp false [5,33,51] [] 0 0 (by decide)),Xdh⟩,⟨(R u30 XaF 30),(zp true [11,21,25] [] 0 0 (by decide)),(R u30 XaF 30),(R u30 XaF 30)⟩,⟨XlG,(zp true [21,37,41] [] 0 0 (by decide)),XlG,XlG⟩,⟨(R u23 XlH 23),(zp false [9,18] [40] 1 0 (by decide)),(R u23 XlH 23),(R u23 XlH 23)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,bk45.2.2.2.2.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Xut,(R (zp true [25,55] [16] 0 0 (by decide)) u56 56),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Xut⟩,⟨XlI,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),XlI,XlI⟩,⟨XlJ,(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),XlJ,XlJ⟩⟩,⟨⟨Xuu,XqG,(zp false [30,51] [40] 1 0 (by decide)),Xuu⟩,⟨Xcm,(R (zp true [37,55] [32] 0 1 (by decide)) u56 56),(zp false [23,30,53] [] 0 0 (by decide)),Xcm⟩,⟨XlK,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),XlK,XlK⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [37,47,61] [] 0 0 (by decide)) u62 62),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Xuv,(zb 44 2 (by decide)),(zp false [3,24,39] [] 0 0 (by decide)),Xuv⟩,⟨(R u23 Xah 23),(R (zp true [7,26,61] [] 0 0 (by decide)) u62 62),(R u23 Xah 23),(R u23 Xah 23)⟩,⟨XlM,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),XlM,XlM⟩,⟨XlN,(zp false [5,23] [46] 0 1 (by decide)),XlN,XlN⟩⟩,⟨⟨(R Xuw u78 78),(zp true [11,26] [32] 0 1 (by decide)),(zp false [6,17,20] [] 0 0 (by decide)),(R Xuw u78 78)⟩,⟨XlO,(zp true [11,26,47] [] 0 0 (by decide)),XlO,XlO⟩,⟨XlP,(zp true [25,26,47] [] 0 0 (by decide)),XlP,XlP⟩,⟨XlQ,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),XlQ,XlQ⟩⟩⟩,⟨⟨⟨XbA,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [20,54] [46] 0 1 (by decide)),XbA⟩,⟨(R (R Xux u78 78) u96 96),(R (zp true [26,55] [16] 0 0 (by decide)) u56 56),Xrm,(R (R Xux u78 78) u96 96)⟩,⟨(R u30 XlR 30),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78),(R u30 XlR 30),(R u30 XlR 30)⟩,⟨XfI,(R (zp true [28,37,55] [] 0 0 (by decide)) u56 56),XfI,XfI⟩⟩,⟨⟨Xcs,(zb 22 0 (by decide)),(zp false [51,53] [46] 0 1 (by decide)),Xcs⟩,⟨XlS,(R (zp true [47,55] [32] 0 0 (by decide)) u56 56),XlS,XlS⟩,⟨Xfy,(R (zp true [14,41,55] [] 0 0 (by decide)) u56 56),Xfy,Xfy⟩,⟨XlT,(R (R (R XpJ u56 56) u62 62) u127 127),XlT,XlT⟩⟩,⟨⟨Xcu,(zb 51 2 (by decide)),(zp false [5,9,51] [] 0 0 (by decide)),Xcu⟩,⟨XlU,(R (zp true [7,41,61] [] 0 0 (by decide)) u62 62),XlU,XlU⟩,⟨XlV,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u84 84),XlV,XlV⟩,⟨XfG,(zp false [5,54] [46] 0 1 (by decide)),XfG,XfG⟩⟩,⟨⟨Xco,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [9,17,57] [] 0 0 (by decide)),Xco⟩,⟨XlW,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96),XlW,XlW⟩,⟨(R u109 XdU 109),(R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u96 96),(R u109 XdU 109),(R u109 XdU 109)⟩,⟨XlX,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),XlX,XlX⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,XfZ,(zp false [23,54] [40] 1 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Xcc,(R (zp true [28,55] [32] 0 0 (by decide)) u56 56),(zp false [17,39,51] [] 0 0 (by decide)),Xcc⟩,⟨(R u23 XlY 23),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78),(R u23 XlY 23),(R u23 XlY 23)⟩,⟨Xeu,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Xeu,Xeu⟩⟩,⟨⟨(R Xuz u78 78),(zb 29 1 (by decide)),(zp false [3,9,39] [] 0 0 (by decide)),(R Xuz u78 78)⟩,⟨(R u30 XaK 30),(zp true [7,11,41] [] 0 0 (by decide)),(R u30 XaK 30),(R u30 XaK 30)⟩,⟨XlZ,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),XlZ,XlZ⟩,⟨XdY,(zp false [3,23] [40] 1 0 (by decide)),XdY,XdY⟩⟩,⟨⟨XuA,(zb 57 5 (by decide)),(zp false [5,18,39] [] 0 0 (by decide)),XuA⟩,⟨Xma,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),Xma,Xma⟩,⟨Xmb,(zp true [21,26,37] [] 0 0 (by decide)),Xmb,Xmb⟩,⟨Xmc,(zp false [6,27] [40] 1 0 (by decide)),Xmc,Xmc⟩⟩,⟨⟨(R XcM u16 16),(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R XcM u16 16)⟩,⟨XaG,(R (R XqC u56 56) u62 62),XaG,XaG⟩,⟨Xfk,(R (zp true [25,47,55] [] 0 0 (by decide)) u56 56),Xfk,Xfk⟩,⟨(R u124 Xmd 124),(zp false [17,24] [40] 1 0 (by decide)),(R u124 Xmd 124),(R u124 Xmd 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,bk107.2.2.1.2.2.1,(zp false [18,27] [40] 1 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Xca,(zp true [21,38] [16] 1 0 (by decide)),(R Xqa u16 16),Xca⟩,⟨(R u124 Xee 124),(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84) u127 127),(R u124 Xee 124),(R u124 Xee 124)⟩,⟨Xme,(R (zp true [26,35,61] [] 0 0 (by decide)) u62 62),Xme,Xme⟩⟩,⟨⟨XbZ,XqX,(zp false [27,51] [40] 1 0 (by decide)),XbZ⟩,⟨Xbr,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96),(zp false [20,24,57] [] 0 0 (by decide)),Xbr⟩,⟨(R u30 Xmf 30),(zp true [14,21,28] [] 0 0 (by decide)),(R u30 Xmf 30),(R u30 Xmf 30)⟩,⟨(R u109 XeB 109),(R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u62 62) u96 96),(R u109 XeB 109),(R u109 XeB 109)⟩⟩,⟨⟨XuC,(zb 37 1 (by decide)),(zp false [3,18,39] [] 0 0 (by decide)),XuC⟩,⟨(R u23 Xmg 23),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R u23 Xmg 23),(R u23 Xmg 23)⟩,⟨Xmh,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u84 84),Xmh,Xmh⟩,⟨Xeq,(zp false [5,6] [46] 0 1 (by decide)),Xeq,Xeq⟩⟩,⟨⟨Xcd,(zp true [7,37] [32] 0 1 (by decide)),(zp false [5,39,57] [] 0 0 (by decide)),Xcd⟩,⟨(R u30 Xav 30),(R (zp true [11,21,61] [] 0 0 (by decide)) u62 62),(R u30 Xav 30),(R u30 Xav 30)⟩,⟨Xer,(R (zp true [21,38,61] [] 0 0 (by decide)) u62 62),Xer,Xer⟩,⟨Xmi,(zp false [9,23] [46] 0 1 (by decide)),Xmi,Xmi⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,bk109.2.2.2.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Xbj,(R (zp true [25,61] [16] 0 0 (by decide)) u62 62),XpQ,Xbj⟩,⟨Xmj,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78),Xmj,Xmj⟩,⟨XdV,(R (R XrI u56 56) u62 62),XdV,XdV⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 17 2 (by decide)),(zp false [30,54] [46] 0 1 (by decide)),bk65.2.2.1.2.1.1⟩,⟨XuF,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(zp false [27,39,53] [] 0 0 (by decide)),XuF⟩,⟨Xmk,(R (zp true [14,28,61] [] 0 0 (by decide)) u62 62),Xmk,Xmk⟩,⟨(R u49 Xml 49),(R (zp true [38,41,61] [] 0 0 (by decide)) u62 62),(R u49 Xml 49),(R u49 Xml 49)⟩⟩,⟨⟨XuG,Xrq,(zp false [3,30,51] [] 0 0 (by decide)),XuG⟩,⟨(R u23 Xmm 23),(R (zp true [7,28,61] [] 0 0 (by decide)) u62 62),(R u23 Xmm 23),(R u23 Xmm 23)⟩,⟨Xmn,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Xmn,Xmn⟩,⟨Xmo,(zp false [5,27] [46] 0 1 (by decide)),Xmo,Xmo⟩⟩,⟨⟨(R XcR u78 78),(zp true [11,41] [32] 0 1 (by decide)),(zp false [6,20,53] [] 0 0 (by decide)),(R XcR u78 78)⟩,⟨Xmp,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Xmp,Xmp⟩,⟨Xmq,(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),Xmq,Xmq⟩,⟨Xmr,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Xmr,Xmr⟩⟩⟩,⟨⟨⟨XuH,(R u128 (R (R (zl 63 1 [62,61,55,47,31] (by decide)) u96 96) u127 127) 128),(zp false [23,24] [46] 0 1 (by decide)),XuH⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [26,61] [16] 0 0 (by decide)) u62 62),(zp false [17,23,53] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R u30 Xms 30) u62 62),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96),(R (R u30 Xms 30) u62 62),(R (R u30 Xms 30) u62 62)⟩,⟨Xfn,(R (zp true [28,41,55] [] 0 0 (by decide)) u56 56),Xfn,Xfn⟩⟩,⟨⟨XuJ,(zb 23 3 (by decide)),(zp false [53,54] [40] 1 0 (by decide)),XuJ⟩,⟨Xmt,(R (zp true [47,61] [32] 0 1 (by decide)) u62 62),Xmt,Xmt⟩,⟨Xmu,(R (R XrA u56 56) u62 62),Xmu,Xmu⟩,⟨bk49.1.2.2.1.1,(zp false [3,5] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨XuK,(zb 53 1 (by decide)),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),XuK⟩,⟨Xmw,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u127 127),Xmw,Xmw⟩,⟨Xmx,(R (R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u84 84) u127 127),Xmx,Xmx⟩,⟨(R (R Xmy u56 56) u62 62),(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),(R (R Xmy u56 56) u62 62),(R (R Xmy u56 56) u62 62)⟩⟩,⟨⟨Xcx,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(zp false [9,20,54] [] 0 0 (by decide)),Xcx⟩,⟨XaR,(R (zp true [11,37,61] [] 0 0 (by decide)) u62 62),XaR,XaR⟩,⟨Xmz,(R (zp true [25,35,61] [] 0 0 (by decide)) u62 62),Xmz,Xmz⟩,⟨XmA,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),XmA,XmA⟩⟩⟩,⟨⟨⟨XuL,(zb 3 5 (by decide)),(zp false [24,27] [40] 1 0 (by decide)),XuL⟩,⟨(R XbF u84 84),(R (zp true [28,61] [32] 0 0 (by decide)) u62 62),(zp false [17,53,54] [] 0 0 (by decide)),(R XbF u84 84)⟩,⟨XmB,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78),XmB,XmB⟩,⟨XmC,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),XmC,XmC⟩⟩,⟨⟨(R XuM u78 78),(zb 29 5 (by decide)),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R XuM u78 78)⟩,⟨XmD,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),XmD,XmD⟩,⟨XmE,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u84 84) u127 127),XmE,XmE⟩,⟨XmF,(zp false [3,27] [40] 1 0 (by decide)),XmF,XmF⟩⟩,⟨⟨bk1.2.2.2.2.2.1,XtV,(zp false [5,20,51] [] 0 0 (by decide)),bk1.2.2.2.2.2.1⟩,⟨Xab,(R (zp true [11,14,55] [] 0 0 (by decide)) u56 56),Xab,Xab⟩,⟨XmG,(R (zp true [21,26,61] [] 0 0 (by decide)) u62 62),XmG,XmG⟩,⟨XmH,(zp false [6,33] [40] 1 0 (by decide)),XmH,XmH⟩⟩,⟨⟨XuO,(R (zp true [14,61] [32] 0 0 (by decide)) u62 62),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),XuO⟩,⟨XmI,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),XmI,XmI⟩,⟨Xdy,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u127 127),Xdy,Xdy⟩,⟨(R u124 XmJ 124),(zp false [17,30] [40] 1 0 (by decide)),(R u124 XmJ 124),(R u124 XmJ 124)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u128 (R u124 XrC 124) 128),(zp false [18,33] [40] 1 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u30 XuQ 30),(R (zp true [21,61] [32] 0 1 (by decide)) u62 62),(R XqB u16 16),(R u30 XuQ 30)⟩,⟨(R u30 XmK 30),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u30 XmK 30),(R u30 XmK 30)⟩,⟨Xek,(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),Xek,Xek⟩⟩,⟨⟨(R XbC u84 84),(zb 13 0 (by decide)),(zp false [27,54] [40] 1 0 (by decide)),(R XbC u84 84)⟩,⟨XuR,(zp true [35,38] [32] 0 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),XuR⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,25,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R XfK u16 16),(R Xqj u56 56),(R XfK u16 16),(R XfK u16 16)⟩⟩,⟨⟨(R XuS u87 87),(zb 39 1 (by decide)),(zp false [3,20,39] [] 0 0 (by decide)),(R XuS u87 87)⟩,⟨(R u23 XmM 23),(zp true [7,21,35] [] 0 0 (by decide)),(R u23 XmM 23),(R u23 XmM 23)⟩,⟨XmN,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),XmN,XmN⟩,⟨(R (R XmO u56 56) u60 60),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R (R XmO u56 56) u60 60),(R (R XmO u56 56) u60 60)⟩⟩,⟨⟨XuT,(R (zp true [7,61] [16] 1 0 (by decide)) u62 62),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),XuT⟩,⟨(R u30 XmP 30),(zp true [11,25,41] [] 0 0 (by decide)),(R u30 XmP 30),(R u30 XmP 30)⟩,⟨XmQ,(R (zp true [21,47,55] [] 0 0 (by decide)) u56 56),XmQ,XmQ⟩,⟨(R (R Xed u87 87) u127 127),(zp false [9,30] [46] 0 1 (by decide)),(R (R Xed u87 87) u127 127),(R (R Xed u87 87) u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R XqP u127 127),(zp false [20,33] [40] 1 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨XuV,(R (zp true [25,62] [32] 0 1 (by decide)) u127 127),(zp false [17,18,53] [] 0 0 (by decide)),XuV⟩,⟨(R XfC u94 94),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R XfC u94 94),(R XfC u94 94)⟩,⟨(R u124 XmR 124),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u124 XmR 124),(R u124 XmR 124)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 18 0 (by decide)),(zp false [33,53] [40] 1 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Xcp,(R (zp true [38,61] [32] 0 1 (by decide)) u62 62),(zp false [39,51,53] [] 0 0 (by decide)),Xcp⟩,⟨XmS,(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u96 96),XmS,XmS⟩,⟨XmT,(R (zp true [41,47,55] [] 0 0 (by decide)) u56 56),XmT,XmT⟩⟩,⟨⟨(R XcP u16 16),XqA,(zp false [3,39,53] [] 0 0 (by decide)),(R XcP u16 16)⟩,⟨XmU,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),XmU,XmU⟩,⟨XmV,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),XmV,XmV⟩,⟨bk49.2.2.1.2.2.1,(zp false [5,33] [46] 0 1 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Xdw,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Xdw⟩,⟨(R Xac u94 94),(R (zp true [11,28,55] [] 0 0 (by decide)) u56 56),(R Xac u94 94),(R Xac u94 94)⟩,⟨XmX,(R XqI u56 56),XmX,XmX⟩,⟨(R u128 XmY 128),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R u128 XmY 128),(R u128 XmY 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 0 2 (by decide)),(zp false [23,30] [46] 0 1 (by decide)),bk1.2.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),XqU,(R u113 bk65.2.1.1.1.1 113)⟩,⟨XfJ,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78),XfJ,XfJ⟩,⟨XmZ,(R (zp true [28,47,61] [] 0 0 (by decide)) u62 62),XmZ,XmZ⟩⟩,⟨⟨XuZ,(zb 24 4 (by decide)),(zp false [54,57] [40] 1 0 (by decide)),XuZ⟩,⟨Xna,(R (R XpF u56 56) u62 62),Xna,Xna⟩,⟨Xnb,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Xnb,Xnb⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Xva,(zb 53 5 (by decide)),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),Xva⟩,⟨(R (R (R Xnd u84 84) u87 87) u96 96),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R (R (R Xnd u84 84) u87 87) u96 96),(R (R (R Xnd u84 84) u87 87) u96 96)⟩,⟨Xne,(zp true [21,25,35] [] 0 0 (by decide)),Xne,Xne⟩,⟨(R (R Xnf u56 56) u62 62),(zp false [6,18] [40] 1 0 (by decide)),(R (R Xnf u56 56) u62 62),(R (R Xnf u56 56) u62 62)⟩⟩,⟨⟨XcE,(R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78),(zp false [9,23,54] [] 0 0 (by decide)),XcE⟩,⟨Xng,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Xng,Xng⟩,⟨Xnh,(zp true [25,38,41] [] 0 0 (by decide)),Xnh,Xnh⟩,⟨Xni,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Xni,Xni⟩⟩⟩,⟨⟨⟨XbT,(zb 5 2 (by decide)),(zp false [24,51] [40] 1 0 (by decide)),XbT⟩,⟨(R u23 Xvb 23),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Xrb,(R u23 Xvb 23)⟩,⟨XeJ,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u127 127),XeJ,XeJ⟩,⟨Xnj,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u127 127),Xnj,Xnj⟩⟩,⟨⟨(R u23 Xvc 23),(zb 31 2 (by decide)),(zp false [3,17,18] [] 0 0 (by decide)),(R u23 Xvc 23)⟩,⟨XaP,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78),XaP,XaP⟩,⟨Xnk,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Xnk,Xnk⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,33] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 62 1 (by decide)),(zp false [5,23,51] [] 0 0 (by decide)),bk1.2.2.2.2.1.1⟩,⟨XaQ,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),XaQ,XaQ⟩,⟨Xnm,(R (zp true [21,28,61] [] 0 0 (by decide)) u62 62),Xnm,Xnm⟩,⟨Xfj,(zp false [6,53] [40] 1 0 (by decide)),Xfj,Xfj⟩⟩,⟨⟨XbM,(R (R (zp true [19,31] [16] 1 0 (by decide)) u84 84) u96 96),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),XbM⟩,⟨Xnn,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Xnn,Xnn⟩,⟨Xno,(zp true [26,28,37] [] 0 0 (by decide)),Xno,Xno⟩,⟨(R u124 Xfu 124),(zp false [17,51] [40] 1 0 (by decide)),(R u124 Xfu 124),(R u124 Xfu 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,bk43.2.2.2.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk1.1.1.2.1.2.2⟩,⟨bk45.1.1.1.2.1,(R (R (zp true [19,61] [16] 0 0 (by decide)) u62 62) u84 84),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk45.1.1.1.2.1⟩,⟨Xam,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Xam,Xam⟩,⟨Xnp,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Xnp,Xnp⟩⟩,⟨⟨Xvg,Xqy,(zp false [24,57] [40] 1 0 (by decide)),Xvg⟩,⟨(R (R Xdv u84 84) u87 87),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(zp false [18,39,51] [] 0 0 (by decide)),(R (R Xdv u84 84) u87 87)⟩,⟨XeZ,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),XeZ,XeZ⟩,⟨Xnq,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u96 96) u127 127),Xnq,Xnq⟩⟩,⟨⟨(R u23 Xvh 23),(zb 33 1 (by decide)),(zp false [3,17,33] [] 0 0 (by decide)),(R u23 Xvh 23)⟩,⟨(R Xae u94 94),(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),(R Xae u94 94),(R Xae u94 94)⟩,⟨XdZ,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),XdZ,XdZ⟩,⟨Xnr,(zp false [3,51] [40] 1 0 (by decide)),Xnr,Xnr⟩⟩,⟨⟨XbV,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(zp false [5,27,53] [] 0 0 (by decide)),XbV⟩,⟨Xns,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u84 84),Xns,Xns⟩,⟨Xnt,(zp true [21,35,41] [] 0 0 (by decide)),Xnt,Xnt⟩,⟨XfN,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),XfN,XfN⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u128 (R u124 Xqk 124) 128),(zp false [18,53] [46] 0 1 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Xdm u16 16),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R Xdm u16 16)⟩,⟨(R u30 Xnu 30),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78),(R u30 Xnu 30),(R u30 Xnu 30)⟩,⟨Xnv,(zp true [26,41,47] [] 0 0 (by decide)),Xnv,Xnv⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 14 1 (by decide)),(zp false [30,33] [46] 0 1 (by decide)),bk1.2.2.1.2.1.2⟩,⟨XcK,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),XrJ,XcK⟩,⟨Xnw,(zp true [14,26,41] [] 0 0 (by decide)),Xnw,Xnw⟩,⟨Xnx,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u127 127),Xnx,Xnx⟩⟩,⟨⟨Xvk,(zb 42 2 (by decide)),(zp false [3,23,39] [] 0 0 (by decide)),Xvk⟩,⟨(R u23 Xny 23),(R (zp true [7,25,61] [] 0 0 (by decide)) u62 62),(R u23 Xny 23),(R u23 Xny 23)⟩,⟨Xnz,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u96 96),Xnz,Xnz⟩,⟨XnA,(zp false [5,20] [40] 1 0 (by decide)),XnA,XnA⟩⟩,⟨⟨XbG,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),XbG⟩,⟨XnB,(zp true [11,26,35] [] 0 0 (by decide)),XnB,XnB⟩,⟨XnC,(zp true [25,26,28] [] 0 0 (by decide)),XnC,XnC⟩,⟨XnD,(zp false [9,53] [46] 0 1 (by decide)),XnD,XnD⟩⟩⟩,⟨⟨⟨XbX,(R Xro u64 64),(zp false [20,53] [40] 1 0 (by decide)),XbX⟩,⟨(R (R Xvl u78 78) u96 96),(zp true [26,41] [16] 1 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),(R (R Xvl u78 78) u96 96)⟩,⟨(R u30 XdW 30),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u30 XdW 30),(R u30 XdW 30)⟩,⟨XnE,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u96 96) u127 127),XnE,XnE⟩⟩,⟨⟨Xvm,(zb 20 2 (by decide)),(zp false [39,54] [40] 1 0 (by decide)),Xvm⟩,⟨XnF,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),XnF,XnF⟩,⟨XnG,(R (zp true [14,37,61] [] 0 0 (by decide)) u62 62),XnG,XnG⟩,⟨XnH,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u127 127),XnH,XnH⟩⟩,⟨⟨Xvn,(zb 48 5 (by decide)),(zp false [5,6,51] [] 0 0 (by decide)),Xvn⟩,⟨(R u23 XaX 23),(R (zp true [7,37,61] [] 0 0 (by decide)) u62 62),(R u23 XaX 23),(R u23 XaX 23)⟩,⟨XnI,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u84 84),XnI,XnI⟩,⟨Xfc,(zp false [5,53] [40] 1 0 (by decide)),Xfc,Xfc⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.1.1.1.2.1.2⟩,⟨XnJ,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),XnJ,XnJ⟩,⟨XnK,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),XnK,XnK⟩,⟨XnL,(R Xrd u16 16),XnL,XnL⟩⟩⟩,⟨⟨⟨Xbg,(zb 0 5 (by decide)),XqQ,Xbg⟩,⟨Xvp,(zp true [28,41] [16] 1 0 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Xvp⟩,⟨(R u23 XnM 23),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u127 127),(R u23 XnM 23),(R u23 XnM 23)⟩,⟨XdQ,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),XdQ,XdQ⟩⟩,⟨⟨Xvq,(zb 27 0 (by decide)),(zp false [3,6,39] [] 0 0 (by decide)),Xvq⟩,⟨(R u30 Xak 30),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u127 127),(R u30 Xak 30),(R u30 Xak 30)⟩,⟨XnN,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u96 96),XnN,XnN⟩,⟨Xev,(zp false [3,18] [46] 0 1 (by decide)),Xev,Xev⟩⟩,⟨⟨Xvr,(zb 57 2 (by decide)),(zp false [5,17,39] [] 0 0 (by decide)),Xvr⟩,⟨XnO,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),XnO,XnO⟩,⟨XnP,(R (zp true [21,25,61] [] 0 0 (by decide)) u62 62),XnP,XnP⟩,⟨XnQ,(zp false [6,23] [46] 0 1 (by decide)),XnQ,XnQ⟩⟩,⟨⟨(R Xvs u16 16),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(zp false [9,30,39] [] 0 0 (by decide)),(R Xvs u16 16)⟩,⟨XnR,(R (zp true [11,47,55] [] 0 0 (by decide)) u56 56),XnR,XnR⟩,⟨XfH,(R (zp true [25,41,55] [] 0 0 (by decide)) u56 56),XfH,XfH⟩,⟨(R (R XnS u60 60) u62 62),(zp false [17,20] [46] 0 1 (by decide)),(R (R XnS u60 60) u62 62),(R (R XnS u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨XbI,(R u124 bk107.2.2.2.1.2.2 124),Xrk,XbI⟩,⟨Xcz,(zp true [21,25] [32] 0 1 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Xcz⟩,⟨(R XnT u60 60),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),(R XnT u60 60),(R XnT u60 60)⟩,⟨XnU,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96),XnU,XnU⟩⟩,⟨⟨Xvt,(zb 9 3 (by decide)),(zp false [27,33] [46] 0 1 (by decide)),Xvt⟩,⟨Xcv,(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u96 96),(zp false [20,23,51] [] 0 0 (by decide)),Xcv⟩,⟨(R (R (R XnV u87 87) u96 96) u127 127),(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u84 84),(R (R (R XnV u87 87) u96 96) u127 127),(R (R (R XnV u87 87) u96 96) u127 127)⟩,⟨(R u45 XnW 45),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u96 96) u127 127),(R u45 XnW 45),(R u45 XnW 45)⟩⟩,⟨⟨Xvu,(zb 33 5 (by decide)),(zp false [3,18,23] [] 0 0 (by decide)),Xvu⟩,⟨(R XnX u94 94),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R XnX u94 94),(R XnX u94 94)⟩,⟨XnY,(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),XnY,XnY⟩,⟨XnZ,(zp false [3,54] [40] 1 0 (by decide)),XnZ,XnZ⟩⟩,⟨⟨Xby,(zp true [7,28] [32] 0 1 (by decide)),(zp false [5,39,51] [] 0 0 (by decide)),Xby⟩,⟨(R u30 XaU 30),(zp true [11,21,26] [] 0 0 (by decide)),(R u30 XaU 30),(R u30 XaU 30)⟩,⟨Xfs,(R (zp true [21,37,55] [] 0 0 (by decide)) u56 56),Xfs,Xfs⟩,⟨(R u23 Xoa 23),(zp false [9,20] [40] 1 0 (by decide)),(R u23 Xoa 23),(R u23 Xoa 23)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,bk45.2.2.2.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Xvw,(R (zp true [25,55] [16] 1 0 (by decide)) u56 56),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Xvw⟩,⟨Xob,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Xob,Xob⟩,⟨Xoc,(R (zp true [26,47,55] [] 0 0 (by decide)) u56 56),Xoc,Xoc⟩⟩,⟨⟨Xch,Xre,(zp false [30,51] [46] 0 1 (by decide)),Xch⟩,⟨XcS,(R (zp true [37,61] [16] 1 0 (by decide)) u62 62),(zp false [23,30,54] [] 0 0 (by decide)),XcS⟩,⟨Xod,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Xod,Xod⟩,⟨bk49.1.1.2.1.2.2,(R (R Xqp u56 56) u62 62),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Xvx,(zb 44 5 (by decide)),(zp false [3,27,39] [] 0 0 (by decide)),Xvx⟩,⟨(R u23 Xof 23),(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),(R u23 Xof 23),(R u23 Xof 23)⟩,⟨Xog,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Xog,Xog⟩,⟨(R u124 Xoh 124),(zp false [5,24] [40] 1 0 (by decide)),(R u124 Xoh 124),(R u124 Xoh 124)⟩⟩,⟨⟨(R Xvy u78 78),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(zp false [6,17,23] [] 0 0 (by decide)),(R Xvy u78 78)⟩,⟨Xoi,(R (zp true [11,26,55] [] 0 0 (by decide)) u56 56),Xoi,Xoi⟩,⟨Xoj,(R (zp true [25,26,55] [] 0 0 (by decide)) u56 56),Xoj,Xoj⟩,⟨Xok,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Xok,Xok⟩⟩⟩,⟨⟨⟨Xcf,(R u128 (R u124 (zu 63 1 [61,59,55] (by decide)) 124) 128),(zp false [20,57] [40] 1 0 (by decide)),Xcf⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [26,55] [16] 1 0 (by decide)) u56 56),(zp false [17,23,30] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u30 Xol 30),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u30 Xol 30),(R u30 Xol 30)⟩,⟨(R u45 XdA 45),(R (zp true [28,37,61] [] 0 0 (by decide)) u62 62),(R u45 XdA 45),(R u45 XdA 45)⟩⟩,⟨⟨XvA,(zb 22 3 (by decide)),(zp false [51,54] [40] 1 0 (by decide)),XvA⟩,⟨(R u30 XaS 30),(R (zp true [47,55] [32] 0 1 (by decide)) u56 56),(R u30 XaS 30),(R u30 XaS 30)⟩,⟨Xom,(R (zp true [14,41,61] [] 0 0 (by decide)) u62 62),Xom,Xom⟩,⟨(R u113 XdR 113),(zp false [20] [40,46] 1 0 (by decide)),(R u113 XdR 113),(R u113 XdR 113)⟩⟩,⟨⟨XvB,(zb 51 4 (by decide)),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),XvB⟩,⟨Xon,(R (zp true [7,47,55] [] 0 0 (by decide)) u56 56),Xon,Xon⟩,⟨Xoo,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84),Xoo,Xoo⟩,⟨Xea,(zp false [5,57] [40] 1 0 (by decide)),Xea,Xea⟩⟩,⟨⟨XcU,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(zp false [9,18,27] [] 0 0 (by decide)),XcU⟩,⟨Xop,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u96 96) u127 127),Xop,Xop⟩,⟨(R u109 Xoq 109),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96),(R u109 Xoq 109),(R u109 Xoq 109)⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨Xcq,(zb 3 1 (by decide)),(zp false [23,54] [46] 0 1 (by decide)),Xcq⟩,⟨(R XcI u84 84),(R (zp true [28,55] [32] 0 1 (by decide)) u56 56),(zp false [17,39,53] [] 0 0 (by decide)),(R XcI u84 84)⟩,⟨(R u23 Xos 23),(R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78),(R u23 Xos 23),(R u23 Xos 23)⟩,⟨(R u109 XeY 109),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u96 96),(R u109 XeY 109),(R u109 XeY 109)⟩⟩,⟨⟨(R XcA u78 78),(zb 29 2 (by decide)),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R XcA u78 78)⟩,⟨Xot,(R Xqn u62 62),Xot,Xot⟩,⟨Xou,(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),Xou,Xou⟩,⟨XeC,Xqx,XeC,XeC⟩⟩,⟨⟨XvC,XvD,(zp false [5,18,51] [] 0 0 (by decide)),XvC⟩,⟨Xov,(zp true [11,14,25] [] 0 0 (by decide)),Xov,Xov⟩,⟨Xow,(zp true [21,26,38] [] 0 0 (by decide)),Xow,Xow⟩,⟨Xox,(zp false [6,27] [46] 0 1 (by decide)),Xox,Xox⟩⟩,⟨⟨XvE,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),XvE⟩,⟨XaV,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u127 127),XaV,XaV⟩,⟨Xoy,(R (zp true [25,47,61] [] 0 0 (by decide)) u62 62),Xoy,Xoy⟩,⟨Xoz,(zp false [17,24] [46] 0 1 (by decide)),Xoz,Xoz⟩⟩⟩⟩,⟨⟨⟨⟨XcT,(R u128 (R u124 (zu 59 1 [58,57,63] (by decide)) 124) 128),XpS,XcT⟩,⟨XcG,(zp true [21,47] [16] 1 0 (by decide)),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),XcG⟩,⟨(R u124 XdH 124),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u124 XdH 124),(R u124 XdH 124)⟩,⟨XoA,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),XoA,XoA⟩⟩,⟨⟨XcF,(zb 11 1 (by decide)),Xrp,XcF⟩,⟨XbW,(R (R (zp true [31,62] [16] 1 0 (by decide)) u96 96) u127 127),(zp false [20,27,57] [] 0 0 (by decide)),XbW⟩,⟨(R u30 XoB 30),(R (zp true [14,21,55] [] 0 0 (by decide)) u56 56),(R u30 XoB 30),(R u30 XoB 30)⟩,⟨(R u109 Xfg 109),(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u96 96) u127 127),(R u109 Xfg 109),(R u109 Xfg 109)⟩⟩,⟨⟨(R Xdn u87 87),(zb 37 3 (by decide)),(zp false [3,18,51] [] 0 0 (by decide)),(R Xdn u87 87)⟩,⟨(R u23 XoC 23),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u84 84),(R u23 XoC 23),(R u23 XoC 23)⟩,⟨XoD,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84),XoD,XoD⟩,⟨XoE,(zp false [5,9] [40] 1 0 (by decide)),XoE,XoE⟩⟩,⟨⟨XvF,(R (zp true [7,55] [16] 0 0 (by decide)) u56 56),(zp false [5,51,53] [] 0 0 (by decide)),XvF⟩,⟨(R u30 XaI 30),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R u30 XaI 30),(R u30 XaI 30)⟩,⟨(R XoF u56 56),(zp true [21,41,47] [] 0 0 (by decide)),(R XoF u56 56),(R XoF u56 56)⟩,⟨(R XoG u127 127),(zp false [9,24] [40] 1 0 (by decide)),(R XoG u127 127),(R XoG u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,bk109.2.2.1.2.2.2,(zp false [20,27] [46] 0 1 (by decide)),bk1.1.2.1.2.2.2⟩,⟨XbO,(R (zp true [25,61] [32] 0 0 (by decide)) u62 62),(zp false [17,18,30] [] 0 0 (by decide)),XbO⟩,⟨(R XdP u94 94),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R XdP u94 94),(R XdP u94 94)⟩,⟨XoH,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u127 127),XoH,XoH⟩⟩,⟨⟨Xds,(zb 17 3 (by decide)),(zp false [30,57] [46] 0 1 (by decide)),Xds⟩,⟨XvH,(zp true [38,41] [16] 1 0 (by decide)),(zp false [27,39,54] [] 0 0 (by decide)),XvH⟩,⟨XeL,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),XeL,XeL⟩,⟨XeK,(R (zp true [38,47,61] [] 0 0 (by decide)) u62 62),XeK,XeK⟩⟩,⟨⟨XvI,XpZ,(zp false [3,33,39] [] 0 0 (by decide)),XvI⟩,⟨(R u23 XoI 23),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R u23 XoI 23),(R u23 XoI 23)⟩,⟨XoJ,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),XoJ,XoJ⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,30] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R XvJ u78 78),(R (zp true [11,55] [32] 0 1 (by decide)) u56 56),(zp false [6,27,39] [] 0 0 (by decide)),(R XvJ u78 78)⟩,⟨Xaz,(zp true [11,28,35] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨XoL,(zp true [25,28,37] [] 0 0 (by decide)),XoL,XoL⟩,⟨(R u128 XoM 128),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u128 XoM 128),(R u128 XoM 128)⟩⟩⟩,⟨⟨⟨XvK,(zb 0 0 (by decide)),(zp false [23,27] [40] 1 0 (by decide)),XvK⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [26,61] [16] 1 0 (by decide)) u62 62),(zp false [17,23,54] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R u30 XoN 30) u62 62),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R (R u30 XoN 30) u62 62),(R (R u30 XoN 30) u62 62)⟩,⟨XdI,(R (zp true [28,41,61] [] 0 0 (by decide)) u62 62),XdI,XdI⟩⟩,⟨⟨XvM,(zb 24 0 (by decide)),(zp false [53,54] [46] 0 1 (by decide)),XvM⟩,⟨XoO,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),XoO,XoO⟩,⟨XdS,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u127 127),XdS,XdS⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,6] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨XvN,(zb 53 2 (by decide)),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),XvN⟩,⟨(R (R (R XoQ u84 84) u87 87) u96 96),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u127 127),(R (R (R XoQ u84 84) u87 87) u96 96),(R (R (R XoQ u84 84) u87 87) u96 96)⟩,⟨XoR,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u127 127),XoR,XoR⟩,⟨(R (R XoS u56 56) u62 62),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R (R XoS u56 56) u62 62),(R (R XoS u56 56) u62 62)⟩⟩,⟨⟨Xdc,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(zp false [9,20,57] [] 0 0 (by decide)),Xdc⟩,⟨XoT,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),XoT,XoT⟩,⟨XoU,(R (zp true [25,37,55] [] 0 0 (by decide)) u56 56),XoU,XoU⟩,⟨Xfm,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Xfm,Xfm⟩⟩⟩,⟨⟨⟨XvO,(zb 4 1 (by decide)),(zp false [24,27] [46] 0 1 (by decide)),XvO⟩,⟨XvP,(R (zp true [28,61] [32] 0 1 (by decide)) u62 62),Xqb,XvP⟩,⟨XdB,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78),XdB,XdB⟩,⟨XoV,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),XoV,XoV⟩⟩,⟨⟨(R XvQ u78 78),Xsl,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R XvQ u78 78)⟩,⟨Xan,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),Xan,Xan⟩,⟨Xfb,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Xfb,Xfb⟩,⟨XdD,XqW,XdD,XdD⟩⟩,⟨⟨bk1.2.2.2.2.2.2,Xqf,(zp false [5,20,53] [] 0 0 (by decide)),bk1.2.2.2.2.2.2⟩,⟨Xao,(R (zp true [11,14,61] [] 0 0 (by decide)) u62 62),Xao,Xao⟩,⟨XdE,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),XdE,XdE⟩,⟨XoW,(zp false [6,39] [46] 0 1 (by decide)),XoW,XoW⟩⟩,⟨⟨XvS,(R (zp true [14,61] [32] 0 1 (by decide)) u62 62),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),XvS⟩,⟨XoX,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),XoX,XoX⟩,⟨Xec,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u127 127),Xec,Xec⟩,⟨(R u124 XoY 124),(zp false [17,30] [46] 0 1 (by decide)),(R u124 XoY 124),(R u124 XoY 124)⟩⟩⟩⟩,⟨⟨⟨⟨XbR,(R u128 (R u124 (zu 59 1 [57,63,43] (by decide)) 124) 128),(zp false [18,39] [40] 1 0 (by decide)),XbR⟩,⟨(R u30 XvT 30),(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),(R XqZ u16 16),(R u30 XvT 30)⟩,⟨(R u30 XoZ 30),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u30 XoZ 30),(R u30 XoZ 30)⟩,⟨(R u107 XeO 107),(zp true [26,38,41] [] 0 0 (by decide)),(R u107 XeO 107),(R u107 XeO 107)⟩⟩,⟨⟨(R XvU u84 84),(zb 13 1 (by decide)),(zp false [27,54] [46] 0 1 (by decide)),(R XvU u84 84)⟩,⟨Xdi,(zp true [35,41] [16] 1 0 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Xdi⟩,⟨(R u113 Xpa 113),(R (zp true [14,25,55] [] 0 0 (by decide)) u56 56),(R u113 Xpa 113),(R u113 Xpa 113)⟩,⟨(R (R XdC u16 16) u64 64),(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),(R (R XdC u16 16) u64 64),(R (R XdC u16 16) u64 64)⟩⟩,⟨⟨(R XvV u87 87),(zb 39 2 (by decide)),(zp false [3,20,53] [] 0 0 (by decide)),(R XvV u87 87)⟩,⟨(R u23 Xpb 23),(zp true [7,21,37] [] 0 0 (by decide)),(R u23 Xpb 23),(R u23 Xpb 23)⟩,⟨Xpc,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Xpc,Xpc⟩,⟨(R Xpd u56 56),(zp false [5,17] [40] 1 0 (by decide)),(R Xpd u56 56),(R Xpd u56 56)⟩⟩,⟨⟨XcJ,(R (zp true [7,61] [32] 0 0 (by decide)) u62 62),(zp false [6,9,27] [] 0 0 (by decide)),XcJ⟩,⟨(R u30 XaY 30),(R (zp true [11,25,55] [] 0 0 (by decide)) u56 56),(R u30 XaY 30),(R u30 XaY 30)⟩,⟨Xpe,(R (zp true [21,47,61] [] 0 0 (by decide)) u62 62),Xpe,Xpe⟩,⟨(R (R XeH u87 87) u127 127),(zp false [9,33] [40] 1 0 (by decide)),(R (R XeH u87 87) u127 127),(R (R XeH u87 87) u127 127)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R u128 (zu 61 1 [63,57,53] (by decide)) 128),(zp false [20,33] [46] 0 1 (by decide)),bk1.1.2.1.1.2.1⟩,⟨XvX,(zp true [26,28] [32] 0 1 (by decide)),(zp false [17,18,57] [] 0 0 (by decide)),XvX⟩,⟨(R Xpf u94 94),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Xpf u94 94),(R Xpf u94 94)⟩,⟨Xez,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Xez,Xez⟩⟩,⟨⟨XbN,(zb 18 1 (by decide)),(zp false [33,53] [46] 0 1 (by decide)),XbN⟩,⟨XvY,(zp true [41,47] [32] 0 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),XvY⟩,⟨Xpg,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96),Xpg,Xpg⟩,⟨Xph,(R (zp true [41,47,61] [] 0 0 (by decide)) u62 62),Xph,Xph⟩⟩,⟨⟨(R XvZ u16 16),XqY,(zp false [3,39,54] [] 0 0 (by decide)),(R XvZ u16 16)⟩,⟨(R u23 Xpi 23),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u96 96),(R u23 Xpi 23),(R u23 Xpi 23)⟩,⟨Xpj,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Xpj,Xpj⟩,⟨bk49.2.2.1.2.1,(zp false [5,39] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk43.1.1.1.1.2.1⟩,⟨(R Xpl u94 94),(R Xrs u62 62),(R Xpl u94 94),(R Xpl u94 94)⟩,⟨Xpm,(R (zp true [25,28,61] [] 0 0 (by decide)) u62 62),Xpm,Xpm⟩,⟨(R u128 Xpn 128),(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),(R u128 Xpn 128),(R u128 Xpn 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,XvD,(zp false [23,33] [40] 1 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Xwc,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),Xrt,Xwc⟩,⟨Xpo,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Xpo,Xpo⟩,⟨XeQ,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),XeQ,XeQ⟩⟩,⟨⟨XcX,(zb 24 5 (by decide)),(zp false [3,5,17] [] 0 0 (by decide)),XcX⟩,⟨(R u30 Xpp 30),(R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u62 62),(R u30 Xpp 30),(R u30 Xpp 30)⟩,⟨Xpq,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u84 84),Xpq,Xpq⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Xwd,XrX,(zp false [5,17,18] [] 0 0 (by decide)),Xwd⟩,⟨(R (R Xps u84 84) u96 96),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R (R Xps u84 84) u96 96),(R (R Xps u84 84) u96 96)⟩,⟨Xfi,(zp true [21,25,37] [] 0 0 (by decide)),Xfi,Xfi⟩,⟨Xpt,(zp false [6,18] [46] 0 1 (by decide)),Xpt,Xpt⟩⟩,⟨⟨Xwe,(R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78),(zp false [9,24,27] [] 0 0 (by decide)),Xwe⟩,⟨Xpu,(zp true [11,41,47] [] 0 0 (by decide)),Xpu,Xpu⟩,⟨Xpv,(R (zp true [25,38,55] [] 0 0 (by decide)) u56 56),Xpv,Xpv⟩,⟨Xel,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Xel,Xel⟩⟩⟩,⟨⟨⟨Xwf,(zb 5 3 (by decide)),(zp false [24,51] [46] 0 1 (by decide)),Xwf⟩,⟨(R u23 Xwg 23),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(zp false [18,23,57] [] 0 0 (by decide)),(R u23 Xwg 23)⟩,⟨(R u23 Xfo 23),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u23 Xfo 23),(R u23 Xfo 23)⟩,⟨Xpw,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Xpw,Xpw⟩⟩,⟨⟨(R u23 Xdf 23),(zb 31 4 (by decide)),(zp false [3,17,20] [] 0 0 (by decide)),(R u23 Xdf 23)⟩,⟨Xpx,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Xpx,Xpx⟩,⟨Xpy,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Xpy,Xpy⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,39] [40] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,XrG,(zp false [5,23,53] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨XpA,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),XpA,XpA⟩,⟨XpB,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),XpB,XpB⟩,⟨XpC,(zp false [6,53] [46] 0 1 (by decide)),XpC,XpC⟩⟩,⟨⟨Xwi,(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Xwi⟩,⟨XpD,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),XpD,XpD⟩,⟨XeG,(zp true [26,28,41] [] 0 0 (by decide)),XeG,XeG⟩,⟨XpE,XqK,XpE,XpE⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
