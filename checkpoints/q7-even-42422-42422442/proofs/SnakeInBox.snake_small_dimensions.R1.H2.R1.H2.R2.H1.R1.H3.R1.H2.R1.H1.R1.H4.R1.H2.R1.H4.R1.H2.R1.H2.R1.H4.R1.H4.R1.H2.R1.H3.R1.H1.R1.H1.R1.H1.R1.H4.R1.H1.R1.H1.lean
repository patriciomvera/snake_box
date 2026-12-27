import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490079) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 113262583201856) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1098994319501459506) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 8560036937906308562980) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 9371810767442782191646) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197523471) (lf 7010555456314998652936) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579047833768) (lf 11409391658) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175837705) (lf 102264245534736) (lf 26939175837705) (lf 26939175837705)) (node (lf 958485) (lf 7084387493895012302902) (lf 958485) (lf 958485)) (node (lf 696403) (lf 855760902262603788) (lf 696403) (lf 696403)) (lf 1990771)) (node (node (lf 6715326495144419672198) (lf 113260301500446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244511) (lf 1004392886386851854) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711884953) (lf 9932996628) (lf 16711884953) (lf 16711884953)) (lf 17114833147))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 123158993305676) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 16376291444) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 801730900873592868) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 95119165653132) (lf 7822338313941447966760) (lf 95119165653132) (lf 95119165653132)) (node (lf 8781650092016033906830) (lf 8560226073697495678984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 8781695110963702595632) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 88520417976457) (lf 92369177608216) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642841255) (lf 7379562422871689527354) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 87970460565518) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104933028083)) (node (node (lf 14563942553) (lf 131952670539816) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866551) (lf 122606553661476) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 801732003874881574) (lf 1810635) (lf 1810635)) (lf 139105000128732))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 131956428636256) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 7231790284410349322248) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 1071946878650515492) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030833321) (lf 109963645616186) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395921) (lf 738678309214519308) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773485263) (lf 127556100358206) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1204243) (lf 9371657641756916432920) (lf 1204243) (lf 1204243)) (node (lf 136352328237208) (lf 9298276011418640646208) (lf 136352328237208) (lf 136352328237208)) (node (lf 2023641) (lf 792721505279934484) (lf 2023641) (lf 2023641)) (lf 8523800691)) (node (node (lf 10551960982613777367054) (lf 1638472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624206496) (lf 950352990869733412) (lf 106115624206496) (lf 106115624206496)) (node (lf 8389402717) (lf 1071953479075741744) (lf 8389402717) (lf 8389402717)) (lf 1148553160883421374))) (node (node (node (lf 79790579942186610048679940) (lf 3490133) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102266125508746) (lf 123155906297886) (lf 102266125508746) (lf 102266125508746)) (node (lf 100344237589254090412032012) (lf 6493992579054663139336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 11140956198) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113809185431687) (lf 112159850332176) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357227327506) (lf 116561923440716) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 132505178595473) (lf 91268860657676) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 15570141288) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954846693886673028) (lf 7527136356769936703512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078618) (lf 1004392885984198664) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 7674638249566820237332) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164312)) (node (node (lf 123705863954577) (lf 131953610063926) (lf 123705863954577) (lf 123705863954577)) (node (lf 1026937276964864197) (lf 116009886122026) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827023) (lf 107762877825092) (lf 1827023) (lf 1827023)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 125355601207428) (lf 138551351017536) (lf 125355601207428) (lf 125355601207428)) (node (lf 57729259986953) (lf 1098994320709419076) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 6494019616045590200356) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3309929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416781) (lf 100066832859176) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 96766150443016) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 7231979457584931782704) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750796) (lf 136349106503696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11437512784544503578646) (lf 7379562420672666271798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 8560226075896518934540) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 10330573011789929414664) (lf 136350046027806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 14161133582) (lf 69823350956063) (lf 69823350956063)) (node (lf 761931) (lf 765702107344224292) (lf 761931) (lf 761931)) (lf 17114816755))) (node (node (node (lf 11074084997) (lf 3309885) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 139651667968076) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 720652915320127496) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 855774096402137124) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 26941055115281) (lf 8855337969871575646252) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434573) (lf 9003056017858387312648) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623227781164) (lf 11812044848) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 114909770817677) (lf 105563317338136) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953510057) (lf 9298077849736501100602) (lf 12953510057) (lf 12953510057)) (node (lf 778329) (lf 738668411462385678) (lf 778329) (lf 778329)) (lf 139104933028053)) (node (node (lf 2080595979) (lf 1409068) (lf 2080595979) (lf 2080595979)) (node (lf 1144019871287689398) (lf 122607493185586) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2056415) (lf 1044926383753330726) (lf 2056415) (lf 2056415)) (lf 2089087))) (node (node (node (lf 13355786375) (lf 3457357) (lf 13355786375) (lf 13355786375)) (node (lf 11342749833) (lf 136355548954736) (lf 11342749833) (lf 11342749833)) (node (lf 13893214411) (lf 747685508200841224) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 134151425392676) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751733905) (lf 138550948364346) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843385361) (lf 801728703997820940) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796814) (lf 114362363281476) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013723795) (lf 9297915701458217795608) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8265069196502723313736) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 87970863218708) (lf 1728663) (lf 1728663)) (lf 16712130791)) (node (node (lf 88521357582479) (lf 1835104) (lf 88521357582479) (lf 88521357582479)) (node (lf 42336097181701) (lf 1004407181514620964) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305045) (lf 1044932980823097394) (lf 15101305045) (lf 15101305045)) (lf 3293443))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 128655344099466) (lf 6863008537417445982238) (lf 128655344099466) (lf 128655344099466)) (node (lf 112713566560397) (lf 8781388844198808289288) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388457) (lf 96768432144426) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 711647915559436422) (lf 131951059927056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102266796662930) (lf 136353267253326) (lf 102266796662930) (lf 102266796662930)) (node (lf 132506252353741) (lf 7674611223571009454092) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 16375513196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080579607) (lf 9150485864056349065240) (lf 2080579607) (lf 2080579607)) (node (lf 4362559533) (lf 1044957718224109576) (lf 4362559533) (lf 4362559533)) (node (lf 8120901705) (lf 801722104780570644) (lf 8120901705) (lf 8120901705)) (lf 16712130805)) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276964839556) (lf 950367285326413872) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 12986944728738600517712) (lf 13959954512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375377)))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 116561655005256) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 1099005866588143720) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 93469494558756) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3244397) (lf 1006739467) (lf 1006739467)) (node (lf 7315234829) (lf 138549740404776) (lf 7315234829) (lf 7315234829)) (node (lf 114912858267791) (lf 8560145008904202862600) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 104465416306736) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015053) (lf 9150485859658302554128) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388647) (lf 9371810780636921724982) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632852) (lf 127552744914956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 1261056275853246472) (lf 100066832859176) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823216672799) (lf 950356288330924052) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007699) (lf 882795697656070180) (lf 1007699) (lf 1007699)) (lf 16846250171))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 136353267253326) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 7231754255613330292744) (lf 128107668971721) (lf 128107668971721)) (node (lf 1099005867796758692) (lf 8560226089090658467876) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9887797121270128132100) (lf 3187075) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416572945) (lf 105565330604086) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 720654015100207116) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 8560145031993947045938) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844559497) (lf 116558433779736) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711606441) (lf 7822320312737077985344) (lf 16711606441) (lf 16711606441)) (node (lf 680007) (lf 107761669537806) (lf 680007) (lf 680007)) (lf 1135043461982863588)) (node (node (lf 12550660251) (lf 112161729380396) (lf 12550660251) (lf 12550660251)) (node (lf 1144019321196298398) (lf 14161281132) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1728667) (lf 792727003643379754) (lf 1728667) (lf 1728667)) (lf 14093884494345342271550))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 15637815465) (lf 139654620758136) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 855771899257929736) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 7010564480006927826982) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43432789811215) (lf 9150269686876188377104) (lf 43432789811215) (lf 43432789811215)) (node (lf 864788446778294416) (lf 116561118134336) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573325) (lf 10738565132) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 1044949470007853136) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074131) (lf 113259898847256) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576115755) (lf 8265069198701746569292) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 6493992585651732906004) (lf 2023623) (lf 2023623)) (lf 17114783975)) (node (node (lf 8191210140627843104918) (lf 2080894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 1098994318561935396) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353237) (lf 11946688562) (lf 16980353237) (lf 16980353237)) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416811) (lf 9371765731446508404766) (lf 59926672416811) (lf 59926672416811)) (node (lf 121509793800333) (lf 7010510420318724866056) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 8560145027595900534826) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394254614662) (lf 7379454313390888255504) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089973376620322962) (lf 139652204838996) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709085524113) (lf 7231916387398939181068) (lf 123709085524113) (lf 123709085524113)) (lf 132507191877809)) (node (node (lf 10671562903) (lf 9150593950447406153752) (lf 10671562903) (lf 10671562903)) (node (lf 8389091373) (lf 14966390792) (lf 8389091373) (lf 8389091373)) (node (lf 14564368585) (lf 104463537258516) (lf 14564368585) (lf 14564368585)) (lf 16712114393)) (node (node (lf 1008911880453079192) (lf 116560715481146) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4899528711) (lf 1044957720908464176) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457315920) (lf 15570567272) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408153)))) (node (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981128999046) (lf 138551887888456) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877768) (lf 1728620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 792723701618835492) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 9298023796645367906344) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 7674728314962298044424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 936845486764720176) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059465) (lf 9298239956233342550032) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292311) (lf 9150512902146787754038) (lf 12819292311) (lf 12819292311)) (node (lf 134704738771093) (lf 720657313769357326) (lf 134704738771093) (lf 134704738771093)) (lf 8389599349)) (node (node (lf 10805780629) (lf 112161460944936) (lf 10805780629) (lf 10805780629)) (node (lf 106115691372703) (lf 9932791828) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 1071946882005975076) (lf 1007643) (lf 1007643)) (lf 8389566557))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121824393) (lf 131955623329876) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 6493893499862860808200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 1044925280752042020) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333661736) (lf 136351656640566) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750395977) (lf 6493920523659648335884) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 127555295051826) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638247921714299016) (lf 138548666662936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16711688345) (lf 8265096213702441074752) (lf 16711688345) (lf 16711688345)) (node (lf 103367511432038938879508502) (lf 9530343438) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1135043461982748884)) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 1728672) (lf 12953575601) (lf 12953575601)) (node (lf 9224371956932425629850) (lf 855780696961564720) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204310388927))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 7822176178857304195102) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1098966279136378888) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 8560226090190170095654) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961593089371192508422) (lf 100065222246416) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080969475564830864) (lf 112163608428616) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132505178595529) (lf 9002749775282748817420) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 13959528528) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 9297978751853001097240) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816351084699) (lf 8855446074954330406990) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 8560036929110215540756) (lf 1777753) (lf 1777753)) (lf 2039929)) (node (node (lf 88521357598865) (lf 112162400469046) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 1044957720237375526) (lf 125908377247941) (lf 125908377247941)) (node (lf 778319) (lf 1098982773421408318) (lf 778319) (lf 778319)) (lf 3293449))) (node (node (node (lf 110511187370117) (lf 3473761) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251149) (lf 7527136360068471586846) (lf 3020251149) (lf 3020251149)) (node (lf 990904631520952460) (lf 7010528434717234380808) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9150666052579048063176) (lf 8560172049193664806954) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898509) (lf 9150341744470226436112) (lf 44531361898509) (lf 44531361898509)) (node (lf 3422855189) (lf 136355548954736) (lf 3422855189) (lf 3422855189)) (node (lf 8265082710607389065360) (lf 9002803818478277361676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1085498367650955440)) (node (node (lf 12282159251) (lf 100066161770526) (lf 12282159251) (lf 12282159251)) (node (lf 1024045) (lf 116007872856076) (lf 1024045) (lf 1024045)) (node (lf 16711950553) (lf 9002947938064399990804) (lf 16711950553) (lf 16711950553)) (lf 8523849851)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 14161412144) (lf 15503843527) (lf 15503843527)) (node (lf 8302034753247350751392) (lf 16375873652) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 90119) (lf 90119)) (node (lf 94569275629700) (lf 116561118134336) (lf 94569275629700) (lf 94569275629700)) (node (lf 57729259987013) (lf 14966734898) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 747687705345048612) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3195235) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 8855392005370522796062) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 7674638242969750470664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 7010564485504485965872) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361882121) (lf 105562780467216) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852040213) (lf 7600896327959819272246) (lf 7852040213) (lf 7852040213)) (node (lf 1745107) (lf 104463000387596) (lf 1745107) (lf 1745107)) (lf 7852679219)) (node (node (lf 1253401) (lf 116558836432926) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 116008007073806) (lf 69823350956091) (lf 69823350956091)) (node (lf 9150593986187708924056) (lf 130851816718356) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16980599027))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 131955086458956) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 16376389748) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 9002812838871671652388) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 96768634421388) (lf 8855392010868080934952) (lf 96768634421388) (lf 96768634421388)) (node (lf 1712209) (lf 114358336749576) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 127555160834096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 97316510998665) (lf 1245208) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 9371810782835944980538) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 1098966279539032078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641320661)) (node (node (lf 14563877001) (lf 136350717116456) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866527) (lf 116010289201200) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056413) (lf 855775199403425830) (lf 2056413) (lf 2056413)) (lf 16980590812))) (node (node (node (lf 9597689991) (lf 3375437) (lf 9597689991) (lf 9597689991)) (node (lf 11879653541) (lf 136354475212896) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 666607518889443336) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 1098968476817391652) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 116560715481146) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418129) (lf 747685508469276684) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773452495) (lf 12751568958) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (node (lf 136351657033880) (lf 7600977402648716738632) (lf 136351657033880) (lf 136351657033880)) (node (lf 1777815) (lf 801728704534691860) (lf 1777815) (lf 1777815)) (lf 8523800631)) (node (node (lf 86441664369572064459407374) (lf 1671244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 950356289404665892) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 1098975076840013872) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128655344107691) (lf 136350046027806) (lf 128655344107691) (lf 128655344107691)) (node (lf 100344827939109294114947084) (lf 7010501413119470108680) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 134151559610406) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124972175) (lf 113259361976336) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619585683) (lf 123158993305676) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 6494019602851450667020) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 130857453863016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116558232961156) (lf 8265006119719660945432) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126004372998013082) (lf 1004393985495842824) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288969) (lf 792714905525813268) (lf 6510288969) (lf 6510288969)) (lf 1693419988264484952)) (node (node (lf 123708011454623) (lf 136351656640566) (lf 123708011454623) (lf 123708011454623)) (node (lf 954875284611965060) (lf 14161362986) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2089183) (lf 13154648132) (lf 2089183) (lf 2089183)) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 139650862661696) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874309) (lf 14161576004) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 6567806592340562624548) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3342697) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3020201997) (lf 102265856147496) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967755) (lf 7010564463514253410312) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 8560145030894435418160) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389090457605750792) (lf 138548129792016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11437512780695877238806) (lf 7600923349557583544374) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327135043605) (lf 936825695555420172) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 1261056275853262868) (lf 138549069316126) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576148511) (lf 116009215361044) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 792723705108496420) (lf 1007709) (lf 1007709)) (lf 17114816747))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 116562057658446) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 6124949611188743929864) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 104464611000356) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3473785) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672361) (lf 9150485875051465343020) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523155985) (lf 127552476479496) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 130853695766576) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559501) (lf 109961363914776) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953510041) (lf 8265096210403906191418) (lf 12953510041) (lf 12953510041)) (node (lf 729159) (lf 765690009226657806) (lf 729159) (lf 729159)) (lf 136905641205973)) (node (node (lf 3959676955) (lf 100067101294636) (lf 3959676955) (lf 3959676955)) (node (lf 9371810785588751548574) (lf 116011228725310) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826971) (lf 91270203408422) (lf 1826971) (lf 1826971)) (lf 14093884496544902529118))) (node (node (node (lf 10134610055) (lf 3490125) (lf 10134610055) (lf 10134610055)) (node (lf 15637749925) (lf 138554572243056) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 765699906710355976) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 6567806593440074252326) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 83572547584016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607913) (lf 139650460008506) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192721) (lf 936836692819181580) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374734) (lf 1044942872938086468) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12013756563) (lf 100065759117336) (lf 12013756563) (lf 12013756563)) (node (lf 4228341811) (lf 8855365006862502707272) (lf 4228341811) (lf 4228341811)) (node (lf 1827015) (lf 1071944682177413140) (lf 1827015) (lf 1827015)) (lf 16712130743)) (node (node (lf 105014166282391) (lf 1966192) (lf 105014166282391) (lf 105014166282391)) (node (lf 11953940561512800755716) (lf 1044957720103157796) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101305037) (lf 97867273175090) (lf 15101305037) (lf 15101305037)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 3539287) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 7084369466302363254814) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 90169080578056) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899593) (lf 801734199408476202) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927820697673220230) (lf 136349106503696) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133053390700723) (lf 138552290541646) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709085556881) (lf 8560054939110678544396) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312604388730732592) (lf 134156391448686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691192343) (lf 9298077831044803428376) (lf 3691192343) (lf 3691192343)) (node (lf 8389140539) (lf 116007604420616) (lf 8389140539) (lf 8389140539)) (node (lf 5973286937) (lf 9002812830075578630164) (lf 5973286937) (lf 5973286937)) (lf 16712130793)) (node (node (lf 123708011454609) (lf 109963645616186) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 950373882396278832) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 127554087125096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457297)))) (node (node (node (node (lf 80273610948740) (lf 3162411) (lf 80273610948740) (lf 80273610948740)) (node (lf 100066833784966) (lf 123158724870216) (lf 100066833784966) (lf 100066833784966)) (node (lf 99135754527527676485877828) (lf 15570985064) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 133056612319460) (lf 7010555471708161441828) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 9371765736944066543656) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 855758703239348232) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 882802291236175920) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 9298059812248247402512) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388631) (lf 9298059833138968330294) (lf 12282388631) (lf 12282388631)) (node (lf 102762974708232082422267924) (lf 1098955282677858316) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121131123)) (node (node (lf 10268893333) (lf 102265856147496) (lf 10268893333) (lf 10268893333)) (node (lf 106115691405495) (lf 950357387842568212) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 936838893184614436) (lf 679963) (lf 679963)) (lf 9372081034555501134010))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 138552290541646) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311039013001) (lf 8559919828922833928200) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 936838889694953508) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446953) (lf 116560447045686) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 6493893502061884063756) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 855781792983531570) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114910844690577) (lf 123155503644696) (lf 114910844690577) (lf 114910844690577)) (node (lf 16711606425) (lf 9298059838636526469184) (lf 16711606425) (lf 16711606425)) (node (lf 974919) (lf 8560226076996030562318) (lf 974919) (lf 974919)) (lf 1135043461982863572)) (node (node (lf 12550627475) (lf 116559775957036) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 14966587500) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 93469226663978) (lf 2056395) (lf 2056395)) (lf 115457101795695841518534718))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289417) (lf 139654889193596) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053955576194228362) (lf 882793497022201864) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129453998121) (lf 8560090982201348735014) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789794827) (lf 86871082516496) (lf 43432789794827) (lf 43432789794827)) (node (lf 1080969475564863656) (lf 131954281152576) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178595533) (lf 6272631652368769122316) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 8781695128555888640080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46730922074117) (lf 123155503644696) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015911276715) (lf 8855365009061525962828) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 6567779561946705330196) (lf 1630359) (lf 1630359)) (lf 17114783927)) (node (node (lf 8191210140627843104910) (lf 102266795671606) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 14161313828) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 1044939577892864062) (lf 16980353229) (lf 16980353229)) (lf 3178761))) (node (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251173) (lf 7084387480700872769566) (lf 3020251173) (lf 3020251173)) (node (lf 990906280989769924) (lf 8560036922513145774088) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803241) (lf 855777394937020458) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 7600815242275805528080) (lf 1187857) (lf 1187857)) (node (lf 417829) (lf 131956428636256) (lf 417829) (lf 417829)) (node (lf 132505178546321) (lf 7674638245168773726220) (lf 132505178546321) (lf 132505178546321)) (lf 132506789224625)) (node (node (lf 10268893319) (lf 9298275989428408090648) (lf 10268893319) (lf 10268893319)) (node (lf 532525) (lf 950340894631034892) (lf 532525) (lf 532525)) (node (lf 16711885013) (lf 8560172037099036901396) (lf 16711885013) (lf 16711885013)) (lf 16712016089)) (node (node (lf 1008911880453079184) (lf 123157785346106) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893181639) (lf 116010288775216) (lf 13893181639) (lf 13893181639)) (node (lf 123709890896033) (lf 130852622024812) (lf 123709890896033) (lf 123709890896033)) (lf 3424537)))) (node (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 126456052375686) (lf 139651399532616) (lf 126456052375686) (lf 126456052375686)) (node (lf 99135754527527676485861384) (lf 1826924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 9002803831672416895012) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 792728653582860428) (lf 7822320299542938452008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8191291231262545068174) (lf 8560172030501967134728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 8781587024572645507120) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97317584773263) (lf 9372026932528314974224) (lf 97317584773263) (lf 97317584773263)) (node (lf 16577454263) (lf 9298086854736732602422) (lf 16577454263) (lf 16577454263)) (node (lf 121510330671253) (lf 738678309348737038) (lf 121510330671253) (lf 121510330671253)) (lf 8121131093)) (node (node (lf 10268876937) (lf 113260972589096) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117047) (lf 14161182740) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608356753915930) (lf 1098968479770247204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050675347548))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289447) (lf 136353669906516) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 639585921125171208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 8781695104366632828964) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124826914660876304) (lf 138550679928886) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418185) (lf 7010429357724455305228) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 1071954575231909938) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252850316) (lf 139648178307096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711491737) (lf 9150539929242110165056) (lf 16711491737) (lf 16711491737)) (node (lf 1777875) (lf 130851414065166) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 10551960965571011592206) (lf 1490998) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575585) (lf 1310815) (lf 12953575585) (lf 12953575585)) (node (lf 1810525) (lf 882802294725836848) (lf 1810525) (lf 1810525)) (lf 1148555360443678942))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342130966025822218) (lf 100066161770526) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 59928820162573) (lf 10738532360) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803303) (lf 8781695105466144456742) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87420906365067) (lf 102264245534736) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 90169349013516) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 130855843250256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83572884127876) (lf 8264979098121896673304) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001260109995) (lf 9150666041026793046100) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 91269397528596) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466164312)) (node (node (lf 106113677910169) (lf 113261912113206) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 116009617686566) (lf 117111747289221) (lf 117111747289221)) (node (lf 1040479) (lf 12751994942) (lf 1040479) (lf 1040479)) (lf 3326217))) (node (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234859) (lf 7822284265248361283614) (lf 7315234859) (lf 7315234859)) (node (lf 990906280989720716) (lf 7231889363602151653384) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150666052579048063144) (lf 936842188229836842) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175854089) (lf 9297915697060171284496) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852154901) (lf 138554572243056) (lf 7852154901) (lf 7852154901)) (node (lf 8855446076609906966672) (lf 96766418878476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507124760752)) (node (node (lf 10671546503) (lf 102265185058846) (lf 10671546503) (lf 10671546503)) (node (lf 1423205656265441324) (lf 1098994316951322636) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 15101272217) (lf 114359142055956) (lf 15101272217) (lf 15101272217)) (lf 8389615675)) (node (node (lf 3020234789) (lf 139650460008506) (lf 3020234789) (lf 3020234789)) (node (lf 13893165191) (lf 14966718512) (lf 13893165191) (lf 13893165191)) (node (lf 1013431976714764448) (lf 6494001601647080685604) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408159))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3178789) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125355869667493) (lf 123158187999296) (lf 125355869667493) (lf 125355869667493)) (node (lf 40136939708425) (lf 1044957721847988286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1594336947366314084) (lf 8781397866791225835556) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 6198790635083801870468) (lf 3309923) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288702989) (lf 94569274638376) (lf 3288702989) (lf 3288702989)) (node (lf 100948774286038799349235726) (lf 8560081958509419560968) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 7674647272159237783600) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 116557896908816) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 882782500026875916) (lf 1990867) (lf 1990867)) (lf 16577896691)) (node (node (lf 13745439023113) (lf 123155906297886) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 122605076840462) (lf 35738356211743) (lf 35738356211743)) (node (lf 778333) (lf 134150351650836) (lf 778333) (lf 778333)) (lf 16980599019))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 136353133035596) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 5239505895649074839560) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 97867541135396) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 9150666016837537234984) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1044909887589253128) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630434348) (lf 1071953475720282160) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 114908697043081) (lf 100065759117336) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642742935) (lf 8855337977568157040698) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 10738581518) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664576213)) (node (node (lf 7969714099905612644488) (lf 138549740404776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551833759) (lf 122607358967856) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810587) (lf 882796797167697958) (lf 1810587) (lf 1810587)) (lf 139105000128732))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 138553498501216) (lf 97318121808009) (lf 97318121808009)) (node (lf 7181279307) (lf 81372987424776) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 11006738468) (lf 16040911015) (lf 16040911015))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132504104607917) (lf 123157785346106) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 765699906978791436) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 130854635290686) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 7822176175558769311768) (lf 10403094675) (lf 10403094675)) (node (lf 1116998272919339160) (lf 8265060189303468556360) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 1728711) (lf 855771900063236116) (lf 1728711) (lf 1728711)) (lf 16712130803)) (node (node (lf 88521357615247) (lf 1687630) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 1004399484933111844) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 11812470832) (lf 8389369941) (lf 8389369941)) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128654404575370) (lf 138549069316126) (lf 128654404575370) (lf 128654404575370)) (node (lf 114912724082885) (lf 8560027915313891016712) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 8560081977201117233194) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113810124955787) (lf 116557896908816) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213631667) (lf 139651667968076) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178579145) (lf 6567806579146423091212) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 134155988795496) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558434312324) (lf 9298023787849274884120) (lf 116558434312324) (lf 116558434312324)) (node (lf 1126002723126591642) (lf 950356287525617672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120967257) (lf 96766955749396) (lf 8120967257) (lf 8120967257)) (lf 1693419988130267224)) (node (node (lf 106113677861009) (lf 138550679928886) (lf 106113677861009) (lf 106113677861009)) (node (lf 1026932878649892996) (lf 950363986791481392) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1826975) (lf 1044949473497514064) (lf 1826975) (lf 1826975)) (lf 3162383)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 1324114368224616454) (lf 112163608428616) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 44535120437257) (lf 127557509677160) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 7674611236765148987428) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3178861) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315234853) (lf 109962437656616) (lf 7315234853) (lf 7315234853)) (node (lf 114912858300559) (lf 8560090965708674318344) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 855780693471903792) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 9298023783451228373008) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503480342) (lf 8265006136212335362102) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 114358605185036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699)) (node (node (lf 10330573011789929414664) (lf 139648580960286) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 122606285127700) (lf 69823216705591) (lf 69823216705591)) (node (lf 761883) (lf 801730904363253796) (lf 761883) (lf 761883)) (lf 17114816699))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 123159127523406) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 6493884492663606050824) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 8560172045895129923620) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 3506553) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 9150666019036560490540) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 9127690248) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856929871) (lf 134152230699056) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 97317584773257) (lf 112160387203096) (lf 97317584773257) (lf 97317584773257)) (node (lf 16711688375) (lf 8855392020763685584954) (lf 16711688375) (lf 16711688375)) (node (lf 974937) (lf 7674638246268285353998) (lf 974937) (lf 974937)) (lf 139104664461525)) (node (node (lf 10671579283) (lf 102266124582956) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287689374) (lf 122608298491966) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1728715) (lf 1098969579281874982) (lf 1728715) (lf 1728715)) (lf 14093884496544902398014))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 139654083887216) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 792721504474628104) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 8560081975002093977638) (lf 1908841) (lf 1908841))) (node (node (lf 918828891648401540) (lf 83572547584016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030800529) (lf 109964048269376) (lf 132503030800529) (lf 132503030800529)) (node (lf 101553901283135817486237712) (lf 1044923083876270092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788341966) (lf 127556503011396) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7748434236364146507923) (lf 102264782405656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341803) (lf 8855446071655795523656) (lf 4228341803) (lf 4228341803)) (node (lf 2023647) (lf 1098966279941685268) (lf 2023647) (lf 2023647)) (lf 17114783987)) (node (node (lf 105014166282383) (lf 2031736) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953940565911115702276) (lf 116009483468836) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16980386013) (lf 1071954578587369522) (lf 16980386013) (lf 16980386013)) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 3359067) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131685) (lf 7600878300367170224158) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 6494001586253917896712) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 97867943788586) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927828394321764490) (lf 138548129792016) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133053122240658) (lf 123159530176596) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178579089) (lf 765688909715030028) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074449)) (node (node (lf 3691241495) (lf 8265096191712208519192) (lf 3691241495) (lf 3691241495)) (node (lf 483373) (lf 1098994316682887176) (lf 483373) (lf 483373)) (node (lf 8120901657) (lf 97866467393556) (lf 8120901657) (lf 8120901657)) (lf 136905641238745)) (node (node (lf 864779649745617040) (lf 112162668904506) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5302198343) (lf 1004417077924724784) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348696) (lf 1071984265401319528) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522833)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 126456052383911) (lf 131954818023496) (lf 126456052383911) (lf 126456052383911)) (node (lf 99135164195684672269221896) (lf 15571083368) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 7674638258362913259556) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3342703) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292621) (lf 7379535391378320605224) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532717199) (lf 8781505937789120135176) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126030764498567338) (lf 107763951239216) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 88520417992841) (lf 9150539902853831098384) (lf 88520417992841) (lf 88520417992841)) (node (lf 16577388723) (lf 9298077847537477845046) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771141) (lf 9396125708) (lf 134704738771141) (lf 134704738771141)) (lf 68727329415253)) (node (node (lf 10805780631) (lf 105564391079976) (lf 10805780631) (lf 10805780631)) (node (lf 106115691405471) (lf 1044951121959649300) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 1044925284241702948) (lf 1007691) (lf 1007691)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 11342766245) (lf 139651802185806) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035209) (lf 76974940848136) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 8781587017975575740452) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695639569) (lf 123157516910646) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412305) (lf 7674485122781442850828) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573222) (lf 104465550524466) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 6493974569610265067656) (lf 131951596797976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953395353) (lf 9298077853035035983936) (lf 12953395353) (lf 12953395353)) (node (lf 581655) (lf 114358739402766) (lf 581655) (lf 581655)) (lf 1117027414004498644)) (node (node (lf 12550627467) (lf 123156845821996) (lf 12550627467) (lf 12550627467)) (node (lf 4362592305) (lf 134154579869812) (lf 4362592305) (lf 4362592305)) (node (lf 1663131) (lf 11409817642) (lf 1663131) (lf 1663131)) (lf 140204578889919))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749897) (lf 92369580261406) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 1044923083607834632) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 8560145025396877279270) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789794823) (lf 92368640737296) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080961228892078224) (lf 138551351017536) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858316945) (lf 6493992581253686394892) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946257) (lf 127557308317776) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704458261) (lf 136349643374616) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 9298086866831360507980) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 9002749779680795328532) (lf 2023575) (lf 2023575)) (lf 16577781943)) (node (node (lf 8191210140627843072142) (lf 105565330604086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 14966620196) (lf 125908377215173) (lf 125908377215173)) (node (lf 1135030266232471756) (lf 104464342941758) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3211529))) (node (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741897609229) (lf 9371783745845017919518) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 8781397851398063046664) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789159081) (lf 104465013653546) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9346855575561) (lf 7822176171160722800656) (lf 9346855575561) (lf 9346855575561)) (node (lf 417813) (lf 138553498501216) (lf 417813) (lf 417813)) (node (lf 132506252353681) (lf 8560081960708442816524) (lf 132506252353681) (lf 132506252353681)) (lf 132507124957392)) (node (node (lf 12282175639) (lf 92369580261406) (lf 12282175639) (lf 12282175639)) (node (lf 1024065) (lf 116009215295500) (lf 1024065) (lf 1024065)) (node (lf 14564368537) (lf 9002893894868871446548) (lf 14564368537) (lf 14564368537)) (lf 1121531563521933528)) (node (node (lf 8265006124671624741008) (lf 131953878499386) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15503794375) (lf 122607358541872) (lf 15503794375) (lf 15503794375)) (node (lf 123709622460577) (lf 1310828) (lf 123709622460577) (lf 123709622460577)) (lf 3490073)))) (node (node (node (node (lf 4630585349) (lf 3326257) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 113263388508236) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 15973638254) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 96768029491236) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 96768634470564) (lf 9150485872852442087464) (lf 96768634470564) (lf 96768634470564)) (node (lf 8781650092566125297806) (lf 882780301003620360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 114361021104176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114909770817679) (lf 9298275985030361579536) (lf 114909770817679) (lf 114909770817679)) (node (lf 12282290327) (lf 9371873831031705026614) (lf 12282290327) (lf 12282290327)) (node (lf 134704470204565) (lf 792721504877281294) (lf 134704470204565) (lf 134704470204565)) (lf 68727329300565)) (node (node (lf 14563877013) (lf 116559507521576) (lf 14563877013) (lf 14563877013)) (node (lf 140200686117023) (lf 14966489108) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827037) (lf 11007164452) (lf 1827037) (lf 1827037)) (lf 139105000128732))) (node (node (node (lf 2617319431) (lf 3408201) (lf 2617319431) (lf 2617319431)) (node (lf 11342766217) (lf 138552693194836) (lf 11342766217) (lf 11342766217)) (node (lf 8560262138234951729288) (lf 78074452492296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 9003056033251550101540) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751766697) (lf 139650191573046) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535388905489) (lf 666609717912698892) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058063) (lf 134152364916786) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674638256168252850312) (lf 86871619387416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105565331456152) (lf 9298113881832055013440) (lf 105565331456152) (lf 105565331456152)) (node (lf 1827033) (lf 738678309751390228) (lf 1827033) (lf 1827033)) (lf 8523817079)) (node (node (lf 10551960982613777399830) (lf 1523770) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691323553) (lf 1826976) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 1044931881311469616) (lf 6510321749) (lf 6510321749)) (lf 1148555360443547838))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431499) (lf 102265185058846) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551661581) (lf 6125057697579801018376) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 9003056034351061729318) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113809185431691) (lf 105562780467216) (lf 113809185431691) (lf 113809185431691)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 6494001588452941152268) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 134154378182736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954846693886673028) (lf 9371783742546483036184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 9298239993616737894484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 93468420816916) (lf 5973385289) (lf 5973385289)) (lf 1693419988264583272)) (node (node (lf 123705863954585) (lf 116560447045686) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311429) (lf 1098994318696153126) (lf 125907840311429) (lf 125907840311429)) (node (lf 778271) (lf 936856485370658884) (lf 778271) (lf 778271)) (lf 3178765))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 9150449838557864919070) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 8560054936911655288840) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 1044928579286925354) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361898505) (lf 9371702673355143708688) (lf 44531361898505) (lf 44531361898505)) (node (lf 303125) (lf 138555109113976) (lf 303125) (lf 303125)) (node (lf 8855446076609906933904) (lf 7010564465713276665868) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1085498367650955440)) (node (node (lf 12282224791) (lf 109961766567966) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 14161117196) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 9003056024455457079316) (lf 16711885001) (lf 16711885001)) (lf 8523833451)) (node (node (lf 10773348923201055662084) (lf 109964048269376) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 15503777927) (lf 950367285460631602) (lf 15503777927) (lf 15503777927)) (node (lf 1013431976714698912) (lf 7010510435711887654948) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440927))))) (node (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 1026915284316102788) (lf 136352327729216) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120453641) (lf 116011630952516) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3211625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267629) (lf 9150359772062875484200) (lf 7315267629) (lf 7315267629)) (node (lf 100949364644900102929465358) (lf 792708308456046600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 97868346441776) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 123154966773776) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638307680295) (lf 9371783759039157452854) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 107761535320076) (lf 1728659) (lf 1728659)) (lf 16846332147)) (node (node (lf 1261021641035644936) (lf 131951999451166) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956087) (lf 1098994317085540366) (lf 69823350956087) (lf 69823350956087)) (node (lf 761939) (lf 747687708834709540) (lf 761939) (lf 761939)) (lf 16980598971))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 138552156323916) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013061) (lf 5460866824533992112136) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 8560145024297365651492) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 35737416605737) (lf 9298239969427482083368) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412365) (lf 8781695088973470040072) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824868412175078228012) (lf 1098975073887158320) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 97317584773261) (lf 102264782405656) (lf 97317584773261) (lf 97317584773261)) (node (lf 9076653868811560468630) (lf 9298059835337991585850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 6272631653468280750094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104933028069)) (node (node (lf 2080595987) (lf 139649252048936) (lf 2080595987) (lf 2080595987)) (node (lf 864796144299327646) (lf 116010423418930) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827019) (lf 936839992696242214) (lf 1827019) (lf 1827019)) (lf 16980541660))) (node (node (node (lf 11208302727) (lf 3440973) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289445) (lf 139653010145376) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996939) (lf 738678308946083848) (lf 5167996939) (lf 5167996939)) (node (lf 16577781927) (lf 130852890460196) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 136351925076026) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750363153) (lf 792721504743063564) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374758) (lf 134153170223166) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 9150341748868272947224) (lf 12013707411) (lf 12013707411)) (node (lf 136352328122520) (lf 8855355999663247949896) (lf 136352328122520) (lf 136352328122520)) (node (lf 2023635) (lf 1044923084413141012) (lf 2023635) (lf 2023635)) (lf 17114800375)) (node (node (lf 105014166282395) (lf 1736788) (lf 105014166282395) (lf 105014166282395)) (node (lf 55530505183301) (lf 950357388916310052) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389369933) (lf 855781796473192498) (lf 8389369933) (lf 8389369933)) (lf 3195139))) (node (node (node (lf 84122371432583) (lf 3424599) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578930204810) (lf 139648580960286) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912724082829) (lf 738665112927502344) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 792727000153718826) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113810124955783) (lf 123154966773776) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213598867) (lf 123159127523406) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912724066449) (lf 7010528436916257636364) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488510795824) (lf 15972810860) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 7822320290746845429784) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 1004399483054063624) (lf 532539) (lf 532539)) (node (lf 6510288921) (lf 8560090972305744085012) (lf 6510288921) (lf 6510288921)) (lf 136905775554793)) (node (node (lf 123705863905425) (lf 139650191573046) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026937276696404100) (lf 1004407182319927344) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1843297) (lf 114359947591760) (lf 1843297) (lf 1843297)) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 10847144912192706764806) (lf 113263120072776) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729259970569) (lf 127558314983528) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 765702103854563364) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3195245) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 123156577386536) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967751) (lf 7231979435594699227144) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 9002866888664269963312) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417992845) (lf 7822320286348798918672) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819292339) (lf 9298023804341949300790) (lf 12819292339) (lf 12819292339)) (node (lf 102762089264516544363790356) (lf 1044912086612508684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 1261056275853262856) (lf 1376296) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 69823216705567) (lf 950349691261059092) (lf 69823216705567) (lf 69823216705567)) (node (lf 680011) (lf 855774099891798052) (lf 680011) (lf 680011)) (lf 16846315707))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 131955220676686) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 7010393326728413020168) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 107763145932836) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270329483274) (lf 3539321) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 62126769446957) (lf 102266795671606) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 134149546344456) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 7231979458684443410482) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114909770817673) (lf 113259898847256) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282306713) (lf 9298113878533520130106) (lf 12282306713) (lf 12282306713)) (node (lf 729111) (lf 104463134605326) (lf 729111) (lf 729111)) (lf 9298276040563618513108)) (node (node (lf 10671579275) (lf 109962706092076) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287656606) (lf 116011631378500) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056403) (lf 11141382182) (lf 2056403) (lf 2056403)) (lf 14093884496544365527102))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 11879653513) (lf 138555109113976) (lf 11879653513) (lf 11879653513)) (node (lf 15772278987) (lf 801728703729385480) (lf 15772278987) (lf 15772278987)) (node (lf 66528037642313) (lf 96768163708966) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 7822104113566684741648) (lf 1171471) (lf 1171471)) (node (lf 132504104607889) (lf 113262583201856) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858317001) (lf 87970326347788) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144045712696983758) (lf 13154222148) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 3959840811) (lf 9298276015816687157320) (lf 3959840811) (lf 3959840811)) (node (lf 1826967) (lf 10738630676) (lf 1826967) (lf 1826967)) (lf 16577880247)) (node (node (lf 8191075032088930599054) (lf 2064508) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 122606553235492) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1098976176351641650) (lf 14832804045) (lf 14832804045)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 3391835) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288703019) (lf 9150404802561591132190) (lf 3288703019) (lf 3288703019)) (node (lf 121510062301325) (lf 6567788562548890320904) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108474212521) (lf 7231979454286396899370) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927828394321764486) (lf 139647641436176) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133053390676114) (lf 138552693194836) (lf 133053390676114) (lf 133053390676114)) (node (lf 132506252353737) (lf 93467883945996) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074417)) (node (node (lf 10268893331) (lf 9298113859841822457880) (lf 10268893331) (lf 10268893331)) (node (lf 1024059) (lf 14161084424) (lf 1024059) (lf 1024059)) (node (lf 15101272277) (lf 8560145015501272629268) (lf 15101272277) (lf 15101272277)) (lf 16712114409)) (node (node (lf 1008894837821472912) (lf 113262180548666) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6912811079) (lf 1044951123838697520) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457348688) (lf 1099005863165591656) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375385)))) (node (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 126455112851590) (lf 136352864600136) (lf 126455112851590) (lf 126455112851590)) (node (lf 99135754527523827993837576) (lf 134154579509356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 8560081973902582349860) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 7822257249148155150376) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 104462731952136) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722662989) (lf 8560226095687728234544) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 97316511015049) (lf 9150666003643397701648) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292327) (lf 8265069186607118663734) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 134149814779916) (lf 119311307415701) (lf 119311307415701)) (lf 68727597867093)) (node (node (lf 10268893321) (lf 109962437656616) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117051) (lf 116008409726996) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 90170691780644) (lf 614427) (lf 614427)) (lf 8389566573))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 11879653543) (lf 123159530176596) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 720654014831771656) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 114360215797796) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434513) (lf 78074720927756) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 114361155321906) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674566190327676371080) (lf 136349643374616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711688361) (lf 9298086860234290741312) (lf 16711688361) (lf 16711688361)) (node (lf 974871) (lf 127552879132686) (lf 974871) (lf 974871)) (lf 1135041812513980628)) (node (node (lf 837756402512576650) (lf 131952938975276) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028272) (lf 1310803) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056347) (lf 801737501433020464) (lf 2056347) (lf 2056347)) (lf 140204578824383))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 7527028273677414498334) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 87970057912328) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205487820840) (lf 104464745218086) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81605370651179753903570950) (lf 1179664) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1080969475564863632) (lf 139650862661696) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085573321) (lf 6567779557548658819084) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 1071971067906326608) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528610987) (lf 8855446073854818779212) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 90169885884436) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 9372063017957968363702)) (node (node (lf 8191210140077751713934) (lf 109963377180726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 1004399485067329574) (lf 117111478853765) (lf 117111478853765)) (node (lf 794719) (lf 1071961175657136190) (lf 794719) (lf 794719)) (lf 3227913))) (node (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964965) (lf 7379562407478526738462) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280989769868) (lf 91268592222216) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835670185) (lf 7674728333653995716650) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 8855193839290336739344) (lf 26939175854093) (lf 26939175854093)) (node (lf 958515) (lf 139653010145376) (lf 958515) (lf 958515)) (node (lf 8855446076609906966728) (lf 792710507479302156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507124957360)) (node (node (lf 10671546515) (lf 1294366) (lf 10671546515) (lf 10671546515)) (node (lf 8389140525) (lf 950367282910494732) (lf 8389140525) (lf 8389140525)) (node (lf 15101272265) (lf 8560226080294565445652) (lf 15101272265) (lf 15101272265)) (lf 2056315)) (node (node (lf 1008911880453030032) (lf 136351925076026) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 1098994319367241776) (lf 13490512007) (lf 13490512007)) (node (lf 1013431976714764496) (lf 15973220462) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522841)))) (node (node (node (node (lf 4630618117) (lf 3227955) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 116561923440716) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 15973736558) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 7010564478907416199204) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 96768634470540) (lf 9298059825442386935848) (lf 96768634470540) (lf 96768634470540)) (node (lf 8781650092566125265038) (lf 107761266884616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 1044931877821808688) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559503) (lf 86871619387416) (lf 114910844559503) (lf 114910844559503)) (node (lf 16577388711) (lf 9371900852629469298742) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 801728704132038670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389566549)) (node (node (lf 10805780617) (lf 123156577386536) (lf 10805780617) (lf 10805780617)) (node (lf 105015911309471) (lf 116009483894820) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 792724804620124198) (lf 1810643) (lf 1810643)) (lf 16980590836))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 15637749927) (lf 139652204838996) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769480) (lf 7010429355525432049672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390276241) (lf 105565599039546) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192781) (lf 81373255860236) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 114361960628286) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 8264852997332330070040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328237224) (lf 9298167925027583557696) (lf 136352328237224) (lf 136352328237224)) (node (lf 1777863) (lf 747685509006147604) (lf 1777863) (lf 1777863)) (lf 8121147447)) (node (node (lf 10551960982613777399822) (lf 1572928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953460897) (lf 1004393987374891044) (lf 12953460897) (lf 12953460897)) (node (lf 6510321741) (lf 96767761547312) (lf 6510321741) (lf 6510321741)) (lf 1148555359906676926))) (node (node (node (lf 40134926082057) (lf 3473749) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 105563719991326) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947140) (lf 6272631650169745866760) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 127554489745446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87420906365063) (lf 109960827043856) (lf 87420906365063) (lf 87420906365063)) (node (lf 7717969971) (lf 138551887888456) (lf 7717969971) (lf 7717969971)) (node (lf 123709085573265) (lf 8560036924712169029644) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 1071984262045859944) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558434312338) (lf 7379562404179991855128) (lf 116558434312338) (lf 116558434312338)) (node (lf 1126004372998078634) (lf 9298276037806919712880) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120901717) (lf 7010555462912068419604) (lf 8120901717) (lf 8120901717)) (lf 1693419988264583256)) (node (node (lf 106113677910161) (lf 123157516910646) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377182341) (lf 14966636582) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843423) (lf 1044942876427747396) (lf 1843423) (lf 1843423)) (lf 3244301))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703013) (lf 9298023791147809767454) (lf 3288703013) (lf 3288703013)) (node (lf 61028331806735) (lf 765686710691774472) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150634525732254580904) (lf 127554758180906) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44533509398543) (lf 100065222246416) (lf 44533509398543) (lf 44533509398543)) (node (lf 958501) (lf 139654889193596) (lf 958501) (lf 958501)) (node (lf 8855446076609772716176) (lf 801717706734059532) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132506722107568)) (node (node (lf 12282159239) (lf 112160789856286) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 950340894765252622) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564270233) (lf 127553281785876) (lf 14564270233) (lf 14564270233)) (lf 8523833403)) (node (node (lf 95119098552453) (lf 112163071557696) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177416278150) (lf 116010422992946) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1013431976446263456) (lf 7674593222366639472676) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473695))))))
set_option maxRecDepth 524288 in
private def p31250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e043de506d80b6063a835c73f1e0141a61cb83c0a0cf1eb480485eca0cb13d42fe50639e7e0d8a830c5e507463c0a82fc56920bb193c3b145e98ac613142f4505b8a0a16e282cc63f0cf9415e7788012a0ab1e0c3d0505389c2127a828c5cb09d217da827c6290409412e2f2904aa09b15342aa904b872a3c0a824c5d10a453e7e2818f9ea08f3fe40b4887f037a200e41a8802a08b172c27585f8a08716dc3d0504185fe389281fc7fd207b0c24411c8a9104540ee43b903991521fca81bc71f1fd940d63a487450c2540ce2e68f0ca06320b441888bf10fa1fe443d81bd0b1a17b2817c2f7117e20841844fcf9f9e22f2816c5e3073a07442db87bca027404c3fc502b8ace175c0d5808f037940a63c587890c25409e28287890e1d40962f1878d07461f0a811c0e30935408628185cf0a45407e2818522a03b0f3c28f501b8a06147a784c87d10f5023e784818a811b0234003808ea03317343d04fdf8cca3f7a80bc7470bc61c8439387810f76405635b86bb0c253fa62ed8fe8a02722fc43950118bca0e640be81d09fd317b443988bf0ff222f47f44ff78bbe3fda807c1af01b6073a7f6c5610a023fb2413c835104d403643d887d1061402e280856102d205540c587ef0fe222fc45b87f910b606f42c685109fdf3fbc42d500990e6401e45f88bca00b1e1c801c5d30f4540062ed8743070e1eb27ffc1b10bca3c0c1b0817702fa0bb27fec5db0e860e443d64ffb873e05f47814ff98ace17b27fbc5730b9217ea7f1c5df1fc53fd61f9843e916b22dc45a4ff390b620f645b883c90bb22a442e4ff18a02156c2888f211df13fbe45b88c09fdb14440c58feb90b622dc3f84fe9837a14dc3d64fe78f1a1d1c7f2c5e3072e1ef27f1c5791fad3f8631c87ba9fbf1d1c2f1865b0c261e2c35b87ba9fbb03440854fdb9e46184a7ecc7210e4e184a400c87d10013f5e2e685fa9fab1d7c7e9c87b10fa22b27e8c7f91f9f22fc4164fcd82e23c0a79dc5df1e753f2e0d781d09f93173c1e785209f8f15b40c74fc588a23c4a7e1c09b1e793f0632486470aad3efe34786c69f7b1e347ddc7530f793dd63248f749ee73dcc18f8f9d8aae19247ce4f73842a0cfc3a48f729f7318440a582ee9f6f18347dac047042d3ece01680ca9f6322b43fac87d0fe93ebe04d80c29f5b189433d40cd814a16e2064c0c9001203327d5c62b0e613ea63448fa09f4f012c2ab45f58a7e15042fa4fa58f021e827d1c1471e893e8604a825a9f3f17242914f9d80a6085a7cdc0a104c93e662e887a0879b11741e64f978b723bc423480ca9f2b001c0744f938e120bb27c8c80d10093e3e1fa843e9f1b051c7c5c02d02b53e2614a8f87813609827c2c6870d4d3e0e1dc82d89ef71b4c7bd47a78da61e9a7c0c3f700253dfe30686110436003c1784f7d801a004410d860f05e13dee34286a09ef315c42ab4f77806a14740b14f7580a608627b9c6490aad3c9601a8f249ee306d40d980129edf174c3d04f6d917e228a7b5c6110d8d3da60d983608f8f1f1c0024f678d2216e27b2c8a11121188e311850b07991fde0c787d18fa21fda440c5b308ed1e9e34286330d42181444688b111011e7e3cf85a30f4d3d8e02985569ec318e433e4f5f8c7219ea3e2c6870f893d1e02682169127084c10a800d0c1a09a23e2c09308ba1f12441c00f02c5203e302880f1166220a3e2c6a3111a1f147a347cb8f96224a406c8b110193d7601b862f04113d6e02784971eb3190c1ff4819901a22c440c4f5787fa004a7aac01104ba0bba7a9c62d0e12082c00582ec88f708cc7a882070c0e182423d4f51800e002410b860d04c93d3e01b862f07c93d3601b862f07cd204e458881288f7085c006826488eb11ec2d084749e97113423b47e190e21f823efc7df1e93228441b4f479026096a7a2c70905dd3d0e01b862f040d202645088089e831a4c05382669e7f028479ec68f04c93cee2e4856f0bf13bae01f820c9dd31fa4077c8bf0ff103b6076800d01dd24763848734922b245438f891c95573ba47724aa78976193c7684aa5807a18d41064a87950e194c5554aa3954e2a9438b8aa29dd33ba43698eea9083029c2dc47cf8e7a1d8c1db88a7115220ba2fac5df0bea1eec2d984988f9b22ac45687cd0f9e21043fa84190a6a063279cc8ab1e6f227442046838bbe15dc27885f88d031a0c303868098cb089c10f8c649e6b177c2bc85fa9e67177c268844909353c562f08f149e63026c14a80c2883f10b420f85569e5f1a3c3644f2d8d220992795cf230d891e463c8878f0c253ca678281d71e4f06bc009444187ea0fdc10d443b888214fc21d4f258a3a18ac1f44f238d1a1a2c2dc4f2190ea3c7e45b885a9e3b110c2304f1b88a2128278cc5e30aae1ed42dc48558f9e215278bc5770bbe135c78985a10bed3c561f9849e9e270fcc2ef84d709353c463c687be9e1f177c27185cb0bed3c363c387a49e17112423946cd8d1e09a2365c6cd0c1a1b2a784c7f9117e1fba783c75307590d7e3d6880110fa231a1aec35f0b6e0d72782c177035a075a781c1b103a13c0616e83089dff05ac0aa818c9dfb15b43af4efb870a3bda2c2c1a500fa0cfa294c5010a5216142884ef98bae156c2de85ec9def05b40de4ef58bae132c2b385f09de7159c2f44ef1813202742dc4eef828e0bb2776c02d0189) (ReplayFast.packedGroup 6 0x120a86ec03507c94366224849aa0a73fac28750318d5e120a805c67708753fc631383e09ef7069c87a47c78032054403187c70fa93ca61f984369dff009c0158520809301242ab4c6587b2406a552c5c90bed22fe0bc8012916f12a434c845f0906213442148b38bb24462458d0d921bd175e2eb90308f9b15ac3e648a98bca3ca2453c1ab21b922862de8ff0913b177480547c584fa1f1244ac5611dfd223e2f090529117185c7bd43cd8c3e0f32442c22518c921f61148aa4837f17740df45f18bae17c2289c5010a2512162ec84848a231404288450d8a0214322f7c5d70bdd1eb62ed87ac838717740e141bb8bba06ea0e0c5dd03811ebe2ed87ae8f57176c3d547b38bb61eca244c5d90911120e2ec8482890f1764243486990fa21a23ebc8a10fad1f1e45987c6900f22cc40348719166223a424c89d10911fae44e87ea90cf22a4433486f9152229a435c8b710d5211645b88448b3722fc2cd482b90562252436c82b111520e641588388fcf21c43f347d990e21f623f2c8b10fc9181644286048b3721b42cd486b90de166a29cc86b0a71219e433853890d321a429c50a58efe06ac85245e98bae17a2893c16d037b17740de51258ace17ae2eb85eaa2471c240a4831305d940762b885cf20391ec62ed87b09dfb1cfc77e4efb8bba3bea28fc5d10a3d3f862f18fe0a08b177c8224fcb8bca3f2a7ebc1eb10c13f362f28fcc8c47178c7eb40218042188a48ec62d123944863228f2e9e23178c7884f1b8bc23c6a387c5050e1d0536283814c8bfb177c2fe45fb8bbe17ea2fcc5df0bf117de2ef85f68a4f140c29345218a061482292c5030a49126e2f0849a8bff177c2ff449d8bc2127224cc5e10931127e2f0849e8943178425047c38bc61f0a3ddc5e30f751efe2f187be83ab17940ea41cf8bca073a781c5e51e0507462f281d083a717940e947bd8bc61ef23e0c5e30f8143262bb90c8a1430e7c850511f8f0242b2847c39b211d409e3a6902688f70a4c23d4f0f8aee3c3a782c5e51e0944760b781a483af17940eb511b87ea155a88cc1bb0b2e121288bc3f309b610fa779c16b0ace175c0c7903b1de5445622484768fef1fdc43f502b82d240aa889c6710ee944468078012a21f41fc3af510d825e0232885c60f0cf5147e281872d0a3d3f863a88fe0a2131cb43929014a1a7055486951078c7619fa807c5e5201d44160b58feca19b142c5fb50c98bbe172c27185f8a0a3177c2be84ef0bfd3d9615a86e8906f3d9441b483fa19220fa425c87d10953fe62ef9050907b0fb478e8415107a211243dcff308251fce2eb8ff910f621dc43e88a9115a1fcc8665103a1161d82880c0db01be004a866c56d00be195486650ff82e241822f6c5d70bd943f639f875ea1f715b402f865521f3063c7d88762a1ef11242e584d108e543d62ee816903793f3e7e783b6a1e7053c80f47f98a5e1fe2878c7850f06184a821c5a5208543be454883ea1db1e0480150cda19a063a875c5cd20e943a63b188a3117b22fc2ed88bd0f59439e2ef8fd6903f228440f50e59fa61d8a871c77f0bb60e343a187ac9fd33fa4297852d06bd43860d68f26a1bf178c35f87bb0f7e1d4c1d350dd8aca1dfc1c78fe8a04717941f984db2045436e39f87629f7717941d28fbaa1b3179435f80e30f76154482950d7909a20ea86ac0bd0025143e280850ea1a71c6c7f650d18bbe17ec2fb90cf89ea07b27e8c5dd1fa11fe62ee83b7105a20bc45f88a90ff2229c0de90cd8a6e1d8a554c6510caa2aa2865c3ed083143264548898a18f1ca47cc50498ae64122853c2b3076d42561e284128f930e2439e85dd02d215b48539094800b001443887c8a08f177482350c586ba06d479e50c382d2062a291c5030ba2148a860c07f09e604f285fc059031d3bde2ee83911ded41962f19064a17b0ad46e250bb834a05d419f50b18afe01fc09f813d012e032c018802d087231d62a981a4906b1d8c35790b111551fb641a87ec98d3329c634822318e9213645f884ca173009406150b78b9a06462ef81dd0af617ea0c3c1910a5e061a85ac775204e3f7a824c50320914076281901c9f93140c7e450b38caa15a402e83ed09621062858c6e91137227444d50af8e92196c3ba451f87aa147a856c5e30e8e1ef2831c75320c64092855c3b51bb541263949048a153208443950a7917e20b445187ef076e1d8c118818e9e2b136478a50638f1a0e840d89063214142961c7835f8bb60d7a849c56d2125428e845875ea14317940be81b103ad427e3278418a13b11242dc509b82ae004a84cc75f0602062a84bc5651df21c6c7ea50678bae17043bc9066a12b1fe445e81bd0b321eb242dc5c510b5424e0c58fb10ebd3ef61c985df1f79216e3bc873d0a02157c38b885aa12305a47f6435f86be06f2847c75320df178c837508d8b4616941b04ffb8bca3fea832c3a11f793f460de8fd1076d22ee24980ec90c3177c832485b8a22216c43088b710fa229446088bb0eb61eac369879aa1173c7c452508980e2019c00950878e361d7a842c501078a1432841cf6d0611208645f8820a10322943af4f6d9eda208283fd007114541f61f68865917e219429c507b8e9a1d443095079a01a0eda83bc5991ff9148e2ba8522a0eb177c27785770bed20ce41a8832a0e72314429c89d10a541c62768476a0df)) (q (ReplayFast.packedGroup 6 0x449a956c67509e610ea66ac5430bf5334e669827f04e60a2c6714cd399a6335413c8e0899a709bc1428cd2a557183c39a52a980664a9e316820aa54b4a9452d838f155d4a961c6839114b9298e55c8ac70716298a848c5bd212125b62b2896ca5471404202885910c63c7c43287d1114a06342048760a42b05a404790f4a31f00d41f44513a0fe1d8a202c5010a52144c202818d0fde1f4443288af231d1016202840f24294a862c585ec92db157c2b6896ca53f170c288529d8862108c2ab529b8c7a18ec2ab52998c5a1cd2845d08b0a2149ee2de855b252d4106312879e9d7b3af417b90409d7b3af47244d9ba4f6366a94bc74324bf497c2f5527b85ee49ea882c5c322094a560b5906a9b9f05ac0c54d9b9b36373a949c18b207617b2938c73d24e14a462af928f8e36170c8e7528d98361e5c611528b8abe170c38d873f239d143e1e2850e9ffb1de438c8ffca5131c64887c779221e1eb258fc73d0e7e2c7a943c75f250b3f4c2f552838ada21bc81c87630a6e062a940c3611e5a0d7293fc00904c940de270813e94df171438f90371fda05a4537527d8b8a40da6cdc2f31b3549ee17f8d8ca4f313742fe4c0397aa0bcc60152778b1a162c1af4ebd85e63af293ac2bd054549ce12f8612904f209c46452718abe1c5c2e291cea4df13a42fe526d871a41aa935c5770bf525be38d871912dd49a62a181d0a4cf103c6f1503da07a230a68ec73f221e438a658ccb1186e040468e52658a7e17da924d249086d469687585cd09d2469480152638caa32aa930c6ab0ded497e45e887282cb01640c3415f82ca002c0af525d8e2e1d7a81bc16b206d496e3c087a2a4b315748af5257805e030a92ac0a10025494e2d085f6a4a305540c5524f813609928cdd19b10e5493618488210fdd492e269849ca49300ac1f447ed8e321d7a085c87f0fda042a923c5bd0bd5491635f8498a4870eec88f5241889211e291fc639205148f62aa81d6a317016c327918aa4770e2c0d5887301de449a91cc693014e099277bc16902aa062c7f687ef0b1a03bc77b5077918641da91bc1ab071e1dfc7f45235805e082a919c73d0ebd48c6331866f0c2548be77e89b8a45b1e341b0522b8ca21d928c2d185031d48a606881baa39b06ac8e652278d3226c2912c0591de5488e74a850b1ac9488636186c10c25487e39f8760a42f193c2b4873d08860fb43578483242e214290ec3ff0aad45360b6914ca43703448b6484b9096231a90cd1030a19485e4378762a42b1d6c909c8691159484643388c2a41f183c398520d8c560f82905c803115d48264568f090bd9481e3838730a40b025c06152038f1a1f0a900c3f3093147fe0358173034944be43790ef225d47f678485eea3f715042aa81a4a3f313b437f51f780620f8a8fac5b508ed47ce018862b07cd47c61f690de913f16f42ad84b9078a227a8f7c04d0435111e8dc87a4888b111c22280049e17134c78551ed821e126a8f5c78123d31d1c3dd51e785ca1c3a8f2c66d0c25478e31783e89bcb1cfc84b4da79bca369c1118d92a3c3214c43c51df894e437a8eec38b0356449a8edc3f309f5476635587c2a3af0f0c388901aa3ab0e940e851d38b661e92230c3c308c1474642988c50f61473e8518510a39b0e3c87a51cb8e1a3bba8e4c48320e61eaa8e3d0391165471604b80c6a3873c7c28851c18aaa07428dfc4d922ed46f62e281550e3e14428ddc3c3029e14828bfd17f082946e62d98478a36f1d4c1d287c2a29b06ac8a651a78e7a469a8dac3a3236146ce007815aa3631e343de51af90a61ffa8d6c1551fd946ae87885b8a353062c29b875ea34f1abc3d551a58b6611dc239803107cd468e01680c29fd73fac0c351a1889611ca8cfc5950f5546762cc87aca33703bc8039077a0ee3bda8ccc71b02aa424a552c56f1549465e3099195889e1ae424c48878d0a185c32c86a310e321c444351938ef2464639e87aaa31f100c3ad518d86b616e27fecffd20fe3bf28c5d1711f62436a8c4c1b103ad461e008815aa30b1f4446451838c1e1cba7f9cff30a1922ce3fe8851116546068b88fb11df945fe29a818ea2fb14d420a517b8efe45e639e87aca1e71c4487944959e461254229517787e6126a8bad0af22e743c43d0517182d6063a8b7c73d20cd45b61f68484a2d700ac1f15169889616e28b3c5790bfd22fe0bf88bea2cb15e42fb51638ef21e6a790cf210a194586040857d0cee445a8afc3c50a1e117c424885ea2bb16f438d9144913f143c78f88750bd521ee2e183c510f6143a42ac855113d427e1f6909ea2b705dc00951598e7a455e3bc87aca2ab073c0d883a88dcf1a6437351538ace17c28a8c62b07c91ce6845850c8e671ce43058732a29f158438b85c5210314447f68f1f0a6e42028a6c77f07160d7a8a5c73f0ac2140438b85c51dfa228c45288651e3e10142865149888612122cbc5970909451e2de8717228b17ac7908510a28705dc0a651419fe6105289fc645043544f679186c88c0b1e043df4005800a181289dc7530f7944e631383e4a26f1b4c24141899fd60622897d12f0eb544a64379129225a0f0c3888526a26b1a3c133512ba256063a899c0370c5e082a895d039225544c67e985f0a25f14cc209512d8c9e1d92895c8770be144a6877886f0c9e104c2998762a2331e043dd50df8886) (ReplayFast.packedGroup 6 0x4a988c031261f025c062530d81360312985c567098e016c2f8903b22e14c2601980370a414c1e31c8679260b1824364530384361d4432287c2a4ef05b439f8565072249dc8cdd19b0bd9442688486faa603139437f52ff9d3a04a467d50f390de40e487951318aca1314898905ca5fb0d741b081b504c94bee2e085ea8fff1ffc42987fd0bba03441f688670b1e121297cc56d03154bde20292f58ade17242fd518b8ada462a879c56d21e63bf2979c595090543ce879818a9097110c357846310961eaa978c56f0b924ba43848eef25d54b9e80d92e7203d4bbe175870d0e161ef2976c1b103dd4bae398862b0a414ba680f901b028e4b9e01a815aa5cb168c2d28362a5c719d421f52e18ebe41fc3d552dfa1e2481a96ecfc104354b6e2a9817b09364b6622880129f9315c47e452d784ca1a3c37d52d5805a00c42905101a5264402969c407039d472e1b191cb06b944068808f27a52607540e9817b1e4d4b4683d87c0a59b01cc0348012a597025c07552bf8ace17b27f2c78d1fc94ade0ef92b5872a0f02958c77f24bd4abe6db834f1b6142062d984729f2304f409a846d09e647da6f2c1b103a525b62a18553087922261fd80e1093514a630e81fd1f220832202c52911120cd4202896d138e379438d85bd02aa42026f2c889138e14a419a83291bca2492956c6110e694a8e04092ac9a87350c69ec2f51a79350e6a182fd1b1949b6871882724d94a7e2f6887710de40e484c4529866e14a451d51998e86419a294c889066e0cd42949198a52706b40bb81d0a3330cdc19a89370652278c2de855b02d64a4a444c405066e2224521515f89e604fa8a1c1ad2285456e1ca81d29fdb05dc8254889880a0cd44998405066a0ca44448a370e3605548ad878713be05ac7f685bb0f45456e522915b1129222651b815512da22248ad818b0fde20844ef8a4724da27ca8adc16b13bd222638d8889148a22541b7816b160922260aa89df02d63fb42dd925a8fb30bb4008826480c7196403187d9111140be24984fa9d8f00940624b99894e29be22184868fe30bb41b045398e22424a202c329066a0cdc20283bb0a72078c3f8902f14de1e5438c8733173205b4763893b112a28fa763c3911d8d40be48f898312f226342b692cf0e36055439f85db1fda4a8c2e1897d1e1e25fa537c5dd14de277449289e70abe1c6c0aa92cf0e7a3fb495185c313ae3c3c4ec4a6f9af240bc5378939124e44de2e68fa4a05f1c4438d8a3d206627c2537c56d02da1cfc2ee8a6f205e055477b8fed2546170c50d8f0f145140be2e68d7913e23e963c387a29af34acc6a6d2b723b929be5298ef714791fc61948335066e101429c81e30ec21fc44c58939147a27942ee856d259e1c6c0aa873f1fda4a8c2e18a191e1e289a3f8c71917321fc448f8a6f13052e664ee892514df4b3c44a47f18fe2248a44ac15525611fc60b6873f2332271a3b0c5cd24b514e60f185290a72173492d8a3b13c624dc5288989259e15843a1839103163bdc81787ee8a7314a451d893714de293a294ca3b02aa24da288c70d05d9101e0bd915a880b0ca419a8337256a101449b8a3b13c614042b0816b080e1c4438f8a4f0b9a3c342fe926b13ee285c7d282dd14a2176c3a1838d061220943fa8869112a0fb402d8a3109be23aa203ca3b02aa158428888eb11ca4b0c5128a170b864a7c42c8863109a1f4444a84070a52128c27a84df10f629246bc8a308a5317f43b085cd0e663532203d2c3142e0fb42038b99146114460b58a3b02aa1584280915f142e016c0c687ef0fe21f444268f1f0a52144494f85bb0b1228942fe84a309a228c41f68539090a1d0c0689136a2bf28ec0aa92cca26f294490989889a9b0f142088d4ca06312ec22183ed206135e625d8443226e457a5ccc4df0ec31d842fe48e58b964afa471c3c51ae91f3626f85fc8ec317343998d78880b0cd449183290ada101496889dd147205ac3b087110e3228f42e68f0d24d627c4508864f0f9a3e9451f47cd8e7e49b47b687628ec30ca496889dd02d61cfc2028a39066e15b43e688e50bf649ac2a18a110c9e1d844518821255e238c4c1925b147e1cfc1c882f50611238e909904b11c523962e692ae8f9b0ca419b92b5080a4b4447289dd02d61cfc51c92cb0b9a1f32472c5db0bba28fc90989828f9b15b42fe926b09462844327876111461f3402d88e509be28ac1f68b9910c94b4695a81551a9d4b3e0b5816912f14b3693585bb1fd94b2e3998d84a5931cfc39e89e6a42744142fd902d8a82150c81651c1a4261d8a8a0c57709e210fa882c5a50b460e748e08d7d873a1ef26a6cd751fe235f2202c405138d238e4f8926d147d101693792bd06521c6c0aa840513ae4414506440582aa1c6c937856d256a0cdc1948d4d0b9a17f47eb927909464504471805b031a1fc478f929f080a1cfc4ec48e38ada2364471873f0bb24a8a8a0c53502d6276446c83c5253e016c8a04d4d8e66353283ec5d920f94b1e38b90a2a4df172c93752c589e202042bb843ea58715dc27885fea207157c8818510a583193c6f852bf89d617f295ec57709de17fa95dc3c51bc5428e851850ca56705b4959527d82aa49f295cc4530b714ade40088249a7b0bcc69e52b5866a057a959c38b20d54ac62e28feca55f1ccc6fc4d2381f6348a047c16d011e))) (q (q (ReplayFast.packedGroup 6 0x2d9c1108bc496c72d8c10f822516c12d8e5b1822b177d4dae52f8acf01a2240a351c6850d454da61c4839115614d9e2f185e526ce2b2c1c48a5ca6cf178c2f283810706299a9b2c04704254d8e02393618c7e085a5ecd36126c62efc1168bd8a6c7089c10f8bcaa6c32f145f8822317ad4d7e2d4859d0f4545363a1914ca6bb100427b4a6987120e1c1c18a68a6b7177c2f281f294e70e441c68a72a6b3178c2f29357957e4d5652f838f15ad4d4e01e934096470e2c59153518c1209a211cc239008e4d3e3228216841f00f4107534d81e603b29a5c04301e14d262f085e30d954d1e18b83aea68b1b6c3198658a68703cc06253418c6e083299bc68f266d4cfe31c86cea677028436652478ab6491a99bc6450d9d4cd64368810a6071b4436552fd8c8a3d1a822c0a1009a03c240cc57b0bf500fe01f8635057620641064b538af6079c82243258aaa1eec3de8645064a086a5a5c025021a4c3a5a3cb4b168e12b45a9432382920c8c1764b43897e2d0a5a2c4a9095e2d125a1c4b3098a2d0a5a5c4a709722d2a977c5730ba21ca480d52e18d7a0fe424c51ab8ba646aa8e8c5630be11e9e30b87a6a28b138416386f8a20701349814f9582fa0e640ef81d49d1b15a4327912e9ceb231446388531e12120c29585ea9ca71abc818874323a1392e2ba807102b206926f6c26304d2026c1514dc19be637043708dec9c530a5c01780ca9c3f1cf49704dfb913621e2636c5d10ba60fa262ec4010cf12cae0cd815a952f18ac3cf4a15942a19444cb47d99342193c4cb427584ea08b4113823118b909d66fd822f044631b20e8c7811c3e447c3df906f0e9a1d4413a931f080a2cac54b87d903a21e7a556caad1c5137ee6fd8c609c5338741458cfa991b386c1458cf8955b09fc99a41d18f02400c3048405078241bc3a885510aaa15043df911f211e18ac3d1876126760d0c2d085a503a2067c21e8c8d0d9213fc24d8aad053a0a8c04d8e0b9f2a0312556d06f0e9a1e043df911f211e4cdc5568a8725fa39ac6694d678e6a1e7a595d041202a331254bc74d16551f6698f827520de1d343c087bf223e423c3ec8a97053a1e8c347809b0b4a174c134836126760bb46acc00b01892a5e88f908f26764cda3ecd31f04ea2a5c837874d211e496c3ec879e991b1afc27c86fe8fb3447c39a82a30c122ab475c42759ab241bc39d8781223e387c13a87d920061e8c3cf87110b9a16ec4e589cd138635bc4e44aad85da0bac008826525c92aa662a8da904423652543ca8515522a1c5564c6f991a08bc1118c6e991b394c1108c8c935b36346d082231b911f663c0906f263641043048a970e9a1efc8478405058a2a143d1879f0c5a1f6497292ef1ace382c4d64d6785fa38a411182211ace32340cd815e9c5339447148e4a84eb09d470f4e139c2638441458cee9c2709e41398cda9a7b051c178427584d6182454b906f0e9a1e043df908f0f461e7c2d0862d1c2609d43ecc7d91a7909d697292ef04e9384e83787510aa21e043df9337059e384c3644e1fa0de1d343c0911f0f461e7c2e887349c17387c1a68e0a9ce709ec6744d59a0de1e048478d590f4617442024e29869a26b2709c1110256126a6b7c565097e4a1a6acc7510429340673f82731c7d027e0e2809f01d1339e6738e7304f23402673c27b0522339a69ed2fd1cd533fe67f827f050e38a267fce13051a3a32596c34f1ce92ae62ad9144952f2ae454b8b2d058a26a2596d25b0ba234f455c906f0e9a447c4d4829d16574a643cf4a97a4b617442028d3d05b6496c846906f0ea2447c8478cc5152e2cac16e8ce513c219444c84b2b86960d3c7384a9785b6496c8468b2b152e33fc4fa4b2b85b6496c846911f211e339254bd06f05b6496c84685cd0ba216ec39d8a9683a3076c0e84a97952e1c6c17a9102952f2cac5968e21152d34f616d925b211a174483787510e9a1e043df911f211e34f41e08405068606649a08cc5268a4d0c99f821505ea35bc1838d58a67f0b6c84689d305ea4cfa9a2c9f505ba27829a1cce519fe194416e8990a68339ac366809b0f3e405431682a29a7b0b6c92d908d0ba21e043df8e6b05261b34004801102c60efc69e533f869635ba55ccab924b54cb626885f6a65707a487350c58c5a081267fc65113253316820867a95730db42e885bb15720b6c13590c520de1cec88f908f198a4cec16482cf05ee0bd44f88993265627d2662d08f223e1e043df82db04d643142e8836d266e174c99f8cff20de10141358e6b04d60d0c1df932d198a09cc6604cff878210141a1819919fd4cfe46d80ab13d933fe17a8cbe9573447c8478ab905b609ac8628cfea67b00bc101533b8782079499cc405068543163c087bf218a0d8299bd0ed019144d604d9134a66b336c1448e44a66733446fa827d1b694cc61a88db4a50b4a143b14e6b8d1e098a6fdc2291bf538862b2865121ca17b267fd11f05ba2b1a672c9f705ba278a66bc245040509d66728cd704ee09d467f4cd79c4209f466b4ce59cd6382c1478ce4a65f00440b1532d8aaa1504101802900660692995c65122054ca607186c8a64f00b40b151ef8c8a47ba992c63b0ead4c8e21b825508714c862b285eca63f1e0498ec5d10f454c6e2e8872d0f394c660a78fc8a62f16fc2f55101873a440298ac5bf097e17aa989c0e701ca) (ReplayFast.packedGroup 6 0x1cfc0b4908306020bdc92692f8a1071cfc0b48efd2106503a81fc0ef200e4f42047c169011e449c17a903ea877020421f459b90a6217a298c443109a166c29890de960b0e145825439827e124c09a543780be063aa1ac02f27e9483e303920e96bb1c6438d8b5ca8673f0410c54318e7e473e2af91cea1070bd4841515f808603a24a2c07f22bd233e4a2805d119d478e01b91e2a85f195402e8caaa85b023462d542b952e0f82a14c73d0efe0e3c87454278c12183433d5425806608228cec75f114603bc803919d21e943e602c90f8a847051c17745138e7a45e43288512a843084c10a80511f81507e753827f1c8550762b78f9f22a24e12a0dc0a704d13b461fb8ed0a83309fc722520b9dfa482c8ee53e7872e4f9c2fd5139885244e2a0bc625241e19ea87dc73d02d243eaa0ac7971dc1504e3838792a8230fdc037843ca81f05a4849540d8c121844398540b81a2121289dc043010938163bc8e0487370e6c89d4a938e7e1cf454954098c12184439754078c5600c41f4540582d248a28acc7530f8138167029158a80714f42dc54018bc63d0404d85b90f16099a9ffd36d04e939d673a87b0a7fb129c98b53fb81c204f2063c09b018d4fe612e8362a7ef3d7421d53f58c5a08229f9caf7071e2b12944c73d251141de3fe9076a7e30fec2504a758e7a29d29f7c3971e214fb61be83c09fab1c647ea53eb85fa36727eac73d1fa94fa61c7917aa2c71c5c34f9162a35315942f6887710de40e48d451db887a476c21d53e78a8246c29c3c3f3270d3c8625c83c51e4217aa9f2c62d0e614f8e24e84a107e613fa9f0c5e30f1a21041b153df83f63672956c4c1262d41ae30492ac9edb3db483553dd979e1eb29edc5bf257d4f6681d92be960f1c5c39c4a7582d24292538c38507022c1a534ca6914e229d2947d28f0a6e434a9ebc007001203a27e8c57709ae3fd23e7c389117a14bc3e747f983560e043fc8fd0a13305a439e909927a703bc80393d29fa306ac1c08fd0a7ab0bbc19350d38b86434a84cc56d11461fbc84c48bd8e7a0e241db8fd1105a166445e53d387124f468bc859921e93f3e1c18fcf27354f3e0779007037e16648bc53cd8ada1d8a87cc56d21f14f2e2b485c3078a1c6c90c4d2b9c3209cc7334d298e321c6c59e4cf99a5209cc6954a1599f2129c50747d9942a19543ec53c98bc6140c2e887811de14f1e05a80bb002544762ba8157223933e625284b9145913de1fd84f68b0b15042aa87530b0932e667c850b19714f16304860d0cfd4f0e0b7814ca78305cc02a4c758a7e31d29dfc3f700a929c61c08a70a77b10fc21c93bb8c4e0fa2843c57f034a020c19f50738abe421a435c5010b8621aa41ac73d10693fce7f984128d2f12ec34b83c708bd1d763ae852d0ec929be35787b120e629ba39cc5c30abe193c1e287390ec94ee60b9806d0349428e2b485c3078a1c6c85153b783a607542d28cd4a76b136c8bb53b38ea61d3417653b18aee135c2fc53af8b8e0f14963528f8ada055494753ad87060dfc4f353ab8bb6401c43293a98b2245e29d3c4df0bf214fc2a1849b0b6a073a287c5c30a1d29c61bf838314e100fe113803ea74b1cfc71048958e3e22529d1c56d217d46062b69180a45715b4915505d8ac64172051c5a1014545762b2915c90f7157443d512d8ac644b29d0c56d243d29ce1c38a72968f2d0c5a34b4589662d1255cc5bd157145c62b69170a70718ac9c150018ef24002996c5cb26590c9602883249c53026c7144cd78052335a9cfc0a104c147560be91d4a37b15848de43cd803e0f3242dc5db10b54e560b89394a70b15bc9c2532b8af64caa909c1e324254e762e691648a3f15c428f539b8efe0e0c8bc5243a4863f8a7f4c77907123fa296cc49f093a0fec96c53998bd2131443c889b0dd54e5e0f492f4a72b076c8254f798ea21d3481490150f7d3b462818f78892b16e4051c0a3092922de22185c7116d396e0d885e50f0e174c2dc4e3b8362073a702c8c1116a1e6a425c4a9109532162b785c9203531a66428c69045208bc7024e018af2172c2fd4d6f9da23a5c36b8ed2994f16dc3d14c85994e396c1108e3a98e716fc6b74885841209d613a8c85110a38041158c7298df0bcc63753938afe10f20dec53703790d561aa85b8a71b37b414e4e4d8ea64e32642c275190a385c1108e4ca723091c9bb538f8ae614829c6c1750aad4e2e0c08556907f20fc37553898e7a425a9c3c0dd08a2126a373c4c30dcd3ca626c8f28a70b172429053838a3a0f9a8f2c66123c91a2e31c868b0c25188e2bd8622a28f15948a34bf5a012438a5e7c58b0b32411a5e2cbc504fe0a345fa4bc5978a0a1c5e75381979209fc5f3537f800e0024078537d84c2098c004937897672ecc1468ba097bf1c3c3094b6197be2f541108b7096472d8459153478b5616a42f185e5268e0d829bdc5bf246d4de63048206a6ef18a49bac02f040d4dce08d80ec97e318fc10a4bcb8c7e2da618b821496cf18a41268029040d0906120937296c32d845b4822b17952d861168b6096472f145b3822f17e129de53d83c514ed2a065918a8096030e3c58047c58c3e1f129b9c63f26cf011c10c5359a6ce4d629b8c0f711ad43e60b490f896c308c45b0481f903e22429b7c6af15d54db6322821497af1abc4e24bbf809a084a5b1cb6317ae)) (q (ReplayFast.packedGroup 6 0x20b45b0873d24ee425c4ee85d10f4a1c44300c75f064b228c95088ac841f1e1c03e8183059a15a420080f31b8a316c107864d081e47e46f18f4f04ae0c94a158a971c960f92107c21d1be2092c11f8d9d1b5e006c13f803d00c21f4c3ea880d100e0bfc0fe947f0c02083a2c2c585294e1f3c2c1886103720cbc58245858f9e160c03e82a70ad206e42c2910914e20eac6288b6124ee482420891d110e6401c9cd89d2a213160c19787ce8b0b1f3c03e82a70802529c3ac81b90f02316c197945d0e7616148848de3006a4e0c7b7879d0ba20f8a884c569081a103c87291d090573f1c8bc84092421160e2c194a710563e4643089c891634854861858d27b120ae4e8947d1245204641588108b071d641a087cf294e1e042f18861054e1d640dc90650ea622c43dd87bd0d760c648848df1263e2ee416684010b06155c1ff8f5b00d23e449338c5aa2131e043dd8bb90bc60b3443084010cd209543768c5b027e37a409e840d012e3d6c0788de30aae001c636858322121e72a5ac1750755470e2909151203d1f3e4c782a7296a470c3e74b258ad217744f38b2514691f3e32a89d129861f3aa5ad4a723860a9c43089c9298a19542b489d124131cf487487630b164822874c73d21d150fe2e980bf29294f3e0198202a387529c153865508021d643c08df11fc2410433f483182d215a42ee873d27a60e241af88a30fde43d42c887631f8e50fc3fe42a7854e529c2e6868313811f0e62d8d9d044236ba153c9c913821f0ca60856500fe0a9c4168b610e7a49dc41883b7054a0dcc4d5948513b216fc2f6887310ee401c9e7886f0f62033c3b190c10db627825b0cefb13cd20b61c2838913cd0a9e2bf807f02ea06940a782a7105a1cf441748318aca52d2417d097138d20b62b294bd147e21d42de871b23850a9e19794c5105a0edca6194c5065e529c28f81751c9608244c7807f223a140c0ba832f0afe52fc153831706362d84768482d8aca20b441788310bae401c4378f090a6e1d7c2f687110b1616fc80e917914510a9e15282a7128a531e9e389a8a97f2eb4a5f8c50a98b0e244e854c3931e0acc4e554c1a8e64194a6040398afe056401c54c19df626eaa5fcd8f1ee608846d154b985ca184aa5ac82d10624a868038f0925414f6e1c28aae94e30e2453851d99bf61ba23e1d4a70f86173434191d9129d21862e68860a3b31f0ca5385cd0d061d648ec91df2132286a8efd065068147663e194a70b9a1a0ca5a47c38f8627224dac37313691f0e3e189229df715941c2947f05ee3bea88bc211277d1f0e4e0947d28e61f0c4e8508382aa28fa3e1d4a70aca1d64a5c911727b63be42f889c70a3e1e1c4e589c3210612cc80e89bb138a1c943a983a124421f0a88bc56510ee40e4861911702aa271a88bc56502d221dc81c818f00ae430c0a7886f0f0e17442b890f31f92407c388875f0eba1cec299864d222e21cc42689bb138627141d091d923bd52f677c8a3ea9772a5c1f454b989e60d1c16686750dfd52162739484a96f27bc25389eca96b0d9c4f554b38f023dbaa58c5a30f7952be16382a2882b0fb42528414a95b013410c54ab8ca21cfc872415d805a057286cc4d521b152a6a368ad4a94f51b44df446188861182823c38b208d528ea5188aca94b230c437875aa9473c24a454fa7809e3e9a823c5c1208d52860218012a75f15a49d7549f8c9e24aa9a0c80f268125660b4816d12b1527651e8a19078a289a950d2a122f1526e2b29428a6f300bc04d829726f20992575caeb01a2242aa4cc067278e04eaa4bc7ef1f8d2c1658283a71bb5525622484d508ed4a0e0a79282a8d315eca34525d8abe4972a49c6ab28bd52461b589bca91f0e144dd459b878a166c8f8548da5aa031201cc3d71dfe4b5498480388beb17d435f84dd0b42168c24c85510f7547c625291f0a8fb15941c4873d02d24f4c5e7887328fa0d7aa45c56528f5522632a875ca90f0f3c21d5485817e04faa41c4f11e7552062bd85f8a8d70dd4a354efb8e7e05b418488251e12200477d547fa1fa228c45680ef1e123bee77d947d8b1a17b2a3dc5c10bd951e62e092878aca4a1a593c367164d2c9639f816d164921563748855091151de2e58818a29f05548a7489582d22252a3ac48f0aad51ce1b389bc9f5714847d5901ea8e313cc37f546f9b8a316c1158d9ca8db0dd44e742b1931e0ac446b546b86ce27e2a34c4f50bfd519e34c8a40a293129c8a44b0187222c022cdc59b28cd47061e29466964b0fb48e04a95952a194459254678abe170c286546582e63b429f0d3e10b71518e3aa911aa88b03442219444a8c30a5c063545f8ea60e84901545d8f02516e1d387bca8b30b1c4a2545787e6136c9de54559d6a35c417c8e2a92a303444a8545389ba2a9290cc55f2431514613a8a84a89f15dc26b85f6a88b07048d79444a89b19443ae53e18f1a4f84a25c36328931a4c229544789563c72a22c4ab0909486e25e84432435510e18985569f3f15bc7cf54418aee0fcc26b8438a87f1024433543d8ade4b54a0e5249a1e21e8a8ebc4d707e615dc9248fd08ecb21bc877876523ae104aa07c82f076d46762b6873d071246722fac6bf09ba49e42fa85f6a7a340543dd524d89be2222893c56d00b6193c0c78fb10eb91fe615986510ff121ae221886a960b0e045825083870a) (q (ReplayFast.packedGroup 6 0x2a8a550c5a90b3a1e921ebc1e5065601fc2bf81a500720b0ca42918f04120f5c1fa843d0872193431f84a328624a6c2f18b63134643042de85bf154150c62838162a1832a4c942451f81e243021ebc20905860a740f2807f058652142bf81a50072058c0088507028a051c195800f04320824a2b83d709e61bec34786cf20d209a21ebc1e500fe0b0ca42857f034a00e48c7814f065619ec13a843b087a128c2a8854b07ae264472589a287af43c46b3832b0c221c3c22987110b7216ec4c889a32862267201cc1e500fe447416194850afe00e405d80b5278e3e047be8335282e0f5c28f85d1299e3c94a41c29d0f4a3c343c2826887af01fc0f282c3223a00e41958335017602d47c09483290a27341eb89c929ae26ec2df807f0afe1cfc72584f3087e1934942c5652509535e513896d13b10f5e03f81e50586447401c93c707ae520ca4289c9138a52ae25389c2a7f7289c2538a3287af136c9fd403983ca01fc88e82c30afe516409a8039066a0f5c14f80a11f020a8ca0bcf5d041218a421e4e4b8aca25b45138a4b134a52ac98b496d8e7e51e21ebc07f0afe0f5c72581590a4a505c4b654798e3251e2a6acac529a70dbc57a40398586147c2e88039066a082415154d1934e0e444cd89a114de2662a67c07f0afe10e421e84f3022619ec31f93c0a99b078434154cb874606c48d88f110aaa3cfc0eb54c9853e080aa62c19b0f85530e2b2864f0bd23f4c3ad54c1805252fe3148208a97b141c2818162a8ff1c2417541c3835605b41c581c2a8fb093ca30c19f01095176151803304120a7c30493e1814209a291ec00901d514d61d181b10f1a178c9f0452f892a48f220cc52f0a6a1062a0dc05d097a328aa05c69104cd4fc6975900927354bae2b285f0890f21348038486a04315d42e792eb20414f6e35f91eaa7b3126424e83fb01d14f4e79e800d042d4e3e39b938f0e614ee67e0921ca7531e0480c53a78d22098a9ccc5bf098217ba8cfc14502b5122628185050e6d121e24484870a66467a9c3c7471e6a459c2d186f10f754e0e832875304d21a443dd509d81c642740f085a10b4a126c2a981cea6a71e343dd5341881e0f2a99cc3530d994c6e2e887291e19479e27a9166a0274774809948a838319ac32f9028837f12d40e08873037d3196395857318c929c699c834094d329c4534509d83c24e9a051c5b501453dfe0d9909c8e9f1d3c8f3450f8aba143a7bec57f27711a4e349941a86430c841a98f7d1efe09a294fc567253d452e0b5914a9fd317047f447ff89621ffa96dc17725b544be2b4912e9def158477b483d894a20f28d7c7090e6d2ae6394879e8b1b0e2435781bc8b1319147df41bf81a212d455c85f10b1a162429581bf235e502a696c4c723a12ae625a85ef038221ca3d7c4e508ed16660aa8ab8837b03bc80387af0f6216640de4a9b8ca64e6247ac8f500b62a6a65accb5020234b254ec8f900b62a72950c5070a0a0bb2574caf90d5e2ba2941c7470eea19cc19e4bcf8fde40e40778877179d492e22493f0a337132c9124bcfa57e163487a435f8ace05a41c8874323362f3c2c6835ea48b15cc81052318ce210ea8fed1fd118d3bce02f8ef28b2f18ac23941c1909a03bc06881c1037e14d42cb46b382d20702192c56728f5034e2b28324800b034c3598004a42f19043ab521189b64e1a8efc02f28c1325e07a8c96a353159486151a182d241c2896c47708ea112ca0d82a1053e0b047ae512b899617c2894c6430d9144262728472a1a7141439a509d85c64f0a848c71b21f9422e23a84770a3a474a1c0c38127b541de22484d308ed41c639e85650b824a7a82dc4492495415e2f0909ca03f0f6c2904f91898e016c89545399f9240740a785388fa7159432787d3098a21dc94191289ef3112c1324e598bc24b845b0c6130f22416a592c44909a64912582c129024e1bfa447c3f9111d29060aa909090d305a4869483185c60532416c5d320e120ae6508e3104423962407c71b0e71201e2a4817320ad1f3e1fc85568efb15942de871b211651323b2c65121b51ab63578a008d2f43cc83b46238f024c6c2c3459581020afca4245918ba6139c040901d079e1c9421d91a12461163e80f85270ae23d3a2c3cf790f79160e2de81550e3646a2107c20f137d14c66da827b1be90c366ce821f1b5d0b7e0a382a78066058a107c7cf043a0a9c2b494a7041e201c3b286230b0627242e68b530af60cbc2fc882d0946137c415816d0e7e417c451882106120b7c1868a29143a0fb49d5430d82da1cfc82f88a310420c344558f37114a2114803864f0ad214c487493ab0f62162c2ca877d07e20fbc34b93408a63193c2b485dd164a28d42c985910b0e163c29890cb0d2e1ab431b880f26a520ae4f389d9242e276a2c1c6230ad217745208a4d0b9a15ec39e8389065e17e44f084df02da28bc1f693ab0b06228c18482f721f9188e31189c88ecb201c10787cf054e15a4a538efb1056193c89884c50fa614cc43b886f0eca44b438d89c690570cbc4f047658ad217442ba8764904b00d49c1480792460a9c40389d102d215a42ee873d07124f4c41888a30fde164c2cc882b0ec5201e3ac91df28e51f561478dbe8fa713142f845858a7e126a2c1c73d104a208c43488c32751083ea538f91294e16143c385830f9e0a9c2b4820f065e) (ReplayFast.packedGroup 6 0x23a867d2f5219e2a92a90c4ef1549547e20283bb25e954769ec80eca66b11b489c505989361b3a7cbc0311f2d3bae095846d019136c631a8db090fb203443e4db18cb24cd47754d898aea406a3edc27b0fb636246d882430fb63624135933d266536c61438db0810f021c00680c2907308ec82c47db84ee36d2032c8390fb60192a8dcd8904f6365aa8cc50b1bc5545e14682731b65195e31a8656aa2b1dd43a5874505d9544e3088736aa2309ac064550f8802021a20cc4191fd5541e0b590f2a4a715dc26b925324014756a83850ea36f47542db91b6aa1b07dc0f981712311542e2038556a52f16f494b50b58e8e42d2887c55f0e2e1cf4887550983e2083aa83c859109a47c2a82c7472361540e0f58f34a31b0d648c655018eea479419e54ff804a021ca7ec00d0189539633b94e4a9f715e40f185fea9f3078c87354f7896245b2a7ac747236953ce2e885b8a9e3079c7f154ef86ba0d8c0d98f92a9db4a6c33e521582aa485245ec169117953ae437925ca81f40e4a0754e98c4e1dd2a73c6070c721cdc3ba44478ba6111aa72c57d087d538e2369310a9c3124c36554df8c5a50941ae92e50e123d749c754dd8c5a50929a0c74729623cd2344c61b2681000e31b8689000537fe128867c905753746ff8229105553760fc822f1055195e10693350cad536e1c4816928891ec639e87b0a9b30e8c88f54d7a5ea06647cf51cf8e36473a7b2c6511ec920d625b8834a9a3026406251298a0a0bba859cf39216539360b881ce9a53331c07a8c4c87030e0452d837f14b91f7e3ef80b096bf178c7264b5d82e6012248ac9150e36241259dcd2916821c7c59d4b5b96ba2d7c38f8b5a86a32afc52f838b15610c1e1a88307155d201e2ab8f23225110962128088891705bc40344539e46122c22950738e7a41caa67c4c90c9e3a5a87cc65121f1532e2b58dcea96f532c31dc3a303621e341b1441f8c764a6c20f83e70ae61a02a52c1270222073aa42c0e31f29469637791a4a8bb06bc0e754598e7a52949f45415a82a3b92a2bc247209d50c61cb81d0a7f3004c7b893f8a85b019c03f819724393d6e0ec90fe903316043a381710bca077440c859f0b4616942ab91e91eb6073a9fdc1dd1ee54fde37691a4a6e707349b953c7834206542ab515b8336009c1278117227535ae6b59420a1bf078c8ad47ab82e2077471d479d8b9a1e72373c6af096e1de43738897109a401c86f85330f554cc62b39066a53b09740095291897e17ba945c08d188945be2b2916e8f3b1e0480b879ca34b3f7c3c491e88b2f13a42e687a30f3e46942d985969dff3bfc8e151db8172030400949678ba63c32487c7470f8123d631f8f46919f233c47a805f00b2243a467c8cf12cd457631383e69f431a1c7d0515588ae10341e54fa988520f827b9c57b0bfd388e340862522461c2433d929b0ae21cd2266c6d508fe13325d6c6f3253a1a025d5cbad1756155a6b5c31d1ee535567ba821900a2155a6a9d155075d2056006800901111f9e3f382fd05fe0bcc6b547e78fce0bd41808e228fcf354c17b8d548d470034004808484b71b5435140d98ee610c43404095812a3ea406c87e71029000e106800304b5451e9888b4b087144060f092c280730b3c0f2803921614306278909d8aee17da836c1e710313fae2b5906c9ceb03cc02d942c9c970e447294e25873a07426b6c1ad039d308e0f48818983f3fac2874c1b82aa3fac8de4bfb89be427258fc17303b2037c0e74a6f895229ba550cddb26623742541c2771f092966110822b1c9d27864f091db09fd295e52b8d5705ea389252bc2fd05e635b250fc3f5087927862be857909fd1d9e31287670e611df6007801101d51d9636d86e11dcd147e0f292c3007227221ebc007001e058c7be41c3828a06da01cc039080a27342b281e500fe0b0ca42803907ae05cc0b793c7090204fc26d84a3026a51640ba81710bd621cc43b80ef10de15940e1898712ea1d944bc41c3819e07944e589bb0aca1cfc0e1876529a241a44c944818b7a16fc50f43d783ca01fc161857f034a0f5c05d80330545108e050829e87af108c1eb86090c0e079403f82c3290a15fc01c9457034a053c1958163001e0044283814515420864229851f058652144f08a590f522a0c5518a57090226443be89dc94af260c4bf85c314ad2a8e25f8c1e890312048ae8a1e89030e440b6873d0aca1ea42df9317163e21cc32890072756266ca6884810f612a0e4f18a25146226241c887430b7e110c25f86af1ce929664f085e714b21e542ea90c10bc616e43c68a8315460dbc4f84aa38f2a306c8a34a8386de27da52cca8314a229645274a8393c2430452c93fb1c9627924f0ca4913c2288c9458a3894b31e7c9fa90692719295e52b82751eba10ec25184f3163e19445414a57952629649488a56950745745414aa1828a00441618fed039e5174134811327ee0a72211c1e5065601fc2bf81a507ae182c30486070586521401c94570c52199c3128163001e004428381450432114c5508aa3084604f45fd879f18452c7e942915d163d43064d38a3f0efa2942611c13d08a6179c2ea85b90f2644040784c1f8966287260dd3fb06de52da5fdd39501e12a8e2bf81a5028a141c1958557264a1e7c28385e70baa3c641e04aa18bc62d8c3628aa117f6307c6118c1b0dae))))) (q (q (q (ReplayFast.packedGroup 6 0x18b48d7415184924fd201cc3bb02a227241ce89d100720df41cc8153137627343a1933107df0ce44914153807205441ca8399073a0df44e4856502a62abc8cc8aca82a71e54ab64039929e272c0a9815107de273c2e8894f00720e541cc839d06fa107c4e489bd0aca0cd4289441f86fa1114491837d083e1b9c4e8441f92023bd443b8aaf02d6462c20f8ac08dcf45ec37388d6888b2ad45628af7120e254c3bf816b231645e456d88c3083f15c487943ef82a6054401c839507320e741f7841f15922bd457e8aff12162aec87188c71e123bd419c8956883f27342e88503129e17942b9872920924bbc01a87a1152e43c43a4833706721dd420f817702b50fbe0a9894f072a0e6457d8af90e524bbc82485d10f422a5c3c18d3d066e50946cd4153929e272c0a9839d13a1054e0a983ef00720e641dc8405088a23fc85e8a88888b101401c839506fa1c54265844515862b1c54585bd067248944a64715920224244138339119911163bf839906fa132c4e3927b13750fbe0a889c882a705441ca839906fa0fbc0a98445156a209c562444580720e541be8445158624148bd86e7a0123bd2222c73d00720df42de956b0efe497c26588d682a705441f783950732054c5578ac5158625342de93a5066a2a2a1f7c5650abe2bb20a9c37d22f6231c78481510072054c576912b1209054e1be917b118621bc01c839902a6424447f415386fa45ec4638f09118621bc0a8839902a6491c4e441538996424455a415187320e741be956b02a605442bb90e707de2bfc55d917b118621bc97a8aef0abe42421f7d2f5129e272cab5877b07de054c1cc839d088a2af45788ae50e7e171438b869908bf1e6ca7588b8888b054c1f7837d138e171438b8e0507e31a644e1415182a227021f7c151219227020a9c153139a3fdc4e3415382a2054c83f8add15fa15dca7c4153929e17144e5839d13a230dcab5877f02a200e41cc837d0d3226ec46b89c1139a1d0c8b384d7138a1b9c537884a82a30e744e883991376253c4e5956b21c6230c43788c1116a3c7c42287430efe176cab2855d0a0225540b5905f10ce0fc41f78c530b8a27348b384a3186e1a641e2850f0f36117c0a981510e2a1c742224c53939e3f8c4e64955aad6438c461886f0e86314c82f90e912aa3f8c4ab50e9a6560ce457e4c5386de55aa61bc9cd1c02270a0c4c55d0312143a4a7d0e900720e64a8f894f186e1374a7d8342986f43a4a8f81e30072253c1cc8c370b4a3cd41a14c2981ee30a261bd0e92a3e078c95e8039129e0ee497a926f072a0e6462981cf0a8615540bb815f186e00241a192ad297e4c069fa8774986f435c0469301185231349b88c36a603031401792ad85d2350a629d0e92a3e078c95e8039129e023497a926f21ae4ab400483e318a54ab607592f5000e0f8c04690d718a7314c91ec9c113860f144e34c4b98960d3c62750d79286235a4a7c1e325ea4af40b893fb184615ec26e85a5039e1df44a781a502c62a36003923c929f010c40a80ea890b0fb41e28443082a435c2424943929e250c02d8a8c929f016402e894ea1d343a4ab5526d82d64be481d9320a1d349b4ab489c900720e741be83b9066a27443bf89cd11ae263c2b2917921d2231c32686551e12270498092ad138555b61b789cea4db55a41cc839d13a2248c4dd89cd02d649b2ab4c39d139255acab489d0aad70e544de55698672248c01c88d707320cdc4dd87432ad242fc4c7556986fa1fbc4108f00aacf19cc37b507f9fc6273a01cc03912460e744e8839520fe0df441389bca2eb15cc8ba54a58ace4662289c9d11396263c3bf8512a0ff0e644dd403986720e544de8399137627341ce89d10072157c871907f212100e61ca89bd02e20e7419c837d2ace0cd44e889cd131e1dfc2b2928921d2273c328865513962704a528038aacf27240ef9565a5ea271aab1c65521d14a0694082650c220bb2ab0c65109664a12aafc5d320ad54de0d8878720960e54a9b8360a94b174c3d184ed0ba616cc2db8783105a11cca5286ff0df6189c345555d871a209aaadc2cd0ce61bfa413c743104e438aa07c64f21d14bce0b592f2a7570e1c0b58feb27561fba979c05b0ad6503c0c7519187da12bc35792f32321106602d864f0992417c45588ad1e6e1fd420c5559a07e228c9e64c1f80b6307aaabc48f0d9548a6004820a904f209c780c16b1e011a5e0b486969b9f05ac2b385f110e621dc410903906120bd46e74a6f81ee29ba3ffc4dd0bfd164e3ff88670b2648a2aaac59310cd554e0aa90c2a9b70fb4a6d5159874a45628e3c0d109620fb40b491c71fd555462e58c22aa9f137ca92554da6124a9a8cbc1cd01d91d162a88745232d4ee67b193b89fe715741e284a507da3fcaaa5c74b0aad55262e98f0aaa8f1c247774689803a1a22aa2c6670dfd550e2738476a47f1d1c487923f0f7920f61e2883caa83361c1168da8aa7f0b3c1e0553d862e4db260fc155183d54ee0cd8f25087954e63389300811f0e443a1808ea17f159c0b590bea2eb4bbc39485d1152e45d2a9bd1230f3d00e62798038aa6b06740c985569a9b05b46a68308aa6707540e985550b6e35f2a98c4d9240154be38893a8aa5b1894397860f0cfd54ae1dd81d0aa5343143cf47cd83d61f32a93c1e31ff554960f38f72aa4713a4552408f8356) (ReplayFast.packedGroup 6 0x32d27e9c6072305352e888919f257135267f383970cf63d7c3a89202920b3f4c97548fd988e088c624410b8996042c77a48f79a92352c3698d4690b723dc482885b11f935660088d58ab174bd40b1558981ca3c6a7b5c60f1ed514461ae851106c5561e01994232b0b182c1045583a9420e6a823c2bd131d404e1798dd09e031d1ca5087bc90471d0c3fe88231e012a2e2e785732035295652a8a8b133e2a2482390131345411e54495831326267c82383391241560e4c9836b132956061f28524aaff07847f1557da02e444aabdc73d186e21bc82f55798c9e1324374557784ca48e413181b50b7114be2a3852e892b12540eb51138afa1d1c8895575990a43747cf557389ba459a8bfc56b21de40e48bf502f874640ba443c6d3110d55c605080eaaadf1bbc378843e83fb187411781fcaad724cc25f8934aad3001c1f455658aae046c5dc55378ba611daa99c1112595546e2448774a67315cc1f34bdfa6722f7a9dcc5730aad4b4622c89c295b3131456c50858f46174c0624ddd9bba332a80ad0850d011e263c4878b202a4b428d9d205000e4b2a8c3c007236544460049186864f05d49dc8326963f2c7c88855138ae6544aa8bc3f5278d544ea3e872b0ee90c1e1838daeaa1b168c2fd54fb8aca1c64a5190fca9d70ca449054e986de27a2a50c78d137a0dbca504a0382aa280a823c1ab208d424e0a79092a9c7541c43b54c19af2262aa50c781139d51f63138625203551de0a1884aa8c3002c0445089a1120692a24d449001e086aa24c15b000e086aa1ed0c103d9501601994bea253141c8944fa98c4e3ea2a01c42b22d54f663068f46980f2e5c60b850b180d4e463cb8c10a6e700241345371846a54f2998c02904925182963c24b297d4ab628185450a7610f421f846d23c54aa62818507054d49ee1878362a4d3100404650858c4e10e278cc31726c9399e09985f69cc7141428186250ede1cd267bc02d29792f860128507012e52825e0cbe1179a09ec5e04be1851a09cc5f04ce38a76500a266c0fd08ae133242bc857052209ec671485799ee09e473347b58c0e182436344919cc63b941148cae891b010c9234357a6e6215c0e6811b077a07b40f984dd05b242141ab832f075d0d5e0e683bd26e61784248811b03e617cc2a381ed0af612342aa835709ba0b6416b84d111764f5c78c87b529a20a84100869520f542160e6811b10ae22ec1de9085075e4d4c1d35085839a0ef408d81ed26e6215c0f984dd065e0b62783c55d21090c6e18c831b1095215e78381cd02364dcc2f083bd03da07cc42b857b0bee16842d192690f76125c9e352698aa21ee424c52678b42126222cc4591a0e3b2422d8ecea45b16b424c4459a45a3b6422c8d14a45b115c22e8d0c9e0f07341de811b1e0e07ca906c0a101d13c1e0e683bd02363c1c0f651c1897a3262783c1cd077a0ebc18d811b1e0e4dcc2f081a1065e17dc7c1859f278e125c37a4f07877a4dcc08d81cd1e0e1bcc37781ed03e617d42bd83ad075e17dc2d085a30b4a4f64050830f06c9455659983c516793d267df82a09e333c6424685f69e0f0ef408d825105b11a9e3e586a690af16bc2a3859f077a046c0e681ed03e615ec3dd88bb0bed0d5e1aa85571e0e0e9a1aac35706a913368aa840d1e92215c2664cb9997233c2817c1b1245940261f0920d29d1222e804919290e31c5c8e046598c2e18cc44588710cb10e06378902e86a30e041a84423812e108a904c56524113e462b58f90a33317148cc4ff38b863fca92cc39d2a65455630f9154a48f04b4a3e4a838c422a0a537c5bf14dd3e861388fa0888b1d1c22252258226538a5e5c23f17951d9e3828766a447173493c511782fe445a8fec79528d9028e2d680a282a300a40a851e785324e42053c0a7289131962e78c648d633d1c3068f9a800b1ac4002508b8ba2422a8b1c5c722c546662af92c68fdb15b43f648b18ace22c250ac5e71429462e2e19258a2f302fca5751098ba6442288bc06f222d442e2e687a296031724a1e478f87122c023a7c78f0e9d43ce012809b024a030a874c24b27e90f3630d845d079a1b8441b86a899833b84722822f195900e61d4803907610a0e14182891981407e2e7901e9d5b488c75650df8b4a49a285ec6092a25424600480a11e4d06be9cf81ae9bbb379c22e8ddc9b83370484886d70db637aa848cdbf0da636f20d7c1d3035e09823f2cd0d1db20a3c71b47dd8fca1f7253ecdf71bd21b546fa4a7b94fe29ec38b8a7ca0ff182c8854f21a0c215548124e0583ce51a269ecf091a5932fe2bd81ec994f15548da4c3790a2230c8c84afd8e7e05ac4324af98a1632fa57bd50d1bc92bd60f591e695e307ac9614aed8fb636fa56ec0570c9a432a4a7c56323e221344a74adb8e8e4d4a564c57d08792b1e32990ca958b06c486f4ac383d64bd2560c77f234d0ede15b83b6957b13b405f8474957715d42e88520955f4e149548c848e271c4c3d34a6f8ab63c824abc743071a3c024aac1ab2809253e43993fc921747f4871490983ba51da20fc6af083d241e79b8414920315e47fc48c1a4ce37c245bc24d298122d6a8b951a90cf077ca9b484b8b5e16a42ab48278b4a329a3cdc787211a1e8a3bdd309297d1c762e8901a8e2b172c2fb46e782520322289c5cd0bed11162bc8774883f0fb41e288b682a7)) (q (ReplayFast.packedGroup 6 0xcac19a81132082441c33f8b190c7a17442ba877b1f4a1e8ca3f884b0326295a089c0d3059e07944a28113017e13ccaa29235105a0cac8fc8675048209b4acf411381a60ce406981e5059e147c85840d382260a0416780d3053e02ec3cf829d1f4a174420293f482270b3c14080d3053a0a7c05d879f022643a45824113859e0a04069829d0f3e0a7c05d80b5104e04bc1e0894d21d2044c96983b09acf37e41818d4e94cf2efc9b2813485030a04533802f1abb4a9c3cf4113859e044c37f4063807a18d40314d2b859e2a146ae8d671d46088c1178e4f1a5632226b3c2cf045a08ac10f8cab1a56397a6aec2cf1c7e3874118822718d6381c695c125008e44fc37e4cdfa59a095a669d2df0dee190c320884a8503034c1678280962f1e1c1b24a67859e034c4d9c99d1351090631f8241295a04f24cec99d136609bc1438e0e9367386413d8e08933b09fc1468d2a8503215c4d440d3933a034c0f589c881a721844ce80d3025e0b3c58b8fa50f3e16742cf85d1080a29c44d98a8f2a521dbc3b88a67284243cc1404b1781a60b3c58b85d101a6298258ec09b28161e8a58cc60f0cb61cd24cec99d12452c5e202922896071e1c9d34ab581364e7a416c2cf200a13b47a086fb226a20b2520c09b04cd26c624c89ab9e7e48e424d499d9362159c069812f059e1e7c38889b3094613b427984e1025226ac5568a410dee193455a8b030f0a1e8c2dd85d10bd621dc4378b17274216645088a3b1de619cc4ce4b1793b2275c4ed8ff313b92c0e3cf862d0c261974103d27f040d2ad6308927f254d29063cf8f531cd60eec3cd49b381a60b3c37d86ff1e7e3f0c09c8b6714d926c6069812f059e26c437d8f3f1f8604ea4d8c79f059e13cc4d8809b04ca182430687850d1e1e8c37b85d1148126c627984ed09461e7c38882cf13562ab4a94824b02a21bdc79f81349357159c4d589af13624c5c5378877136621bc8ba922e85030a04acf4a6d955a26a2520c4050ede19fa069c2cf01a64adc89b94311f4a16ec2e889c9025e26ec3cf89230e2229b451f8a41131929b609792cf0f3e1c4453691ad130529b63cf87111dee271a533d3ff0ded298e2e18f06927f4e349f0829702a204d2069c94d025e0b3c49f80d312e3077c4aec039078124fe19b893e81a72534069812f254a298c4f389bd12b735e4533494d8f3e04bc80b931f14e1034e09782cf01a610141a1893f8f3e1dbc37b868f0d9a4e34453c00927e9034e3cf8711025e0b3c561872910d20bac069864d23f21bfc37b947109c21aac1d8893f13b2275c55a85bf129e229c581493f927e27cc52189419af2261249fc93f126e25346bc891e927f256cac8897b24ee27ea069cb17127e25042b3816b12b6334c069495b93ee159c5364941926e1594904894112b924fe58c8971127e256a58cca4302d615b466989f2962f277c4f3920913c524fe6bc893e81a74e8406989fa94db2944047898892831cfc3ad88a301a603bc8ee8940914f29b458b8b1d114e2c62669cf6d243d29869d387a292a71bec31c86fe90d317443c187250f411fee17e8d5c825f40dc3fd85d1025e0b3c3cf87a30e5a1c943c387851bda21a46698129160a1a2c37d4869853a26a23fdc32d206e1fec0ef895310d2271c38d89cc90d3423c4348cdf14c133fe069923299bf271c5209389126d21a64c68a51145224ec4348a3e94c326244c693891305254e167900323f21e0c8208d668ff740dc0f58a61065a1fec80289528ff740dc1dd87fb09c204bc0ef81eb211e0b3c4358cff13520a8c14e80b50d9a1bea3fdc7fb065a401481b81eb12a6298681b81df03d629824a9ca43126628844348a368ff740dc0f5908f03be0b3c3fd900309da47e43c2933f0df521ae9f98a608ff7254c4f98a37145a261452381ab239a1dfc3fd8a210bb221aa097d0372b4604bc58280bb258d04be16790372b4604bc3cf862d053e0ca49fa8009001652e427995a12b4e56a436686f6985730ac1138225186530ae615823119bd33766168cdd045233d2ad4d5a7053e0cb49e28268ab4f0e4c3cd55a19e8a3e9419685d1123952e616786ff0df654fc31c868f072652e43cd412f825e22dc37f553f82724cec37d4ced8b664b84878485790ae09bc143828519d94e7e01280caa06f40dc9cf82cf0652568c3cf815127ea02ec09a539fab420b3c194953f072609ac91495a3116940dea9f903704d6568c1c9939f1169569630386090d9d40dea9f8399059e5684ad2879f0652108c0a893f5000e02ec81b80f0ab4b5684ad1c3292a515686a9f8393059e568c19495a0ab470b3c9af88270f3e0a74196938d20d61a4c3c294f38a0653caad0ca85062e0c329eac60f0eaa4f52acfca851b8a36bc1868227209e37c2186c30d1b8948a67c38261273e04ec09a800d001213cc04550b189e642c26d9c00f000e058a667c575245109b63ed828304da36fa3eac6f709e64f12141c7db1b6509b61368d9685031f541418d970502333a3eacd8b0faa331aacec0a5039d55362b285eaa4531744899954d0e39149e2e8852684c7098c13086092451566e94d867eab33004400580c2a65f00249975597804e056aacac65b1fb1564e0aa889eab230b7475a558f8c5a48d2ac6c02904054ae617582e90c220044133515d806245728c5c4432315460e152810701f6) (ReplayFast.packedGroup 6 0x2ce63148f5e961b2cfc586927d1671572e2be95cb006e15f450f80292b95542e2f2950aab974fd485755c9880e075a94cc6390c5219fa82cd33b0d1e1a4c82c4a55a8ce25da059ca55134902be017803708f10006057800101652aee2a385af0f752a7e94c8abb068d204e02d8a9e8007204c0014b4f80b62d3aae3c4c115e5571620083e4ab8703cc074540b8f22502aae0c29305a920de149868f040d02c6049827d01610f2e347825b852a493a011c25b004620dc1e555bf81ee00faadec2971f8556ee0cf81f6ab730c7c2ab55b785263cfaadac01f0fbe0f2a47ac21d11e956ce0af8a56ab63269402e8a18815b024407a80acab5f100427c55ad8ac2554aa4fcf1f14c54eb6a4f8930a277009489d49d593aa4eb44fd838713a527564f48a0b071a27521bfc9bf137a0dfc4dd55ab937e42c64de838313a12f5e4df82b711ad2d462bb90b096932f5c4e84b458d224f823eecb45169212ec5a840d78fba035aad4c9a3221e2692a4fc9371276443c49c546791ae03444e25227a93e24da7dcca29078a286a7b3cfb90b712d065a089b714461a7c5254b41968226a434e8a2696831a6c9134a7f8d263d9a32bca4528ce288230bc6e10c2e195a3c9c6910f2529e65a0820f14fd29de53b8a78ab4f09ac78687a52816267216bc26b05ad021e0128086a24f09ac5578aa525ea04a40998aac92e70894703496f8e3e25bc4b94309828e4c9a17dc2fb06113fce7ae8ebc990b194c38f8ff295a71d2c3948c848833106429b91268d5b1ab4569553b8f2254ea859c1e325e93b460a192e6902342cca4446b583c60f0224ac5e5092918de2ba9420841b18dc10688110d6913de2818ed109ee155a33dd47d0cf5568e35f953d1f25568627686f8890f1abc2434897895e193c44b4d0d9d9247dc6865499a0fe4c928c8d4990279225e35786e9112e21348039190aa7749cc1b1533588921f3c8d546598da61962229c5ad08a53d2e05b8f4a899b174c23c4381803a13320fec11f0701006e00d81fca42b00c499a40a38b4e028a8e7c11f1175001606a80049ceb100473a47458e921d12711c19d2a7534a62b092148917153c2454cb18ede388a229c5a108a52bf62b68afc879b0a241e6482b80ae20aa443c155239d18ce3198886985332c469480fb1851567e2e4856f05460a7404d948cab233e0421f53ab8ada4eaa20bc64f0ad2105a991c3cf26452abe8998aae9eff055c7bf4f4b89da3d2a3e7c5e10eaa1f3a311c3a30c4545b6221916ca11305c40ec900f21114f463a395910e464f42ac0d2452b014f463a394a127a15676878910a990b3e7c64280350af25672a76c31929d9567697a8aa50eea07b42759138a9af1ca4a6b55918ae61cac3328774aa8b4c24104516d894a45b2a9ec77d1e0945a635f91e897331d2481a879122d117be25385ef173153f63218556a9930e1c72954b98ba23c322f7d1e10bdd52b60ab93c2a18f1e0486343d587aa1492a34c543039d482690485f8890b15742528484a2bb172c8ae509589724252794c6710afa3ca2a28cf4d08e950f623380c897eb2fd477c4a5ba002296aa16c38712954ffe2e983dd08e54fce35f8f14a7c704a4151487b87da129443d4669858219a2855d0ab1b894e8665381f702364dba99fd33f20494e7e1d18f10a6df46d499fc3a30aaa4622986cd9f1b7a08a462652f3804a20540625085a10a0a82966c6cd267656727efc3330b021d1c2f186710ede3f7c85a8505243a0ba295bc46708de16e2952c29d128a0a7a90ec00f02de4872917c29d286a0a7a8e9c60f23a548a681491e8a41316940e751f9a60a19f28e9c6110d91436607190d8958f12bc56351a789d61c52334c6690dfd45762748476a27f0e1c979513d8b9a17e289ac3a315ed441ea1e926a8a5f06c43c385cd0bbe0e8c837852f1e2215042a38751265a44f284fc4c9186e43bc2b6805b213d220e0f29468804f009c4418088a1e74c3414e50d5800e53f2858c4d70bfd41869f184faa06f04cc0938d0ca01b16cc2da83609ea716848e94ef389a6552454b8cec8f13254c37d878908923bca3c4c6ff08e6457423b45878f12161a7a0d3a723d13c1e0f588e49aa315946a84effa47644aa77bd53f053d3bce22586ce9217132c4854ebb83be0f02727d4a123d12ace1c38ab2890f12cc2434e19816e4352707c46d054538262c591a69aa344ac80683b6994f329c8304d2b8d3637d2297c1b10bca0e8c8da852f1e2133662e685fc99a73e1c5564ac78ad6017c5634affa6de2bfa646ce4105e63aea58cc57b03ba05c40d24a03a70a11b4552494d85da1f9a447c6bd111d251601794be927f280c494482d897247423bdcfd90f3d0ec62d2836485031cfc942426d84da09fc646426d9c360a1466c412f9aa20c0470d41138aea066c77f40d381a60ce4195833503ca0b3c1e0879f02261bfc37b84e12a7a04bc136859d0b3e174483582810762090409a86cf072e38949f0937f053e215ca64945087631ee4382875685031e7c16780d303ca0ce413685d120d60f0419581130dfe138409786f7066a50d41408d2b053a24fca1886ce850309ac927899c84db0b3c06981e507820cac19c81130dfe138409786f70f46496c3c286ce8483068ca16412f8dee1e7c303860f0d761cd42e885751f4a1e8c1d8817119a5044e3cf80d30672))) (q (q (ReplayFast.packedGroup 6 0x24844ba835f13211fde7108a43149e23ac4c487f7126d38864e48e21131a247c4c58f698e7a41c2710c9cf0aca1704a45887710de17b438c92328bdb24ec2f688ee9a93292425f8a2487ab0f547f389cc95f715d457d4c49844e312257dd6052c052a3e3ec9284905f29ac116822b18a90f561cb91b10e760f5441789c8951316f471043d5a0ca0f523fbc5c10bdb01643fb43d59ed20e5c7f382bd07aa0b142c383c12362182c0f281992042337c84693b3001642cc87943d5857a3da42ba83d5151e2adc57d8a890ca217b46f883bf1d450f567f3839720fe0f546a48eef211a51f257dca8f156e0af47b48fe70a3e1a044c8865125e12a3e15e8a8f274a2beca7d8af2a74b27249d285c1139d4bc60f28df0a1674fd4b014a8f951e53ec5484f699fce23fe15e83428bdb0ad447f42bd880a17b42e48fa50bda547c202833506520cdc978835d04be0af485989cd0b9215bc4e889bb12461a5c4bb45ed86520cdc7b494312972401438889c9139a4b242b2875f115a3c242f685bf138541c6a5187ec9ffb3ff45288989126e278c1af8a429ffb3ff499189849ffb3ff42b293e302d2530c4f2907113cd530e1af94fb14a53ff652389df12663ff452253e39276249454e8938a64725e44c3898b0e7e1c642e09479298631cc25184b312fa25fc4c0857107e64c8a7b4cf69066e27327b4c3291ed22722907c33512653da64dd94fb139d0af62b785c9057a484c3c693e31ed21efc8d8920f0d9257bcb0353e3857a161c9f1866904022b0c274959eac0f2b0c996959ea7c70af42c383c10cd208049f181eea97352e42024f69a5d23da497353eba7d6353a809d0131b395236a4682a2ac0b3d74a6e93f50a42002c7c9908cac0715d47ae8d890a4a42340ac95851ddd0f563408d490c0e0f52b00c49f015a3b541188e9c87ab35247d683d48fef159c0b487f7257d518602a8012952b195454a53e5801e518258fc17103b22c7a8ecc2c72bfd446e2da849ca1e743cc15145e98bd2131432991d892db132c4b65103a86a1e7a74dc6d31d3541ae3a4911a9f57316c6e2810119a1337e2a0874d1f5529c601780c48d272d1434993e129e641aa085c059056a042a288c25d0a211d9e35e86b90ef50e6e1ce8f0103be4a4c71294a1059e44141cd8d7d24b240b41a18a710e9a036c88192e727ca1d9c66f55ff8ce251c286cc5d321b2151482b55fd898a193c9425281a5021442afdc0bf2bb5487608a81f69ef33d3c1514ef3817e0a8a5a3c44d1ef125be284896e8fbb3bcc80140ad8fba2d1a00bc0170159114e2d38452a277043489d4d4ba97a352a5ccc54717313f7e32d8fde97bf1a3c5ef4e758a0e4872031c22900c533760c18e748bdf16fc2f74c2b98563372a83c5712a0d52564ec89d7129e276a5faca5114762fd44f144d588921354a4a88891c3150de2b69436abf311c47cb55f782361beaafad0e322f6278a4a5c38d12955216a4289c4aad707c46ed49139226017c47d4ea7aad624b26b1cd631d26142c75355f38a1636eaadcd25511512b6e7358adaaaa715cc3ba5509837254221eac57107a94aae30392aaaa3346b44e35445866a232a90dca3311da28648e38938a2fb24b49958a26a2af2a944e350839fe21bfa41ec55d1079414e0a79049210529a62b58a689fbb088c63b4a698b8605541e290532aa5231691e850c90a7353ca8c8df88a6f0fb490d944510a614dc462915691673cdc8be459387da15a42ee816d0e7e164c459478f94d21e3a774c6512851171e2e285c692ab255477484b71fb9521e53a893496230dbc46d4a8194a227dc1c789888d5b1ab456b418980be0622535cc4d1b7a08bc6c5478f8f1e2a04588478f8f1e29aa518ca3114a13c564078a4a9463289450b8a3115d24752765c38f0722274a539c569281d29ae5398a6a9cf3138ca434a399492288c49a928f147138b6357892e99670acc15b88d496b31c447cf8b5a913322643754a9d87224a2241ec5c31079171e2e38ae0820b03fc0828c2490cb040c6594403880621924b4c38912ed244624f849d0a7e16842fc48d191a2016402e896891a3244402f88d0928f285c02f893684ef3b2c71682771cf123ce54e894691e323c478a88f296af100433f494d801600b44a64b4d863a56e25a3cb47169a2d5c2528b58ab9b05544914b439e4e354cae683a88fbb2d0c3ee4d6d82ee35b2404c809003557c63258fd8abdf1c149f255ed852e3e1a662c63f19894f4e32293d2953f4fd401b94dd153d1aa63b8879e8d4b09ac13246038d4a180c354420d8d0a0832af5c09b2bd3048476355e781360a5c92b55e58532495a024c40109fd01160228048abc700a49fa40c384d6030aaf0c90d00ba2ccaaefc3bf05b157768918556a4ff0814101860924fd22062d18880a373168c8dc51f58b4a47d2aedd0030b6654daaecc4f90de91fc61dc832d0fe145de27e924b09fd3e263148f608d8f0f2c9f78f888d1b18e436586c70f6a1a348bb8f60abaf049c45a4f418c5e00dc10482c104152bae0a1819302c11eee3dd9353274d2b6e56d8f4094cb2bac53253b98a064ee2345c78320821a2aaeac1290b4617da7e9d4091fa61b3aae9c5cb1e1556d622e95b4a6e741ac9b951f989be47e2ae8c6391f7d2f5e5eb89caab9f0034004808a85630ac44df55cd84ba101aa73c60f29cd) (ReplayFast.packedGroup 6 0x42e15a88d6815b271c51c80ad1266290c9478a20815b271c4e6848115121cf42f6898c809f03a402783b90f3e1e1ca77879b1f26002c0079123057a0b143d1859f0b3a32c43f985cd0526097c80283bf208e042c19c877b0e4e1dc43b4808520d631b40bd89e107f202b46d3410b8f0e50c43d185d10215013e0748787057a40143d1879f0846002c7c9908d072a0af4074804f200a1e7c211800b000e48bc12f87870f46167c9af9137031a0ce43bd876f0ee21da40c0895320d61bdc2ab848f09f1063615e80e9200a1e7c21193d70319108e9fa90f2831b03a43c387a3200a1e7c2e8818d211a0eec15e922f04ba108c89b9431139a13fc61488d311ce236493b88ee89ff440c7768d4288473b1caf182a2831b3e4c48e800b21e5013e02782bd131d05ee95095dc809f03a43c3804f03620e541b0817b001606320bdc2bd02f603a48028423018a0f5e3cf93f50545013e15e817b08462efc074943127ae3f540279005018a0a7c12f83d726360ce40af87ed03de0f0431b84ff0f3d1fb62e6939d1e1a22ec27fc76f0ed257c21ebd3d7177e457c027804b01da1784a18834326561fb41dd83d70d021fc427f43d78afe0f5ca32941710d24c9413a44ffa2be4f5c34084ff04ea54749fa8f528fdb0d0c99594310fda042a3f8c7b511091fb6281857515f6155ca4c827482f703a43c3817b03620e547828361031b3e4c3cf417b831a0ce4074817b07764c6c44a46378f6a4d243c3825f06a63efc81a86431a8608243cf87a3000e002c3b8859f271506360749431031a3dac3da83970e6a14462e88fa4872f1e7c074418d81d20af41a1817b200a0eec0c6932b198a08549b282131eea181c307800704122c8c1cb85030c6d0e5e00389c707ae36cc39a83e922ee580442d418d81d20af41a1932b02f640141dd8787031a3d74881879f0f46578c2d08c2920c21164470418d82f60eec186417b81d205ec19c83c1226e07ba0bdc0e90f3603a415e8343265650c495087f30782067c0cc810b15f6148c5b18cb104e9042e4e389cd2592425c4e440e981d2042c0f1904b02f6150c5628fed209a0e5415e952703624e540c682c5058617ec2ff85a3211a4b94891957109ae0d0c3ba87f10c16183c6ff418d81d2042c0f192b481d30af44c7810b01d207ac56189c7072e14448b3832d09e2273c967856102aa46f443187d1031a017c4e04511872e042c07482c303d641a4212cac3138e273c4e889cd0b8a1cf444343ef8aee4ef21cbc10b01d20b0c0f5906907de109456189c71246147c4418b53072e293c8be8f1514310e5e38f89cd0b8a157c1cb88a51e3e2312074c2bd131e1444074832d02163ef446b8977139e05a44e887ed139922564e3815f2b9a353a288c0e9084b0cac49140e9857a263c47d82bd021603a444a857907760efc48b84250a221724a468f5d2c0a406a48bc8fb057a042c2ef80e9112a15e447c81e9077e3c3c2e58715011a245c212c9c7084a235a48bcc652a8a09d4707876f203523ee08580e903d2248a47cc21517e2508430387492a35225608580e903d223fa42dccaf193e142c62247898b2631ac10f8c768b27322452c8e1c89233c3c27485cb0f110e5e964925c81d3042c15e80e906720e5c7fb89c7124610944d2927d132110964e7805918350e5e7fb89c711a623b444a88ca81d3042c07492f5138e0ee41cb837d0bbe0af41a187330af6308c7b995510b3e1244212859303264cbc6d98eed284a00cc7ea8c290c0e182c314958b122a1d5c2ab885b257a1ffc73a485baaae2aac48d8919221e245a2c9c2bd0216177c0748397068615ec7b98c230b3e124421285a50b460ee40d2817302de3f547898297005e2a741b244258686065c01482090c0e182c3ab8b5d084a155a248c2bd02160d0c2bd85df01d2308c2cf94212aa24bd439989c707720e5c24892bd10b60df43e1885281a303442c9485b83364bcc14d83530fcd12461a1857b0bbe508497a93eb029e066c9978db31dda12447ea8c2904ea23ec42d88f890a756a44d34813a0f646c2248c68121923bb415140e98216177c15e83430af6204c28883c1058a411c9cb8c232aa2271c2cf85a1211a4b94a108293298a1ccc7b9857b10a631d40d2817302de03a4176907f1ed631a42508cc109221e5c57f8b5890a7500c39988528a2306d42884fd5884603a27b4ca29149a1a64529451180221442789cc2911ad3aee30582ec953b561417648138af60af43c693e723620f043df8f730b42423497285550ea24ecc3fb82c5239e0694007800b1e5e3c4c04447f78e163bba3f6d3a31f621fb23f9c2150426183c3bcc00f05d90f5640988fa821727241ea87f3139e0cb41ca93950ef20b141df82c3208e379406789230fee2adc08588d88fef170446b919b13951de615e898f272a0e5419689231376159ca3d8877207242fc75d88d687ab0f543f99395139e1de42b3947b10ee21bc4e687ed8e7a1fb23bcc5c1126e15947ea932087ab0f544e8445f8e7a1de438b845e8fe7272454e83d50fe60cb44bb89d113760d7c49147f3857a263c1ea8a9d139e1fdc16187f3131226347b4891e8fe741c42e0893b14a24afc38c87f310ee286c437922b0eba29343269470953b27241ea8339065625dc4e889cf139a26ec2b28a9ca0e327348d08922a04315a4ab14e21934e)) (q (ReplayFast.packedGroup 6 0xca44dd8399066e02b415e8001034227cc52189411c4a164eaae8a46834302b41cc8337011e0af420285d1065200042c981a10b3a2924aae8eff14a238944c4459d9af21744aae930b0bda3894526859d143517b6985898712fa167677a857129c506860c188eb034235e44778e2511a5164e4fb88db13ea44ac3e988772a0e27aa1ccc059131d02b60008059057a02b40b28399066e101419a89371266249c49a89250aca1cfc2658eff123e389449d838d1a3a1dfc92f940f0e2216fc495901d12590e660b289211326267c4d089910672132c4d185650e7e3bfc4ba8e25134e0e3468e877f24be503c388871b0b7e265c4e3901d13310af6000805903b60cdc19482bd073214e61b789e48733000402c81db066e0ca415e839909ef0dbc5274399800201641bd81db066e0ca415e84050732534c0b5873f26160dbc50c8539144e10d62df929e884753546bc9322857b0af44f94399962223b21bdc37b12720dbc493437b866a076e4c9836f1349059619594ea815b511446a408f8ace15b45214059831a00042118059065a0ce40b28ab9138e057c0568fe307760efc0f181db06f60e3c2b0863702aa023c6af438f8c6e249448f838b8e860b746a6437b93ce24ec2c9898d20a60e2c6af41db93f6236c4fa892712f60ad40aa8ecb1abd02b60568165831a016410e8001058a1e7c3b787710ed248bc37b868f0d9a4e340049300815b063402c833903de0cb4211800106f605941dc83bf015a0f5c3bf81db0a12057c0aa8d4483b724cc2ad81da82cb06342118059065a0ce41bd8001015a07bc284815f071e05540d081650fde20841cc8957156d0e6615a8d64871f24cc4658925126a16f4485437b948e23bc4f3893b149a466c2de81ee811f1ad404785ec83b7232c0ed893483df2ae44e341db92662494265929683430dec46c40ad93e6236c4fa892713a6159c85f903b225501660c6821d015a0b141df8059265617348738cd925ea49ac06c89c702be06844e641d7843a2a520d0c21d0fb257346bf4059939a02b41df82c50772108c0c6821d000206841a18059104e404202cc05911ae1cf44e58ddb03de21aa02cc21d148e23bc49d8a4d00b2337432884cb18b6286c6f884351bd1068621180ad077e0ee4000832b07ae376a085cb2d1d6902b6211818d043a00040d0834303ae173427b80ad14a22a044fb88eb131224dc3bf8169239a01643fe8803207223240c78feb0a5a285c3d99075289e2ba2056c21d03420d0c0c681d709ee108c00080ad221643ac3cf87770e22076c1cc810b0e7a0e3c2b68e1f0ebe1aac45186fb200e13749f48981102225f21c7c91f12560e3c810410b9276263450d8169021652221ccc8cb11de234c46f856d0caa51620edc92713f625ec87d89ea815b08741a184f70b9a16740ed80ad07760e6432380590ada29d42f68987191219440468835289e2602323c91f0c8e0e3c7484399843a24ec5268593131a01644aa8c89146a513c04640ad8b9a08748738cd924d603643ec80ad1d45076e46588e911de234c2b68ee883af063410e81a10686076c1cc817d0bca00043cf8827245e1a4c0eb41ef8aca1944872912a83b706840f7821d068606341e083170f3e08746e28daf061a0894af18c5a8343108c0c6800106564cac3cd81a10332076c3f647f1930a277c6bc8a428fdb08743f685d110d214841758f5d14ad1fb63f689c70fe226144ef8829a29a291a3f8c7ed17ea4b2484b47ed93f627dc4f989d324ee25ea3cdc32b084600044ae4423831a0744a9583b908460ce4863815f138e1f84056879a8fc3405c3cf479bab9a3502211c18d263e00040c681d107720874876879f245e4dcc2114789ab060d0a3abd10f139d1ad646c82b5156d191e46582b5126918de1c7838d12f117b646982b5130d16764fb892711b627ec4fa897b0e7a43e22c9c8ef056a293227bc3990d690f5e07489ba857b0af446d439794a62794aae893886f7557446542bd93ee27e44e9896d13e909064f2836f13a50636000818baada26f2074c9bd071a2742027c39d1e020d0a000c18b009e0b0c1c9800103d60f02000c0e9072e00043888511138e2724ae688a08317000402780e9031a062c0f58fe283174c6c4e3886712462724967818b1df1063600088fe80e3194491e8ecc80cf29ac4178c4704623652000c3970e2203a402780d328620af419c832b26560004802899f134626644d08a9318e5000619c80e9009e034c15e851f0d020794995832b072e0b0c07994310f2a0d2413583b300ce440c9fa802914ce04fc61584a313920dec41487e1000216fc2c989cc80cf40143408067042a4d941098bbf0c8e181c3078b23001e05cc8c887350aea13da033d0050d021e1c5ec8275033601c4033859d031a1cd42e88112831b01c430387570f4648bc1eb859f0b420434092818d048116763848f7127864a7458b4593a5922a3a0bdc17b1345063624d849d07f23efa0c5c56110ee40e4ae6818a82173ec49d140ad8216272a027c0e9226e0634074804f077e0cb419585111ff6401482382c5286202b227fcd3f044e351a0c6c2bd031a263a0bdc17b138d063607491370319123e3c4859314b225ca0c6c04f07260f040748397065a0cac3c382bd03de4bb4850836106224c74384891d0e6a410413a913b054505ee4d39389133d) (q (ReplayFast.packedGroup 6 0x2b0c19a8329066e06340c7808f03a235244f18989144a48ec98b41d183a20e344ec89e726f625e20e8c7810f421c444dd8d790e7e25fc6398986831f24dc49a892d124a247c2b2931521524aca0c6c0d900e20cd41948337000227dc49389d313da1cfc9678434831300040388335065206240d089bc8313000403883370652013c2028ac3066a0594a50839d25261efc8168d7d220a49643a892e7281a4ca20b2d4d501d213dc211853881d327dc4e994fb13f1036602782c3000202fc06c84ed1dee036402784ed00e20b0c12a86fe81b301c420285cf009e0364876859101d201c402780bf24ea09240ef80bf05860a7c0008135168a400a074c071066e013c2028ac3066a0ca400080e902ca06244ef82c5130906260c482bd13c506261c68ab70fa6275a0b2c933126e24d4913893b2936247a074c04f00e210145618329000227cc0f789d281b3013c038840515860cd419483370586000406c83bb03be3ff42e785030bc652843de87bf0ea21d3466f8ef32222070c1008fda81b3013c0388595000208741bd82c3080a2b0c19b832901b2023c19a80e9072e0f5c4e6928913a103a62028ac3066e0ca406c83c1073a0dbc12094c1149d03664f989f713a627ac4fa89f90e7e1704afe4071809e00040748ac303d601c457a95031fc615e48b38af10b46137c0c781db22ce128c19c8e011fc60cb44e380d902ca06342b081d100be0f140aa850f031222cc42f41d1943655744eb418f85861d1c8f494e71e5e0a7c14e92a501764c020c6c36f144d059649a892d127224ac642892e81b30ce419689c7124e274c4f589ed02aa0362038c071131d03660b5818880e301c402780e9058606341a195831586057c4e381eb01b224dc0aa816501a63c1c27a92bd0e66293c5129083142e1c7c47141659586271c0aa81eb09ee173478386830f9a28c206cc3432b062b0c0af89c703d6059406c80d31e0e13d495e873321061c6c0aa8d7506de527206ccac3138e07ac0c785cd1e0e439c66c8683285603643ec8155247a35ca0c7d583084905962af871b031e034c0b2418f92761dfc49a86512852387c48f86af29090636038804f01d22b0c4e3800103060cac28f888326562d4c27b855f0fb21c6c120836f243e28648be949f114901c602780e91586271c0f5800113ee06341a189272b0605544fd927113f217340698f0721ce3364341942b13ea0364038418d800227dc0278ac3138e0cac28f888316a6274c0eb89eb13da1cfc9e540e9931e2724027818d01a60744074832d031e27444e589cd1f2a033c2b2873d0ca21d8c45184872909063e000804f031a034c0e880e906560cb41af838b031e261ca438a48831f000402780d306be0e3c047839113122a040d5923702d22f3c4588d290b7e063c0a789c7144a3f244a343918e7a19443b19429114622b48038f0915824c544c0943f12fd0e3e48f89370aca3ba21c5ca4d131a294449d8583138e17443e98a1b0ae20e2c456944d0e224ba47f9871c8717159478487f5262a46a498c8a2886bf27ec4fa892713ee023c39e86510ec6228c45690071e124c544f6943f13de3824ab042c5800220a44f940e981d226ea15ecce513122944540816d0e8640f4afa41ef809e00044bd89fb13ea0e443a1835f124e0ce428f89f713d61594afe858b281d03a60e8804f058600044b880e9137a27441c5897683a327240c681d106fa423c7128001137a0af41a181ef124625dcae6902a857b0004027818d01a6389484789bd03a20df419c851f137627342b287d912ee436c0b68f6c83430dbc1cb40ad8b26277a027c04f00020e6419b840506520cd4a8f856f015a278c4e9892503420744a7c89e7259225e496790a483430cd41948925066e278c2b68001080a2a94a8f89e50342279c1eb9288815b013c1cc84050ade547c19a8329066e000405681d129f20af4162838d13122a04528882323b90e36aae895a858b0e3c49d42bd8b9215bc4fb892713f61a5c4bd40ad809e0e642028aa52a3e0cd419b8001015a05940d0955d06de294a0d0c5c90a06177c90994a10f7a1efc66f9111038616e4791845320f6119c100927482cb0dbc49c40ad93f227dc49387190ada1cfc0b580ad016727ec0749288815b249c4fb85c929421ef48498cde80b348bc13488a71bd9013e0278059015a267c19489de815b013c0b280ad058a00042b380b3066e101419489e313a60dbc4f285d1263e1e7c3d189e70e221cb42f640b382ca159c02780ad058a0164000899113260cb4ac189a3134e0dbc9c489a5138e17443cf87a30e221cb496f923312a622b425181a0809f27240b280ad058a00042b3804f066e10140c685d110d21e7c92d87a30e5a02cc18282eb0e220b74aae8e8714a223bc8c08efd020e24120d0cf0925d502ce3bb871113ee16744fd404f82ca02b402c800111aa264c027879f0e2205ac7c8899701663894aae89a681670c140c189751c42482cabe89a2809f00044c9830503062694059804f134e0e34a52416580b206840b28329066a24920b2c1651321068605681a100b20af4907899e857b1e7c38882c500020af419b8405066a24dc2e8872d0aca496c3d1893b0bdb1ddc2ced2df1c3e197493042bd9242264c19c89a30aca1cfc3af88a31042401c95990e312ea38944d341a180b200041bd40ad8732) (ReplayFast.packedGroup 6 0x874000927f067205ec00089a9105201fc401882f905e09fc1468e9e905f38e41438e1690530794033482380fe200e10e87d91492194c50b47fd80020874349829c8fab0004927458b9d3e0a4467a417b8faa05ec167858a8fab05ec167821d00021a4a0bdc2cf043a079400089a902f60ce43ea47f59c860a1c70d47d5859e087400087f501363f0c3ea82648feb0b3c0008a6c8fab1f5496b437b80020dec4d447f1854252bc13247ed86f20dcc50447d39e7a0a8234fc98b0d3e25fa33ec4010cf91f361bc837315311ece5f490cd17211e6e68b8af91a0d0c1e6ed83071ba11e468948f668ee30a647a1428b8516336c1488e4485170a34145439980020e62145c28b1a291d3661a828919111b6e0008f868dab1f6c6f346b58aca0e2467f429d853a26ca358c60726091a5e2d190808d27080c017829e8b1700044d9455b9f46508c38687a4870b05b41c2855b0b15191e8c98fef10e118de1be87bd0ea60d422f6c45d15c1175e1468e1c8b830e54972459da94245a214fc857053e26a221ac4351cd209ec75442a18542384c4d4459794ba2b2c1c48abe8b2b13cc918459382d649422c8c1eb20d1162e2eb90a68abf1cfc82e44f7854a13dc288443584de0a1c7404397872e391413d8e10872f09cc1468e80864f1744396947d07b218c2089c053169902b62e88fa5015903a62af8362815b140c2ba8175015a518c30785d101d2508c19781a1180503a6281857502ea518c1978b9d03420bf45ea40ad815a15d430784350ba2044c197832b01d20c9c1cb942305de470c9f2911d03e6077c16c44879956088472f4397872e03a42e8832f03421d5421a81750aea140c3c38f7f090e0d4c9af82a10aae3bc47ab44878f0e1d549fc83fd26be155a193c3970eaa10d40ba85750a0617942ab83fd064e1e1c7bf839f27f10c9e0ba85030aea044c07487cf0c1e0c9c1774397815a0cac197811305a10c9e187953c81d305d43aa80e90a0615d43e78397064d03a6195832f022602b4168832b0eaa10d40ba85750ba2140c92d935f0aae0ff40748f7121c20eb2074c43502ea140c2ba8755015a0cac197811305b24d7c2ab83fd0c864a6c2e8925b03421f3c0748013036a0eb485b87a30f3e1bd427c91db2372209452b4113865e0cac2ba80ad090e41242c584350ba2470c3aa81750f46212c08988808b17049c09190ba890f17440ba84350aea140c0ab84870eaa2d7c32191188abf0c3c58b44878f46209c2d48787163e3f041d693d4816f02dc2269536882f2f5460a822f16e1044e098813318e902b62438ccf0eaa05d42ba850306560cbc0898fc10c7e0c5c18885a90b560d849ac8bc9015a4e04602822d1509044e2e88539065e0ccc2438ccf0eaa10d40ba85750ba2140ca31929b0aae0fac32183fd0abe1c442c58aad150a09d402b819b0112044c29095a1078626e44d789b729123ce420b458b890e0ccc19785030aea05d4a31929b0eaa155c3218ccf0ba2162c3c38b1d0dee26745438a851c7e3a8c10f8e5e8b1710d424385030aea05d43aa855707fa333c30685d11de2004c7bf82671365157e66786070ba2148c6c481570336437413a8a85155a38641c644878ba2121c29cc5a90f45121e21a85030aea05d43aa855707fa183424382a3053a026c0098f7f1bd9121e2e884868a3f147c74b8e9f0daa3a8228fc51f0dbe1b64752451f9d363a62288cd6f0dba1b8c76f44f78db61b9476b4487865e0682233ce3705fa35ea229c82b194510d60ac85230ba215d4984800b0a220e6e7a28a56872f16a498e439384f6349a064c0c905890e4615589ca81930324194c36d13790a0e576826f050503261cb80c882f75634101904f005e0e6a064c32901920e4c1c88001218a3c3493f92e4819300044d4832d065603241c885e7086a0efc55681210a22057c0bd8a570622123a21acd9d03f6263a212c42504fe0a346df44259b160a1c6cb4423850a0e761488ea88737215c09a86b1261a0a1461543978ea63f92064c0010722401406483292a520e5c1df839999a2367414589a8872f0004a9480c914d90e464e7837905890e3e1ac923919c50e365568faf13390e2e1488ed886f7334c4ce435f86e226f21a1ce3f05163442147cd9d1bea0a3c66842c5800226a20dac1b504ba2c5a161c5cf1b110af6a3f905505d5090686a8d59030107be30f95b483bf548c2cb41db8ba249220ebd041107107462d785a9253643c20d0c5751eba4c249fa8d88831f4c2496a82a2831b29fc13441899842302c2858b9a82cb1e447b8801306c20b9ca9d40e982ae053206cc0d90aa60fec45440d99e3612842da95c8816715f483540ad97ce2f947ce408f9f8a3b1a038c5af21e2190ca85404f8b7e4a1a000c001009e01c410e8337080a0ca419a80ad01a62b0c1bd808f01b20e6c0d089f713a602cc4fc40d9a9aa03a427b853906de5302056c04f00e21014561800101b2077c0568329080a0cdc0b240d9831202b606c804f00e21014561833506520cdc000818d1c4a063c49980ad13e5063e4de818f13c624dcaae8a50831f1594964818f03a22adc4ec89e70b7e12fc1eb92b083a31594aae8a4d14524c541eb887310424a520c7d2c90aca2b0c753892d127616fc4a592b0831b01c4202804f15860ca419b8001031a1fc44f9418d80e210142e880d9009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2849eb8e0b22be3f441f189ff121a377254ec53f0bfd2a6653684dd058a22ec4a3853f0ffe0efc37f4a95aa220a2a536c4dd14360b1445d8aa5128e0fec906849d0d1e1bbc5368629080a081a50dca85137d243625e8acc8fe72ccc59a9155121a2a64af091c0820b1fcc651810514352a4e2fb8cbf0bf92a3e224915c95133dc472c456d82d215b4aaa90f49437286c61c496992d22742543c1ff05452a1626e946d14ff144c29f919514fe126c2d9910a94ff44dc9f0486594fe3a623f9c8650fe52a065408287051a3182540cc8704fe319a53fc28d1c2929b6556838d2a2200c4ae94a6b954a057a082c1052306328a533c8bb0b711d363a68cac94c3303c60685b8851333446fa82891b8929767ad937e820b460c082417b8c7205ea4aec24912b9296610e82d894a31b349c14a4d9cf633a422e8e76949310040454a47867a19cc1a04a43843a09d40cd833c8eaf17943ab4a1b81fe03e4616486581fa286a3f9ccb5020e2192181ce3f1afe0c0c77247df86221fca183c3071b69164e892903b0b25008600f87df004129062f09474947314f42a781a4946b06640f84a319ace367217cce371af60be475b43819b32364468d8c470702364a512c10119751a2e302868b20821a3c83d87bc8cf3459c5a886789437460c65a80f519e5285e3478266942751ac4fbd4e91411258e586896293eb187c7c2426384c60b12375c5812111147e28f8a2d095e284a28fc4c50966283a288c6eb1bf617c227bc51f09ee1b8428849f38c1a112c8d549e9a06a4ee21b4c36913d20dc4504436986ee0da44fc46018e7a1594300426b84d629023e9c26b0fa526a61358b028d2709ac34941b5836a26a20c7c18f1351016602c89a8871f09ac1c749efa4e626a21c6c26b071905960b289a893cf476c4d449e3a1e626a24f0ce0f1351277e8ec89a893af3de44d449b984d647124dbc26b15b526d61359280936757ec4d4408784d6021a4d8c26b217126be13593d2935709ac93f49a784d62ad23ddc26b0f75268e1359374933f2d0c4d4499d84d62d1a4cdc26b2879265e135933c932309ac8d1498984d6502a4c3c26b155d25d6a9d89a8840f09ac1034973a10a26a24b8d2a5135125b691789a88cd319a44d4495d84d656324adc26b1ab9255e13589aa92ab09ac58e494b84d629824a3c26b13612506135958e926b09ac92b493384d655da490c26b2b31246e13592b8835f09ac0d7491784d63e1a485cf491351241613591b291ff09ac9e748fb84d6413a373c26b0dcd23ce55e89a891df09aca9448e784d652da471c26b1dd5237e1358f9691ab09ac89948d384d6515a468c26b2189232e1359234919309ac9d348c5a90626a245dc26b247122ce8bc89a8916309ac95348a7a25a26a2452c26b1369031e13580c6914309aca00489784d62d9a443c26b26ed2216135937c910709ac735486b84d63cfa434c26b1e79219e8a289a890a709ac902484784d6335a421c26b25ad20fe1359062907309ac7cd483584d63eca414c26b1f85208e1358f42901b3d544d4480384d63d423fec26b1e5907fe0ff89a8841709ac1054297852e26a214cc2991351030606089a885270a4c4d44295852a26a212fc25f135102e605c89a8840b09ac102420384d6080a168c26b05a10b4e13582d285ab09ac16a426184d60982163c2c713510b0616089a8819709ac065426784d6099a151c2a31351080610089a885370a6c4d442bf857e26a205ac0b5135102ee05d89a884bb09744d4475782fa518a05fc0bf1351061625283c50b86140441e8f1d1086211c83e885d030a143a000c001135214941a1469da8ba004a2a5d5a701360a72131c24304c5117e1438d0e84c709ac1318434883f33441c8c2911be909be46888f284cb09bc1328e9e84df09bc1438e7c8687271c16ec2dd050a0a1c6828d130a1632f219ac0012a510b766b182911971099613d8e6483cb236416e88da80072034001417b8d1e184a069c0d3059e0b240f5800115e23c1c0bd84df22ce33643408b41138227344e18aa7139505ee578817b01a60b3c15281eb04ca3f8c0f2426581a60b3c7838af102f62b0c4e389c1139e27144e1841f139507964e089cd138a225c4e5417b95e22b0c4e3817b1276158406982cf149a0b244d382a5000226a450d805f0ca63c1c5148fb909761a7441f841a81a7274456189c703d605ec00080d315ea3f8c700815f168257346c040d3958610144e381eb03ca099406993ed10a50996561840503ca268c57889970e7a271c0f580011352268482f886f186e266c26f8cd904ca26920f2caf11586271c0f581e501a60f041be8757139909962e2869b08bd079640181eb158610143408dbd00020e444d4417b866a263c19c821d000220a499e8265105204ac411834303ca00044d4817b0afe0cac21d843f077215142a58c7507ee1ff47c383968ffb00c47b891cb01363cb4afc8fb282f7208c3fe817b100520a641187fd068605ec0f2800113520a2c10e80011e864f3c63a93931005208e13280011352515c145817b043a509c132800128ae26a412d83968ffb087400089a90ffa208c99e8e3e90470a3477047fd800226a468882911dc10d0e132817b043a00044d4812300fe0ce4ac688230d020d0a132c0010ffa0874414904f13522ab404d817b0672509c13248298ffa) (ReplayFast.packedGroup 6 0xef4150499f83560b140f59511077e267c4648aac933f07ac0d582c52a220efc556899d858a25ec4e391e3080a264e47f82dc92f7261c16248c9858a23444c384048b8709ec68a43bd8b9a253416240cd917623240668260835f07a4162898702be271c46a80f3035654441de81e3053e0b74536862d1162465c0048029020a170c2f9861112024e3a025c2c5276e06bc825804b2ae12546101820500163aea1cec39d19f525364d487a287030e046cb49378de61242499cf290ce213642be8ff5005645d43ee94ba921312f46864907858a3e944aa84909203183492448f3845e2f4a475cdf5051a367246dc09b0d49231e35e86b91fb12316053829c917b03cca8848638356544242fc2c12acd21661d18de490af16fc948484989ba2a9407b483da14248747fd4617844e185a400c56321291fde30489f28fe315ccac040e98f0e03a21c7c35b071d1f460798a548f9325a44df47c789da26ca068c4b101a11ec6017894c8f270cd454f470d8cbe572a0e6d4d703991bf66f6829c894b12948c546b3933a0b122edc9970589171638687928b23164406945c38d4a0b122b0c3150fed157638486128a9b17244c144e98bc24cd2242c2c5133d0a6ead388c4839b0cb456941bb8a9a2e620d4cb49139506168f191f7092103de49181850af213a402081ab01ee2704079805b227e48f44dd874b066240240468c9e81ef07340d484e9008227144e089c700b603da0d4c1ab138613a44e081ab008213a426e8a8503520a6a0c2c4e9008206ac0c284dd150a06ec14dc931125a24ac1e284bd1a1a3b2405485c2837706140d589c300822a1426e84e9035627040d4c0f300b612f4651808d29fe093c1248857053506162748041035617140c281a9138627043ca87a900b6536c4bb855d1476121406781ba8abb1cf49d789c6835324c4496892b126e0f142ae81a910e106162e285db138e248c4e6804109d206ac0c28a19144e27e402d80f71f9d061627481ab2856270c020873d1382158407983c500b6061464f80f7015602341608e948bb744dc4e745c589d201040d58a0f1456287460f892e8b87478c15044e9a3fa13a22b6c3b51d3913a687589ce8353217c483885f1092216442683c50b86511c07a916c8083235c02084f5273a51b2020c1ab0082235c27a8aa512ee07842ff85432202403c274923d035113a68f191f707c218243f841a983c2378a020c1a9139a010439e83890f5206ac27a8e05154a24b449890a3275a43ac49541a983520d9c46d41a9a3fa44dc4764041a33a29d4388804123fa236c81988ec80831cf41c4903f11464f3432681690fde4be42748057117a0a941d981b90306433c3e485db09ea1bf435587b11186231c400856d0d6643d41f58041081206a48a087c7142103de24280f7107913a60b48389207e525a248caad054511de053918c86e3168c1d841df8b924e14580941d1e9e2ab40c741cd938606ae0d58901157a23ac1b884e911e6453c8ab41ab835649ba0ddc9cf138a27341b587d0835706ec0ef8863295206ac0dd886306ee26fa0d5c1ab09d22a940e6849112a23c3c0dd890103be242407982c10dea02344a1952d0b8906ae2e584e9154a073424889511e1e06ec48081df0356242407984771fa624cc160808d12861712499c44b0b9617dc552844d0b6614ec2ef893312f651443e9497b889a03ccaf2839688ef11dc23980312b4a0f9a4a8cf330a7e3fe23e8c9bd1382274449190a107da1cf49d589ba839b07343e882c109233fe40d5856f092124f60608a8690a7088c63845c5921a328c2e28a328fa324040dd886312120d1a0e6c0f303761f4442981c5039a172c274893d0bee11dc2d9900d071e0d8a49ec1bb03be218c1b447d18fa203cc5464935853e24d414e47d189d2112407985cb0fa22a3c01884728fa311242e584e90fa1218e0f1926e837703cc2e584e90376112443182c51ff214fc79993d70fa1218e0798abe8fa3214c23b45c589622b7a286c0f314c906ee07985cb09d217dc2bd8f0f01da14340dd8d35125e12c4495450d9e1e25dc4e091c7138906ae7fc926f0af62af40d583b303da077c4e78ff90a8246d4a4881aa86e33fe42bd89228377254449e41ab835624044e641ab9ff215ec49181ab137e3fe42a081df058a3f94909897b06e2262a0d5cabd1ff215ec2ac85410b9641d42fa84e903be05a456091571fca486c2e2871728ce2b0c56283c30a1a216443180ef0fa206ec0d58993286e27aa562cff90b962af42a08fe509d249bc23a82c508e61a5c22687bd126a0ef41bd4ac389d22a942024ac183722af455fcff90af607b49374abd8b963f5c4df85cb20ea13a455288b306ee23ce0ef89ce916723cc7a688b2956f04b4046479386b61e4a55acab517860a1c5e64ab584fe0a345f94aaf97b61e5c5ee4a618b5e16b49c88a6094ff2f443cb8bcc921b32bc3cb8cac91bb286c53f8aa728a62a1426e8aaf2ae624040ee815f156a24fc1f98d7b11ba24344ff4ab5943629fc557957303ba13748b285a10b3e15e455385df128e126c0e485570e961d14334833c94ff137453f4aaf94362a9ca298a8509ba4fec5574aa789ba0b140f188bb154e1ffa557c15f0e662cec49f8d84954f14fc4a34a1b9532286a536ca85153207b426e8a6d154e2a4c2ff85a10b092a9e0f68f3b1206)) (q (ReplayFast.packedGroup 6 0x6bc72786bb01e617d430a87470af2178c9c391a503da11141998e751f26066452b4241835e393c35d861501e606ac2fa87470bc60904150829d21aa4e1c37883ff03da45942cf93c6848306bc72794a10c2a0a9c0798747048207b419d861f053e46943788445066645940a983b128b5187ea1a89450889090672786bb0c2a03cc0d585f50e8e15e42f18f3522ce4e1c2cf93f7053e111486a943507fe0cec19882410aad06be78080f303560b147f389b72a2206bc430439381e606ac2fa861f1e021f840768a6515aa0b147f389b72a220e4c0d7c29f035e4e1a30fc615054e06ac2fa92131032393c3f0893f0d562cf459b8a1923aa2cd230ac0f321d6444c83a90510b4642b48f483bb0d761adc30a81ed29ea27dc83a85a301e6414485683bb222654848f486bb0d6e18540f68fbb29ea16ec875861f06d6249c4e9927d13e1187e388893913ca28f40b591ac8c2b414433884ef067606640cf843b1eba18ac2ae8a56854f06ac3a385c92a264f44aba40018af20b1419b83bf0922232441188ff0001058634786f68163250414c401f858a1a1c30f801f08ba02c44ff89ed0fc60dac35340938126090c4cb82988127140c2838101054e024a080c5af0b3e18b43d940938a0600847a685b10b5e14142838101012644a4176829324f504062cf85b10a0600847a685af0b5a11e43d2809305262f8c1b281010c2a05843cb8c01069e27b230ac50317fe301c1a789f08203140c0108f4d293a27e41a78bfc8043008412186148043008401b862f11a61e5428191e30b5a14142cf8f5d0e6e4b1c1248847255a1ebc5fc89c70e3e305c5bd8b6d1822040437088e88c2f00f430b46158042208c162850323c616b42cf87710c29234e46980210a06478c31785af20061222469c021006e4b1c010850323c616bc7b788d3123309247ae48d38042140c8f185ad0b3e4ab43d78f5d0042140c8f185450a7610fc27392ad0486304c60c8bf916de2df437081011231211e2a2853b09ce50ea40bc1ed258a07c230ad5430f5e0b620f7c79716d905860b0845d0f2e30220b0c79716f5024e0b08c0701260a445bd41618a06271a049cc0705222dcc2858b768043024c4ae809302a2058401092a913d6024c45b89e703de01fc03693310c2907be2d7859f0f4a00840b0829f058a14ec04988b70052140c28385470eea0d1ca08801304ba51ac0f7461596ea2ec45d78943176a1e5c1e6427183e213c40f640938a76151421e92a9012506264e582b3137d024e73185030312271a010c5030a0e0a9c0b085450a76008421e84390de6234c12382c505262f8c049813305b107be59d8c20812710045ba8bb1175e024c0f7402182c210042a2853b005222dc4238245086e0b14149820902622f8c30a802104e22dd45d88baf012656d2138c27103ed0086014806d248e091442381612bc60082138c4ef05b100861498be316ea2ec45d7845d004105862a2853b19ee05848f38299108e10f20b0c1610a8a14ec13882c5132e232c314843d01025442138c02f0a8a14ec4f9824904e11ece3d1848884e3151429d88b7086e04940b0802f2a22477c5f18be1080250d4104860713d63ed4a1a89e7005e082430a85af0b3e1e9440b87b30da20c045cb827116fd1ece01785030a8e14ec98087b293cf2e541808c10902f305c3708271170d1ece59d8cb316b509c634385b10b3e3e8440b87cb0d422abc53082271b61058628185070a8a14ec4f38a33005e25044cb88cb0c5210f4a0888470106004c0b0809b17c6271c60382710f6528ce2d6859f08f100865ba8baf176a2e2c049802093cf16b42cf89e708f127ae5c8830117ed279e28385450a7600bc4f389eb00da27ce963843c93d70b144f584e309ce07dc5dc49eb8b5a167c23947db80ca579c3ed8bb091c312fc26588e0936b082c162426384c60cd24d9ce2d12750bbe17787e68f731ee490b499f86224d9a344d511058901965d8828d173d00762078689003a01924ced3330589264e7819091080d250e5d78b8b0a162ed23ffcd93051a379a3dfc5490a8a141ca30439399f20a341c947898f1209ec1468e0c8f1339ec1398e328b83317c13d8c6687270e4c67c450d9a1609e473d43c1878233ac1488e7c878309ec13c8d0e877b17fc2fe854129610e561df828e86571f043df85412a1909b61628aad058a5444130c59106f5080e1458917072d06162e6894c8097267c97a8759080a012c0698e050f11012e46b83bd133e06ac16280f32a22061413083b9009649e486f87fe8097267c0c280f3077a06ac162951104c20ee4025826d2426080c0be83d719cd080e4cf818501e60ef40d582c52a2209841dc804b276e4bd42028fcb01d6001c101426d8b823354825404b954e012a130c1ab07820e544ce837a830b06ac16280f32a22267c97a89c7077a101495e89430af6308c195932b0b4a1c6c1308185132609b2130c7ff03560b14079951125ea101495e83b90a1a257440a93e510c226d4130450d86f256c4286494383560b14079899f25ea10144a18a9909ba49e43ff85a10a7e126c9eb8203840621824a1c99f257a03cc97a8405011a250c3e880f301da30f2286c0f301da1e7c2868c3b052230921dec99f25ea06ac4648759058a0ef4a0488610faa0a3a430c2c505420a741679510877b06ac16288612a22) (ReplayFast.packedGroup 6 0x88464842d5845e214a136c26d1c4d0b262858ae0851f08a46c3426d9bfa08a4631420783ee0a3a0f5ce3f1c0e08a463541c79c0638e41148c66838317fc0939510835f0b140d7897b080a07041dc83bf0656071c37881eb02560b520f5c2c503820efc1dc832b040e07ac3479332840f06bc4bd82c5080a07041df83b90656071c37882d483d706bc4bd82c5080a071c0e083bf07720cac16784df0d62081c0e083bf1339071e0e083bf07720ef20e0c2c5035e25ec20288ff0382478c4648343035e070413086090d1207ac1628591059106be0e0826d058a0ee41df832b25ea101419182a1035e15043a885ff0de23cbc26f82d4838305340e381c104c20dbc13782e886df071c0e0826106470b141df86c711690ba678381c7038209841c682c484df3c3c0d59551058a02f4012802d1502280c202868104de1f644174261805e26d20e3cf0f0b96071c248829f12f63d343598478838f172c16283b9077e0cac97a85fb27ce220c202854105421ef441191b883830b140e083bf0d8e22d497a84050bb507060e08261038d0b26135828284c30b1427595e70869071e30482c5053a09ac04d886927dd07062e582c50e2a17f429d8541077e0eec7f287bd0b6e1a5c440862f11420a720d7cfe5058a220c3dd418f859254420a6c1af029a063c0e082c5066e0b520e0c1c7294247a413081c10e8e1724a898723244109860a6818f035e0b6419881c70af252848f481c1215a1d1c174826125421c241918a4084c30ba40a6818f035e0b6419d81c70af252848f4815f0e8e090c10d8a4104c2350a174c18f029a06bc16c81c106760cc4121916703da53d4a3f95b2838f1d840e3421b84362e4c17e8bc684370bd41798b8e838f06bc0a6818f294247a48e986b1215a0704174821b06de071c2e4873686df0b6419883a6843706bc0e0814d031e0b64a5091e90d62474c17494f504350ba697a8736838f15e40e081af0e8e178c85691e90396071c3588489100d063e3b0818f294d098678081cb03d9086e19d81ec83bf077c599836f1641077e1ba8b26831f3f9c0e088c906f505360e082e9031e05344648260831f15e48d382e90bc6172455290c120da086c26f94a1224e077c14f91e9031e1a3c6a5414d835e0ec40e0814d03c22fec79a85a307250dc635386fc843715e479a81290bed05362bc83b105d2070478083b32a9e137c2fb85a10b46169492691e90d82057c10d83a70dfa054c1b8829f005e250405a8013117e05321b8c6fd2bda4cec44181390492016210dc3b30af2137c2fb85a323d21b0c0e085a1249a16ec2cf91672a9e469c1d882e90e221d1c2f1906504361dbc19e9161201211640a9815106e238a409c84970aae059c222445989220a74af58256888b546422c43b3a94206bc1d881c107270e4c8f443b18af2469c0e087110b9a490c55c911f23d64e74abf94f1220e0df435584df0762248c4e3889d02aa26048ea897e876325f4508889d12550ba63b0857905d217dc2d190ad22ce07aca9283b104860cf41d08a128763459c09381eb2a4a2a941d8833d061e56ca1d8c28b057d0ba60e081af09be04cc79a85a323d2474c97a82e88727474c174c6b10e6d07060d78579088a0ba41c983b30b4647a47f081c10bfe4b0c8fc41c18766168c8f481c1215a11147f085c905d215e40d793a9234e0e4c3a3812d03ce04cc09386150cd60ec415091e325a118567f8861f0c2a116622c892c8c3f116450646158c2a2694513949d1496017c25d8c988c2b243402f845913310ece0e082e90af2399c79a41c19c9e11141c983b3088a18e40d783930e8e18547c4862903820ec491f46158af20ba42488615268257548564615888a06bc17484910136185433582610d1e0e4c31c87b70d761b24832954f0679185631c8747247e40a45ef43938e8e092c12886610cda52847808491053a0e4c91442e9888a1d1c30f8615049619843368331247e40a491486a723ca1a1c81382e900222f7c14e46a78d1e0a72343c4450c2a19b491f824b0c3e479481383530539185630f8615088a06bc2bc8687066652848f48fe11ec23e24304860b09220a743648829265a1ec44f146878c3e185422281af0e8e15e434391e90d763d847f390650c12182ca8046878c3e185422281af0f1a1e2c34385790b463cd43c5878d0b5e187c30a8445035e178c3db83bb0d4e1ada35dc1af23d23d847c486090df91ade37e83a70c5253b2353c5e303961bf494d862924511a1e4878f890df9187e22281af04a2187c2d195df1e69187e7c190ac8c2b11140d7866b0cee48fc7c18747035e1114335865f038248fc91483b10cee0ece14e861f053d0ec67978bdf01423f121c9c09b17bd0906532837526d506be0d782410fc223b457a8a0907261f84a354393876606bc2bc94f520ca1f84476898b1c0a25648688939219e4a0c2dd8a3d0e2246b2120c2411fce47f44df42418f2a06bc5888af528d653a20d7c1af23fa0902153d4f5137909063a386150af206ac153900901e617d41c994f50fa203b41208d30872706bc3ce946a84831e74a4e41af872606bc90994f529d106be07985f5035e4dac07683930f2a1d1c30a857903560a9c80482410762579c6988cb71a720ffe22e89fe87630e4c3ca824101e6393c35b8f0103560ec424886fd01360d4c7768a568763))) (q (q (ReplayFast.packedGroup 6 0x200c0758062817b0e5c06380bc825f0de452240c7877e23aa05ec8290ded012e05e80c7025e0a7402581fb90521be2025c09b1322012a0c2d27d1611031e75e812f017a031c02586f507960e5a025c6710cca012c3b9852500621fc2063c0c71f1904be0c28491018e12441ca8206818f0ce419d82d0817b0a2c05e80c72a222484471846f15164c9c3f39515072e0e3c48b40c7817a0a74063863101362ad45e289912a2224844cd87e708de029c2a585870b8a07ea05ec6f3009648543b9829d1516149404d8eec809719cc443804b0dde19c437986650cb602f407ec12711d502f616883bf065a0ee419c8397011a085404d891704b622ec4c486111ffe1ec4a8e83e700c70cac07e87fe809719cc4438671053a026c02589b11502018c19990d680c719cc443829d01360c2402589b11502196c55a8063178a1e7c3b587730ce23554247812e814f0c3c1a982f10c22099a025c673110e0c243f3829d0f3e012c053830f06a6246a053c673110e0a7404d82d506121f9c32d866513122ad45e2879f017a1bec27685d5014e07ee2dc8359122d02f63398887053a026c16a865b0cca262455a8bc5142e0d6405e81fa85ab138442140bd8ce6221c14e8bc5156a245c332809b0ed61dcc33884ed017a1bec0bd82e70026011454082d506721fb216ac3791272286402f89a483f7175416a412f919e1c7c1ea81fb025e0aa448988cc87ab0f544a4448f8672123c3e64309805a19cc443829d0cb6199404d89890ed60e3441a84ed0df605ec184870e84f309e42e1ce81052233ba13cc2790b85176ea4a85db1456283c50e9593125d176e2ed8ae1125a28342c9c4ad0b25176e50a894f1422164c495448b8aea4b542454531833207da202cca90dba38f20cec19d033610fc2728e2287fb130cae341898312263a1ccd1e110590b0e0ad82c302c50db6099853086871c1439a427f8dee09fc4e543378e121c1a16ec6e31b8909fe1028ee31dc21b5c751426f8d1e204a102c7651d521b4c3708eaa806700cc96341e99b02360c3698d7e83c743c47b741af848626aa063c46d0062031a0c2c1af273a078c0c282a111de090c4ad800909ea24d20c2c185035d078e0d7939d035615e437390e6835f00043f6408794a603dc56a404b8096124414e809b010e13d4421408790c61242025c5790002261c46a808711f623fc4cb88d10eea1d2c19e8e0500960b740f140878af205343398243010e42bc0d786090dfe1bdc26e86ce83c70dcc1bc8b3c835f15e43398243010e1dd44658161a06a034e0b0829e810f261c85e88b112820024352829e8097090c1684001835e034c02580871c02000416295110731021e00082c506da0de40258087137a078c81993df1349021e02592f680030b1402592f50002021a0f1c04b25ea000439987350c1e56720dbc011117603343fe81b30b71012e02582c5130e0a2c02581e9035e034c162892107fa5442025c001058a012c043c4050409012e1df804b035e034c162838d09220a7400495110b96241c85e86a4809707a40af81af01a60b141c684912a22172c025916504dd012e0d782c501a61244a8881ab0b960e34018800b00120a7455a89c703c6177c4cd804b0d2216e40db835904fe3ab2025c4910faa0a72000c2c50f66261c000840511fd00060d7804b0f6618b4162898701a6021c000951106861014ae093328003021c0d7804b139600043d9862d0f3e18a416288d5130e182430390f72aa21b1455589c712de055447b4087835e012c4e580010f6618b43cf8629058a23544c386090c0e034c0f489c70bb6544487b8f0f0d8a021c19b45db858a1ecc4c389c70c5a23541df82dc866f2aac48a885b12de1c7c38d8b4e809700043d9862d0f3e012c1628379149d00063d9862d058a23544c3832d0af20cdc2ed89c712a223fc16e8001077217ec846888526651ece30482c50f5e236c1cb47af85160b121cec6150739143628682911ce51e2e16386fe807f33843c5803e8f3b4d4c09a943914b91e2e68a86e11a211cae61f8a251abd0d0e7cf872b06851dc6392872d0c250d0e1a182c48e6f18244d1435f86be0b12395d1e321923d32031d41f051a1fd200cc01900c51c1e40682688dbb088472e427d98f609f461846d983fe095a363d5cd138d1aee00792cb1ad91ade777832f1f191ace35986df0db23902359ce330da638d2353c1270a611a2628190d282b3056484d45618ac247ea343c5bf050119b60b894b48cb3261425f897e8c3f3c140f9461781762a1a30ac285050e345201fccb7007e344213fc29d0922026c5e28a5713220664094827f0c2a272c37186e50dba20bcae88c8c8c2b057c04d88350b9e00b48cf94bd2942299a2e0c013014b029442045918e5a1c94056861288ff37146fa8df11b5e185c62d44598d1e27bc81a94fc888b46e480143fd9f16280a1dec7230e5627a41fe861280a73c3c87b84d1154a47ca028c05300a2552ca1043bb85ee3a0a1d9ce6f18f2103c73843b1992a196464943939e1a156a16ad44b0b7109b616a826c84ff2194143827f1c650e0637f92990df50dee01789b886df1c1c96f80ad0e6903f61c0828d1be636ac6f080fd1a410cae623828d18ad09ce2e0828d04e631fa191c05f119903e669280f919a103f607e840d08fe088447842e987fa4f0216ac2d51caa) (ReplayFast.packedGroup 6 0x284c0a981f5067a057c1018d4304924dc4101847e83eb000419d81850fc205342ce8a1329ea063c78093d102a609041ca85e311f21dbc1bc8195033e0e3c13a81f4871f393c2ce81850fc21d1c2f193011eba18b4003859509123d642ab4379800205340c287e10b3a284ca7a818f1e024f440a982410e8e0de4980943502a21e721bcc001030a1f84509818f1e024f440a985e311f2350c52181f583ea2652120c00103e60e3a0a9c35302a60a720c7c001030a1f843a3814d234a1dd42ce93d1072a063c19d837929ea088416381f301da09041c7954702a6346417e8d1a872b41940c5438f800203b41208d1f05ea0bcc68c94dd1a3507d61ba8a9083bf077c17982fd044626b4aa38d4683bf361c17982fd1b42551c69f418f80021f8419e87ed058106160a689c9030a15f42b9853f03be4f6c8b48b250f1a063a0efc57d0b0215cc2ac81df294247a47dd86ab03ea405ca5984810bb507d600081df29ea284a0efd4a103bd063e1ba8367031e2cba0efc1850ae6077c1ba87e115dd077e00081850afa16042b9814d03be400c1ba8373116607d40768a651a49077e8f486ab030a15f42c085590fc20e3c832818f8002077c1ba8367031e2ca21c7c375071e2b7c2de818f12d6164c5aa438f96362c544a78b12830b15f42c085730ab205341bc90650f1a45a43f08001074e0e3c5988b33030a257a1c7c395071d0e9e0008962872b000456880011252000438f927d0b3212b4585438f8002259459f8b3d166e2c3c2de859286f31f840c5435f80022ac2169c00105a50d666458eaf1d6233f47288eb308ba00720bac17502de0bb219cc00113fd0cd60008ad4865b049c5d9432b82e63d8a193c4bf15b10bbe4e88389139245bc35a871105d31e7c4e7401d807a0072173ce8b1902103c74442cf800226fa137d39f074609bc31d42c587763a3a130c001074d080e0008a13074607c20c7ca6f0602227a064cf2f0541000600082cf01920b3c162818f01361a943048260831f063c16286a704050b3e0c782e9059e272c16287af024e04ac45a83cb14f9063e17383bf031e0ba613582c485cf063c47582c4859726a4801951085874aac174815884d709ac0ebc1d7283109ae0eb8ea884430de44e7418f831e0882131c887073908861628001132e03220c7c0010192579c1628243086904be1488ece8193088406482430669032611082c5025e03240c7824312a1063e11082c5031e0ee412189ab06b9096639b826a84430e741624203886a0b120ebc2870bad063e162818f086a245c1ce418f86be273c10182c5044209e419a81d7031d088610186db058a096444282cb048a091c173420384060b120ebc2c50ba6252c0eb41e9a1e2400a0ebc26302c5064628f89ca82c70e5c001415da1624d5a084c591067d000e8768003200a057402982c52b55014e6b882fd1c55000e80282c50ba643b4084800303220eb2001d0ed021206ac150879f00a63c3c0ae8a0323e6272c05f8455053a1b2c161816305de0bf43ca8d8103d22a0c0eb888d1ab6000c110821d25150bbe16287951c5e39144fa86d3111a38fc0eb8e0714b2000a0b1ce4705fa360a084c15d054202fc162810903ee4faa084c2c521da4014084832f07510426150829d02121f7416280bf05b104260b184a30ba61e8c3bb882721da0df4802829d054a0a8405f80a9058a0eb41d4817d1392235c4df89bd13a24fc408489cd019e073c19981f685871fec708416382ba0a8405f84671392235c25a89c482bb0a84060832b02ba17940b18f8b297a0b0c4b381b10fee2c5c2c89546858751cc16289be82bb1e7c16182a106560b1405f815d01820a740ad816305b21c9416280bf0d6e0cbc11b900503e60e9c18342c385420cac16280bf02ba07cc2e982c31eee0e4c6cd42c3853a0b0416282a1065603042e981631f160b0c8ba8575064e0cfc480859082bb40140ae401d845200720aec2c5054202fc19c85d30ab60a842e9832b02ba11b4196878501820bbc0b18f8b0b220b0a0aecf3b29020572196c2a10172030405f897286570a84195832d00a61e7a196c359065a051419582c503561d840a38b17054202fc14e82d9066206640d589cb05b2057c12782511cf226f41b389031252281c50589fd213e28021acc32d058a0cac3b08145028e2c5c15080bf075254f419cc19903d90bbe3b082c505dd0cb615080bf0d760cac3b082c5028a051c58b83ad154226f2195c2c5054202fc0a385312025042608487e90fd6401c43c87ad0a5a17c2184c76f0f3d0bbe1d5878f1b1e0bcc6e342e784860b14173847b0b850b9e19a82c5077e0b9c4d08d2b13490b9e17382911a2230d41148ce085cf32b477082291cc10b561ce95bd0869099e37894e084b7006c43e880484174fec046420788022092063c887052d02f6312855c814f2b9c2548ae280c7433c0af404b9c2a0bcc742402d805e082c30488db050500961cb828b013626443f38921014e54440d58025122e22ec3fe8359005a11bc269890515ee07cc3ed8bb30b7100b61458829004a00b416886fa805b0a2c41486fb051620a412886f4804b0a2c012838d072e012c016800b04d61844177404b872e026c012802d0fce2f1455a951106b60d6495b8842804b0e5c04d80bd00961bcc16583cb04b622ec9e29201077e3cc40038031004a)) (q (ReplayFast.packedGroup 6 0x137455281ab22d600ac5a8848d1e2d030e554822f051d02666ce8c5b0f8608bc9b08df08007400c00182951101019602c839d00b2019414e846d10521bea032c46d00b20b5437d405980b203b4018809900ca030c411406581da00c407e806481db01640d591f509da00042d585b10b4a09e406681b103e6107a061c2cd01850166076805902a6090c1ce415380b20a2a076c00100b2208c07684ed05a21242076c0ed20060882076c059110101e6850834480df15f499c405988e201640378f4b00f2208c07681270ffa22d2080d421117e3e7203cc06f08da0b3403c862f0c4e07ec14e40ed8ffa0a7203cc06f08e23d2c02c846d059a1bfc32e8989086901be03795e700f210d2069c001159d01e60378243104501be018838d00620196798839680b30004234846d006211c467180590a8a141c2818021156a2f04032809b004a0b4400991f300de4b8a032c05900ca008628180211e99019655a812700c90166234847120ae16e446a8bc5065a000446a85e501da0dcc9b58b85051a2e02016c425005a0a2201fc9c100ba0c8a013c001004e00fc02c807903ee08a203cc00100b200fc3cf8729004e057c0d58fe3273a43ac89b942b221a435c03c893f184e31041ff8c4280f3054c0ba4059800200fc3cf8729004e057c393815326be19cc42f82c102c2034c37f88c709221dec32186a906620544080855700f201647f185cd226e235c86881cb02ea24fc4ea872a82eb03dc1b389fa80f354e48f18a1e80b313e47a68444807f1e7c163849102a20004163829f0922277c3cf87290f8e50ac1d380f30e4e054c9af86d100b219cc42f81ff02c2034c99b877b0c861aa419881010aae448c01f8fa504ba423420383ae807f000414f89c1267627541d4803e80b30b1c000829f0922009c3cf87270e424d7c3548309067a040406986f700b23e9422c831306324232013c347059e0cec2c0879f0e4e1c840a98481004e07943b48309066601e47ae870d246243c47ec80d309521bc434a4079800243ac4c7879f104e4d7c15182a102ea01e42208d6b033a086a03cc4a513de0fd4ab7864a804f0004167833b131e1e7c0a995e30542009c33890eb12660ccc03680792ae24d94add8197090a354c4b481df1b1d009e3cf95e30e4e205401385cd226e240413441e58002270419d858103061e7c3938153104e4d7c3b4830906660b3c25a8f5d041204040058d6b1f2607942568b1683cb0004158898f0da242c41d482e706b212a40f283b300ba324c61787c5191d12d619983090f3e1da419d82a1095a224c150833306121e7c3b4833b02a6263c16784a5095b44dc0008fa50b3e1e7c393872113de40142c08153104e4d7c0ba908d075e05c42ab845907f257620baceef02e9129600090b1075209b21a3c33b0f3e1c9c9af89df058e0e9c24894dd0412578c003800b0dd64dfc09a879f02021da418493c71eb21bda0bac00128fe0d4c0ba82ed254225d40d2855707f21df430f40278f3e1ca49f2802700021e7c19995bb1f26350a03fc07f13810bd625291d50da621ea114c001131e0cf41148d9d05e60bf46e88d4f028e0c44acb87c28453000419e8347131e12b46a7830105ea37e46e8876f2bc60c446f88c5b045236ba256c001067a0d1c3a5815f29ba5014aa944a980020b44149448f88762702240c5a10b661e8a23dcdf11bd2102c6f1446f81062702204c50f0602298a056c0ad03b5037e9f980de87971b2c76d42e385c60d3e81b92fe85c737146f4812b19a10a9e90089c0841f000410740df800226fc1b380de84df39fc1a78eb883230b1c37d40df93820b3c15389bd0746037c08e81910c4643b4302879f0d561afc89b8711145a28dc2cd8a20832304744de852f1392037e06f811d877e273a06fc0010bce26f416782a70eb211bc7ad826f137a11bc1d182cf054e1d644e0811d01be3fec6f28f21019e038c35593071396193c8988dd30a661cfc1da885513b5037e06f811d8bce26f44e08191097213141e58a2281bf00044de846f1eb60b3c15385e7205e18ec3ac89c123a221dc437811d0812428441f8379107a0b8c07180df0236495498391210db110264e5855f137504768e8887710de21cc42683a30f1a15a4901933f0e76033c071811d022a1d7c8988763145e328c388840922923dbc511446f80020b3c15389bd138215a4237847b11d2193c26291d117ae21dc43c886f1136436c374949311b111ee4e082cf054e00045eb8d2d10f2226c43b886f0ad2272c327957921b61aac8ac89ba84df4e84137936e88df40bc1d186050f3e4194ad14467800224a21eac05d131d09be65388e704de043c08e8669070212421dfd1fd059d06260008188854f0efc4e6836b054d0efe1b383bf13990f2e00083a303621e3486c955f089244d42a385070a0a1f04989922109264ffa1dfc9cf29b226f21ddd07922a50ee63889018874f138416387670df50e562b68ebe85af000416b438f800207da1bcc001068d09066e195f31a81063e5c682fd174106160c7818484330c443bc8218840725b44b8877483eb000407981f71f5500fe173803f1d8234bcadf8e56831f0bfc17e8d84830b39241808d5682a70004780859d031e06143a381530eea42d4339830f067a3f7c1a9829d0d2625c20a9c0010fc24f441ca876f1e02393c0c7814d0eb2) (q (ReplayFast.packedGroup 6 0x22a031c4dd00c6144c01f88dd04420b1a031c03f021213742fb85a511ba137437f803f010e007c24888290d721bf41fd855317f6531c702806310620eba084c01f09ba028c24881090bee17fc2d091ec8213237401f40a3810e137401f8957058e237204fc08728a6007c26e81ab07e615dca2093bd2ade00c42484087807e021c46e40938fca0b02045d219078a0ce2043c4dd010e168424e95f7010e1684a9889c10b9a16ec5fd9453007e2a142fa81ab2ae62734107835112fe26342a68341067e21c439e885d243222e4326916310cd021e26e803f003e021c45d8190810f126424e853f0bf2046c0878490807f1374552801f054213740d5803f23ee00c41f983ee807f007c14e82a109ba06ac04580870902173428992230a7e15ec093849903da5444377803e8117022ca2089c1003e0a8414e84dd03561e54049878904e654440e08411059a15e4a968d008127022ca2089c1003e0a7415084dd03560b1c16088d721aa263c02e809322ca168497082170ede114c25e83750671024e4c7879513822734a969262811751044e0801f053a1e7c043890d01160b1c16083d511ad022e00f82a1053a137401287890222049c208840d12221bbc13b4087a882007c15080a9053a13740d580870116575c163408baa220b041ff40878bea294c4e084dd03560104513949d1211007e0d5801f0b92027c4e084dd010e235c04580a323c6024c08481390582263ca0d89c282730b44123827c8213028c04382430951028e043809311ba0a7a043c093003e17242e684dd1c0a028caad82cd053e2a1404340a39c0a007c2d084dd11122fec045809f0126167c2ef80a3053e1bfc37d8381027254fc314817b092e15e43a28557297e002c0c0876f0e9d028e00f898f1c0a1684045809f1382024c0d585c923c6173426e82c70146046c24e86ef04fa2a1441b862d066a243402f846681470b1c045809f1382024c0d5801f0b92478c26e819d026e1bbcadb827c8117007c2d084dd0146126c1fd808a8147010c045c029013e1374051808b1c0a0222051c24d048a1bfa04fc1ab003e17248f184dd07e615dca2088b7086d024e0d5801f0b92478c2d08093237e2d2ca2040938bea024c0798bfb013e043cab989cd041e26340208104813f024c00f81ab1c52168426e849b0a7e027c0e082c6813f137400f85a1093a1ae45fd92e10b9a16942d185f50dfe18a430981750315024e0d58e29005e54440628299012e137400f85a1093615442a9853f0b3e1bfc04986730405024e31485df0496566a00fc1ab003e0f040fd809309ba1e7c885862d19d9024e05184dd0dea0f04084801f09ba17d40d586b90766039c212829f01260b042fe944f27f6065c1ab8ab7013e086c24a94df282510961e088dc807f13748b289cd0582263c2fe944f27f600fc55b926313810ece26e83b28783042405184dd0f150dee5fd8f3b2762083c4e0897f131a262c323898283ef3fbc8c94109803e06ac1bd80dd03ee0dec00f80a309ba042416681170236208c7e885f9138214fc13e919510710dee26e80a3003e06ac1bd84250de909f628683c10816104413e8c9c884b0424adb827882131be4435829e80030004084415d80020572031c00100c5107e000866c880f000440b4271800209c21ffc0010fe50ece0008a92875f000452343ad800228d21d5c00126a90ea60008636874f00042cb438d80024d6a1bfc0010f910da6000956a86cb00043564363800254221acc0010f1d0d460008a78868f00041bf4345800256aa1a0c00114ed0cfe0008a7a867b00041a8432d8002433a191c00121750c4e000908685cf00049b442e580024d1a16cc001067d07ce00081f285a3000416842d580020b620f8c00103e10ac6000833c83db00040f6428f80020d02146c00112c1082e0008a0483cb00041d641058002297a072c001075501e60008ad6803f028c26e86ff0002007c26e916501ca0b1c1608a9300021eac03c40e589ba03943d1822081cb16cc072401f8002041400f829910c6049c9118368803f000426e801f0bee14fc24d848106d1007e0d5810520ea3d3c05184dd22ca0b1c14982c111ae27044c7805d139a19542fb857b011a31f464d8ca5003e30ca082c0a309ba1bfa051c4dd22ca06ac83a80a303ca114410588d7051a09341238a7102090a36314867f253218f424f420b8002028c0f2844f0b6a16cc0d590750c5213748b285f517f6223c33f82cd049a04e471486132b3a05d450941e589ba0396932849a814741d431484dd22ca06ac0f286b90dde4a6405185fd01ca0384087829f10d64cec30b8a8881cb13740f285f70af617f40d586ef0d7a1ae431485df0002028c0f680e5038a2d8499d8a71053d079610581e511b9082e10581e520ea18a426e9165053e091c55285fd0bee19fc2bd92e1156e1204a96821b8002235c4e085f509ba06ac4c790d72836243457288491669082e0f281ab03f700bc98741e589ba079437d41f7805e032a043c001139a17d404389c7229e119a0f2c11b0bf9077e08780c4833b17fc2fe853f24cd065e2a181c90bfd05d6000836506c60b941d7416184ea095c4c740fd821a048448840ed89ba2a940d586ff0dea03b431891d701fa0a84091951102a70b0497940fd89ba03f40128a1b0582082a07ec2c71c0a0b34ae7886881db) (ReplayFast.packedGroup 6 0xde2084c9190056007408485d1123200ac00e8081057e0f948a889d70c163c340908d9b284628c20dbc315288506060408109849e278a01fced10b1d007601f801d0f461e1c08489550869042601f801d129a0a7a05bc0271399029e76a840f1d91016623683e8807f00fc0fb82d1048600fc0fb801d129a058ca8882a0807f0b5c02c803f014e0ab428640a786da016600e894c807f02dc01f805903560b5a02cc03f014e270405b88d709621324263801d15e601647858a2c807f029c4e080b711ae08cc05389c1016e235c25884bd099200fc00f8a1c816f02dc05381f71382272c25d89c2816f0424251871511ca14fc08d8f33016d04260fb80a7138203364e584c5139102de05389c103ee272c25789c4814f029c08481f705a602dc1218162816f029c08481f713960b4c04081810946007445d847307a6033429d85490a8e15144239565047602dc3df40cd814e128c00e88bb08e60f4c08481f713960b4c0408181036e033426a80b72a86396c7c0812729ca1a0c4e6820f130212cc4c241818bbe17841b980d30966082a084c0a709460b5c16880590cea442423a843b089a26c2053c109014e235c0c081d7867213041054181814e042446b89c309822292097c8d707fa28844708a228213029c87582d6814f007486081f7139600740538109023612049da410983ee042416989cb014e4ed42da85b30b5a0fcc2f084a30102458409b89cd11be0834a348438821307dc4e580a701c60b4c1069161139900762d085d30b9a0074251826b021207dc4e580a7025e4ed481183f30236045c10682d329ca2732084c5d10ba6075c8f1801d021206040fd89c104ca102c14342658b160a1422f41fb8ba600740eb85d123c604240fd826b0b4217340c08289022a128c9da80a704c71bfc4e541fb894610ec4e0828b1c5207ec13241098ba600742e6826302122702145c287081a1d32143c287050a0a44749426383ae225c13585d10ba6478c00e84a30b9a168413192a32016272c4e680a724024ed4811886b059a0832131c26303ad09ae2e885d303ae478c00e84a30b9a235ca88823313820e741688245048e10ea119c4c7097a28820ebc26b003a17342e985a1152a128c0fb89cb014e04bc90093b5242204443e9412f93820c9c25d8a20803b075c054828b055e075c2e685d10ba6478c16e82e305220b9c09988d705a20e3c05582470466060c7708e61025e007465642e78722075a171c131048a0b4216ec42303ad0abe1c581d68303174c0c042ad824e1b520ebc1d7059d0a1e67882871a09075e2e981d711ae54441568cfb0ba6075ca88828b03ae090c16841d783ae0abc2e981f70303060413541d7855e0b8c0eb8ccb03ee17442e984f31382270c4e3889f14de053c38882dc85c717344e442af93960abc17142dd8ba2174c55691e30f35075e2e9834f054a075c0c08614859b043c14f42c789ae27020f3c1e711ad05a60b4818306c63e4446b4187a07245fc8dd818684f30adc16741af87ee445c9e0828e81d331646918dc2804f09e407483090dee1e7c0d780270e520b3419d896d01360b1c36642cd871e2252165c6c71a9d09e607483090dfe06bc013879f0e5257fc5828125138247cc13d40e9835e009c413879f0e5207dc14a829902c635649938a571e8a03a47c941af8f3e0b340fb82cb04f206bc14542cb92820b2c1cb42cd84d625041ce42c7a00a1e7c3908727004e097c12e8e29052a27bcaca8ec702c2191437b428d8afe270213ec23d1e3109ee4608c5a84ef37146f486e51be109ce31e8639093d086e6f482dd1be908364e5820f0cb1080e27b89ca83f710442058c9d04f631ea0fbc2cf06e60b1a0e0c2e700f1067656489c0832f1b5c1064191887a2702053caa3014d0606714843482f713944e0417585e6372a0b2cd43061e363c17e8d4482a7362c17f82fd05e6370c6a095471b6d04e662782f718b104d609a8f12821b00f431a82230a5104264e184b9139103f60068097014503b627989c0814735b434e409f87623242049c5af0319023e1f989c0811b0ee43ad408b8aee2702043d09d138101ee021802b02c901de003800d009a572200cc30b0c32006201fc8e9097a288a012c04113a1007e0d584dd0bea007c01f802511ae018c5428077058e124408680fd02421aacab99223139a01ec24d85a106f501ee4e68f3b17f60fcc4e08351041e25fc4c68983067e07dc531407789ba009446b801f007e018c0d589a7117612444a3812d1539018e14e81230541009603189c101e600fc00f84dd035601dc1508a1b27f6009203bc57707e6451c047402580c62704079803f003e06aca2980250d463b1c24880770dde494a03bc01f035600fca298063138215dc1f984dd086e475c31580ec804b018c4e0857707e603cc01f801f09ba06ac33a807b086e475c31580250115018e079840100ee2a140314077807e007c0d5829d0542218c0a94063880203cc0318183007e023400f81ab010e53fc160849080c71004079803f003e13740d58063010e01dc97982a127f6286a03bc07701170b044f14087803e218c1454063880203cca7f808d051a124425e8092807f027c4e080870d7a514c01f8a850bea13740d580630a7e15e482c89cd138e44dc051864d00f2022c19a40a389ba018c29f80a30dfd022e2e387170e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x372400d827d1b8d068e9b18085931e36dc6278135045609646c6401b86fa2a841a483290696083c4c7801b0526372c6c68085045e313a042cba9174e011c11c8dcd1f6a4d947db864904d21b4c00489cb03ee2d340d18084841f08f41be8aa106920ca41a58c4f0036083416082951396372c66486d301ea373499d8d1e80370d2c6db83b50c9a0df455083490652006c44982b9047a08d440d8c4f1012363200dc34b1b6e2ea45d3837d15420d2418f831d0036263c7ce8231045a313c6c680471f6e068c014937927c22924042820f0275006e18e831f069636dc1da837d15420d24194821d042208f411a832f189e062c00d906f0755006e6c6801b101621b430e8db706fa4a4cadc92cd054602ec6e6846700b64d1215cc37d067a224c848821d0d9a370415c43e39ba6363c1168db887c30c7c1888317063a212c5d583e3169a16c45d3836107c10f8e1728ba907c30d2c4de43a5811e0b5c18942ad855a272a043c0e9010d000618a8001063107560be83a5236e124c0ea43b181160ec21eac7170a021cfc77e91812332228c02b914b07862bf41f58312859b01142ab808905990f4e04782d7093d0f46076848e879f03b44e540058e8200121e2c01d017e54da1e0c0e301450ee6315833e876701fc09e43b181fa17e21d7c20305ce14821d4c31927760c4a1d3c08f093503ce079950e811303cc044439d81e656ba024c0f300910d3e079834e810b03cc042439781e613ea075c0f301d50e4e079926883e703cc0f942d581e60b521c7c0f3071d07b607981ec85a303cc168413f827e235a09bc13711ad04ee09d88d6827b04f446b42dd85ba235a16bc2d711ad01d603a88d681db03b446b40818102235a03fc07f11ad02fe05f88d6872313b446b438d89d6235a1c5c4e111ad0e0626f88d6825304a446b41338266235a093c12711ad043e08788d6823f047c46b412b8256235a088c11111ad046e08d88d6825b04b446b42bf89ea235a08cc11911ad04c609888d68247048c46b4125824a235a039c07311ad07860f088d6841b0afc46b406980d2235a070c0e111ad038e07188d681b7036c46b40b5816a235a05dc0bb11ad048609088d683b3076446b40dd81ba235a08ac11511ad045e08b88d683ef07dc46b412f841a04ba1bdc2ef1399030e02b80c286df0dbc903436d8b3e29821b1d06514a10d6600e869e82bb0ea40ae4059806201621abc2350fbd096612c829686a300741514221803a0882044c40101110d3e20084fc868310041f0433f88020f9a19ac40107c50c9e2008680863310fc4e04315886e2702189c43913810c3e26789c0861713644e0430988522702183c42b13810b9e1e789c085c70f4c4e042dd89ce270216bc4db13810b4e21689c080eb01d44e042cd88422702162c41d13810abe33a89c0855b19c44e0408181022702148c66313810a2e1e889c0850f199c4e042858cde2702138c65f138109ae33589c084cb10c44e04261885e270211dc4271381083e21989c0840715c44e041eb87ee27020efc3f5138106d62be89c0835f0bf41798d688343007c33c4193a00205ac8c240a7814e328a0c0c1eb090e08bc7ee417f897e270a0bcc1791061055e4e094cd11ad042633b89c081fb270427888d681f705f43a991591f76168c2d785b7100d023639e83ed0c9e15a461b91c910de1ddc046405180a2085a074c4ef138101f603e88d6818b2c1c39c952f139d02ce3cb89ce815b138c4e0403f9a06325c6974033806e18bc01091e31e9e31b401980ad0e5245cc3948571018a00fc05940c58b521e92056c0370c5e31b47d280ad006603142f281f1177903160568033051e478c31781db23c600dc7ae8243258e00cc7a78571004200041fa875728c606dc20388bf063205fc0bc806d003a0a5c9e48aa1074e0da2056c033051e478c7a78571006e18bc636802103b62a942fd875704e1027637c82028067478c01b862f18da068412180370c5e31b429c8001006e18bc01091e31e9e31b40d080330b1e02b404e925b053e1c94197904901d21a3c90b80c481d300dc31791e318da00cc2c790e904fd0316a8b8770813b027404b81de813b06540d082350b1e43a482493bf013a00440ed85711f1e04a4062409d8ae2007400994c729a202741c694f325be0fd4425864104fd02b6000803723c63d3c3178c6d006615c40d0832f0b1e00747be911d034a3e4c0098235048606d403682972792107c183406d853e495409a40638bc61d442ab40338332478c0ab8f25006e18bc63681a11e9e15c40008063001a0cec0198235048606bcac8922500da1e8204fcdb701070bdc6e1406d867606bc3c38b45053d018e8f180370c5e31b40d08f4f065e3c9410e84010042000400e879502b200cc19d82430326018c05a931101fa4f241c987a51e1a235c074826106b216a43c190f107ea54d490b809f058a0bdc07d8d1e80c704d4050829e800300ac03180010c5e478c7a78c6d01060682000c06300561e7c792862b22a231b41f4808300da41243c2800080db4124036819f021202b418941098a06153c245816f0b820a82031c02b003a246408483e907c6182c315815f041e018c0c086a280c7057c031880d0fcd083e1078a312bd204b4248420f9d8e0a84107838f1461083e82185df0b9a40647868092821304243cf81fb8e52) (ReplayFast.packedGroup 6 0x111405f80f304330e3c13d40b78ca6195405b89ca841309a40b1414b8f3e06ac4e580ad071a177c2e982090a0615bc55c872d200a26f42ad947f1e8a407c9c2800f0296052423287f729e627342c881d10c9e03cc655820f80b60d9c2334209815a0824315833f001640147a242098ba6082448e9005057a111419894348413177c2e9801d02c60824225878504be1e42104c01d0e12058c40681f9a00a09a20e0d30925aa0a820d1d39d02523f8a017c02f2685068614a829902c505fe83289bc828f022c04783a882731abc046401f803e272a089c1e10bf21684071849b0aa64822083c6d105a9040e15f8cd880fb01f403340ff8676273207cc6072ad103360cc838e808f25a402340c7898e28b2059c1df0631029e4e58191099201240534065937a010e1b382ce805b18e433e402384a60b52001cde90046459c0218003005a272405980ab05a2132c0848065139502ce001801d139e00b40fb8d2b1395020e040813e80070b3c01191671bd247f44e780271396086c001807b02fe272203dc3c50b66400a001c0271396132c25b84c3145a288422495370532000a021c02322ce37a4066802322ce37a402181f7098e2722021c02300361bfc339898e804702cc04189cb0272008c00d898f0cd20abc03d80431b39026eae280bb018d01ee6e28de9049a07fc62d8107081a04fc6f180bf2b89010e01180b30106272c00d898f055e197409c86691b8a37a40fc829d0922010c6f1840d04aa316a021c09b177a2ee46f48031067e571479d85cf03b602fc234810701fe131c62d8d2529aa0d5403d40238106272c0598139177a2ee46f482c10dde263c6fa8df70086367407c80231bc6098416980990f86044ca1040238c42115c01140f98106272c0598de90272010c6ce86ef0582263c0fb84b1098e017462d83931ee60bf41198a2d1a9e456c82d4043939637d416081f705320a4c66880f91b6a040c3e28c5b1bc600ac021808904c104e601681f705a2091c47540b38106272c0598139028e00b4032c065091e07dc168824511d5051e4e58df11bd21bd437f81f70582263c0a38c5b047236bc1118d9d053211d414582e30411051e11781031b3a0a6466841398106272c0598df1139a11ec32a8065131e0b0437f40b38166020c4e58de903ee04e44e78cd90dea270c6fa879f098212ac22d8457145a33446f186bd152e076ca0341398106272c0fb8de9138613042558083139647f41058119803e034a065cca7137902ae00e88bd139e33441bb80ab0671020e6f481190106410400e8bbd17721b446f48a7d0436120441386391ebe08348d584cb096e130c50e81a11441020e36889cd1bd2273c0658147010629f46fa821b1ebe1a6c09c4147823237a209cc20d0996272208ccdf10dbe37d2041c6250105032e6f48f3b0bfa17fc2d085cb0a7e022c32784af097637c450e8ae109321c5c31c8df90c4a0682022c1eb008a0c62063c13f010201ccae240b384ee098a04fc2af1395019e4c7801b8036316c0338daf044a3712014c09b2685006e00d80670619006e014801b21d21e7c4e780839bea1e5c6fc4067803602cc033821d0036020c09a80c70fbe027a059c63f043a3ed204fcbcb0345020e47a801a80cf087400d863f1f6a51ba00dc083013e02ccaa0801b013e019c04180b32a8209f404f80830166550410781a28167089c10f8d94808f0704082401b813e019c10e8047041e09f41f180b300364bf40508bbf1e8e40347fd86492696570c08c849881670874107809f00ce011c1f1801b1bca4d949a7945f06fd006e4de834b0035027e06580b3013e04e40a3829704fa068a0a3c139019602cc04f821d053e011c014815126ca0c5c0a3801304ba26f400d934f0696374c6ec8dd51bae1c0c3cb87a6828f011c0148151028e3dc47da81790c0e50920a3c317053e26f400d834b05ee376209cc0b3013e020c10e8139053e04d40508bbf1e8e08ac3068ffb27c104e610e802f27ea04e41188def05ee3722065c0b30106087415482ab050626bc14489cb013602740178391019502ce04180b302a2051c1168227043236aa116cdeb04331e5c174409f810608743ef80b302a2027c0a3cdad044e37ba04fc083043a027c3ef8711043a3d740598029043237ac6668ddf0f2e11744e78447028e351c29382c8828f051c5954219844e330c6d28dab0f2e0f34284850b05be13fa04fc21d010600bc1048607013e0864059c0b30462312210cc60b0c0e0862059cda9044a315204fc083043a027c4cf830109fd027e0cd8f8c810736f4041930d1b3e088c6c5821d013e0a7c0a88dc31b7e1e5c88189ce813f05446e1802926f236fc1448cc70f2e273c04f80b32b0e3d7429382411b76111c2f640b3937a370c6df8797139e410c5d18ba51b6e0d2c6dc80b30f4a06343c08b45001a0794242817d014502ce6e18797139e174c2e891e31b7611744e1409f82a2370c6df8797139e3c344b385d123c636ec22e8ae104820b7c04f4083843a083c6db8083062e0c740d18db9069626f4781908d01660bcc6c540b3a6f236fc144825d045604d40a88dc31e1a02ca115c04d25fa4114ae18dc1013a08461c589ca8107083c6db821d26ca084c033800727ea020a107c21d06220d5c9b2806683472a84042c35d1379006e00d93d927c1006e4de80850346)) (q (ReplayFast.packedGroup 6 0x1ae010804b0126027432189cb00d627340388279299e174c95582e7075e146418a40b78042012c049809d016e174ca5987b522e502de31681e8812701c416a8243004201eca9b8f5308ea012c038806b139a272c04992ab05ce422c32784c91c620bf46bb4093804201ec23a95371ea618ac22580711396157404984c9040e0be2049c02100f654dc226844b02c609a48fa888108ea3d4c315855d06c20df42e991150d921c44038806b139a272c05b86b301260be436f81ae8127272c03589cd00e2058c010807b2a6e3d4c388844d089609a48fa888108ea18ac2ae836106fa174c88a80b705aa1dc4364801d08aa057c0cc80e48097024c12880930496024c00e893d139601c413c806b0042174c24880bd0172132414d8beb00962fb470a86250e12082417e8c5d0e6a4a6c28c8d60817b007405c85d305361894049829103d102de3ae88af10660edc167409380e201ac00e82d512e2509c04980b903f1024e01084751eba124203dc01d034101c6010807a80d700849ce806b00f601be1c7800280d70cec035406d88de02ca035c06b00420074801879f0f0a220434b87290e4e3f640609327040e057c037903502de0892035c021003a4124801879f0f0a220434b8727286a3f6405c80c100de40d452b8209067e0892010c01d00d61e7c3888021131e02dc036829700e101b605e8143012600844c789cd13961e7c388806b09460074a2688ab11363d94355814909a20c3c0368327040905268769005137a0d9c1b24093817a1e7c03585d30e524cbc0494143817a1e7c00e82dd017e081c22240bd817a295a05bc1ab02f60e442698027016e27343ae8811115a34f4516407982be02c2010c021003a01e416084910172174c0358093904e4014801935f012501e6010879f00d602f42e9801d104e401480185af0b52295c03c8207237202e40c64079817a008403c8a5720061e0c2d7879f00d60074187822305ce1cb428c81db23720a440ef822701820a5413f846f02b61904a3b40e5843a03940ba863305e63732072cd990da6365a058c38f1a8501e63cf80bd0e5243b401090050676057c19883d700725152036c5d3069e081c92040218f3e01ac00e82970c5a07fc01082dd00da00841c889cb071a0b743cf862d00d6007414b87110946273432780b1200a400c876844506de0f0c03c912f118502c64e589cd0c9e086a036c729067e1112010c01d00d60a5c222801d03fe01ac14b80210f3e18b4149871109460f0c23280b101ca0cfc8248515139a15a403681ab09a2272c3278e8d1186050c3ae88ab1e6e106c209805b07da24ba0a1d0ed065e401403c406d803a07fc14b802105261c440a889cd0ad207d4197806d03e6396c4de81430ebe43b49644143915a3c242f8836704150396056823b05ce0b1418381f500da07cc2f281710aae0cec1a1406da3fe06940b7806c816300740ff879f0c5a1474103823b029102be0cd839280d71e7c0b1806b286a01c67ae844480d7058c316806b0296050c0b1862d00d602bc00e81ff067e080c876801d03fe18b4802900303d20cec22286610e9202e4058833104fe0f5c03881ed01ca3f8c1b441438d52058c035862d029501e64de83d706ce45ec03c406b82c60074281806b0a7a15042a185730f3e050c1258bad12d9050e035879f0ae61c9405781630f26058c124856f0aea145410c820280d71e7c2e981c10a06058c00e862d27ea1ca40a1820f017211b4058852102b201ac0b9900303d216a40e88fc1058609fc3208fa6841f08b40b1414382c6174c0e093f50406050c290846d0459080e00e80bf041a0a7a0a1c0bd0ba607048cf8b17137a056c0a18729015e058c9fa82030a06083c115822d84860a7a115c0af02c602f4058822a841f06ac1c7820f189508ae58b89bd139a058c31687111396193c11585df256e0744137422b871e4abc20c82b708cd080e0b1801d048a0a7c05f918701e502be0b185d3015e080c17383af0e3a537431681e90492089e0ef82910321052e95581e88293400c3c190f10e6a077c3a48aeb109502be05682dd02c6174c801879f09021e0c31680af03d21cd49fa82910eb2054419d8243046a0e3c23f40bd8ba61e7c05e9005057a156c7a2800b075e05240b1891d06624fd20a4c79f200a3d140a490030f0a44a42e982bd017a05ec18787090296088c3a5877b044b077c4254223a00616a48768481104e174c00e87352556189454b84cd1e56081614a827e8297209c00e85d3200a400c2d4912921da02f40bd89cb061e0b743cf814b051a06d4132823b071e4aac2228df11e560a541024209829222fc7c940218ba616b40108478817b209c104879f0296174c00e90030b5e1e1c3c2855b28fe3d140a48223088a148405f80bd004e247419b8162817b272c1a787cf09d23f6405e862d139a193c6bf82fd1c7d088e00e90030f0e1e7c7a2814900160044a3f87850b5216bc104814b0c560cfc0f481d109d21ca42c887551096190c13f8223069e08341bc422384fe174c7a0818d02c5087e1a98ffe84131e7c0a5820884371d744568f091246454c4e44209843614f429d87090ba6209c80282bd0fee3d1400780110016087c3168208843f40144de9003003a1cd41b78515088a02fc079838f041e316a10dc01d0eda1ca43938581200a3d14007800b067e) (q (ReplayFast.packedGroup 6 0x3423689e1126e0372006c053018e0034018814b018e00340188053126e00ac01189cd092200de160942f131d003602980470046273400680370216031c89c80a502860376160898f0caa37c2052d5c50c561f9c19a8503227207dc2489225024a05841908f27014a15d451c91fb223a0cac00940a583ee42ac4e4810502d2119a029c023139a00dc06389cb0c9e014c05295c5227218ac18140a580a6008c08580c713c227244e689cb0c9e128c042856907861c4408c912f139e21dc97d4053804627344e5864f0216128c06383c300a6278404280998e2244bc43b91d1139102164e689cb0c9e1e7c4e7941504a20c9a029c031004600dc08584a3018e0124248820d064e014c3cf808480a700c424882a5139a272c327856907861c4431580e5225e0d0443b8053139e4bec32b40538a2a00ac19181fa808f003406380470131008e00680c70046014c04cc29d054204ac236934280a7008c063804780620a82011c037018e008c0238053013218acae2834100161c8c9e88a5706b63e4c10f837f02c9026606380370309014e0858047004e273c0118037018e11ac23280530fce4a340a44053804e18ac2448a57031e4632023c037018e011c02983dd07b6061401091af14ad014e023802b0062001c4e5810b018e0124248820d131e194c0298fa90682181c10b8aa880a7042c02480c7006e011c018849126ba0264011904907be029406e837f00a503762b98503041a178478892210d861c8c33e8158814b0d4c52b4099808e042c0638099014a047c07189e126b902960118ffb036200ac01881351c9a08341584099804606c42f2804704be042c0638049069e11ac23289e107ba0b545b081bb07f202642498e3b03a615241aa40998cc208dc3254047801a031c01b8023008e004c12f8a57031e28c489183bd0771011e04c8d4306a606cc0bc9505008e376a04cc99306a6450a011c00d006e008c00582690c120cfc824818a811305044c7405180920d3c073924a804700dc063839b0309003601b80c7001201444e5800d016a1244106898f0ca6008c313832722720cfc3b792448047365417e8d46801b0144004800d0216031c0a1804908da0a8405082d513960264011808881330224079833b25822732044cd2518b603d4668405180120034063815b13c20e44160898f0112026201bc051006e031c052846d05420974103879f031502960288037001a00d4103810b018e0cd4ae291390a06145c303815b00924d7405a85e108a2037424882a1041a04c412e80a5131e085c0b187810f6a0d14250826d0aa60f040f24163816a0564248415b801a031c0a280b5029707dc2484145ab8a181c89c80c702860b044c780890283085c0c04051806a11ac28d8334806f081c08581411e1a273c0a58051028600dc0244051806a052cae2860b0c0e0cd428b9139040e0504786810b018e01440fb838b092204940b0814505ca0c447774145818e07dc01a829d118a0cd42818207231a366a028c50326ba17840ac89cb0a06273c248812502c201440a2833b06625122028c051010905664e5820d0262263c042865300a22aa20a5c20702823c344e7810b018e11b423289e102960e4410681311396263c3298207282a189c33e863f0f85052e78689cf006e0d3c2f082a11b3605265dc918c828b273432794148283031c01a810b0282052423682a104d21b343048691067e140c0a5834f20ae05140e180132626492a0a5c0c7006a05040a1814908da0a841348609040e18340f189cf006f0b044c7805d006e24320a4d5c526864d441504143818e27840144141806a031c0a0846d025657149a8829c828300d4103810b018e124415082a5041a04c40fb8269131e272c304860d0ca60cfc33e91730a06145c04289cf082e014420294d50f2e1e6454d413396fa2dbc07a8b888253344469b80f51955046631580212b89042e085811d0042047454b95c48217047401080c700620a84004811d0b9a042c304862b1e1a09a2085c0c700620a84004811d0b9a177c1a085031f4a209c0c6402989220a74018802882031cfc4dd40e58c9e3a3444c40cd825204cc24840b3852202ca063c11d0067008401940c18616272a05fc3a3137902f681789bc81733c8c3208612816f07c400d40af83ee272a042c0851395024e0f88002810b263c4e789cd0ca2505203dc28d011607c203cc3a1137901c607489ca80d70ce40eb84ab02310196042810b069a0d2c736404b8582080424840458042047201bc24f015d008601095db0042012c01b807b12a500de01085d3006e259c7b791730f0a220434b862f00f61bf201bc04b035600842e9804500ca11d4a9b91150c56081c225855d0ee20ee401b849105f201ac0fb4065808a012c0d580270042007405f807b00e2027403c860908961ae4344806b0126396c032409383e637a203cc02100f601c404e801d018201142e9804b24b61dc41dc95490d9d01c631281e880d712c406340458096011414381e8808b012c0d580270ba61b44010801d0f2a115403582c100f607dc23a953723ea229c7a082e705c60a2c2d685a7089611341a4855d0c261c04382898f00f20a340808045002605049e1816f059a0b640668c6f060a36340e382e1103e180a035c04b00421bfa025c0210096024c04e879f00d602dc0b190ed1f7d) (ReplayFast.packedGroup 6 0xf3c02581010032019401c80db013228a42538394803301144e1804102c62734080804b0aca16fc25393fd10e621dc410886f207201042f381f10086248c4e889bb017a1cfc0b5926d05023bf48b882db003104060208163139a1cf408081410b7e248c4dd816b253d040602583cf008601042f381f1015e00e402294ab0729012e02085e703e2010c080804a81330d8c056404b938a01042f381f102c627341e7804301c6023c06f83d30132126c355804b0b4227440b289cf01421c443b88601285a160c55941659116522a0b1c0410bce0576013946c828301144e1410180ca038c4e240b18bce009c4e7832510e6401c4dd900113a1010616789c9008202c40a689d0816302c44e64025804a0b3a058c2cf139201044e882cf1392010c08f89cf0282079c0f0804102ba05fc0588923008a270c0a089c702c604049d741638bba022c1ea89ba82bb011408f89cf003e25fc48f8981131a17640bf814d12f202c44e6873f13064ebc04583d482870ab40a1407783024db49a7831700ed056e045831482b321644de40c98da20322016c6d1005901ae03589ca829f1b4433e40498da20122081c1031395052e368839682931b4462e41458da20c9a043c0871395029e36880a682870f444e54141857e272a013c0271395009601289ca825f1b4409741338da20f2a06fc0df139504c61a4834682571b440c4412986920dc2020c041139503de07b89ca823f44dc4de411986920572086c9ef1379042e8b489ca81f71b447b440f98da2162207ac6d10d1903ce3688b3881db0d241a240e98da219ea073d39f1379039699f89bc81c3254c4e540dd8da23eb206cc6d11ebd0336368890a81871b4480a40b98e9e26f2058c32d139502b631d89bc814b239c4de40a19e1a26f204cd1951395022671d89bc810b46c44de4083a1fe26f2032d0a11379018e3c389bc80b31bb44e540518d7e272a025c6bd1395011e78189bc807f0d240f24039873e26f201bc0b703e2020c4c74035a6de26f2015c9c909662712011c28d00fe0c4a010c08b0625005612e89bc80230fec070849a8017189c04e4007804208ec0118307058a0c240058011000e0054873811c802b03a407e89cb058e02b42f981ed002a00ac01a87a31f4a0d14023831b007100d60d489cb139e0fc4773402b8ec214d40c540158bbe1b2c35891d3029a14d407d8347002a155c03180b90f723cbc0d682f100c900560bb81cb03920bc401f829500c9002679089bc800f00ac4e78023004203a42d885050a0603f416380ad06120c1c0638035029a2aec35883e900b21cbc0038009002a0a8453f836d01d644840258aaf021a07ba01ac1a90d963072015c5af0b3e1e8a008c0210046050c07e400b8042008c07489cb01fa177c18482c5060e08ec063800b131e0ad416a802b04e9002e0118021015a177c1628307018e0cec197800b006a066479294bd2a6a15846cd400b81fa0b1c07480ad0bbe0b14183823b16324d343e88051034a002c3158689278e1c1439a873103b6018c3208036801717cc2ef87e725424f1c38582ed05d60044005934308ee0a82028c19504764bd48738733030900de0d48d3a8047008c01b898f02860b0402880ff13920b3c04284a30aca4bac43b886f03320cbc4dd873f21fa51e484b8711139e148c4e3408593920cbc04289cb1aa203fa042c37d068e3f34029d48f12ed01461678023018e00841838309006e050c028805313920e3c162823b0946248c8a9887720720214044834713763c0c6f283870aaa48944e89025054207f4171899281133feca3940859392248c2b3896912ee178ca4790c3029e1b1c0588503036d01567fd89bc80a7263c11b838f1b4631446e9825b1b1d01464e4837d0046050c15284a3059e0eec491404b96f22dac07a8b82808f3b0476286d31d8500de0108309060e031c0c080c7004208ec18382c5061200da015c02b17de2f0c1178b64806f087420b802b182623cc5b74023808e008418383090046031c01b898f1552030c47e40478042011c01b802300420b74162823b07c2084c07c8214808f00dc18482c5060e08ec0638503131e105c015403780420b5c0768309060e031c1068257053a448413f402b969a5082011c0c701990086063800d019a003408580c7071e07cc2f28023004200ac19f81430c4e011c1608037131e2a5c4e681810b020ccc47c4047867e0cd4313860907720b541a7846d0542119423581f30bca0e3c023931327c2141c8c68ebc808f272c19d89cd0c9e04a2015c0c7008e278423580310012001c011810b001a0e3c0f981710bca128c1e1802b13960b5419d89cd010a193c04c402ba0ee24dc01b80eb139a04cc2c0802a808f00c400380210046042c06380491f520d04303804b01110086011810b001a0e3c0f981710bca031c28185750042001c01883db009200ae49b802b02c23f0496e832f011100ae160898f01123f040c040218046042c006838f03e605c40a1802100920e74ae281450de20b041fd860701ce03645b480548043050c011800d0216031c236846b08ca0f641508503071e07cc0b8802b008e00840c540478bca0d548c4402b871e15d428181f302e2179405081c5031a16e412f918d16c21e34a568fc12536099c0098051058206044c74023821600340cf838e801b031c01189cd00a6)))) (q (q (ReplayFast.packedGroup 6 0x14c03e4047939255b43c0811900f9002603789c9003237a402480e1011e0dcc00380e7014e2734023800903aa04c403e4047939200641b98de90092001c070808f00de039c05389cd25d621fc419805b06fa03b4128824f008e150c0c840a7836a042412780a681cf00d46e240c980920dcc0708007011e0672037c98f01a6006a022c08f00010026037838f01c20564249800880070324001402d805a000a014c04500510236046800281cb053c0014049808a012400140c5818a000a070c003008a052a06fc139000503765a480028003011400040db8292000a06cc1450005035602283a881a7041c00140a7808a029c00140d1808a051a066c04513b1032e022812f000500ae015800281870bd400140c18266000a05ec003008a1962058c12b000502be4d98002815b215c00140ab8a22000a054c385000502962f480028147011407d8002814303e4001409f81ea000a04dc0f3000502665398002812f55ec001408781d2000a042d4c9000501f66a8800280e72b1c00140719c96000a035c0dd000501a606c800280cf033400140638186000a030cc370005016e1db800280b3429c00140578b1a000a028c80f0005013e3fc8002809b394c001404ba062000a01fc045231d00f69818002807319440014035856e000a017c2b30005009e34c8002804b12ec001401f897e000a00cc4cb000500563298002801b193c001400b8dd2000a002d04104e24922001c2cf001a272400189cf06ce047a001c045001a272400589d1000600540ee8923000a03dc2e4808700b615ac2b789c3003e27142558443032626ec00c80cf06d6019200cc00500b653dc0c38850802b01144e18005001a272400f89c50956002c4e8896912ee1f449a68d2f1a6a00fc038811f0a6e273a001c0451386001405592f50006001c4e392bb00e1003e022829d005e0a7a006c5e7001a05744e6400d800a00344568f0927320502006c00f008a001400689c309824fc438890730e32271c01c89ce801f1594005923313a100364e8800b859e0d9c0058005006a02f405680bf01ce0294042801500a203ac00793b2801725dc021817f13760114021817f00160b3c029800503e6000c05580071bc62eec5db94a102da27240df89c50182042c2b189cd001a4e644e1400d8e7e21cc43b886f0806436a005c043029a1d840bf89cd139e47f40228005003e4d343e8810500d6034c1af8d3501a201c2002c2cf28da0114002800b003202bc08180270f3e05441a881251696098c0708093013209548208b56800b0b3c1b380050032032a005c019015e002c006809f00cd003600580af079e098a005c2cf06e6001400c80af004a006c4c7800d007a031c0058160807b009400c8de2801b02bc00c8de3008a0034313813f01765712005c019015e0034063800b027a04fc8f780510252025c026805501e100961e18019004a37a401e827b00b237da01ec019015e006c4c783c3000a1ea462d827b015e006400d8df51b8a08fc6d7803d032d009600c84a30005002e022800b0135001600280251391010696d8041039e00462da8010800b011400289c280834b6c0514005800a084400c8de909720102002c005138901061e78019000500161678019015e013c02580cf008204ec09a83cf00ae20b443b9039000a248c00d898f00e601a4051816702fa3f1c05889cc800b012c06780af0032010409d83cf026a015c2b1882d10ee43bc20a83c9094e432c30d83ed088621cc4268483200e03bc0278005059d0106025804f094e110c2df82cf003202a402083cf105a0fb4439887501de2134803884509063c741e383c900c200164b489d1124625dc9ee8f7b000901862df84a701520064167804f0096033c02083cf105a21d44228f1d10ee40e4491804300aa02244dd80b102ce27347e3840f0501012e25380190096018a027c4a70b7e0064057804f019e012c1e7807f027e02a403085eb0a5615948a489cd109e050c422846080c3012c25385bf10e621d4426884522923c741f583c30045013e25384430b7e179c16780190132158c41683ed10e621d443b884d200e211443784830142118c02780db02e202241b589cf004e27349cd89d0809f02bc00c8099009e0b3c253882d10e621d442285bf01423c74221846300fa04941f6884d09061a141e483c70096158c0c180d500c227441c48fe920ce069c0024061815e006400d89cf003a1a8444887cb0fae207403082bb1899036e02285e7059e26341ac80db139a0dd439e87630e2648ca06dc2cf004e0ccc52d89ce8143006405780a900fb01f409a404f8ac6013a04cc019015e0f3c1d94063879e37a2027c82d10ee43bc439884d0972012c8f880cf0d5604f456e809c806f01fc01b404b873245b2020c4a71bd100e62e880a080330b3c00c81d900720dfc0258163139a01048b789cf0086018c9c486010e223e644e3404b93a200e600c81d90082058c4e6804312ee3bec0bf89ba803301144e180390082179c0f88019008620b4439884d009645b48f880cf0d5603944e8404b8082179c01c81f113a2271407180de807301040b189cd0072006439e81410972013c4168877207221cc410873d124626eca65816b070e0bea01cc0450032010c02085e703e2019406780e3138620b4439884d22da271200cc045008601042f381f1015e) (ReplayFast.packedGroup 6 0x47400c85cd0762079c49140458ec20472020c381000100fe1df8c5280770bbc167403786f60b3a019c409028100c60618140805f02a4167402d94d20502014c5ef028100960a08085059d008e77d82ce804301c40a0401f80b20b3a00ec057059d006e0288140802f013c1674015809a0502009c04b028100462218140801f00bc167400b870e0b3a004c025028100161c182ce80070e241674001859e000c1df89cf0016003c00481e103b2004400090c7000900061df8011001e00240ec81e10016273c00080c725de00160a089c9138e1b1c44f4001800a003c000809d09220a7409080a102c100161df800b000a273c00a809f002500560a0801100160094125876f1c6e0bfc76e4011877e05040058025000a273c4e6800d1daa410401b400f8282014c005c3bf139e001424083a6801300244bb40058012038c4bb40018002038c08d800f001202f46f44001877e0b3c1b9820d131e273c005812d0022023c00283d3074e16d400a848f0002031c03b807a802b09cc0358f5280230efc16781410016049c0968373041a263c4e7800908fa009400a8011002e410401640179a123284699803b002e024406b4011877e05041678373041a263c00a80250016049c09689cf0bc211f4036849f0a7e154c2a88f9d002600447694013893a01f43128f528023050400a8025194234cc229803b0526031c04a8a4c80170504007801f0015003e004804712ed002e0a0800b026e00244c2804100a601d2005c3bf059e05041b9820d131e0a944e781230176003c03780110b7e002c05280130d56446c726400b854a023c00283d3051a1aac0054013828200242df8015014a20b43558877093e4b6487783eb223a20044c14011801200444c2400f877e263c4e7800900b600444c2891f034617341d880d9001d00461678373017602d46b6801300224b4a007c141004a005400e400982820b3c004801906e608344c7800f004a005400d8ed4803b017c650401b877e0b3c007801900120dcc10689cf0036410403e401b8282003c00c8009004a046c6f4400f877e006400489cf011e003c0da800104d609c4002811702220e9400d80290b4216cc3b787a080370b3c1df89cf00660dcc03390c70d8200fc7ec8184800b0efc4e7808f036a00041d385a10009003e1df82cf001e023c00c800906e608344e781b9139a007403d801b000100760658de88037023c0048019025a046c0318068801f0efc0224009859e0efc00c8021003a0dcc4e780bb009200c400d85cd011600241d88121021e003c139808680370efc00e80490062023c4c789cf004200640dc80b7051a008c00d80010c4e043c034c06907a501261df8141059e00744c7802f003200841b980bb139e06e49ce80b701321604047807f0046000406a862704e2076a00ec141077e0124012801d004200644e781a3139a37a40f3808113a20b3c4e6800d07121cf4aac892281030504062915680930efc00e80458116144c4e7401d877e008400c81b90136023c4e78081003a02ec049828d0046011402480b30c4e076a04dc1b90146024a010c021092102660128e9c806f09cc06d4021877e008401989ce8043050400c81b90042014c01b406f8b9a520201bc3bf139e00dc09f4021877e0504167806f0032273c0539385273a079c4e6802100a224c41b39099147e05fc1474031931e036404c4021811e008401881150102026c1e940a7803206e40f880a7011e008a053c141037207c401280a301623a72051c141004a0cec19789cd001a272434389ba813305041678025005e005474b407d84e60392037c1b900de0eb4037801903ce29aa037c3bf0282273c00c81b9027e37a40128037806e022c89e406d8a8a48b202ec0ad0281016e0a0801f803e37a2029c0251bd1002e0a0801f0b7e27341df954d139e21e4000889b0c9a002a024c28d08de0c640038190808f038c02385b50702161408940478702038ca348112808b0a3406a40358efe0262018c08f058e056a014c2d7054d006600182ce801f0b1c068400981160b1c0224003a8da0d9c08f803513920064001898f0012273401c800e801300241c7819f0052000c00481f30bca0e3c4e48019006a00c407080490192023c3b7876b03324f1c5cd8301184100c62f281710062263c02e804703321dbc76e83011af5011e4c7848f0632031c2a281eb10560ccca19403181a6320a001c003005300241c78581139a0a3400689c9003200d4007c07d06fa009a001c009071e03fc4e48019001e00241c781f302e200d403e837d004e1934006806d08de0c642478551011e07ac06380470052000ca9980311151011e3e080dd0181009e9758879113621dc43785650156002c3b1875d0d561cec39e87110f821e7c051400f86e6001c004838f00920a34070808f08de0644128804901c2023c00481f306e6001c1c7828d08de064432680351392006419d89cd25d621e444d800b0d56562443b886f050a089c0078367021a1d7401387110171009e4e48035003219344e6856501564bac43b886f21b6033401389cf0b7e01f4942837d0d164b22004c9c900320dcc01a8de901c20124003808f00120a34037846f065e0644128824b02a50026004806f139200646f4804901c2023c1b98007006a371405389cd008e25a403e40479392014c023817e80a7)) (q (ReplayFast.packedGroup 4 0x4e7400392ef003a005441d87ef00e656b44c7833113b9002e00589d0801f00640208000801701140004005800204743b089d10016006400081e1007e011c0ab800500aa26ec01289c4800b001401a400b8002173408e4001939200240088001001e26ec00587431b9d004600989d0801f010c00780651392004c00c80e301ba005a007c01103e2004c007803712ed003e00882210032003c6e2820d0451003e0078331131d005e03289c5019e00a2000c4a3000200aa009c013008605fa009c011051e047400890c702be447c02180bf03e20b2a008c1830013248c004804312ee00640ec81710112020c07180dd007a37da004c0090022248c4e4802b00262734011803b13760cbc4c780b10072005c03c80268027004c02e8873037227441bf80dd0379004e08e911f06fa017443f8833003e006a008c0091246088408e8001000e004401d89cd25de27244e3801300370cec4c74013805e0ccc4dd4011823a00444e691eb0d821b0c3bd4011823a006400082d7263e006c4e34009803200442bd80410011004602480450032012c1c0800903ce00fc4e2809713a1002608e8049001201140dc893b015e24bc008802100260234492884f139a073478f80331261012e08e8009008a00642e680010bf24e740f389cd127624bc00880de8093) (q (ReplayFast.packedGroup 2 0x400285128007000c000801901f90016001808b0001000e00780050012002c003800d0e7a4f34451886f00c22604001903e800f08840078009000a047400089cd273a001c9778011130626040aa8030802308840078009023a00044e6939d000e4bbc008802d145500461108001023a00240058003139a) (ReplayFast.packedGroup 0 0x3023a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31250 : (runProg 6 (evenMask 217) (s31250,get4 s31250 0) p31250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h64 h78 h87 h90 h92 h118 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u26 := (R (R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87) u90 90)
  have good : Claims4 f s31250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R (R Z5150 u14 14) u78 78),Z922,Z922⟩,⟨Z1837,Z6526,Z1837,Z1837⟩,⟨(R u49 Z2490 49),Z7406,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨Z1107,Z5276,Z1107,Z1107⟩,⟨Z2015,Z6821,Z2015,Z2015⟩,⟨Z2679,(R (R (R Z7629 u64 64) u118 118) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z365,(R (R Z4815 u23 23) u87 87),Z365,Z365⟩,⟨(R u30 (R u26 Z1326 26) 30),Z5653,(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7012 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2893⟩,⟨⟨Z559,(R (R Z5066 u14 14) u78 78),Z559,Z559⟩,⟨Z1575,Z6112,Z1575,Z1575⟩,⟨(R u107 Z2278 107),(R (R (R Z7289 u64 64) u118 118) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R (R Z5167 u14 14) u78 78),Z992,Z992⟩,⟨Z1867,(R (R Z6710 u64 64) u128 128),Z1867,Z1867⟩,⟨(R u49 Z2529 49),(R Z7440 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1146 u94 94) u118 118),Z5391,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2048,Z6869,Z2048,Z2048⟩,⟨Z2756,Z7679,Z2756,Z2756⟩⟩,⟨⟨Z390,(R (R Z4905 u14 14) u78 78),Z390,Z390⟩,⟨Z1397,Z5708,Z1397,Z1397⟩,⟨Z2203,(R (R Z7064 u16 16) u118 118),Z2203,Z2203⟩,Z2973⟩,⟨⟨(R u92 Z610 92),(R (R Z5084 u14 14) u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1611,(R Z6236 u16 16),Z1611,Z1611⟩,⟨(R u109 Z2315 109),(R Z7309 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,(R (R Z5183 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1889,Z6757,Z1889,Z1889⟩,⟨(R u113 Z2612 113),(R Z7483 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1240,(R (R Z5533 u23 23) u87 87),Z1240,Z1240⟩,⟨Z2064,(R Z6917 u16 16),Z2064,Z2064⟩,⟨Z2827,(R (R Z7811 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z406,Z4936,Z406,Z406⟩,⟨(R u92 (R Z1462 u90 90) 92),Z5786,(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,⟨(R u107 Z2229 107),(R Z7176 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6298,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u45 Z2332 45),(R Z7340 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z162,Z3713,Z162,Z162⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5230 u23 23) u87 87),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1965,Z6781,Z1965,Z1965⟩,⟨Z2663,(R (R (R Z7563 u64 64) u118 118) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z333,(R (R Z4760 u14 14) u78 78),Z333,Z333⟩,⟨(R Z1280 u17 17),(R (R Z5560 u23 23) u87 87),(R Z1280 u17 17),(R Z1280 u17 17)⟩,⟨Z2085,(R (R Z6958 u64 64) u128 128),Z2085,Z2085⟩,⟨Z2853,(R (R (R Z7845 u64 64) u118 118) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R Z509 u90 90),Z5013,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1515 u94 94),Z5972,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2246 43),Z7232,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3076 u28 28)⟩,⟨⟨Z812,(R (R Z5134 u14 14) u78 78),Z812,Z812⟩,⟨(R Z1778 u97 97),(R Z6434 u118 118),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7379 u16 16) u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z933 u81 81) u90 90),(R (R Z5155 u14 14) u78 78),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1847,Z6646,Z1847,Z1847⟩,⟨(R u113 Z2507 113),Z7411,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3799,Z190,Z190⟩,⟨Z1111,(R (R Z5328 u23 23) u87 87),Z1111,Z1111⟩,⟨Z2021,(R (R Z6828 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u49 Z2694 49),Z7660,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4823 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1383 u28 28),Z5663,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2155,Z7022,Z2155,Z2155⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z587 u16 16),(R (R Z5070 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R (R Z6166 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u45 Z2299 45),(R Z7294 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3603,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R Z5171 u14 14) u78 78),Z999,Z999⟩,⟨Z1875,(R Z6715 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2552 113),(R Z7464 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1213,Z5477,Z1213,Z1213⟩,⟨Z2052,Z6876,Z2052,Z2052⟩,⟨Z2760,(R (R (R Z7684 u64 64) u118 118) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z394,(R (R Z4911 u14 14) u78 78),Z394,Z394⟩,⟨(R u92 Z1444 92),Z5730,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2211 43),(R Z7078 u118 118),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2984⟩,⟨⟨(R u45 Z633 45),(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1620 u87 87),(R Z6252 u16 16),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2320 109),(R Z7315 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1029 92),(R (R Z5187 u14 14) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 Z1918 109),(R Z6765 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3886,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1244,(R (R Z5540 u23 23) u87 87),Z1244,Z1244⟩,⟨Z2068,(R Z6921 u16 16),Z2068,Z2068⟩,⟨(R Z2836 u87 87),(R (R Z7822 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4950,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1466,Z5797,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R (R Z7184 u16 16) u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z755,(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),Z755,Z755⟩,⟨Z1744,Z6320,Z1744,Z1744⟩,⟨(R u109 Z2356 109),(R Z7348 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3325⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,⟨(R (R Z1094 u81 81) u87 87),Z5247,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1976,Z6790,Z1976,Z1976⟩,⟨Z2667,(R (R Z7577 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4764 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5569 u23 23) u87 87),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2089,Z6965,Z2089,Z2089⟩,⟨(R Z2865 u64 64),(R (R (R Z7851 u64 64) u118 118) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z5026,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1521 30),Z6012,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2250 43),(R Z7244 u118 118),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u92 Z3082 92)⟩,⟨⟨Z822,(R (R Z5138 u14 14) u78 78),Z822,Z822⟩,⟨(R Z1782 u97 97),Z6466,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R Z2456 u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R Z5159 u14 14) u78 78),Z970,Z970⟩,⟨Z1856,Z6682,Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1115 30),(R (R Z5338 u23 23) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2029,Z6858,Z2029,Z2029⟩,⟨(R u113 Z2725 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z382,Z4873,Z382,Z382⟩,⟨(R u92 Z1388 92),Z5671,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,(R (R Z7030 u64 64) u128 128),Z2178,Z2178⟩,Z2946⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5076 u14 14) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1591,Z6186,Z1591,Z1591⟩,⟨(R u45 Z2307 45),(R Z7300 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R (R Z5175 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1880,Z6724,Z1880,Z1880⟩,⟨(R Z2574 u118 118),Z7474,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z272 u14 14),Z3866,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1218,(R (R Z5522 u23 23) u87 87),Z1218,Z1218⟩,⟨Z2056,(R Z6885 u16 16),Z2056,Z2056⟩,⟨Z2801,Z7707,Z2801,Z2801⟩⟩,⟨⟨Z398,(R (R Z4915 u14 14) u78 78),Z398,Z398⟩,⟨(R u92 Z1448 92),Z5755,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2216 43),(R (R Z7157 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u109 Z660 109),(R (R Z5094 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1624 u87 87),(R (R Z6278 u16 16) u118 118),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2324 109),(R Z7320 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1033 92),(R (R Z5191 u14 14) u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z1931 109),(R Z6771 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2646,Z7514,Z2646,Z2646⟩⟩,⟨⟨Z309,Z4748,Z309,Z309⟩,⟨(R Z1248 u87 87),(R (R Z5545 u23 23) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2077,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2077,Z2077⟩,⟨Z2840,(R Z7833 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z463,(R (R Z4972 u23 23) u87 87),Z463,Z463⟩,⟨Z1477,Z5818,Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z7190,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z773,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),Z773,Z773⟩,⟨Z1769,Z6342,Z1769,Z1769⟩,⟨(R u109 Z2361 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3339⟩⟩,⟨⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1099,Z5257,Z1099,Z1099⟩,⟨Z1987,Z6798,Z1987,Z1987⟩,⟨Z2671,Z7607,Z2671,Z2671⟩⟩,⟨⟨(R Z352 u87 87),Z4790,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1306 u81 81),(R (R Z5576 u23 23) u87 87),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2093,Z6975,Z2093,Z2093⟩,Z2876⟩,⟨⟨(R u107 Z545 107),Z5048,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1528 30),(R (R Z6028 u64 64) u128 128),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u107 Z2270 107),(R (R Z7271 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u92 Z3094 92)⟩,⟨⟨(R Z826 u78 78),(R (R Z5142 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u43 Z1793 43),Z6476,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u81 81),(R (R Z5163 u14 14) u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1862,(R (R (R Z6698 u64 64) u118 118) u128 128),Z1862,Z1862⟩,⟨(R u49 Z2524 49),(R Z7430 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1133,Z5380,Z1133,Z1133⟩,⟨Z2043,Z6863,Z2043,Z2043⟩,⟨Z2748,(R Z7674 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z386,Z4899,Z386,Z386⟩,⟨(R u92 Z1392 92),Z5690,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2197,(R Z7037 u16 16),Z2197,Z2197⟩,(R u26 Z2959 26)⟩,⟨⟨(R u92 Z603 92),(R (R Z5080 u14 14) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1604,(R (R Z6229 u64 64) u128 128),Z1604,Z1604⟩,⟨(R u45 Z2311 45),(R Z7304 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u30 Z3177 30)⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z1021,(R (R Z5179 u14 14) u78 78),Z1021,Z1021⟩,⟨Z1885,Z6736,Z1885,Z1885⟩,⟨(R u113 Z2602 113),(R Z7479 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨(R Z1223 u23 23),(R (R Z5529 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2060,Z6905,Z2060,Z2060⟩,⟨Z2816,(R (R Z7726 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z402,(R (R Z4919 u14 14) u78 78),Z402,Z402⟩,⟨(R u92 Z1458 92),Z5774,(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u43 Z2225 43),(R (R (R Z7169 u64 64) u118 118) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2998 u90 90)⟩,⟨⟨Z724,(R (R Z5099 u14 14) u78 78),Z724,Z724⟩,⟨(R u92 Z1656 92),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 Z2328 109),(R Z7335 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3255⟩⟩,⟨⟨⟨Z158,Z3707,Z158,Z158⟩,⟨Z1042,Z5202,Z1042,Z1042⟩,⟨Z1956,(R Z6777 u16 16),Z1956,Z1956⟩,⟨Z2651,Z7552,Z2651,Z2651⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4756 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1252 u87 87),(R (R Z5551 u23 23) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2081,Z6944,Z2081,Z2081⟩,⟨Z2846,(R (R (R Z7839 u64 64) u118 118) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z500,Z5000,Z500,Z500⟩,⟨Z1509,Z5843,Z1509,Z1509⟩,⟨Z2242,Z7210,Z2242,Z2242⟩,Z3052⟩,⟨⟨Z808,(R (R Z5130 u14 14) u78 78),Z808,Z808⟩,⟨Z1774,Z6384,Z1774,Z1774⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7375 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3357⟩⟩,⟨⟨⟨Z182,Z3761,Z182,Z182⟩,⟨(R u30 Z1103 30),Z5269,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z1994 u118 118),Z6810,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2675,Z7613,Z2675,Z2675⟩⟩,⟨⟨Z357,Z4796,Z357,Z357⟩,⟨(R u26 Z1315 26),(R (R Z5581 u23 23) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2097,Z6980,Z2097,Z2097⟩,(R Z2889 u118 118)⟩,⟨⟨(R u107 Z554 107),(R (R Z5061 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 (R u26 Z1537 26) 30),(R Z6086 u118 118),(R u30 (R u26 Z1537 26) 30),(R u30 (R u26 Z1537 26) 30)⟩,⟨(R u107 Z2274 107),Z7281,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z883,(R (R Z5146 u14 14) u78 78),Z883,Z883⟩,⟨(R u107 Z1827 107),(R (R Z6490 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2483,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2483,Z2483⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z5151 u14 14) u78 78),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1840,(R (R Z6532 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u49 Z2491 49),(R Z7407 u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3767,Z187,Z187⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨Z2017,Z6823,Z2017,Z2017⟩,⟨Z2680,Z7635,Z2680,Z2680⟩⟩,⟨⟨Z366,(R (R Z4816 u23 23) u87 87),Z366,Z366⟩,⟨(R u26 Z1327 26),Z5656,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z565,(R (R Z5067 u14 14) u78 78),Z565,Z565⟩,⟨Z1576,(R Z6154 u118 118),Z1576,Z1576⟩,⟨Z2294,(R (R Z7291 u64 64) u128 128),Z2294,Z2294⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R (R Z5168 u14 14) u78 78),Z993,Z993⟩,⟨Z1869,(R (R Z6712 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z7442,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1147 u94 94) u118 118),Z5404,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z2049,(R (R Z6873 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2757,(R (R Z7681 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z391,(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87),Z391,Z391⟩,⟨Z1398,Z5716,Z1398,Z1398⟩,⟨Z2204,(R Z7066 u16 16),Z2204,Z2204⟩,Z2975⟩,⟨⟨(R u92 Z611 92),(R (R Z5085 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1614,(R Z6246 u16 16),Z1614,Z1614⟩,⟨(R u109 Z2316 109),(R Z7312 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R (R Z3208 u94 94) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1026 92),(R (R Z5184 u14 14) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u45 Z1892 45),(R Z6760 u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),(R Z7484 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1241,(R (R Z5536 u23 23) u87 87),Z1241,Z1241⟩,⟨Z2065,(R Z6918 u16 16),Z2065,Z2065⟩,⟨Z2830,(R (R (R Z7814 u64 64) u118 118) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4938 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5789,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u107 Z2230 107),(R Z7177 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z750,(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),Z750,Z750⟩,⟨Z1731,Z6302,Z1731,Z1731⟩,⟨(R u45 Z2334 45),(R Z7341 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩⟩,⟨⟨⟨Z164,Z3715,Z164,Z164⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5232 u23 23) u87 87),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1967,Z6785,Z1967,Z1967⟩,⟨Z2664,(R (R Z7566 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z335,(R (R Z4761 u14 14) u78 78),Z335,Z335⟩,⟨Z1292,(R (R Z5561 u23 23) u87 87),Z1292,Z1292⟩,⟨Z2086,Z6959,Z2086,Z2086⟩,⟨Z2856,(R (R Z7847 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5016,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1516 u94 94),Z5976,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2247 43),(R Z7234 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z813,(R (R Z5135 u14 14) u78 78),Z813,Z813⟩,⟨(R Z1779 u97 97),(R (R Z6446 u64 64) u128 128),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z934 u81 81) u90 90),(R (R Z5156 u14 14) u78 78),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1849,(R (R Z6650 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z7412,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z191,Z3800,Z191,Z191⟩,⟨(R u30 Z1112 30),(R (R Z5329 u23 23) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2025,Z6831,Z2025,Z2025⟩,⟨(R u113 Z2718 113),Z7662,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4824 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1384 u28 28),Z5665,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2175,(R Z7023 u118 118),Z2175,Z2175⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5071 u14 14) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1584,(R Z6170 u16 16),Z1584,Z1584⟩,⟨(R u45 Z2300 45),(R Z7295 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R (R Z5172 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1876,Z6717,Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3862,Z263,Z263⟩,⟨Z1214,Z5478,Z1214,Z1214⟩,⟨Z2053,(R (R Z6877 u64 64) u128 128),Z2053,Z2053⟩,⟨Z2787,(R (R Z7686 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z395,(R (R Z4912 u14 14) u78 78),Z395,Z395⟩,⟨(R u92 Z1445 92),Z5738,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2212 43),(R Z7103 u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2986⟩,⟨⟨(R u45 Z634 45),(R (R Z5090 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1621,(R Z6262 u16 16),Z1621,Z1621⟩,⟨(R u109 Z2321 109),(R (R Z7316 u16 16) u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1030 92),(R (R Z5188 u14 14) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1924 109),(R Z6766 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,Z7490,Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4733 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1245,(R (R Z5541 u23 23) u87 87),Z1245,Z1245⟩,⟨Z2069,(R Z6926 u16 16),Z2069,Z2069⟩,⟨(R Z2837 u87 87),(R Z7823 u118 118),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4967 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1467 30),Z5798,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2235 107),(R Z7185 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z756,(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),Z756,Z756⟩,⟨(R Z1754 u33 33),Z6332,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u109 Z2357 109),(R (R Z7349 u16 16) u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3328⟩⟩,⟨⟨⟨Z175,Z3724,Z175,Z175⟩,⟨Z1095,Z5248,Z1095,Z1095⟩,⟨Z1980,(R (R Z6792 u64 64) u128 128),Z1980,Z1980⟩,⟨Z2668,(R Z7584 u118 118),Z2668,Z2668⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4765 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5570 u23 23) u87 87),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2090,Z6966,Z2090,Z2090⟩,⟨(R Z2866 u64 64),(R (R Z7852 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z5034,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1523 30),(R Z6014 u118 118),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u43 Z2251 43),Z7246,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u92 Z3087 92)⟩,⟨⟨Z823,(R (R Z5139 u14 14) u78 78),Z823,Z823⟩,⟨Z1784,Z6470,Z1784,Z1784⟩,⟨(R Z2457 u16 16),(R (R Z7388 u16 16) u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3517,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5160 u14 14) u78 78),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1858,(R (R Z6686 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7426,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1122,Z5362,Z1122,Z1122⟩,⟨Z2032,(R Z6859 u118 118),Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z7669 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,Z4874,Z383,Z383⟩,⟨(R u92 Z1389 92),Z5678,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2179,(R Z7032 u118 118),Z2179,Z2179⟩,(R u26 Z2950 26)⟩,⟨⟨(R u92 Z594 92),(R (R Z5077 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1599,Z6190,Z1599,Z1599⟩,⟨(R u45 Z2308 45),(R Z7301 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R (R Z5176 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1881,Z6726,Z1881,Z1881⟩,⟨(R u49 Z2576 49),(R Z7475 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3868,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1219,(R (R Z5526 u23 23) u87 87),Z1219,Z1219⟩,⟨Z2057,Z6889,Z2057,Z2057⟩,⟨Z2804,(R Z7708 u118 118),Z2804,Z2804⟩⟩,⟨⟨Z399,(R (R Z4916 u14 14) u78 78),Z399,Z399⟩,⟨(R u92 Z1449 92),Z5759,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2222 43),Z7158,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u109 Z663 109),(R (R Z5096 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1625,(R (R Z6280 u16 16) u118 118),Z1625,Z1625⟩,⟨(R u109 Z2325 109),(R (R Z7328 u16 16) u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1034,(R (R Z5192 u14 14) u78 78),Z1034,Z1034⟩,⟨(R Z1939 u97 97),(R Z6772 u16 16),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2647,Z7517,Z2647,Z2647⟩⟩,⟨⟨Z315,(R (R Z4751 u14 14) u78 78),Z315,Z315⟩,⟨(R Z1249 u87 87),(R (R Z5547 u23 23) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2078,Z6933,Z2078,Z2078⟩,⟨Z2841,Z7834,Z2841,Z2841⟩⟩,⟨⟨Z474,(R (R Z4974 u23 23) u87 87),Z474,Z474⟩,⟨Z1503,Z5819,Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z7191,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z774,(R (R Z5127 u14 14) u78 78),Z774,Z774⟩,⟨Z1770,(R (R Z6346 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u109 Z2363 109),(R Z7372 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3351⟩⟩,⟨⟨⟨Z179,Z3758,Z179,Z179⟩,⟨(R u30 Z1100 30),Z5258,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z1990 u118 118),Z6801,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2672,(R Z7608 u118 118),Z2672,Z2672⟩⟩,⟨⟨Z353,Z4792,Z353,Z353⟩,⟨(R u30 (R u26 Z1312 26) 30),(R (R Z5577 u23 23) u87 87),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨Z2094,Z6976,Z2094,Z2094⟩,Z2885⟩,⟨⟨(R u107 Z547 107),Z5054,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 (R u26 Z1530 26) 30),Z6034,(R u30 (R u26 Z1530 26) 30),(R u30 (R u26 Z1530 26) 30)⟩,⟨(R u107 Z2271 107),Z7273,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u92 Z3098 92)⟩,⟨⟨(R Z827 u78 78),(R (R Z5143 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1815 107),(R Z6478 u118 118),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2476,(R (R Z7392 u16 16) u118 118),Z2476,Z2476⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5164 u14 14) u78 78),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1863,(R (R (R Z6700 u64 64) u118 118) u128 128),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z7432,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u94 94),Z5384,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2044,Z6864,Z2044,Z2044⟩,⟨Z2749,Z7675,Z2749,Z2749⟩⟩,⟨⟨Z387,Z4900,Z387,Z387⟩,⟨(R u92 Z1393 92),Z5691,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2199,(R Z7053 u16 16),Z2199,Z2199⟩,(R u26 Z2962 26)⟩,⟨⟨(R u92 Z605 92),(R (R Z5081 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1605,(R (R Z6230 u64 64) u128 128),Z1605,Z1605⟩,⟨(R u45 Z2312 45),(R Z7305 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1022,(R (R Z5180 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1886,(R Z6744 u118 118),Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z7480,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨(R Z1224 u23 23),(R (R Z5530 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2061,Z6909,Z2061,Z2061⟩,⟨Z2818,(R Z7727 u118 118),Z2818,Z2818⟩⟩,⟨⟨Z403,(R (R Z4920 u14 14) u78 78),Z403,Z403⟩,⟨(R u92 Z1459 92),Z5776,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2226 107),(R (R Z7171 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1657 92),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2329,(R Z7336 u16 16),Z2329,Z2329⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5223 u23 23) u87 87),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1959,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1959,Z1959⟩,⟨Z2659,Z7558,Z2659,Z2659⟩⟩,⟨⟨Z328,(R (R Z4757 u14 14) u78 78),Z328,Z328⟩,⟨Z1254,(R (R Z5554 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2082,(R (R Z6945 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2847,(R (R Z7841 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5007,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1510,Z5857,Z1510,Z1510⟩,⟨(R u43 Z2243 43),(R (R Z7214 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z809,(R (R Z5131 u14 14) u78 78),Z809,Z809⟩,⟨Z1775,(R Z6386 u118 118),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3359⟩⟩,⟨⟨⟨Z183,Z3762,Z183,Z183⟩,⟨(R u30 Z1104 30),Z5271,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z1995 u118 118),Z6811,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2676,(R Z7619 u118 118),Z2676,Z2676⟩⟩,⟨⟨Z359,Z4797,Z359,Z359⟩,⟨(R u26 Z1317 26),(R (R Z5582 u23 23) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2099,(R (R Z6981 u64 64) u128 128),Z2099,Z2099⟩,(R (R Z2890 u118 118) u128 128)⟩,⟨⟨(R u107 Z556 107),(R (R Z5062 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 (R Z1543 u14 14) 30),Z6094,(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,⟨(R u107 Z2275 107),(R (R Z7282 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u26 Z894 26),(R (R Z5147 u14 14) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1828 107),(R (R Z6492 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2484 u128 128),Z7399,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3488,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z931 u81 81) u90 90),(R (R Z5152 u14 14) u78 78),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1841,Z6612,Z1841,Z1841⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7408,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z188,Z3773,Z188,Z188⟩,⟨(R u30 Z1109 30),(R (R Z5313 u23 23) u87 87),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2018,Z6824,Z2018,Z2018⟩,⟨(R u49 Z2682 49),Z7637,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,(R (R Z4820 u23 23) u87 87),Z369,Z369⟩,⟨Z1360,Z5658,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7018 u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z567,(R (R Z5068 u14 14) u78 78),Z567,Z567⟩,⟨Z1578,(R Z6156 u118 118),Z1578,Z1578⟩,⟨(R u45 Z2297 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R (R Z5169 u14 14) u78 78),Z995,Z995⟩,⟨Z1870,Z6713,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z5412,Z1201,Z1201⟩,⟨Z2050,(R Z6874 u118 118),Z2050,Z2050⟩,⟨Z2758,(R Z7682 u118 118),Z2758,Z2758⟩⟩,⟨⟨Z392,(R (R Z4909 u14 14) u78 78),Z392,Z392⟩,⟨Z1403,Z5721,Z1403,Z1403⟩,⟨Z2205,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2205,Z2205⟩,Z2978⟩,⟨⟨Z613,(R (R Z5086 u14 14) u78 78),Z613,Z613⟩,⟨Z1617,(R Z6248 u16 16),Z1617,Z1617⟩,⟨(R u109 Z2317 109),(R Z7313 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3209 u94 94) u118 118)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,(R (R Z5185 u14 14) u78 78),Z1027,Z1027⟩,⟨(R u45 Z1898 45),(R (R Z6763 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2614 113),(R (R (R Z7485 u64 64) u118 118) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1242,(R (R Z5537 u23 23) u87 87),Z1242,Z1242⟩,⟨Z2066,(R Z6919 u16 16),Z2066,Z2066⟩,⟨Z2834,(R (R Z7816 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),Z4946,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1464 92),Z5791,(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u107 Z2232 107),(R Z7180 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z752,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),Z752,Z752⟩,⟨Z1742,Z6304,Z1742,Z1742⟩,⟨(R u45 Z2335 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3318⟩⟩,⟨⟨⟨Z165,Z3716,Z165,Z165⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5233 u23 23) u87 87),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1970,Z6788,Z1970,Z1970⟩,⟨Z2665,Z7573,Z2665,Z2665⟩⟩,⟨⟨Z341,(R (R Z4762 u14 14) u78 78),Z341,Z341⟩,⟨Z1293,(R (R Z5565 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2087,Z6960,Z2087,Z2087⟩,⟨Z2859,(R (R Z7848 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5019,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1517 u94 94),Z5982,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2248 43),(R (R Z7237 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z820,(R (R Z5136 u14 14) u78 78),Z820,Z820⟩,⟨(R Z1780 u97 97),Z6462,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7383 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z5157 u14 14) u78 78),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1850,(R Z6674 u118 118),Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z7417,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3810,Z192,Z192⟩,⟨(R u30 Z1113 30),(R (R Z5331 u23 23) u87 87),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2026,Z6834,Z2026,Z2026⟩,⟨(R u113 Z2719 113),(R Z7663 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,Z4866,Z380,Z380⟩,⟨(R Z1385 u28 28),Z5667,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,(R (R Z7026 u64 64) u128 128),Z2176,Z2176⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z589 u28 28),(R (R Z5072 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1585,(R Z6172 u16 16),Z1585,Z1585⟩,⟨(R u45 Z2301 45),(R Z7296 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,(R (R Z5173 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1877,Z6719,Z1877,Z1877⟩,⟨(R u113 Z2557 113),Z7469,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3863,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1215,Z5503,Z1215,Z1215⟩,⟨Z2054,(R (R (R Z6880 u64 64) u118 118) u128 128),Z2054,Z2054⟩,⟨Z2790,(R (R Z7687 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨Z396,(R (R Z4913 u14 14) u78 78),Z396,Z396⟩,⟨(R u92 Z1446 92),Z5739,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u43 Z2213 43),Z7112,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2989⟩,⟨⟨(R u109 Z657 109),(R (R Z5091 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1622 u87 87),(R Z6264 u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2322 109),(R Z7318 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,(R (R Z5189 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u109 Z1925 109),(R Z6767 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,Z7507,Z2628,Z2628⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4737 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1246,(R (R Z5542 u23 23) u87 87),Z1246,Z1246⟩,⟨Z2072,(R Z6927 u16 16),Z2072,Z2072⟩,⟨(R Z2838 u87 87),(R (R Z7826 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z455,(R (R Z4968 u23 23) u87 87),Z455,Z455⟩,⟨(R u30 Z1468 30),Z5807,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2236 107),(R Z7186 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z758,(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),Z758,Z758⟩,⟨(R Z1756 u33 33),(R Z6334 u118 118),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u109 Z2358 109),(R Z7350 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3335⟩⟩,⟨⟨⟨Z176,Z3733,Z176,Z176⟩,⟨Z1096,Z5251,Z1096,Z1096⟩,⟨Z1982,Z6794,Z1982,Z1982⟩,⟨Z2669,(R (R Z7587 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4766 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5572 u23 23) u87 87),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2091,(R Z6967 u118 118),Z2091,Z2091⟩,Z2872⟩,⟨⟨(R u43 Z531 43),Z5042,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 (R u26 Z1524 26) 30),Z6022,(R u30 (R u26 Z1524 26) 30),(R u30 (R u26 Z1524 26) 30)⟩,⟨(R u43 Z2252 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3092⟩,⟨⟨(R Z824 u78 78),(R (R Z5140 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1789 43),Z6472,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7389 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5161 u14 14) u78 78),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1859,(R (R Z6688 u64 64) u128 128),Z1859,Z1859⟩,⟨Z2522,Z7428,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1124,Z5364,Z1124,Z1124⟩,⟨Z2038,Z6860,Z2038,Z2038⟩,⟨(R Z2731 u118 118),(R (R Z7672 u64 64) u128 128),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z384,Z4891,Z384,Z384⟩,⟨(R u92 Z1390 92),Z5685,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2195,(R (R (R Z7033 u64 64) u118 118) u128 128),Z2195,Z2195⟩,Z2952⟩,⟨⟨(R u92 Z597 92),(R (R Z5078 u14 14) u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1601,Z6214,Z1601,Z1601⟩,⟨(R u45 Z2309 45),(R Z7302 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1017 92),(R (R Z5177 u14 14) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1882,(R (R Z6730 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z7476,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3874,Z276,Z276⟩,⟨Z1220,(R (R Z5527 u23 23) u87 87),Z1220,Z1220⟩,⟨Z2058,Z6895,Z2058,Z2058⟩,⟨(R Z2809 u23 23),(R (R Z7711 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z400,(R (R Z4917 u14 14) u78 78),Z400,Z400⟩,⟨(R u92 Z1456 92),Z5766,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2223 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u109 Z664 109),(R (R Z5097 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1627 30),(R Z6286 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2326 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3250⟩⟩,⟨⟨⟨Z139,Z3686,Z139,Z139⟩,⟨(R u92 Z1035 92),(R (R Z5194 u23 23) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1943,(R Z6774 u16 16),Z1943,Z1943⟩,⟨Z2648,Z7541,Z2648,Z2648⟩⟩,⟨⟨Z318,(R (R Z4752 u14 14) u78 78),Z318,Z318⟩,⟨(R Z1250 u87 87),(R (R Z5549 u23 23) u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2079,Z6934,Z2079,Z2079⟩,⟨Z2843,(R (R Z7836 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4976 u23 23) u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1506,Z5821,Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z7200,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z775,(R (R Z5128 u14 14) u78 78),Z775,Z775⟩,⟨Z1771,(R (R Z6348 u64 64) u128 128),Z1771,Z1771⟩,⟨(R Z2381 u78 78),(R (R Z7373 u16 16) u118 118),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3352⟩⟩,⟨⟨⟨Z180,Z3759,Z180,Z180⟩,⟨Z1101,Z5267,Z1101,Z1101⟩,⟨(R Z1992 u118 118),Z6803,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2673,(R (R Z7611 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z354,Z4793,Z354,Z354⟩,⟨(R u30 (R u26 Z1313 26) 30),(R (R Z5579 u23 23) u87 87),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨Z2095,Z6977,Z2095,Z2095⟩,(R (R Z2887 u118 118) u128 128)⟩,⟨⟨(R u107 Z548 107),(R (R Z5057 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 (R u26 Z1532 26) 30),(R Z6038 u16 16),(R u30 (R u26 Z1532 26) 30),(R u30 (R u26 Z1532 26) 30)⟩,⟨(R u107 Z2272 107),Z7276,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z828,(R (R Z5144 u14 14) u78 78),Z828,Z828⟩,⟨(R u107 Z1818 107),(R Z6480 u118 118),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2479,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),Z2479,Z2479⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3551,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z5165 u14 14) u78 78),Z989,Z989⟩,⟨Z1864,(R (R Z6706 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u49 Z2526 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1143 u94 94) u118 118),Z5387,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z2046,(R Z6865 u118 118),Z2046,Z2046⟩,⟨Z2750,(R (R Z7677 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z388,Z4901,Z388,Z388⟩,⟨(R u92 Z1394 92),Z5692,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2201,(R Z7056 u16 16),Z2201,Z2201⟩,Z2963⟩,⟨⟨(R u92 Z607 92),(R (R Z5082 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1608,(R (R Z6232 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u109 Z2313 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1023 92),(R (R Z5181 u14 14) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1887,(R (R Z6747 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z7481,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨Z1238,(R (R Z5531 u23 23) u87 87),Z1238,Z1238⟩,⟨Z2062,(R Z6913 u118 118),Z2062,Z2062⟩,⟨Z2819,(R (R Z7732 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z404,(R (R Z4923 u23 23) u87 87),Z404,Z404⟩,⟨(R u92 (R Z1460 u90 90) 92),Z5777,(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u107 Z2227 107),(R Z7173 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1659,Z1659⟩,⟨(R u45 Z2330 45),(R Z7338 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,⟨Z1076,(R (R Z5224 u23 23) u87 87),Z1076,Z1076⟩,⟨Z1962,Z6779,Z1962,Z1962⟩,⟨Z2661,Z7559,Z2661,Z2661⟩⟩,⟨⟨Z330,(R (R Z4758 u14 14) u78 78),Z330,Z330⟩,⟨(R u26 Z1255 26),(R (R Z5556 u23 23) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2083,Z6947,Z2083,Z2083⟩,⟨Z2850,(R (R Z7842 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R Z507 u78 78),Z5011,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1513 u94 94),Z5858,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2244 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z810,(R (R Z5132 u14 14) u78 78),Z810,Z810⟩,⟨Z1776,Z6394,Z1776,Z1776⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7377 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3372⟩⟩,⟨⟨⟨Z184,Z3763,Z184,Z184⟩,⟨Z1105,Z5274,Z1105,Z1105⟩,⟨Z1996,Z6813,Z1996,Z1996⟩,⟨Z2677,(R Z7623 u118 118),Z2677,Z2677⟩⟩,⟨⟨Z360,Z4798,Z360,Z360⟩,⟨(R u30 (R u26 Z1324 26) 30),(R (R Z5584 u23 23) u87 87),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨Z2100,Z6984,Z2100,Z2100⟩,(R Z2891 u128 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z5064 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1572,(R (R Z6098 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u107 Z2276 107),Z7285,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z906 u17 17),(R (R Z5148 u14 14) u78 78),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u107 Z1830 107),Z6506,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2485 u128 128),Z7403,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z932 u81 81),(R (R Z5154 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1844,(R Z6638 u118 118),Z1844,Z1844⟩,⟨(R u113 Z2506 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3794,Z189,Z189⟩,⟨(R u30 Z1110 30),Z5324,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2020,(R Z6825 u118 118),Z2020,Z2020⟩,⟨(R u49 Z2688 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z372,(R (R Z4821 u23 23) u87 87),Z372,Z372⟩,⟨Z1371,Z5662,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7021 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5069 u14 14) u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1579,Z6162,Z1579,Z1579⟩,⟨(R u45 Z2298 45),(R Z7293 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R (R Z5170 u14 14) u78 78),Z996,Z996⟩,⟨Z1874,Z6714,Z1874,Z1874⟩,⟨(R u113 Z2551 113),Z7463,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1212,Z5413,Z1212,Z1212⟩,⟨Z2051,Z6875,Z2051,Z2051⟩,⟨Z2759,(R Z7683 u118 118),Z2759,Z2759⟩⟩,⟨⟨Z393,(R (R Z4910 u14 14) u78 78),Z393,Z393⟩,⟨Z1412,Z5723,Z1412,Z1412⟩,⟨Z2206,Z7069,Z2206,Z2206⟩,Z2983⟩,⟨⟨(R u45 Z631 45),(R (R Z5087 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1619 u87 87),(R Z6250 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2319 109),(R Z7314 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R (R Z3210 u94 94) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1028,(R (R Z5186 u14 14) u78 78),Z1028,Z1028⟩,⟨(R u45 Z1899 45),(R Z6764 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2616 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨Z1243,(R (R Z5539 u23 23) u87 87),Z1243,Z1243⟩,⟨Z2067,(R Z6920 u16 16),Z2067,Z2067⟩,⟨(R Z2835 u87 87),(R (R Z7817 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4949,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R Z1465 u90 90) 92),Z5792,(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,⟨(R u107 Z2233 107),(R Z7183 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z753,(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),Z753,Z753⟩,⟨Z1743,Z6306,Z1743,Z1743⟩,⟨(R u45 Z2337 45),(R Z7345 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩⟩,⟨⟨⟨Z172,Z3719,Z172,Z172⟩,⟨(R Z1093 u81 81),(R (R Z5234 u23 23) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1973,(R Z6789 u118 118),Z1973,Z1973⟩,⟨Z2666,(R Z7574 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z344,(R (R Z4763 u14 14) u78 78),Z344,Z344⟩,⟨Z1299,(R (R Z5567 u23 23) u87 87),Z1299,Z1299⟩,⟨Z2088,Z6963,Z2088,Z2088⟩,⟨(R Z2864 u64 64),(R (R (R Z7850 u64 64) u118 118) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z512,Z5023,Z512,Z512⟩,⟨(R u30 (R u26 Z1520 26) 30),Z5984,(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u43 Z2249 43),Z7243,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3080⟩,⟨⟨Z821,(R (R Z5137 u14 14) u78 78),Z821,Z821⟩,⟨(R Z1781 u97 97),Z6464,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨Z2435,(R (R Z7384 u16 16) u118 118),Z2435,Z2435⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u17 17),(R (R Z5158 u14 14) u78 78),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1853,(R Z6676 u118 118),Z1853,Z1853⟩,⟨(R u113 Z2512 113),(R Z7419 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3811,Z193,Z193⟩,⟨Z1114,(R (R Z5335 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2028,Z6856,Z2028,Z2028⟩,⟨(R u113 Z2720 113),Z7665,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z381,Z4870,Z381,Z381⟩,⟨(R u92 Z1387 92),Z5670,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,(R Z7027 u118 118),Z2177,Z2177⟩,Z2942⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1588,Z6174,Z1588,Z1588⟩,⟨(R u45 Z2306 45),(R Z7299 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R (R Z5174 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1879,Z6723,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3864,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1216,(R (R Z5521 u23 23) u87 87),Z1216,Z1216⟩,⟨Z2055,(R (R Z6883 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2795,Z7705,Z2795,Z2795⟩⟩,⟨⟨Z397,(R (R Z4914 u14 14) u78 78),Z397,Z397⟩,⟨(R u92 Z1447 92),Z5741,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2214 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2993⟩,⟨⟨(R u109 Z659 109),(R (R Z5093 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1623 u87 87),(R Z6266 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2323 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1032 92),(R (R Z5190 u14 14) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u109 Z1930 109),(R Z6768 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2645,(R (R Z7511 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z300,Z4745,Z300,Z300⟩,⟨Z1247,(R (R Z5544 u23 23) u87 87),Z1247,Z1247⟩,⟨Z2076,(R (R Z6928 u16 16) u118 118),Z2076,Z2076⟩,⟨(R Z2839 u87 87),(R (R (R Z7829 u64 64) u118 118) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,(R (R Z4970 u23 23) u87 87),Z459,Z459⟩,⟨(R u30 Z1471 30),Z5814,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2237 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z772,(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87),Z772,Z772⟩,⟨Z1768,(R Z6336 u118 118),Z1768,Z1768⟩,⟨(R u109 Z2360 109),(R Z7351 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3337⟩⟩,⟨⟨⟨Z177,Z3735,Z177,Z177⟩,⟨(R u30 Z1097 30),Z5255,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1984,Z6795,Z1984,Z1984⟩,⟨Z2670,Z7605,Z2670,Z2670⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4767 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5575 u23 23) u87 87),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2092,(R (R Z6970 u64 64) u128 128),Z2092,Z2092⟩,Z2873⟩,⟨⟨(R u107 Z542 107),Z5045,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 (R u26 Z1526 26) 30),(R (R Z6026 u64 64) u128 128),(R u30 (R u26 Z1526 26) 30),(R u30 (R u26 Z1526 26) 30)⟩,⟨(R u107 Z2269 107),Z7267,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u92 Z3093 92)⟩,⟨⟨(R Z825 u78 78),(R (R Z5141 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u43 Z1792 43),Z6474,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7390 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5162 u14 14) u78 78),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1861,(R Z6694 u118 118),Z1861,Z1861⟩,⟨(R u49 Z2523 49),Z7429,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z5367,Z1127,Z1127⟩,⟨Z2041,(R (R Z6862 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2746,Z7673,Z2746,Z2746⟩⟩,⟨⟨Z385,Z4898,Z385,Z385⟩,⟨(R u92 Z1391 92),Z5688,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2196,(R (R Z7036 u64 64) u128 128),Z2196,Z2196⟩,Z2958⟩,⟨⟨(R u92 Z599 92),(R (R Z5079 u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1602,(R Z6218 u118 118),Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R (R Z7303 u16 16) u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1020 92),(R (R Z5178 u14 14) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1884,(R Z6732 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2588 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1221,(R (R Z5528 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2059,(R (R Z6900 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2815,(R (R Z7722 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z401,(R (R Z4918 u14 14) u78 78),Z401,Z401⟩,⟨(R u92 Z1457 92),Z5772,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u43 Z2224 43),(R (R Z7166 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2997 u90 90)⟩,⟨⟨(R Z665 u78 78),(R (R Z5098 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2327 109),(R Z7332 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3252⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z1038,Z5200,Z1038,Z1038⟩,⟨Z1955,(R (R Z6775 u16 16) u118 118),Z1955,Z1955⟩,⟨Z2650,(R (R Z7545 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z322,(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),Z322,Z322⟩,⟨(R Z1251 u87 87),(R (R Z5550 u23 23) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2080,Z6935,Z2080,Z2080⟩,⟨Z2844,(R Z7837 u118 118),Z2844,Z2844⟩⟩,⟨⟨Z489,(R (R Z4977 u23 23) u87 87),Z489,Z489⟩,⟨Z1507,Z5828,Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3047⟩,⟨⟨Z776,(R (R Z5129 u14 14) u78 78),Z776,Z776⟩,⟨Z1772,Z6356,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7374 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3353⟩⟩,⟨⟨⟨Z181,Z3760,Z181,Z181⟩,⟨Z1102,Z5268,Z1102,Z1102⟩,⟨(R Z1993 u118 118),(R (R Z6805 u64 64) u128 128),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2674,Z7612,Z2674,Z2674⟩⟩,⟨⟨Z356,Z4795,Z356,Z356⟩,⟨(R u30 (R u26 Z1314 26) 30),(R (R Z5580 u23 23) u87 87),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨Z2096,(R Z6978 u118 118),Z2096,Z2096⟩,(R (R Z2888 u118 118) u128 128)⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1534 30),Z6074,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u107 Z2273 107),Z7278,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3105⟩,⟨⟨(R Z829 u78 78),(R (R Z5145 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1819 107),Z6486,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2482 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3557,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R (R Z5166 u14 14) u78 78),Z990,Z990⟩,⟨Z1866,(R (R Z6708 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u49 Z2528 49),Z7436,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1145 u94 94) u118 118),Z5388,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z2047,(R (R Z6868 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2754,(R Z7678 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z389,(R (R Z4904 u14 14) u78 78),Z389,Z389⟩,⟨(R u92 Z1395 92),Z5697,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2202,(R Z7057 u16 16),Z2202,Z2202⟩,(R u26 Z2965 26)⟩,⟨⟨(R u92 Z608 92),(R (R Z5083 u14 14) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1610,(R Z6234 u16 16),Z1610,Z1610⟩,⟨(R u109 Z2314 109),(R Z7308 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3206 u94 94) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1024 92),(R (R Z5182 u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1888,Z6756,Z1888,Z1888⟩,⟨(R u113 Z2605 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1239,(R (R Z5532 u23 23) u87 87),Z1239,Z1239⟩,⟨Z2063,(R (R Z6916 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2821,(R (R Z7807 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z405,Z4932,Z405,Z405⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5781,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u107 Z2228 107),(R Z7174 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1668 92),Z6296,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 Z2331 45),(R (R Z7339 u16 16) u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z161,Z3712,Z161,Z161⟩,⟨Z1077,(R (R Z5225 u23 23) u87 87),Z1077,Z1077⟩,⟨Z1964,Z6780,Z1964,Z1964⟩,⟨Z2662,(R (R Z7560 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z331,(R (R Z4759 u14 14) u78 78),Z331,Z331⟩,⟨(R u26 Z1258 26),(R (R Z5557 u23 23) u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2084,Z6954,Z2084,Z2084⟩,⟨Z2852,(R Z7843 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5012,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1514 u94 94),Z5869,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2245 43),Z7230,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z811,(R (R Z5133 u14 14) u78 78),Z811,Z811⟩,⟨Z1777,(R (R Z6400 u64 64) u128 128),Z1777,Z1777⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7378 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3375⟩⟩,⟨⟨⟨Z185,Z3764,Z185,Z185⟩,⟨(R u30 Z1106 30),Z5275,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2006,(R Z6814 u118 118),Z2006,Z2006⟩,⟨Z2678,(R (R Z7626 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z363,(R (R Z4814 u23 23) u87 87),Z363,Z363⟩,⟨(R u30 (R u26 Z1325 26) 30),(R (R Z5586 u23 23) u87 87),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨Z2101,(R Z6988 u118 118),Z2101,Z2101⟩,(R (R Z2892 u118 118) u128 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z5065 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,Z6102,Z1573,Z1573⟩,⟨(R u107 Z2277 107),(R (R Z7286 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z921,(R (R Z5149 u14 14) u78 78),Z921,Z921⟩,⟨(R Z1833 u97 97),(R Z6518 u118 118),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R Z2486 u128 128),Z7405,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31250 ok31250)
