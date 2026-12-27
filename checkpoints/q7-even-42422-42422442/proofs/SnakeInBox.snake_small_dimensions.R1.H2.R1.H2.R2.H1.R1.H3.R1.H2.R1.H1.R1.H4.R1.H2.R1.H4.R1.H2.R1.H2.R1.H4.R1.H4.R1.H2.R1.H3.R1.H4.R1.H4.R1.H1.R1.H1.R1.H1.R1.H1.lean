import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s19123 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109963377180726) (lf 90117) (lf 90117)) (node (lf 101717107859607) (lf 747687702123823140) (lf 101717107859607) (lf 101717107859607)) (lf 2056347) (lf 141304224686305)) (node (node (lf 10268893331) (lf 1044957718626762766) (lf 10268893331) (lf 10268893331)) (node (lf 106115691307167) (lf 1062946276330930224) (lf 106115691307167) (lf 106115691307167)) (lf 15638257831) (lf 3375437)) (node (node (lf 2617548809) (lf 122607358148656) (lf 2617548809) (lf 2617548809)) (lf 110514274869385) (lf 62129856946225) (lf 116558433779736)) (node (node (lf 105015240155279) (lf 6789149491433807593480) (lf 105015240155279) (lf 105015240155279)) (lf 102762089264516544363790356) (lf 16712130791) (lf 2031736))) (node (node (node (lf 13355786375) (lf 9150666030031676768320) (lf 13355786375) (lf 13355786375)) (node (lf 4362543129) (lf 1153011673150750756) (lf 4362543129) (lf 4362543129)) (lf 778271) (lf 3350935)) (node (node (lf 119309428007049) (lf 122606552842276) (lf 119309428007049) (lf 119309428007049)) (node (lf 70922862583857) (lf 1044936275599523896) (lf 70922862583857) (lf 70922862583857)) (lf 136905372803273) (lf 3318163)) (node (node (lf 7046832137) (lf 1004407182856798264) (lf 7046832137) (lf 7046832137)) (lf 647243) (lf 141303419363565) (lf 105564793733166)) (node (node (lf 8781505959783715618958) (lf 8707691939896383438856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2023641) (lf 136905775456441) (lf 9150666008041444212760))) (node (node (node (lf 1171471) (lf 138553498501216) (lf 1171471) (lf 1171471)) (node (lf 34638710399027) (lf 936839987327369254) (lf 34638710399027) (lf 34638710399027)) (lf 1925349) (lf 3260709)) (node (node (lf 1810581) (lf 950373881725190182) (lf 1810581) (lf 1810581)) (node (lf 106115624272048) (lf 1062957271447273532) (lf 106115624272048) (lf 106115624272048)) (lf 16846250155) (lf 3162479)) (node (node (lf 1941675) (lf 130856044576828) (lf 1941675) (lf 1941675)) (lf 131405666967751) (lf 141303419314353) (lf 109963645616186)) (node (node (lf 12282388627) (lf 8781587002582412951560) (lf 12282388627) (lf 12282388627)) (lf 8120967257) (lf 16980599019) (lf 9150449838557864919070))) (node (node (node (lf 1220629) (lf 950373879711924232) (lf 1220629) (lf 1220629)) (node (lf 173731159187514) (lf 936842186350624810) (lf 173731159187514) (lf 173731159187514)) (lf 16443580645) (lf 3195187)) (node (node (lf 1351717) (lf 950367284923760682) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 8707908142365311565886) (lf 13490512007) (lf 13490512007)) (lf 110620845065368920025317422) (lf 3473785)) (node (node (lf 61026184060943) (lf 1153049062921994344) (lf 61026184060943) (lf 61026184060943)) (lf 62128917192777) (lf 13724936103172250681444) (lf 138551887888456)) (node (node (lf 101167016476820) (lf 882783596854083598) (lf 101167016476820) (lf 101167016476820)) (lf 761931) (lf 1139548161054703836) (lf 8265006131814288850990)))) (node (node (node (node (lf 1196166) (lf 9150449853951027707962) (lf 1196166) (lf 1196166)) (node (lf 135802505322675) (lf 792723698397610020) (lf 135802505322675) (lf 135802505322675)) (lf 8389402717) (lf 141303956250817)) (node (node (lf 10671546515) (lf 1153044109683851278) (lf 10671546515) (lf 10671546515)) (node (lf 864796144299327662) (lf 7231979457584931782704) (lf 864796144299327662) (lf 864796144299327662)) (lf 16577781927) (lf 3490125)) (node (node (lf 7046832167) (lf 1044957720908464176) (lf 7046832167) (lf 7046832167)) (lf 128107132035269) (lf 70926084202545) (lf 138548666662936)) (node (node (lf 131403384971431) (lf 8781397851398063046664) (lf 131403384971431) (lf 131403384971431)) (lf 9003002018649834406084) (lf 1117028513516142774) (lf 8264852997332330070040))) (node (node (node (lf 11208417415) (lf 138551351017536) (lf 11208417415) (lf 11208417415)) (node (lf 12953526455) (lf 9445831934216913190948) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3293455)) (node (node (lf 7969822186296669536392) (lf 1071979317867429924) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 70922862567481) (lf 9445669815625443835960) (lf 70922862567481) (lf 70922862567481)) (lf 1117020816129425608) (lf 3473761)) (node (node (lf 1342130966160039946) (lf 1071979319209607224) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 7315480645) (lf 132507192074449) (lf 131953073193006)) (node (node (lf 7583703087) (lf 936823494652952584) (lf 7583703087) (lf 7583703087)) (lf 1728663) (lf 136905641238713) (lf 6862972508620426952734))) (node (node (node (lf 113810124955783) (lf 138555109113976) (lf 113810124955783) (lf 113810124955783)) (node (lf 67624059232307) (lf 1098969576328626214) (lf 67624059232307) (lf 67624059232307)) (lf 1990891) (lf 3211559)) (node (node (lf 86441664369572064459407374) (lf 1071979318001647654) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441873584) (lf 1062963868517138492) (lf 140750441873584) (lf 140750441873584)) (lf 13429788193594314408036) (lf 3482023)) (node (node (lf 1941669) (lf 140752454680636) (lf 1941669) (lf 1941669)) (lf 8781650092566125297862) (lf 9445818464107210014896) (lf 1523770)) (node (node (lf 133603213631667) (lf 9445777875628221857800) (lf 133603213631667) (lf 133603213631667)) (lf 8120901657) (lf 2072701) (lf 9150485867354883948574))) (node (node (node (lf 1243039678253408260) (lf 1071979315988381704) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738356244527) (lf 1153014971685634090) (lf 35738356244527) (lf 35738356244527)) (lf 15906676933) (lf 3178813)) (node (node (lf 3691372583) (lf 1062965521945559082) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 8707908152260916215888) (lf 1646665) (lf 1646665)) (lf 132507192090799) (lf 3219847)) (node (node (lf 34637770743823) (lf 1153055659991761012) (lf 34637770743823) (lf 34637770743823)) (lf 132506252353737) (lf 16712114419) (lf 136353267253326)) (node (node (lf 134152767963284) (lf 1071934784022216718) (lf 134152767963284) (lf 134152767963284)) (lf 1810643) (lf 70926889590881) (lf 8855446057362144362542)))) (node (node (node (node (lf 4630683653) (lf 123157785346106) (lf 4630683653) (lf 4630683653)) (node (lf 9076626847213796245654) (lf 8707691955289546227748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305045) (lf 1157563659344281792)) (node (node (lf 12282159239) (lf 1004407180440879124) (lf 12282159239) (lf 12282159239)) (node (lf 860289795624386718) (lf 8707908134668730171440) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121098345) (lf 3375445)) (node (node (lf 3825606693) (lf 1153044111965552688) (lf 3825606693) (lf 3825606693)) (lf 128107668971721) (lf 70926084186161) (lf 105563719991326)) (node (node (lf 105015105872015) (lf 792708305234821128) (lf 105015105872015) (lf 105015105872015)) (lf 778329) (lf 70926621024313) (lf 6863008534118911098904))) (node (node (node (lf 4899151881) (lf 123159127523406) (lf 4899151881) (lf 4899151881)) (node (lf 136902151184567) (lf 8560081975002093977638) (lf 136902151184567) (lf 136902151184567)) (lf 9445746397716005191888) (lf 3375385)) (node (node (lf 3959676955) (lf 1004396186532397094) (lf 3959676955) (lf 3959676955)) (node (lf 4362543153) (lf 9003074058645175894072) (lf 4362543153) (lf 4362543153)) (lf 7315742763) (lf 3178857)) (node (node (lf 15772115115) (lf 116011630624828) (lf 15772115115) (lf 15772115115)) (lf 1495254455284219972) (lf 132507191877809) (lf 102266795671606)) (node (node (lf 12953460911) (lf 1098953083654209544) (lf 12953460911) (lf 12953460911)) (lf 2023623) (lf 9445854497302812360920) (lf 7822239229252087496734))) (node (node (node (lf 113261375774854) (lf 950352988990685192) (lf 113261375774854) (lf 113261375774854)) (node (lf 855786745484361882) (lf 8707908129171172032550) (lf 855786745484361882) (lf 855786745484361882)) (lf 7047258149) (lf 3260715)) (node (node (lf 999903581552459926) (lf 1004399485335765034) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125358554284229) (lf 1071984262045827132) (lf 125358554284229) (lf 125358554284229)) (lf 139104396091621) (lf 3277173)) (node (node (lf 34637904994347) (lf 1071979319612260414) (lf 34637904994347) (lf 34637904994347)) (lf 8781650092016033906830) (lf 1990771) (lf 136352327729216)) (node (node (lf 16443187379) (lf 747675607495917582) (lf 16443187379) (lf 16443187379)) (lf 14564368537) (lf 68727329366077) (lf 123155906297886))) (node (node (node (lf 14295408787) (lf 1004393985898496014) (lf 14295408787) (lf 14295408787)) (node (lf 35738356146207) (lf 828759092486406192) (lf 35738356146207) (lf 35738356146207)) (lf 15369543845) (lf 3326269)) (node (node (lf 127005338427527) (lf 1098994318964588586) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120437257) (lf 9445795942803289505896) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317913796782) (lf 3506557)) (node (node (lf 61027123585063) (lf 7674512142180183867400) (lf 61027123585063) (lf 61027123585063)) (lf 131956429430984) (lf 16980582645) (lf 131956428636256)) (node (node (lf 34638441930791) (lf 747678906030800916) (lf 34638441930791) (lf 34638441930791)) (lf 1827019) (lf 70926889394241) (lf 9150666020136072118318)))) (node (node (node (node (lf 2617368583) (lf 113262583201856) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023607) (lf 1044925280483246116) (lf 66524816023607) (lf 66524816023607)) (lf 1810645) (lf 3187075)) (node (node (lf 3825410057) (lf 1004399484933111844) (lf 3825410057) (lf 3825410057)) (node (lf 4362592317) (lf 8707908135768241799218) (lf 4362592317) (lf 4362592317)) (lf 136905372803303) (lf 3539285)) (node (node (lf 7046897701) (lf 1062972119552196658) (lf 7046897701) (lf 7046897701)) (lf 8560262142083443769540) (lf 111225898279995991998988336) (lf 136350046027806)) (node (node (lf 7010555477762724118670) (lf 7674647250169005228040) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 103367511432038938879508502) (lf 113643749955258445145505848) (lf 8855392002071987912728))) (node (node (node (lf 13422895238) (lf 136353669906516) (lf 13422895238) (lf 13422895238)) (node (lf 16711622809) (lf 7010591501604692099110) (lf 16711622809) (lf 16711622809)) (lf 1153045214564909264) (lf 3359007)) (node (node (lf 10671579283) (lf 1004403883113906214) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389105) (lf 1071961172301299772) (lf 106115691389105) (lf 106115691389105)) (lf 15906726059) (lf 3195245)) (node (node (lf 1450155) (lf 127557509644348) (lf 1450155) (lf 1450155)) (lf 100949364644900102929465414) (lf 141303419347153) (lf 131953610063926)) (node (node (lf 131954281685166) (lf 8560172030501967134728) (lf 131954281685166) (lf 131954281685166)) (lf 5973385289) (lf 9445854497302006923448) (lf 102265185058846))) (node (node (node (lf 3422724115) (lf 1004403881100640264) (lf 3422724115) (lf 3422724115)) (node (lf 1126002723126591642) (lf 828755793951522858) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7852564549) (lf 3211569)) (node (node (lf 4362330137) (lf 116009885728810) (lf 4362330137) (lf 4362330137)) (node (lf 15302557893) (lf 1153051255569743932) (lf 15302557893) (lf 15302557893)) (lf 1135039063399416036) (lf 3375481)) (node (node (lf 26941189316623) (lf 1153044114113036368) (lf 26941189316623) (lf 26941189316623)) (lf 7583965263) (lf 16577880243) (lf 116561655005256)) (node (node (lf 12416491669) (lf 9445525677347623534606) (lf 12416491669) (lf 12416491669)) (lf 16711885001) (lf 139104664527069) (lf 100067235512366))) (node (node (node (lf 1745045) (lf 1004403881503293454) (lf 1745045) (lf 1745045)) (node (lf 106115691405487) (lf 855780690384879664) (lf 106115691405487) (lf 106115691405487)) (lf 7449927719) (lf 3375433)) (node (node (lf 126455515504774) (lf 1004400585250062384) (lf 126455515504774) (lf 126455515504774)) (lf 99135164195684672269221896) (lf 1974385) (lf 100065759117336)) (node (node (lf 105015240155307) (lf 7674584199774221926408) (lf 105015240155307) (lf 105015240155307)) (lf 1728659) (lf 16980549845) (lf 136355548954736)) (node (node (lf 101717107957927) (lf 855765297222090772) (lf 101717107957927) (lf 101717107957927)) (lf 2056403) (lf 70926084087873) (lf 138550143057966))))) (node (node (node (node (node (lf 90119) (lf 116560447045686) (lf 90119) (lf 90119)) (node (lf 135802102669479) (lf 8560036937906308562980) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956932425629850) (lf 141304224686273)) (node (node (lf 10671562903) (lf 1062972117136277518) (lf 10671562903) (lf 10671562903)) (node (lf 105015911309471) (lf 1071953475719888944) (lf 105015911309471) (lf 105015911309471)) (lf 16577847527) (lf 3391821)) (node (node (lf 7046750245) (lf 1004407182319927344) (lf 7046750245) (lf 7046750245)) (lf 128107132035271) (lf 70926084202601) (lf 123155503644696)) (node (node (lf 131404458762415) (lf 747672308961034248) (lf 131404458762415) (lf 131404458762415)) (lf 102762974726248130400632852) (lf 16712130743) (lf 2064508))) (node (node (node (lf 10134610055) (lf 9298239982621621616704) (lf 10134610055) (lf 10134610055)) (node (lf 8120705081) (lf 9445669804630327558180) (lf 8120705081) (lf 8120705081)) (lf 1843423) (lf 3482023)) (node (node (lf 828746454143238280) (lf 1004407181514620964) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8657575999) (lf 1062950674377441336) (lf 8657575999) (lf 8657575999)) (lf 9150666052579048063176) (lf 3375457)) (node (node (lf 7046897673) (lf 1004417078461595704) (lf 7046897673) (lf 7046897673)) (lf 15772278987) (lf 132507192107217) (lf 109962840309806)) (node (node (lf 8781505959233624260750) (lf 9445561702846107680776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1777815) (lf 141303956283625) (lf 131951596797976))) (node (node (node (lf 43433863667727) (lf 9298276037806919712880) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638710399019) (lf 1044926379994873894) (lf 34638710399019) (lf 34638710399019)) (lf 1990885) (lf 3309861)) (node (node (lf 14765211796) (lf 1004417077253636134) (lf 14765211796) (lf 14765211796)) (node (lf 1153027620231119024) (lf 1071964470836232252) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15772246187) (lf 3285391)) (node (node (lf 1450149) (lf 130856849883196) (lf 1450149) (lf 1450149)) (lf 114912858267791) (lf 132506789224625) (lf 113262180548666)) (node (node (lf 16308953267) (lf 9002947931467330224136) (lf 16308953267) (lf 16308953267)) (lf 6510288921) (lf 16980598971) (lf 9298023791147809767454))) (node (node (node (lf 1243006692703223812) (lf 1004417075240370184) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 173731159212093) (lf 1044928579018129450) (lf 173731159212093) (lf 173731159212093)) (lf 15638241477) (lf 3227955)) (node (node (lf 160535408844804) (lf 950373881993625642) (lf 160535408844804) (lf 160535408844804)) (node (lf 15503843527) (lf 9003056047545201262654) (lf 15503843527) (lf 15503843527)) (lf 13503521126143666798638) (lf 3506553)) (node (node (lf 34637770743847) (lf 1099008066416705644) (lf 34637770743847) (lf 34637770743847)) (lf 123709085573321) (lf 13724936101522781798484) (lf 1638472)) (node (node (lf 134152768077988) (lf 936826793187835918) (lf 134152768077988) (lf 134152768077988)) (lf 1007691) (lf 1153060609204256988) (lf 9150449847353957941294)))) (node (node (node (node (lf 2483101701) (lf 105565599039546) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 7010555471708161441828) (lf 100617327796375) (lf 100617327796375)) (lf 761941) (lf 141303956119745)) (node (node (lf 12282159251) (lf 1004393986301149204) (lf 12282159251) (lf 12282159251)) (node (lf 864796144299327646) (lf 9002866888664269963312) (lf 864796144299327646) (lf 864796144299327646)) (lf 15503777959) (lf 3359055)) (node (node (lf 3825524745) (lf 1062972119417978928) (lf 3825524745) (lf 3825524745)) (lf 114912455598217) (lf 70926084186217) (lf 1245208)) (node (node (lf 105015105904783) (lf 765686707470549000) (lf 105015105904783) (lf 105015105904783)) (lf 8117540287063797563540) (lf 2039929) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 9298167929425630068808) (lf 13356032135) (lf 13356032135)) (node (lf 12416639129) (lf 765703200144965670) (lf 12416639129) (lf 12416639129)) (lf 8657838161) (lf 3227925)) (node (node (lf 972878684850667656) (lf 1099000915631702052) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575921) (lf 8707908139066776682552) (lf 4362575921) (lf 4362575921)) (lf 1117024664621465800) (lf 3490145)) (node (node (lf 1342130966965346314) (lf 1099000916973879352) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 7315529797) (lf 132507192074417) (lf 136351119769646)) (node (node (lf 62126769446959) (lf 1044909887320457224) (lf 62126769446959) (lf 62126769446959)) (lf 1827015) (lf 136905641107641) (lf 7084333437505344225310))) (node (node (node (lf 113811198828687) (lf 1004380791356112904) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015911276715) (lf 1153012772662378534) (lf 105015911276715) (lf 105015911276715)) (lf 133056612319460) (lf 3227943)) (node (node (lf 105014032031887) (lf 1099000915765919782) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 1071971067906097212) (lf 1613893) (lf 1613893)) (lf 139104396091627) (lf 3506545)) (node (node (lf 129754184630436) (lf 1004417078864248894) (lf 129754184630436) (lf 129754184630436)) (lf 8191291231262545068174) (lf 9445818464107209818288) (lf 109964048269376)) (node (node (lf 1089973376620322962) (lf 9445831918823750402056) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 15101272277) (lf 70926889558125) (lf 109961766567966))) (node (node (node (lf 10268876947) (lf 1099000913752653832) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244511) (lf 8707908131370195288106) (lf 35738356244511) (lf 35738356244511)) (lf 15906676901) (lf 3195197)) (node (node (lf 10847144912193109417990) (lf 1062972119015325738) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 8781695128555888640080) (lf 57729259987013) (lf 57729259987013)) (lf 132507192058063) (lf 3391869)) (node (node (lf 61027123585067) (lf 639585917903945736) (lf 61027123585067) (lf 61027123585067)) (lf 123159329751240) (lf 16980549875) (lf 1687630)) (node (node (lf 1499191) (lf 1098956382189092878) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 70926889590849) (lf 9150593962542034059310)))) (node (node (node (node (lf 4630814725) (lf 131953878499386) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 855774093315112996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980386013) (lf 1157563659344150720)) (node (node (lf 1253401) (lf 1004393987374891044) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 9445804919216218685488) (lf 1581121) (lf 1581121)) (lf 7584161865) (lf 3391829)) (node (node (lf 3288637449) (lf 1004403883919212594) (lf 3288637449) (lf 3288637449)) (lf 119311039013001) (lf 62129722499121) (lf 116558836432926)) (node (node (lf 131404458746023) (lf 7674638242969750470664) (lf 131404458746023) (lf 131404458746023)) (lf 974937) (lf 113643749955258445950943288) (lf 102264782405656))) (node (node (node (lf 110511187370119) (lf 123159530176596) (lf 110511187370119) (lf 110511187370119)) (node (lf 136901614297241) (lf 9445525690541763067942) (lf 136901614297241) (lf 136901614297241)) (lf 1013431976714764496) (lf 3408153)) (node (node (lf 1302683) (lf 950356289538883622) (lf 1302683) (lf 1302683)) (node (lf 70922862534705) (lf 882809985133166652) (lf 70922862534705) (lf 70922862534705)) (lf 7449960491) (lf 3211625)) (node (node (lf 129205167055019) (lf 122608700391484) (lf 129205167055019) (lf 129205167055019)) (lf 1495254456089575492) (lf 141303419347177) (lf 109963377180726)) (node (node (lf 16174686383) (lf 1152996279987961864) (lf 16174686383) (lf 16174686383)) (lf 2023575) (lf 9445854497302812360888) (lf 9297978755151535980574))) (node (node (node (lf 113261375897743) (lf 1004396184519131144) (lf 113261375897743) (lf 113261375897743)) (node (lf 1126004372998078634) (lf 8781695105466144456742) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7852630117) (lf 3309867)) (node (node (lf 999903581552459918) (lf 950357389318963242) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14228717765) (lf 1099005860212703292) (lf 14228717765) (lf 14228717765)) (lf 16175177957) (lf 3309941)) (node (node (lf 26941189349391) (lf 1099000917376532542) (lf 26941189349391) (lf 26941189349391)) (lf 1712209) (lf 7852679219) (lf 138551351017536)) (node (node (lf 12013838485) (lf 8781397854696597929998) (lf 12013838485) (lf 12013838485)) (lf 15101272265) (lf 114852675792889672658419804) (lf 9150666011339979096094))) (node (node (node (lf 1253525) (lf 950352989393338382) (lf 1253525) (lf 1253525)) (node (lf 34638576148527) (lf 7674674293757002055728) (lf 34638576148527) (lf 34638576148527)) (lf 1892455) (lf 3350935)) (node (node (lf 127005875298439) (lf 1153037514493132842) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 9445831973799331790956) (lf 57729259970569) (lf 57729259970569)) (lf 1080995317913600174) (lf 3383707)) (node (node (lf 61026049777679) (lf 6125057697579801018376) (lf 61026049777679) (lf 61026049777679)) (lf 696403) (lf 16712114405) (lf 136354475212896)) (node (node (lf 93696104703966975552176150) (lf 792714902304587796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2056415) (lf 70926621089889) (lf 131953073193006)))) (node (node (node (node (lf 9597689991) (lf 116561118134336) (lf 9597689991) (lf 9597689991)) (node (lf 3825655833) (lf 1062939679261163556) (lf 3825655833) (lf 3825655833)) (lf 2072797) (lf 3252619)) (node (node (lf 84628054252196339615170568) (lf 1004400584444756004) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 70922862583869) (lf 855785088431390776) (lf 70922862583869) (lf 70922862583869)) (lf 132506789404873) (lf 3359063)) (node (node (lf 7046733833) (lf 1153044112099770418) (lf 7046733833) (lf 7046733833)) (lf 7969930299079227113608) (lf 111225898279995991730552880) (lf 138549069316126)) (node (node (lf 8781505959783715651750) (lf 828737102253850632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1777875) (lf 113643749955257345633878072) (lf 8855446045267516456984))) (node (node (node (lf 109961364447366) (lf 138552693194836) (lf 109961364447366) (lf 109961364447366)) (node (lf 136902151184537) (lf 8560118003799113007142) (lf 136902151184537) (lf 136902151184537)) (lf 876647) (lf 3178789)) (node (node (lf 12550660251) (lf 116009617293350) (lf 12550660251) (lf 12550660251)) (node (lf 141300197744825) (lf 1098982770468175932) (lf 141300197744825) (lf 141300197744825)) (lf 16846282987) (lf 3244397)) (node (node (lf 15906250923) (lf 127558314950716) (lf 15906250923) (lf 15906250923)) (lf 100948774286038799349235726) (lf 141303419347121) (lf 136351656640566)) (node (node (lf 1378133375436873746) (lf 9445615746041636225032) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 8120901717) (lf 9445854496202495295672) (lf 7379562407478526738462))) (node (node (node (lf 10134659219) (lf 116007604027400) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 8707691958588081111082) (lf 68723839311931) (lf 68723839311931)) (lf 7852564517) (lf 3260721)) (node (node (lf 6509813785) (lf 122606955495466) (lf 6509813785) (lf 6509813785)) (node (lf 5302198343) (lf 1153052355081388092) (lf 5302198343) (lf 5302198343)) (lf 1957999) (lf 3408249)) (node (node (lf 61026184060967) (lf 1062977070374420584) (lf 61026184060967) (lf 61026184060967)) (lf 6510223433) (lf 9224480056519836713138) (lf 123158724870216)) (node (node (lf 16443187365) (lf 801718803024461838) (lf 16443187365) (lf 16443187365)) (lf 14564270233) (lf 1153060609606975724) (lf 7084387489496965791790))) (node (node (node (lf 2080579607) (lf 116008006680590) (lf 2080579607) (lf 2080579607)) (node (lf 106115691405471) (lf 882802288551755824) (lf 106115691405471) (lf 106115691405471)) (lf 16040927463) (lf 3408201)) (node (node (lf 126456052375686) (lf 950360688256548912) (lf 126456052375686) (lf 126456052375686)) (lf 99135754527527676485877768) (lf 62129856946281) (lf 102264782405656)) (node (node (lf 105015240155303) (lf 8560027915313891016712) (lf 105015240155303) (lf 105015240155303)) (lf 1744981) (lf 9298276040563618513108) (lf 138554572243056)) (node (node (lf 105015777091751) (lf 1153002877057728532) (lf 105015777091751) (lf 105015777091751)) (lf 1728667) (lf 141304224751857) (lf 9297996782744185028662))))) (node (node (node (node (node (lf 155659) (lf 131953610063926) (lf 155659) (lf 155659)) (node (lf 105015642841255) (lf 8781397866791225835556) (lf 105015642841255) (lf 105015642841255)) (lf 6510321749) (lf 141304224555201)) (node (node (lf 10268893319) (lf 1071979316391034894) (lf 10268893319) (lf 10268893319)) (node (lf 105015911243935) (lf 1098975073886765104) (lf 105015911243935) (lf 105015911243935)) (lf 16040911047) (lf 3440973)) (node (node (lf 3825606695) (lf 1004410480854859824) (lf 3825606695) (lf 3825606695)) (lf 114912455614601) (lf 62129856913457) (lf 131951596797976)) (node (node (lf 105015105904807) (lf 7674593206973476683784) (lf 105015105904807) (lf 105015105904807)) (lf 102762974708232082422267924) (lf 16577880247) (lf 7379409281792660979736))) (node (node (node (lf 11208351879) (lf 131954281152576) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023577) (lf 8707908128071660404772) (lf 66524816023577) (lf 66524816023577)) (lf 1827023) (lf 3514795)) (node (node (lf 972861642219094152) (lf 1044957720103157796) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222010417) (lf 1071957873766400056) (lf 35738222010417) (lf 35738222010417)) (lf 1117024664621465828) (lf 3408225)) (node (node (lf 1342104577880973322) (lf 1044957721445335096) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 15705161931) (lf 132507192107185) (lf 113261375242286)) (node (node (lf 1450033) (lf 855758700152324104) (lf 1450033) (lf 1450033)) (lf 1728711) (lf 141303956283577) (lf 136349643374616))) (node (node (node (lf 9961593105863866925062) (lf 136355548954736) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33539064487979) (lf 1062940778772791334) (lf 33539064487979) (lf 33539064487979)) (lf 1925351) (lf 3326245)) (node (node (lf 1302559) (lf 1044957720237375526) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 1153029265336860732) (lf 140750441922744) (lf 140750441922744)) (lf 9224444023324234301610) (lf 3342703)) (node (node (lf 15906250917) (lf 134155384815676) (lf 15906250917) (lf 15906250917)) (lf 131405666967695) (lf 141303419117745) (lf 123157785346106)) (node (node (lf 12550824083) (lf 9445669789237164769288) (lf 12550824083) (lf 12550824083)) (lf 8120901705) (lf 16846315707) (lf 105563719991326))) (node (node (node (lf 10182981044251920580612) (lf 1044957718224109576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 1062942977796046890) (lf 1564735) (lf 1564735)) (lf 15638241445) (lf 3359031)) (node (node (lf 1876133) (lf 1044951123436044330) (lf 1876133) (lf 1876133)) (node (lf 13893165191) (lf 9003074061943710777406) (lf 13893165191) (lf 13893165191)) (lf 13503521126143398363182) (lf 3539321)) (node (node (lf 25841409253391) (lf 1153051261945249900) (lf 25841409253391) (lf 25841409253391)) (lf 132505178595529) (lf 13724936103172250566740) (lf 123159127523406)) (node (node (lf 134152768077972) (lf 1044913185855340558) (lf 134152768077972) (lf 134152768077972)) (lf 104576584825608356753915930) (lf 2105473) (lf 9298023799943902789678)))) (node (node (node (node (lf 4630585349) (lf 109963645616186) (lf 4630585349) (lf 4630585349)) (node (lf 135801968418983) (lf 8560081973902582349860) (lf 135801968418983) (lf 135801968418983)) (lf 8389369941) (lf 141303419248833)) (node (node (lf 10671546503) (lf 950352989795991572) (lf 10671546503) (lf 10671546503)) (node (lf 864796144299262110) (lf 8560226095687728234544) (lf 864796144299262110) (lf 864796144299262110)) (lf 1908841) (lf 3457359)) (node (node (lf 7046897703) (lf 1071979318672736304) (lf 7046897703) (lf 7046897703)) (lf 128107668906181) (lf 62129722695729) (lf 100066161770526)) (node (node (lf 131404458746027) (lf 7674611221371986198536) (lf 131404458746027) (lf 131404458746027)) (lf 9003002018649834406036) (lf 70926621122665) (lf 6862972505321892069400))) (node (node (node (lf 7305658333200028598407) (lf 9298276015816687157320) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711622839) (lf 6789194543922755797030) (lf 16711622839) (lf 16711622839)) (lf 106390194929471084095537232) (lf 3277077)) (node (node (lf 972878684850651272) (lf 1153044111160246308) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 70922862567473) (lf 9445777902016500924472) (lf 70922862567473) (lf 70922862567473)) (lf 1117024664621449416) (lf 3514795)) (node (node (lf 12550791339) (lf 1153044112502423608) (lf 12550791339) (lf 12550791339)) (lf 12249124504285802479684) (lf 141303419363537) (lf 138550143057966)) (node (node (lf 7583834161) (lf 1062924286098374664) (lf 7583834161) (lf 7583834161)) (lf 2023647) (lf 141303956185273) (lf 95668115193886))) (node (node (node (lf 95668115988614) (lf 1004392885984198664) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015911211163) (lf 9002866883166711824422) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 3162411)) (node (node (lf 105014031999119) (lf 1153044111294464038) (lf 105014031999119) (lf 105014031999119)) (node (lf 5704851525) (lf 1153035862406725692) (lf 5704851525) (lf 5704851525)) (lf 16175177963) (lf 3178869)) (node (node (lf 1433647) (lf 1044957721847988286) (lf 1433647) (lf 1433647)) (lf 8781650092566125297806) (lf 9445818464106941382832) (lf 123158187999296)) (node (node (lf 12416606373) (lf 666610814203101198) (lf 12416606373) (lf 12416606373)) (lf 14564368585) (lf 70926889558077) (lf 113260301500446))) (node (node (node (lf 10268876947) (lf 1153044109281198088) (lf 10268876947) (lf 10268876947)) (node (lf 35738356211759) (lf 801737494722134064) (lf 35738356211759) (lf 35738356211759)) (lf 16443547845) (lf 3244349)) (node (node (lf 100617059360903) (lf 1071972721200316458) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 8781713142954398154832) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058031) (lf 3416479)) (node (node (lf 61026049810447) (lf 7674485120582419595272) (lf 61026049810447) (lf 61026049810447)) (lf 131955422773448) (lf 139104933028069) (lf 138552693194836)) (node (node (lf 34638441930803) (lf 1152999578522845198) (lf 34638441930803) (lf 34638441930803)) (lf 2056413) (lf 70926889525345) (lf 9298167915131978907694)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (node (lf 9076653868811560468630) (lf 882795691481989156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843421) (lf 1157563658807279808)) (node (node (lf 1677893641) (lf 950352990869733412) (lf 1677893641) (lf 1677893641)) (node (lf 35738356260921) (lf 9445831940813982957616) (lf 35738356260921) (lf 35738356260921)) (lf 8121032777) (lf 3424597)) (node (node (lf 7046832165) (lf 1004407182454145074) (lf 7046832165) (lf 7046832165)) (lf 128107132035209) (lf 70926084153425) (lf 123155906297886)) (node (node (lf 131403384938639) (lf 8560081958509419560968) (lf 131403384938639) (lf 131403384938639)) (lf 974919) (lf 113643749955258445950812216) (lf 9298023787849274884120))) (node (node (node (lf 10201669766) (lf 131955623329876) (lf 10201669766) (lf 10201669766)) (node (lf 12953526425) (lf 801731997163995174) (lf 12953526425) (lf 12953526425)) (lf 1153045214564942040) (lf 3490073)) (node (node (lf 1269907) (lf 1004399485067329574) (lf 1269907) (lf 1269907)) (node (lf 8657575993) (lf 1044939574134423612) (lf 8657575993) (lf 8657575993)) (lf 16040960235) (lf 3228009)) (node (node (lf 128655344124075) (lf 116012436029500) (lf 128655344124075) (lf 128655344124075)) (lf 1695823) (lf 132507057856721) (lf 116560447045686)) (node (node (lf 132504104607919) (lf 7674701293364533772296) (lf 132504104607919) (lf 132504104607919)) (lf 9076798002143725928598) (lf 9445854497302812229816) (lf 100066161770526))) (node (node (node (lf 927837191354310790) (lf 1004399483054063624) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1126004372998078618) (lf 792726996932493354) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315693637) (lf 3326251)) (node (node (lf 999903581552427150) (lf 950360687853895722) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15302459589) (lf 1153049056546455612) (lf 15302459589) (lf 15302459589)) (lf 16980517101) (lf 3342709)) (node (node (lf 61026184060971) (lf 1153044112905076798) (lf 61026184060971) (lf 61026184060971)) (lf 5436465225) (lf 16577896691) (lf 1572928)) (node (node (lf 16443138213) (lf 765690006005432334) (lf 16443138213) (lf 16443138213)) (lf 16711950553) (lf 114852675792889672658288700) (lf 131951999451166))) (node (node (node (lf 14295441557) (lf 1004396184921784334) (lf 14295441557) (lf 14295441557)) (node (lf 34638576148511) (lf 8560118009296671146032) (lf 34638576148511) (lf 34638576148511)) (lf 7449944167) (lf 3195205)) (node (node (lf 100067236438150) (lf 1153044111562899498) (lf 100067236438150) (lf 100067236438150)) (lf 57729796874249) (lf 1080995317645164718) (lf 86871619387416)) (node (node (lf 61027123585039) (lf 6493992579054663139336) (lf 61027123585039) (lf 61027123585039)) (lf 1745107) (lf 16712114389) (lf 138553498501216)) (node (node (lf 93696104730989123407757334) (lf 7010555462912068419604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1826971) (lf 70926621089857) (lf 9298276001523035996206)))) (node (node (node (node (lf 10134560903) (lf 9298167925027583557696) (lf 10134560903) (lf 10134560903)) (node (lf 8120639543) (lf 1071946878650122276) (lf 8120639543) (lf 8120639543)) (lf 794719) (lf 3285391)) (node (node (lf 101715094462601) (lf 1004403882979688484) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356228145) (lf 882806686598266936) (lf 35738356228145) (lf 35738356228145)) (lf 136905372803301) (lf 3359067)) (node (node (lf 3825606665) (lf 116010825252920) (lf 3825606665) (lf 3825606665)) (lf 8560262138234951729288) (lf 111225898279994892218925104) (lf 1294366)) (node (node (lf 8781442908838841073806) (lf 7674674271766769500168) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1827033) (lf 136905775554793) (lf 9150593950447406153752))) (node (node (node (lf 13423018121) (lf 131956428636256) (lf 13423018121) (lf 13423018121)) (node (lf 1116998273120780440) (lf 855775192826740774) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1594336947366314084) (lf 3195173)) (node (node (lf 12550627475) (lf 122606687060006) (lf 12550627475) (lf 12550627475)) (node (lf 141300197744817) (lf 1153025966801928252) (lf 141300197744817) (lf 141300197744817)) (lf 16040943819) (lf 3260781)) (node (node (lf 1400997) (lf 129756532932668) (lf 1400997) (lf 1400997)) (lf 100949364644900102929465358) (lf 132507057660081) (lf 138550679928886)) (node (node (lf 1378164162030886930) (lf 8560226073697495678984) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 5973385241) (lf 8389615675) (lf 7822284265248361283614))) (node (node (node (lf 12013707411) (lf 122604673794056) (lf 12013707411) (lf 12013707411)) (node (lf 173727132655674) (lf 855777391849996330) (lf 173727132655674) (lf 173727132655674)) (lf 6778560549) (lf 3326257)) (node (node (lf 6510092319) (lf 950363986388828202) (lf 6510092319) (lf 6510092319)) (node (lf 13893181639) (lf 1153055653616320572) (lf 13893181639) (lf 13893181639)) (lf 62129856700463) (lf 3424633)) (node (node (lf 34637904994319) (lf 1071984269629177960) (lf 34637904994319) (lf 34637904994319)) (lf 7583965257) (lf 2007157) (lf 131954818023496)) (node (node (lf 16443187349) (lf 828740400788733966) (lf 16443187349) (lf 16443187349)) (lf 16711884953) (lf 1153060609606975708) (lf 9297996778346138517550))) (node (node (node (lf 3691192343) (lf 122605076447246) (lf 3691192343) (lf 3691192343)) (node (lf 106115691372719) (lf 936845484885508144) (lf 106115691372719) (lf 106115691372719)) (lf 16577798375) (lf 3424585)) (node (node (lf 3288653861) (lf 1004403883784994864) (lf 3288653861) (lf 3288653861)) (lf 99135754527527676485861384) (lf 70926084202605) (lf 105563317338136)) (node (node (lf 97318524477583) (lf 8781388844198808289288) (lf 97318524477583) (lf 97318524477583)) (lf 64327135043605) (lf 8121147447) (lf 1966192)) (node (node (lf 105015777091735) (lf 9003074038853966594068) (lf 105015777091735) (lf 105015777091735)) (lf 2056395) (lf 141304224751841) (lf 102266795671606))))) (node (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (node (lf 105015642841239) (lf 765702100633337892) (lf 105015642841239) (lf 105015642841239)) (lf 794717) (lf 141303956250849)) (node (node (lf 12282175639) (lf 1099000914155307022) (lf 12282175639) (lf 12282175639)) (node (lf 105015642808479) (lf 1153018270220517424) (lf 105015642808479) (lf 105015642808479)) (lf 16040911015) (lf 3457357)) (node (node (lf 3288653833) (lf 1004417077924724784) (lf 3288653833) (lf 3288653833)) (lf 128106595147913) (lf 70926084202577) (lf 136349643374616)) (node (node (lf 96218744414351) (lf 8560036922513145774088) (lf 96218744414351) (lf 96218744414351)) (lf 134704470204565) (lf 16577781943) (lf 7822131139562495524888))) (node (node (node (lf 13355835527) (lf 136352327729216) (lf 13355835527) (lf 13355835527)) (node (lf 8120639513) (lf 8781695104366632828964) (lf 8120639513) (lf 8120639513)) (lf 1826975) (lf 3547567)) (node (node (lf 972878684850667668) (lf 1062972118612672548) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575929) (lf 1153022668267028536) (lf 4362575929) (lf 4362575929)) (lf 1080992019110461640) (lf 3440993)) (node (node (lf 1342130966965370923) (lf 1062972119954849848) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 5436432453) (lf 141303419363561) (lf 123156980039726)) (node (node (lf 4362477615) (lf 882780298319200264) (lf 4362477615) (lf 4362477615)) (lf 2023635) (lf 136905641238745) (lf 138548666662936))) (node (node (node (lf 96217938911367) (lf 138554572243056) (lf 96217938911367) (lf 96217938911367)) (node (lf 33539064487963) (lf 1071947978161750054) (lf 33539064487963) (lf 33539064487963)) (lf 1990887) (lf 3162407)) (node (node (lf 4228112399) (lf 1062972118746890278) (lf 4228112399) (lf 4228112399)) (node (lf 140750441922736) (lf 1044949469739221052) (lf 140750441922736) (lf 140750441922736)) (lf 8389533805) (lf 3457393)) (node (node (lf 1941681) (lf 140751649374268) (lf 1941681) (lf 1941681)) (lf 113813078204559) (lf 9445818464107210014928) (lf 136351925076026)) (node (node (lf 16308986035) (lf 8781695088973470040072) (lf 16308986035) (lf 16308986035)) (lf 5973286937) (lf 16846250171) (lf 8855337962174994251806))) (node (node (node (lf 1243039678052057092) (lf 1062972116733624328) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356244535) (lf 1071950177185005610) (lf 35738356244535) (lf 35738356244535)) (lf 16443613413) (lf 3408183)) (node (node (lf 1368103) (lf 1044957720505810986) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 9445777908613570691140) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132507192090831) (lf 3187075)) (node (node (lf 61026049810471) (lf 1153052361456877678) (lf 61026049810471) (lf 61026049810471)) (lf 132506252353743) (lf 139104933028083) (lf 131955220676686)) (node (node (lf 134152365310100) (lf 1062927584633257998) (lf 134152365310100) (lf 134152365310100)) (lf 1827037) (lf 70926889590897) (lf 105564793733166)))) (node (node (node (node (lf 2483200005) (lf 9298086856935755857978) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925142) (lf 828752495416639524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1024093) (lf 1157563659344281824)) (node (node (lf 12282224791) (lf 1004399483859370004) (lf 12282224791) (lf 12282224791)) (node (lf 864796144030826654) (lf 8707800048277673082928) (lf 864796144030826654) (lf 864796144030826654)) (lf 66528037642313) (lf 3490127)) (node (node (lf 7046750217) (lf 1099000916437008432) (lf 7046750217) (lf 7046750217)) (lf 128106595131529) (lf 70926084186193) (lf 102265185058846)) (node (node (lf 131403384971407) (lf 6789194527430081380360) (lf 131403384971407) (lf 131403384971407)) (lf 9003002017000365523092) (lf 66528306077753) (lf 7084333434206809341976))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (node (lf 106115288719513) (lf 792724797909237798) (lf 106115288719513) (lf 106115288719513)) (lf 141302345441489) (lf 3293461)) (node (node (lf 1269787) (lf 950352991003951142) (lf 1269787) (lf 1269787)) (node (lf 8657575997) (lf 8781713129760258621496) (lf 8657575997) (lf 8657575997)) (lf 7449976939) (lf 3162467)) (node (node (lf 15772016811) (lf 122608297689148) (lf 15772016811) (lf 15772016811)) (lf 1495245659191197764) (lf 141303419363505) (lf 1425454)) (node (node (lf 1369155863667154990) (lf 1071931485487333384) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1826967) (lf 136904835801273) (lf 6863008537417445982238))) (node (node (node (lf 113260302033030) (lf 1004393985495842824) (lf 113260302033030) (lf 113260302033030)) (node (lf 138001528610987) (lf 9445669805729839185958) (lf 138001528610987) (lf 138001528610987)) (lf 7315726437) (lf 3244331)) (node (node (lf 999886538786652302) (lf 950356289807319082) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565910847266820) (lf 1062977062656868412) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16980484331) (lf 3228021)) (node (node (lf 26941189349415) (lf 1062972120357503038) (lf 26941189349415) (lf 26941189349415)) (lf 8781650092566125265038) (lf 9445818463007429755056) (lf 131954281152576)) (node (node (lf 12416606357) (lf 738668408241160206) (lf 12416606357) (lf 12416606357)) (lf 16711885013) (lf 70926889492541) (lf 116558836432926))) (node (node (node (lf 1220755) (lf 1004392886386851854) (lf 1220755) (lf 1220755)) (node (lf 35738356211743) (lf 7010564485504485965872) (lf 35738356211743) (lf 35738356211743)) (lf 16443547813) (lf 3277117)) (node (node (lf 127005875364007) (lf 1071979318270083114) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8781713156148537688168) (lf 57729259986953) (lf 57729259986953)) (lf 1080995317913796814) (lf 3441021)) (node (node (lf 34637770711055) (lf 666607515668217864) (lf 34637770711055) (lf 34637770711055)) (lf 131956429430990) (lf 139104933028053) (lf 1736788)) (node (node (lf 31339772796967) (lf 8707908115977032499214) (lf 31339772796967) (lf 31339772796967)) (lf 1810587) (lf 70926889525313) (lf 123156980039726)))) (node (node (node (node (lf 1006706695) (lf 109964048269376) (lf 1006706695) (lf 1006706695)) (node (lf 1515577) (lf 936838887815741476) (lf 1515577) (lf 1515577)) (lf 16980353237) (lf 1157561459784024256)) (node (node (lf 3825410069) (lf 1004396186398179364) (lf 3825410069) (lf 3825410069)) (node (lf 35738356260913) (lf 8707691962986127622194) (lf 35738356260913) (lf 35738356260913)) (lf 108807751488355205487820872) (lf 3473749)) (node (node (lf 3825508361) (lf 1044957721042681906) (lf 3825508361) (lf 3825508361)) (lf 128107668906121) (lf 70926084153393) (lf 131951999451166)) (node (node (lf 131404458745999) (lf 801715504489578504) (lf 131404458745999) (lf 131404458745999)) (lf 581655) (lf 113643491687329514818043960) (lf 7822320290746845429784))) (node (node (node (lf 109961364447366) (lf 9298276022413756923988) (lf 109961364447366) (lf 109961364447366)) (node (lf 16711688377) (lf 828753594928267302) (lf 16711688377) (lf 16711688377)) (lf 1153045214564942032) (lf 3522841)) (node (node (lf 1532059) (lf 1004400584578973734) (lf 1532059) (lf 1532059)) (node (lf 8657575985) (lf 1062953972912341052) (lf 8657575985) (lf 8657575985)) (lf 15906726091) (lf 3178861)) (node (node (lf 11879669925) (lf 122609505796156) (lf 11879669925) (lf 11879669925)) (lf 61028331806735) (lf 132507057856689) (lf 123157516910646)) (node (node (lf 16174817457) (lf 7674728314962298044424) (lf 16174817457) (lf 16174817457)) (lf 6510288981) (lf 9187586568371679461560) (lf 9297996769550045495326))) (node (node (node (lf 1204243) (lf 1004400582565707784) (lf 1204243) (lf 1204243)) (node (lf 1126004372998013082) (lf 9445525692740786323498) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7315693605) (lf 3178801)) (node (node (lf 8191210140077751713934) (lf 1004403883382341674) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125358554284229) (lf 1071986461069115452) (lf 125358554284229) (lf 125358554284229)) (lf 16980484325) (lf 3252619)) (node (node (lf 34637904994343) (lf 1071972723750453328) (lf 34637904994343) (lf 34637904994343)) (lf 6510223439) (lf 16443662515) (lf 113263120072776)) (node (node (lf 16443138197) (lf 792711603769704462) (lf 16443138197) (lf 16443138197)) (lf 15101272217) (lf 141304224768237) (lf 138549069316126))) (node (node (node (lf 14295441557) (lf 1004399483456716814) (lf 14295441557) (lf 14295441557)) (node (lf 34638576082975) (lf 8707691961886615994416) (lf 34638576082975) (lf 34638576082975)) (lf 7047274535) (lf 3293509)) (node (node (lf 126456052433063) (lf 950357389721616432) (lf 126456052433063) (lf 126456052433063)) (lf 99135754527527676485877828) (lf 1076488969238724782) (lf 95667712540696)) (node (node (lf 97318524510375) (lf 738665109706276872) (lf 97318524510375) (lf 97318524510375)) (lf 1990867) (lf 16980549861) (lf 1835104)) (node (node (lf 105015777091763) (lf 8707691946493453205524) (lf 105015777091763) (lf 105015777091763)) (lf 1728715) (lf 70926620958785) (lf 136351119769646)))) (node (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136281) (lf 1098968476816998436) (lf 66524279136281) (lf 66524279136281)) (lf 778319) (lf 3318163)) (node (node (lf 101715094446217) (lf 116009483075620) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592305) (lf 936849882932019256) (lf 4362592305) (lf 4362592305)) (lf 132506789388489) (lf 3391835)) (node (node (lf 7046897713) (lf 122607895019576) (lf 7046897713) (lf 7046897713)) (lf 8560262142083443769480) (lf 132507192107241) (lf 102266258800686)) (node (node (lf 8781505959783715651726) (lf 8560117987306438590472) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1777863) (lf 136905775554745) (lf 9298167903037351002136))) (node (node (node (lf 2885804043) (lf 136354475212896) (lf 2885804043) (lf 2885804043)) (node (lf 1531963) (lf 882796790993616934) (lf 1531963) (lf 1531963)) (lf 1892581) (lf 3227941)) (node (node (lf 1269909) (lf 1004407181648838694) (lf 1269909) (lf 1269909)) (node (lf 141300197695665) (lf 1044942872669356092) (lf 141300197695665) (lf 141300197695665)) (lf 16040943787) (lf 3342701)) (node (node (lf 15906201765) (lf 129757338239036) (lf 15906201765) (lf 15906201765)) (lf 114912858300559) (lf 141303419314385) (lf 1490998)) (node (node (lf 12550856883) (lf 8707800026287440527368) (lf 12550856883) (lf 12550856883)) (lf 6510288969) (lf 16980599027) (lf 8265006123018195828766))) (node (node (node (lf 7748434236364146507923) (lf 1004407179635572744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423205656265465914) (lf 882798990016872490) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 15906709733) (lf 3162419)) (node (node (lf 6510092313) (lf 1004407181917274154) (lf 6510092313) (lf 6510092313)) (node (lf 15503794375) (lf 8560172060188781084734) (lf 15503794375) (lf 15503794375)) (lf 13503521126143666995246) (lf 3449251)) (node (node (lf 61027123601455) (lf 1099005867393450088) (lf 61027123601455) (lf 61027123601455)) (lf 7584096337) (lf 68727597867093) (lf 136352864600136)) (node (node (lf 16443023509) (lf 855761998687207438) (lf 16443023509) (lf 16443023509)) (lf 778333) (lf 1153060609606910172) (lf 102266258800686))) (node (node (node (lf 3691241495) (lf 1004407180038225934) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372703) (lf 1044931877553012784) (lf 106115691372703) (lf 106115691372703)) (lf 15638257863) (lf 3457353)) (node (node (lf 3825524773) (lf 116010288382000) (lf 3825524773) (lf 3825524773)) (lf 128106595147973) (lf 62129856946257) (lf 109961363914776)) (node (node (lf 131403519221927) (lf 6494001586253917896712) (lf 131403519221927) (lf 131403519221927)) (lf 102762974726248130400632900) (lf 16712130803) (lf 138555109113976)) (node (node (lf 135802505339063) (lf 6494001601647080685604) (lf 135802505339063) (lf 135802505339063)) (lf 1663131) (lf 141304224751809) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p19123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15b422545fd882617f421a47578d561ab437146d588461d5a245c48b09120ed2334c4bf09e1188624586208c9b1114321c01f01f1097612e866280cf117c252400388c21292000c00112f2000c4ce80670222264a31fc52509e118de31b863e841714dc092c45f09021292033c067000626740008979024a03fc4c24125800626740008979135204644de84811332190c4b689b5007e05a414a8243024a193c32686d70dce18fc334820b04be003c0a38971137e174436a44b3896605b401f8128933305f44c6c481167d19be361866e90c711ec27846d583ae270a323c03f02ca04a2321c17b040a03da105c003133a00044bc80e308a203fc4de820b13090986208838c8267106c2ee4003826626fc000897903a2270c22d8003047e26a42e882610002190c4bc4133828e04ca321c00f039e25c2130c0e30c7e1b5c33682608c772cb409440658836030a001c00112f207444e1845b039e25c400789a90266038c31d86e70c8e19343218065039607ac0fb81f9136a2614001806782722632001c1630486049c092843b000603aa032c00112f2116c00780e30c821b0c31680570382019c09c898d06fa26dc000897908b6003c071863f0dae19b435d806508c611a44de89bf0ba2098413184fb04860a4c4e089b503060a22368c47d089519de15c8181037113ee27d89988c8704cc0e78971135207444e186770b16070c000897908b6003c071863f0dae1aec32086c30da2190c4de858d138a0afc11e80930aa2110c31686d500ca158a430c2e100111b560008979001e157c03446778aa21124221800112f2116c00780e30c821b0c36885610b9217342e889c5137e14ec26c46438aa2111c221800112f2116c32184a50b1616b42b085cd1389190e000897908b613e42958537138226fc2e88998826700044bc886110c6264c07e8115130a26f40fc848101f6001c01580290266072c0e781d1088615644b889c3076a003c22d80e30b5e190c25486a105d22c8433b89b7059f0df41674133932600044bc80fd130a07e408a89bd090203ec012896d01ee053411f81c7039e07444b889c3001e116c593898d01c604cc31d863f08961b9c36b845f0c9a19b436a89be964f00fc092864f0dae18fc0714999895e132236ac23f1672263412589b513520a5c2e8825e84bb1b5c336825c879b0f341da46d388c2129a226c51f094d082e240800112f2218443180e3089a115c22d845d137e270c4db85570896133425284a70b3a2c84105802901f5188601580fa8b77188436a45b38b660e842dd46b58dae1ad230cc64d0c3219a4131465f847e097231bc6d70cd90336066804c8c4f1b9c32f45e38c4e18da000cb2f138600044ce85e30aa61b4a2f1c001133a178c369c1cd1331178e4d485e312e2016459386190cbe06f4122813d1319187e2b180670c3e1b4a593cb2f138626a459389bf0ba2114c2f189710d9a158c1bd837d136e2cc623882d8964f178c4b88001133a26a459789c3027e07344c68b27133209142a98059037a2cd433186d70c9d178e00081d91339176e2ed83ed0bc52bd632686190cd2097235ec027076918ae01583b48c3b11ec253461b88f612922b2c6c30da100060a1899313520a9459789c3027a05244c68b27137e1744000897103a626641228b351662097a000cb2f13860394000806586f60df416c89b6800b1af430e866f04c500060a189931352052459789c3137e17440728453027a26342588b27023e04144de898515ea132435b86bb0c32186c326862b0d9e04a42b28001000a089c0324af589022cbc4e189a9137e174422984b1028613e457a84a50b16159436686190c9a2cd40948243007e26d44b68193167d2cbe09e8b2e967f009407c4b3d81ee111409a4b2f964e26340a1899313522cbc59a864d03b618644ce8669054a0972597c98d048a2cba593c98d0286264c5938153167a00944b64b3d931a050c4c9814d164e055407c848713811afe31086be96771b9c323464b8c36192a59cc4b1024d2cde25a84f0966b049c2588149137d2cce02c81ba96632cb43344b2f83aa2662317c47105a9187e30f862e965b1b9c32646618dd21982595c3cd165310641c648438dae18fa3e9c4570f93003c07147c78c9a1b9c35b475788220f2c21946398de618e2370c6e106ba0d543b346e18eba0d643ab467f93522714154899c8c6b179c2f588248c4b163428585cb1085188e24384b509ed0e5e3e987c909221f1a17dc6e10dc6188c312867f0c6a0bec1cb809a964f26144c9814f13191f4e24984950fa512b629f84ab895a10fc2554b258a8a06e24bdc10901fa25ea303c42307aa181c21a4b238166033a584c42516112c8618682ff07692c7e14788a28b8f09642e385c508952c763b380430e510e1e1c38b1b88da0b6258cc4bd0976100a58bc3db01512c5605a800896270f6c0554b118d4a2c3e3768692865f0c84197468f8c4a1a3a586c5c3161704b412b4b0985ba0d3a583c2dd08460d8c1a54b058b86178227ac97f131e04344ca44f3897e04d2129c4f5088a13ca056c23307ba02aa051c0ad0746028a128c25308020942581c4b109912c0623a84b309c12bfe23084a295fb133c26b844a95f702ec0684af98792087c2ca43df8ea21dcc06e871887230dcc1c883df07052bde05980d095eb27044df85011325) (ReplayFast.packedGroup 6 0x2ffe3a286fb8df6036c3874bfd979612922ccc7570b3127fe08789fe97f710441e58b8688fb11f42c44bf986be1c125fbc40706be10b25fac04900112fce20c839897e312dc1924bef811203542eac08d001102e62de85d4811302e404480d08dd302e43744bed81122d425f5c41b174f02cc061433d86420cf24e9c4d50bbd1e5e0468ba68dcb0eec1e287968d331e0c2f3877c8c630f4c1b484388bc702d42cbc32508050e6605b80c2872315f45ea438587462e1a177c8150bd22042176c15d02be055c4e942eb86e60bac3488699161e0e642f186db01360bbc2cb42eb86e60e441c282ed013618c42f183990dca0baa176c2ed05e60e6436c859686070c4418183b497d311fc23e83b486930d2c0cb834897cf1e8c06d87d4979711845e546378c6e098a5f2c42705212f8e4b285d112d12f86166838097bf15f439f48038afa200a5eec5950eaf1d5c2164bdb8e0e1c6406d877297b3170c2ef814104b10cbe166832e97af0d9c21b427984f22c2a5eac3bb0abe10341c14bd38aee176a5e3c2310b062f1a5e8c55f0b292f3e13e82c296ab08c45aa4bcd8ae216ca5e5c45f0bb52f2600f803485d70bac2cb4bc78c1226f25e2c0ed00112f0e25a844a9783089c248859a977f0f5c5dd4bbd88d20b52173c2e707692eee20a8b86865f102c197868706fd0f962de83e487c7131c1f1832c808f011c0044bb988362e4e5c98064976f12545c54bb5962a030a0e4c1c90ab52ece0418b2297630fa4061438396da0e0a5d7c07907152eb60248b229757023c59143e387c6174a01bc01b006d0b8601182e092f716140e1855a8d870f2c361467b888e15ea17ec2fd0cf60dfa045c08b12f52e2610f8b8897530b741a54b11972a1772360c2db0675024604886c08d972c441bf46878d0e1a5a17bc40b059a0bdc1c0468f8d1e1b2a5d3c08900112c7e1d18b2292f7070402f46f388da0b5217dc2fb0b311bb620a84328dd3022402f424984920f92373c46305a91b7e24782fc8dbb17a42af8af886730c8419c46c985ba0c62362c02107690fb61f683888d87104421846c18116002217dc3c705f51ae62138b1e89f7113c27d441f820e25ea1c2c37307090cee20f833a87070dcc1c1437f86e60dfa216c41d0859032621080c88673107c19c433d883e0cf233ac6e90ce919ae374866a8c7b1ba431e46af8dd21ae2343c6c90d0d1a8636f86dc8d3f1bb434f46838dda1a0a1f2c6f307c919ce33986c48c531a84314462d8d8618b221ec6e708791a7637386c0887b1abc21e43e58d3a0f9234fc69f07c918ee25885cf160618ec35b4361883a0d825d2c0b30106034257cc57d15f12e361ee8b8c938308cc4e04b5b88462d6a591c4271645156e1bb855a80bf0de402f4437884610da219c423086510c62118430871f0dd41c7438b86ea0e2a1a5c425069510e62118438869b10941a64349884a0d221a7c425069d0d462128350815b021c05640d5884e0352067c427019d034621380d096fb0a0c5be4ba3882a10d621183d308692e8621183d508692e7e20a842307a60da421940d7884e035a57bc42715ed0e361e7841906ea01e41c6457585be0ed21c6c5750719034e21380d2973b11842bd8b9b888e12925ccc07d03e92dce20c837500f22dca378c42505ba0ed2356c30707691a2637886ad0d112e5e23284a685ef19ec17b4b958b8216fc2254b938802178233ec6df0cf92e462688b909703104c5c04b918996112a36bc4230826180421a46638dae198a5c7c5830ae208b42da4b8d8b0608cc2dc4989884626225c5c21d171315f42cc46798d1619e21c0c373070126262098988970f108c21a4ae7859a2b9a5c2c5b908fe0ed25c1c45f089526261eb843492fb271c4be810313111a2e379868a970318045b046c78d921b1a5bcc5770bc12bee2138afa89eb28c409184f48dd72de43754b6d96da16525bfc06f00112df6213808f0176035a5bdc1b505852d8e1ba841900f22d8a5bcc6ed0db52dde03a808707a2029a5bac3730abe0e0a5b9c579071925e6213897896e30f5c5abc08704562d5a5b7c34500a52db658786da96570dd45954b6b87b6029a332c6f30cc9271620a80b3084e020c1eb8af7164610d415d89c50185267620c899c96d307740614b6780e62d9605b80648d3702cc4da43998de61a6c1cc4b2986ea2ca25b1c3d107192d86211836907a610c25afc07300c91a36364868c96bb08d40514b5b8c0a104c21a49c3878a123c2cc43bf8166270a1b0c3bf06c210b25acc481094d2d5e03980a69327108c1ea899296ab160c2da4b51884e2d425a9c01b00712d4613d8afa84c30dd41304b4f8b0215fc2254b4d80e200225a5c41b0b861772367c6d70d9d2d260b68a82968f0dd41c6438986ea0e22355c6ad0d550b8617083b4889b11ec22f844c8ae715a42b9844a968b06fc1284b438b7a096c2ea4b41846e0b1259ac41b0bbd2cbe0df8254964f0f7405349c58156006c03549c3884e09fc04780d093830f744b649bf882a030a4dec3d9094216e24dbc081010a0022305c42307aa182a4dac0730185267603a80c280d701ac00445fd884617f24c9c4150869261616e831e8d271bb4375460b882a182c21a467b8d261bb433d46958dbe1a524bcc283011e2bea319c6930dda18ca2fec3d50bf925c604180a692db021c05345678ace)) (q (ReplayFast.packedGroup 6 0x252c19b8b00912323ac5f188a303ba074408a8113112224546498059048a07ac0dd48eb875a0ebc0ed81d5041e1ea23edc92f084a0eb41d78c750c46121c4a780f70ba2254c0ed8c2882bb1f6c0ae815311bd1f6e481816911a109260df80410e5e092461987db117e057445a47db82de056448147ab823e048442c47a992062484082811d023e1e3e64988be855b108c3f785e90fed096e114822b0cc20ab412d89031222240414d87e68cc30fd41f98b2e84b7108c213825b0c931eac3f080db0f1d096e12d8c4d05422522156c4270fb61ea406c878c837f1724211842711d60a3c1468c3703d608fc0df8c9d045a07ec3098c7f12b630c46518ca50c9222d446688c9055a05843f346498c9203f40ac8c9518761f9a324c01911f2243463d817308f20774075888f0c9219845994ca59142240407e88bc994723ac63bc139186d256e639813b18ee325408189611276173c4ad4c9d91d6308c213828f051a06fc1d783ad042230dc0988c9d183d32866508123022e2292650c8650232213264fc5ed103d32762e483f3075a108c1ce80e518fe077c309897b191a16da60fc13917c523ae47582bb057a307c48f8be31846077c0a48c97925617444934c1f91d60aec15e8c1f020a325c64188bc992f23ac15e82bb17c6325c64dc1df1845325e60f811f023a041447582bd05762f8c0728c971933074c6114c9787e60eb42ad814912be3244646864d10ce17444354c91918e17444654c8d8902112a642c4250a4e094a4afc95b0ba2257a60fc8eb057a0aec5f189011846077c48785d10292242a5f1cc1117c6307c47e80ff022e32125f1cc1119222262475c8eb191a2f8c0d28c11183e324644e8105023a224c640884c983f03f408881131172320442c4be3991a23ac6488be3192e307c0a38898992f051c47e4c1f81fe045c0a38c8490af0eb421183af084e0e7410281e103c6119c64b80ab10ba215c60f8852992f007c07c8c970069321660888b5190221525f1cbe3190a325664a88ac990b25142e483ad01fe045c63b820503c2321400f80f9006a10fc64bc4470902304c03b857a990b321442e4c919932051c64b88ad192224b264ccc11113223f424680ff022e324c45a4c97992a32445f1cbe3123d324608c80ff022e325a646c3f5084e0f9c1148291191a2da46484c97992631da64ac8a10b9e229a649c0f701ea120400f8864992305044a2486d915a03f408988cd10da323e00f80f4991b0fd41f98c8b84b232260e78c2291d70fd41f9842718fe23ac11481cd190f096414848eb91d6247c0a189011906246e08288bc91d705244754919922224b408e811f020a21b44b08c81119923ae63f83f507e6108c1d78427073a25140ea81df04b2029c47585cf11ea307c48d48eb8846109c48c88ea98ff04fc09b8c7f18ee25140ed8c8318fa2f8c08e811f190a007c07c848112b6173c4b04c8590ce173c4364c839202247c08e811f10ba24ec640c01f12c7120407c494592c625144a485cb127d31fe63f8901129224fc08285cb123e076c4a24c7f98fa04144b181db17c7249c2e7892c92c72f8c2e785cd12c531f648885cf121531ee638890098f324ec4af85cd12c131de45e88cd0b9e231a63acc75029630c46198c7298eb109461e862318e731cc63a8893022a231263ac10901fa2292639c8991212040c45a4c719222173448749d387e60f9c4e94c6f9126056c4544c6d82d605a44424c0f82c6303c31188b498d70f9c1ce81d303aa2d1a14ec29d12020a5447e424b884e092c14642498492316662c815f18b5316662c8902849322144a8815d1219091e123824898d3240c155892e98cf116c2a985608ffb109c63387fd04d61ed2633c42704ce09bc3dc4c658f5a09bc3ec4c6387ea0fcc213828b051e3186096825898bf061c60c4c5d84ea202a62dc14d02ea05c443b8c19116931660a6816102b621fc60c88be98af09dc3e24c55803e314e24380f8908317e42f7884084d3109c13882690f7131462118c4f8bee17ac4204c4d925e0ab44aa4c4b87e6108c1f386150c2e15c42f04c4991de054c4424c27884a109c6134055884a109c00d8054853b0a5c14e891e988f10942138052988b108c30782370c29310e2e78954986f109c61b828e98830a9c47e4c3f84ea1f7a61ec47b084a12d428f84ee9877108c15282ad113a22b42d685330c2d30e644b8425084e014c437872f02d2228c35c8c3798560a32335c66b0cb130d626a86169867109425f848709ed30c621284bf08f613da617c229042530ae1fa83f3185530b62dc85b5093215ca615c1bf04b130a60ea820e984f006c0274c25827a050c4684c2387ea0f9c0614c2187ea0fcc211842707ce030c03981d304b22ffa48cc919183f09145ff4c1d83be030a60dc487167d306621284271829305e0a68425084e05744428c15804a0152608cc11124a23f408a889c98270f742dc4c119822242408c88989823044408f88a4981f240c468816b121930361ec83dd0075302e0158025069530261eb80a6980f0c3c23182d697cf118c18782d493ff2f9c41e497f836e06c427841e78396079a4bac0750715105e20b82d888db11a423685da92e725d408a8109024225ca4bac9750236040c4bf497593fe25d2602c1e900ba072a600c3c106be3002601c10302122822600c5f317b9) (ReplayFast.packedGroup 6 0x1864484812310aa007c07a82ed11a204fc002890a8c330ab4021890d17c6311c43b81f10526057424080f7184a0bb625986510cde097c12182451206081447c4043855a23f4623887703e20574212842704a630cc24388d101ee03e4615801f10aa048c4848c8513a60b0c10288f9048a203c3ee80430f6d0ab60f88c47084a06dc12982ed055a050c4544005800a13ea156c15d0526311c0f8813905da050c44b861905590bb60ae8139084a06dc129829301c20ab41768623103204642d288e69033235c30cc6190965188e21281b704a60bb424080f9003e188c08b85a511ad188e42985a582da1cba176c9290232045c4ae8c8110d10ab643c886f0232045c4408c81109507c662381f1084a06dc129872f02720ab444288c902ca23ba156c2ad02e6059c43a42ad90e205b445841f1988e21dc47e88b5021a24240f8817302ca243461888d083e323f445a810d121207c44868c85059107c66238877116a006447e8be30526057423c81f10966096e09e88d083e3193c328864b0cde03ac12f81eb03e208fc5f2890282bb0574311825b10ae0ab443b8891165e22d460782ed11fa042c59942ed8b92311411b8c7b18fa1184033844509b10ab6212825b10ae094c311815d0b4a2cbc1768819055a221c6268c271105221e443810502b624a2443c8b9023a015442742ad9032057431185a5165e0ab444388b9023a309c4274887820a041c6138858855b0bb42d2825b10ae17246228229046e3134156886c90330bb40ae86230b4a2cbc438810501fa21e4626886e85db0574311825b0b4a2cbc212885704a60fd41f988191232221c43882ed020a03f43ec887910de073412a49199032109412985c9117e25443d4815b188a08dc1568954910f0574311825b0b4a2cbc212885704a6321c2d2815d0c462cbc40c83f507e60f9c3ec825500aa220c0e9839890330eb41d78c2e8b4b109412d885704a617242118615037e20642d2888712ce255447a816b052e1f9a12dc62302ba21f4480891b18be221c4978b011232096a48dc9011906246c48f4c5f8c4624040ae887d04522c046268ca51853009407a4b0187ea0fcc49789190fb2095412b81cd18be0154441491982ae054445e8c5f11b5215e311815d07ea0fcc42b8b2f18522464438810501fa21e44378229039a313443f825502ae1f6248ccc2902ba188c42b8b2f07ea0fcc48c8c73184e1eac11481cd189a095458087d902ae213c09088c4989b073411483f507e6109c15d829118fe096261fc3f3075a109c4bd855b038e0a4248ccc27185205743118857165e220c61f89190a6631346218c910ba2041c4334c4d9106188c1d683af03aa084409e8c4c990f055c0af88c8989b0fd41f9825917ca0b0248cc15d0c462cbc1fa83f3075a0ebc2138c7f12320b0c2e68c4303aa08446434c43925604144654c3f82ba188c42b8b2f1852220c61dc1d9184530a60ae862310ae2cbc43b88b5181e30a442a81010216226447e81db18f6243c29985d1121530a6311815d184e21da60ac1db0591303e45a8909021e2cce6138854965f10942138b2f182a21da597cc19165e220424080f701f208a400f8879023a212a597c11f024221e442589538452323a3d5c9530f562192580c85f024225324adc29702ae1f9a4a9c121023a2492475c3f507e6095c45888eb117d169644888190b92108c62f8055110631fc09f861312a6324442785a5023a22e24a9c105020e042442c85ad10c9224640c88870c46172421188910c26245462f88b500aa2154087810b121216b447e491592060fd41f988d104ae23ae12182699016092613482489123188c40c8887120610944888c7d05361f9c4488c0f11a122463118c7f18b631d448648878c4617241d68423075e109c1478c370496317c02a8211045a184c63f8883116a215408088989107220c07e81071099220e427811311252066311815d1031215e311815d084a109c029881990ee0aac0ae8623084e109402988770e421f7e0d387548c4705742e48425075a108c1d784270c4606dc029887d0fbe220c2e885cf110e222430985410b4a220443c812302320434425886f10e2007c09b81d501ea30dc10747df884e1094029887d036e04ec2928c3710ea21fc63682990fcd188e0ae85c9084a109c129872f0372014c43e88850c4622242e78883028a04ec437887502d6059c43f8871057221e408c8117192630ac42b46238b92108c15e82bf0c1e21fc43c8c6d10ea04dc09d886f110604642e888810b46221a0dfc423037e2094138c5f1107906fe21185ef193d057639781bf04e224bc0ae84250272237c0b6816512a222fc12986230a5e310c4a7427182ba06fc212872f02ea05a413681b704a604e4477426d884e09c43e2826904da19843da4271884a09c43d6c04310310a7609c825684931f7c213826b0f5905760df83f507e60eb41d7824904ae057414e89030fb2096c5f187db9932083a14ec1bf049205741fa83f304ae1f6c3ec825b053a0b043f3425b8b92108c114822d0c26096a3ecc4270f5a30fc3ec47db837e172449787db117e041407e81091242228c4a681db12a617342e88955129e14cc62247db837e092446f892f02ba172421187db12a212cc32786550cc619cc44889530b9a17444aa894f11d6185462282c091d713e42998539129a))) (q (q (ReplayFast.packedGroup 6 0x133430a84a50b6a14be0eb8c228a070fcc1fa8005025a322a078c0f10011136e44c8855023624221d5c48101f50bb61d5839d090214d418d84a88563108c309891118f609b214dc29b0556310214dc9010562247a14bc01f00360672125c2ab129109262118c5104da07c62f8883e838300141fa83f304ca2c2c0a88265000a0eb41d781f10426083c07681c1001107c600283ad075e308c0e7806f178a08520ddc3f507ce2da20afc3f308460f9c2ee8c350bc105763de82cd0f75054621387fd02a2055e62e87c482a31ff43ff4137826e23f444c80ff116904de09b8893022222e209bc10501fa2272094c0fd119903ce08a80fd0226253402bc8bf10be01562408053803e03ea021c4b1025100160298c3b00ae010c00281a500aa1ea40af815702a203cc45c88c91162047c61888c481e7057c1568c1680ab010c5f2823f00a604f46104043800a0694021822900aa2cbc60c80530592015c0b08153027a312446b8c85023e239a02bc05302ba0fd41f38c1d07e60f9c0a485e10e590156021822900a60ebc1d68c990421010e0028057034a010c155891a8087015c02a8053000a06941fa83f3039a07ec12a804318d1015e09b805503d6014c0728005034a0574213891b03e20a3461b824b047e04c412f866d0cc6015c079844b187e15ac414405781f2120400480570376244c08f891683e30eb41d78661041e010c0e18921023e04744a6885f0c9a323209bcc3b00a501560298c3b075a0ebc1098211049630da029c005034a2f8c63a8053194a04dc114822b00aa03f463782ab0846109c3244055800a06945f181370452014c4418ca518ea232402a82ab0fcd04de00281a500a6329463a8be302ba109c0f880fd119204dc14788bf052e092209bc00500a6220c0f880fd034a31d44648055194a2f8c0ae8293046a04dc124405582c20154438424987ea0fcc45f815f0fb208fc12a825f03a2073c33688cb1116210c22d87c883e3001402981a5194a31d45f1815d07ea0fcc1f38c6f1152224c0f88235026e228c3ec87f904aa095c0e881410bc107c64ad86b8826f06945f182bb10da1fe428489d305d9014e02980f701ea120400f8137114a04ee090884c826f04540898c9280a706945f1822903f6198402188a3022a044c1244005800a014c14d8c37026e04e447e4137800a0a6c61b81f1075e0eb4029824b042230cc213828d026208fc0ae813b01ca04dc09f88f9121a242c26d844b193630fa26dc1eb090203cc004890900ae13ec0dd86630d7504ee26d8005053630dc0f883af075a014c12582111866109c1468131047e07ac0ae8be303c6226c454813b114e140c297848101e6229427d80090d6e015c31381ba8a5f03e4225801f08c23282281c4230ad615a4309826d1159136e0298005053630dc0708c1e853707c40298005075a0ebc330829b0426010c49088a30232045c124c94d1902217a0f8c053000a0fd41f98427051e092414d81f11242228c07f8119022e1e3a14dc1430493014c002890117c604f448a4053800a0fd41f9842700a609241478903008609540e68c75121a316463287e684930014029815d07e6108c1f3822d0492185c30984f909aa178448581db03ba31d444c888f121a115c3e984af0c8a1afc2644249845a0014029815d07ea0fcc1f3891104da2da42ee405382ba10941f9842707ce092412985250a5614bc29885df00a60a3c61b822d03f604dc1368961119a040c456426d9052314442440538846014c33080430535014e213842500a60fd41f982ad09b6010c1368255110221c40e6810310dd136e211829b925e25544a582af08562072136c26d0ff10926212842700a6136c442824912a209b4397424989b6092414d854112ba109c1478c3703f604dc464810311510a6e213842500a6136c442896718ee250c4a8829b04da1f9a26dc427084a092402984f907ea0fcc26d81430272051c61c8c3704ae010c4978955129e237c43f8457007e05b431d44db884e1094124805309f2057429d854102720fd41f98c3704ae010c4a788df129a21fc227829d96061f1c259424987ea0fcc2118c770492312c30b8145027608b42d68257008624bc451894d0206046c4758c8f10bd09261f983e7049209a60a385de849309240ae82690ff220a44238425084613742fc883084d331dc1fa83f303e22552124cc7707ea0fcc4a881f1853a010e213824904d2315c3f34005884a0fd41f98427000a010c0f884db036e0ae4029825312a204e44778257048631b438f44db83e20014021822902ba10941fa83f3121a094c63a81cd11f20ab445a84db0576180c48182550482205226dc9d3100e03a43fc42ad890e03da0f8c005046e08d4114815d09b607c4156850313a6201c3fc85a501d2234445a80f701ea120400f89090a92215409f811b113116960b68167165e22d2281c2bb0c06240c62d87f8855b00141148235046e07c415642ed8846109c4ff42ad884a109c02988770e5e05d40b98903116a0aec07b8911090224242818b1d0e2d07c62128423084e06dc15c82bf00a607c44448bdb0eee17cc4ff41f18e5e05d40b6813911bd010e2128427120206dc15c805304a624bc43e894302ea1cba002c425188e001443e8901036e094c4a181390b4a236a002cc47052605740f882ad10ee2f8c47e8043121a) (ReplayFast.packedGroup 6 0x178415d8141029203cc26d80e101cb045409d40e180a60494089886480ef1204093405380ae00541f9800507ce014c03b87830bba178430184cf0576109461381410496066424384ee80ef014c03b890f1202015c00a80050b9231c42e882bb188a242c290824a80ef014c02b80150452038412d80e5128a052403b40e584b6172402b80150452071c00282bb01ca311212dc057002a071c070805307e600141f3825b0576097c2f08c3d0495097e02b801504520fcc1fa800504f2081461d88a284b7014c1f383f30bba1e0a0e3c3f507ce071c00f8b7f018501de45588a10b9a01da0e3c015187631ca0e0c48701f504de1f983e7027a050445585e10252229a092c057002a08a41f983f5000a09e4452893b129a05240e340e180a6015c00a8229000a04dc0708c73003e03ec2438115024a0fcc1fa827903820aec4a681c70497309c0a0819e838f0fcc1f3895f0bc208120e0cc73003e03ec243895d024a0a4c0a6807718f21424177413780ae005411480e1022a049407e805307e60f9c02a88cb026e0aec2ee80770b9a1e0a09bc057002a08a41f9800500a608dc1f382c701ca31142f0814101e5049665280551275039602a8527184e068203bc8ad01fa0454466805512c1014e0dd8015875a0e7400a812500a616dc0ef80e511fa24240868123116a01dc42a40e58a761eac03bc3af164e2f22029c12500ae00541498005029a0fcc1f8813704fa070403b8481030a064c07d801f01ca052402984c50ae6071c08e8929192e140417741c790d221ac28085d105dd039603b800500ae04dc13e84810322064c0c281c1024a039400a88d1121a21dc259864f0d9e05242c583f307e2242c26285730896243c2a885d108a6158203bc00500ae0494072801500ee071c1258609029204f4613890b033a11ec2538315061e137a125c2c900ad071e0928149000a015c09b827d038200540e3824b0b9e0ac42d1825a8497071c0028057026e09f40e0812501ca00540a6824b0591096e49681051199092e03b82930c120bbc289850104b60414494824b1245096e46188c904970c5430e415f9206243c094890a80ef01dc47e8855021622d209bc2c100ad04a62e88204824b015c0928004802b015c0028015024b304409b8481024a007c09480fa824f14cc0334125824a049c44c811710a9049e08e81111099049647e889d0226216200ac149002903ce61e8533024a066a00ac15f0382001402b8293029a00540ea80f3121623e412d84b1048a2bd409340f3802a07541d783f503be017c00280f3049603c40ef81d502be07041f983f5000a015c13c8423075e109c1ce80fb003e02a45ff8bdb04be244c12288d684bf089c10e86f8849703cc00a81d5075e0fd40ef805f000a06140c4824b001103ce0728057000a01dc29d813d184e067423d84a50a4e0b2203bc077020a041c42c407791720474427401582be07040728057052600140a683f3075a0f9c1ce829b06f631ac1c48b470ab601dc00a80f3053a097c0e3c927020a231a079c3f307ce17840e083f504f20fc421182c30c1e071c225812f01e50a761f983f1030a064c2628bc9089612043d5425f8a76310c158845304be22e40838be710b1097e08e8105116e213c2a9830f0ac612ac2b284f90cb606ba00ac39d07ce0eb41f9855b168e0dec2f081c107ea001402b82790526053447e890f121623e42e884530aa608142b189030d9a16ec59d867104be0914468812f030a112c5a688b508e600540f780ea85370fcc1f385e102be070400280570526108c16082c90c1e13e414d88fd121e242c2e88453053a22d4085810d10aa2424603853f09bf24141958906853b06140c8819311a221dc14e890c8537108c30784f9029a0a6c02984df05de0ac42e8818501f624ac14b811d10d5137e0c985270a75014e493811d020a219c02988c6853713e40a6829b05df06bc33582628563310c64885d1020a249a125c025027a067a0e3c4f9029a11cc27681c70496081414dc29b0ba2249c08f810512be1204463429b9256310c08f848112bd08161028814849724842818105090222fa102c427100e09d43eb41c7921e242c48685d108a612bc26486b70d3a137a0e0c901123e047c08e81051276217402a88bc82bf001402b812984fa0b02079c4e90989015e00281c1038e03cc14d8057120604a41588c9b0562109c14589010846304409b846101de061410284a511a2052c47c853309aa091448882ef101104a60e384270382015c481828b120203cc14d8005025204dc0c2820511a223e4122880a80af07040e380f300ae00140af80ed16fe308a02bc4270516015c281412981e60eb41d7815f02521f6a0afc0f30ad2308a094c0e5000a0fcc1d6839d01de06140c98c9b0b6a25ec1f983f10846112c26284cd15fa1852079c1c70382109c2d28c2303b20774094822d051603cc45141298846057c309824b025209b441384230c3317a440f4129884e2554456828b03f604a2125c4230c26092412545a5838e07042138903051608b40dd82b182be0ac22b4c3ad075e04dc0e9821080af109c14589031242041408e80568a7714ec45c8109124914ee082811f1189140e490811f1299071e00283f507e604b412c8c990a060fcc1fa8005025a09640e383ad08460e74608814b026e117c2408afd0896)) (q (ReplayFast.packedGroup 6 0x12445678ae114d62bbc121816b0f1907862488aaa83ab2aac508811b1341015e20a858b0b92030c05a83ff07f601fc234839905260b241608467098e2e740f081d508de15ec09e8447089215442aa8b1500ae092c2488227043a2a645678a6b048a1e42125c42304fa02442788211167e00ac1da835107a610bc3708aed04961414547405793ee2a8c54b852100b2015a0f0c5c90b160aa40f0843f0882110c0e5827d09e217342488a2502222a422e6ca7715561414557452f89222bc2234c0e70b990e761ce812688cf01fc3be439d879609840a882cb0aba1b541a98bf300fe103c3be84c706660e7434285bd0d420eb43c9439d881e0ccc34485d2841316f440942078412081c1da438f8832076c297430f873a100a0fac46708d20e3a073c44308921362064c9f7012a268203fc0c50b4a18345cf8199007a184c385860d17f6085c20a80c3015e2e1c1d1839f173e06dc16382650afa105403f86d915f20c3c2af84950eb101fe03f86390cca03240fa804101ce00b60168bb48c2703142d2860d173e2fec0cc8229042e0bbc5ef873307ea1cd2058c4210161178e30181988b9f05040eb825884ef204413b87ee8a5f2cac29745cd88ce15ea2ddcb2b05aa0e3a2d2c58f0eed168e1f583ff0185166e04886f0899b13342254593816a022a2c7c1250e3915a6386856581b61be2124c971003609222b1c07908322e9a02dc05b15ed15861ed8b568aaf01cc5ae44db803e00e21e8c07307a10ca63498b0f081e0eec2af837f0652136a29dc3db08b6029c04080088a670d6c16686cb08590f461e88453133a116c58a434d869a0d4416e837086530ca42e9452f8c5e0e3a133c2670f71146626e833d0d1e146219ec4dd0679149e05b85c318c114865518a5b048a2a5a289c3790bc50a7e0e2805f8102017a078c0f101f50a66289829f053229ec542837d13e5144e28182ab151627d41be8a888a0727e4559837d1575099e135826689ff0c7c18d846305b1114e0c183d108a5137e1af83590ec9136e1b9840b0d3d0f9619e868f0a350e4e2c983930b3502c605883e4898b07a40f08557039509be135826f0e61116e04280330149114e379807516510e161428afa81a7034c06a83ef0709107e5bf80648823106405b8079018510061e9836308650fd620782cd055d0f3620a83cc87e310542ae855f0ede0f361e58079168d0a1e047828715ed02362058be080b7023402d800884cf099c3da43af8dea037438143ad87922f0217bc3b905ed0c3e1e48b8885df0f2437242ed81062d420a8c3cb02a10b961eb8b5a856b0d3c172800885630dd41e642af8abe2db41bf42a983d207842ab857a853b02ec067429b8c0a2fea13cc19709e109d62ff826d8ae2176a134c6090591097e03989c0830710640c1425d879610441c4425b879610445d7420b841625f4087811b1409095e20d80790af22e4a126c0730731092e5748a8d0a022baa124c3db0071085620085de84272da42ed420b938e294c0808a26840b101c600417992e605e420f8a030226261a0e3c5710bb608dc0a382c88387100403241bf849a100a0dec135029506ee2e185de833306dc164418387a225d20bcc973132a28340808a3082ef05142ed415f86ca1b220a8c411071504ee23d84bb089504de0298900825311a416c41278eee049606d870a81e71d2413a873e81d71094211836e81cb131422540e18b5a185a03bc1d9018500660fd8015890203da002c005002a06cc0d880e1000a005403b818302f605e40c081b103660534213812501ca03cc4a488f51112259c46684b308f2006432786510c9619bc07581eb0cbe0a2a072c125000a005403b8183030206cc21283f508460f9c0a380c306de049c4b2888912ce256427f80e4824f01dc002801503620ad412482af123e073c1168c62824b00541f983e704d1039619b876680ef001400a81b103660fcc1f38077024e248449780e512aa0aa40924127800a00540d881b301c20ebc1d68077000a00540d8813702a2084c077820f03860fcc1f3812715fa177a093c3af075a01dc0028015036204dc0a882130252049a09bc3f507e62c2a094c077000a00540d883f507e60eb41d7817704ae0544297820e824f001400a81b303620eb42118427073a16d41ef81270c6a25144968969028a163c456896101fe082c4664127884e001400a81b108460f7c1fa83e704da25244968299044e26d43ca407799120f9c07283f30252177c0938005002a06c41fa83ad075e09540a8807702ee0852094c1470029049e0728005002a06c40d983f307ce24bc4aa82af024b09a4079c1bf105103960028015036206cc070c147189501de0028015036206cc0a8822d045601dc2118427129223d41218bfe80ef06fc136405390ba044c4504015802a06ec029405784ba06f2029c01500ae0fcc1fa800504f208a411b805301c2039461d8855121e2404149889909b6040422d800b116a038c320866f00ee0aec63d826280ef24040af890300ee31ec10240e581c2014c02b801504520fcc1fa800504f2039461d888302960614079811310ba217c435812910cd03ce4508137114503960298057002a08dc1f983ad07ce0e740a4888301ca120422f84a505da133422582d90ab6073c5a340e581ca219408988a481c3014c02b8015046e00141f983e70bba) (q (ReplayFast.packedGroup 6 0xc9625e83248f2b18445df40d1816609ec068431f87b20c7a3c9c3b5060e02aa3c8ca63148605944f2478f95b629a40b38a4a8317011c0c580888f1b00940c380f483970b340e542ef88160bba249c4930ebd1b1604286c48edb114c169476581f6027424540c9819603222e7c5cf16c91d660eb8b648e6b045c0858a008e5b290407f8a1685fb0b3417e44d189a22f4a0adc15b09c1034620a872c817709ec05d80d08bab016c5f540d197da1754068473384f60b122e7c0b70bfe170c0dd85cf169518c630686308e5b016c061472585020b02142c0bb05091c7e20a8606850b0a145864701805603e237ec9b70df91bb61eb86ec8dff020c37ec07304722c9a37cc283174900ce019806a8dcb023c57b4033810a00cc58946df868a094a366c187131903961bb83f707f203922cac595103d1b2e38080310eb119262a18303095519161d182010d7117e62fc86450c9217cc40f412b896204aa364c3170d591ae631080fb00520ed234fc69f0d721fac2f587e08d7317c42f487e28d3f1fd43f685f70fc91a5e19b87248d1b0ae40dc42fb8bd20bea247c5eb091d1a263bb85e90f051a1610180548cdf02bc00d8ba5009d194e04f80c28c5316bc18884aa808b00fc25980450c52194a336c3db10c20024019831a8cd718345eb4519898e06ac28c466380360142330c0b316bd018e02c8062875f0ebc37e465f93660bcc562465b87b20f541b8432386460d42328c729035a1c82325c00700a117e641388450bf220fa324c8250c8b17d42fb883c8c77052c2f08b050b8204d22ccc3c10b3115fe20a8ba684ff09fc11482c4893f08bc5bb444b8b0215fc2258567093d18e61ea84388c6b0f742da42e789160b9a0ddc41b0375189e11d8c128c4708ec1ee8087015a27042c18b8d16aa075c64082108bf717ec4de4615903617c441d43c7905e17c440b433d904e17c4424426f86b20cf2133c26f04cd07262c281c8811b0ee404642eb878e0baa17ec3b905f9184e1188bce8b9b09f45bd45bb8eaa17e43be4595905217b44124589909217b4422449f893a16ca241c4830b11126e24f849a8b270b3436f449b8936112a2bcc033162d15de01e84ab02f115d6037859281cf15e403c80e70bb50b8e17183b48ab312445c5455185b204a45bc452f98ba1ffa05ec06d0179095e03c857901ce095a017c02f00c2028a290c46309490be616d835505f1146e01280fa85ef0d7417b450580360022261c3bb17a10f8e20783e2895b0f145db448f81ba015a14fc76d059a1d8205ec0bd053d116e1f58b0687eb157c5a14395845625b2126c41504990dee22e80e2868310541cc404d804a0132079c40d01e50c2e2068b4285f71024130c3c117b9060e1a083b480af0e543bb83d7082a10cc039805703060984229830b08b6028c58a8b6880af015c3b74223855623ea02bc0570eaa088c3bb839516e21054126826f05f6015c062828b06f60f5c2198bbf0b160fd416984ad0efa1d8c24882cd15bd0fd61dd86010e7e15f41fa878285f71ddc1ca841500e60f5c17d446d859a11b21fac3f50ec511b61dd840b06fd119e2c385748893218418e442f8aee15ac225439580ae0e521b1c3d306c610c21f8c49107250f862618324872b0f8438542f78816123c5f082f7161e0e5436d89c287c303643aa43ad898e174a1cec57d043216521c1c48f06ba146a19fc68d0d2d0cce408826b103d015e02b877707ae01cc11a80a7066326fc0428b148653122c07d42fb88b62ed2177c3bb0705079600d804c80af015c0f2812705f60bbc198860516b60f4c16884f90b1612ac37f83290e010cc602b81e5024e1c24177c2fb0f062d6c30283d3007a162c27c84ab05de1d8a194c48f15cd0bee385832916b618141e9803d05a21dbc17d876286531dec3068b9f007a1db4169876105f70b3401889ba85df125401889c885a311b4168424b8c0a0b220f0c0b708362d940e781e0848b0c542554209980a078a073c41901cd079602b81e5024d07d621f858883cf03d407b8029091507961e58b5b0f0507862e1825904aa050415d85de83970cc41f0833281cf07d42dd405780ae039c2af876e812f0c24373405780ae025c20780e700c21dbc1dd8b75161e1c2c36d83ac81e70eec5ba40e780f2015a064c33f0805025e0738079012e085c03082290191025e03c80e7042e025c06285a500c218345cf81b701e608a420a843706a6157c177870b10061d6424a803105f503ce01e89cb152a07640898a2881cf03142d2807f0ef9025e04b877c819307845ea8834812f077406285a500ff18340cc4057873a049c02b84670b9201fc20a8399018602d404b8229098e03241f88af3057603cc57240c981ce05240f340af803600d204bc4c703d205240f28415018602d41fd839902860b0404b855f0e02089c21180c9007a00d4010801d07a60ed410385590395025e38589fd012e2ac202bc127082a0e641ce807f0b92162c2ae8469018602bc02b822903b62e7410484c7048614bc15f82bb082a0e640a58135092228945488ae1018e03f44f7818714a1090e22084490af5082610b8243084208240f085950db60ca441a424387760f243cc41e18afa201202bc1270b160e742e4807f08d2015c5ce81430552119c21f8441098e078415e852e83c310541cc8139098e07840d8897f044e) (ReplayFast.packedGroup 6 0x146626a8b0483a3074414c43b784320eda1acc3590a310ede20683b682b711e40ad43a98752164a138c2710b291e4e1ed87928a3317bc28c43b78bd60eda064c42501910ce62fa83388b0f0d5419741c5838a1ba2171c4250b0e0b8a360c3210d8106ae0d5872e8d830d5436048058516099c55e4615807a26ca1dcc61510650b6e1dc835505b50ace1598a9a90072d3c61647fd958e285c0818a4082bf0f640af470191f6079c516445b88b60d8a245c3b509161c02138c84104e2211a395c1a70e550c0e4eb8b4914a90b9e18182e68ff71f3c247883a8fef03f450b42df85be13da069c2810096034a304c34d06dd02ae30480aa8c6b08cc2c18634815708ec1ee87dd0155100e01e89a284ff17fc13f43c588260f121c4c62f07110f861f08402849f009c12780508fa726cc510811b15a91f162b385da8f8729640b289dc8f831fbc2fb87f68f7b15f42cc47bb94ce05844ea42598b8609623ccc4810a351b4611b8bcc84ef09dc3e841a1834204d20acc1591455112e1ee87dd0ace112c31a4681808e2fba1aecb4f0b69072e1ae81ca8cf712d428f88628cf312642b3443f887e19ea322c0a7010213122e8c4c50186001c58a4579810a15e22a0c4330f3210da1c7c23b059100be017838e8a43106c582441f81661e5c5d6841e82672e5409943a7874e2c645a7425d85aa09721d7c3af0a42037c06c87148a431d3406d8710868b0d141b64431884a094a065c1e50c6e032c58c43e9882610021d2c3cf0769033601180cc86370f6418d42419306090452142a582ca05b4523427d9322043c53f4241823628020f6c37703d9083e44f8115127107b625c8b8282f707ec0c88c2881c30df43b740d781c2233c06b889502f6076446a81ed023a21420f6c0d7112a05ec0ec88d511b2038446782a507d20fe40ef81490bc223c447485d10ea6074c10783fb04b207b413e811f11c9083e46a80e1119e041445741ed91a623541d383a911ba083c0f682410ff5038606b81431129035e06b88d501c210c447283a5111a027c5e48103115d10c621883a5111910c60708375180e238406b88d5013e00f401a8315003e238c457832b11d2051c07e88ce874b01840bdc3fb176103862a0817b11c6038422f846311d20cac47040e18a82214408088af090205ec21888cf01ae23541cd852101c20e9425281b10b522d5400a45218a6e14ac072417b8862233c2a088510cf210c446780d711aa0fec1d4887302f60ae4322417b8a8210c4467854301c3214421888cf01ae23542a0817b0372148407088f28cf3266408088ae8a83239408d88508863044c428417b90a205ec08988ce82f7214406b88d5086205ec1f4839b057e2e1a218c43102362392218c3e9073615042a1843082f721441fd83a90372046c08088e5115e26640bd88730c8b033c46e80c70e3916b623d86448a430404457817f11da1df427e814711d10e9642880d711aa0e941cd811b0202239445785ad09561204290831a81af035c08888ce8c8b0ddc22f8bc2852b121c59b40d781ae03fc45782950c86120408c88e4852b045c42840d78362035a0bec3150071035e46c80ff115e05ec46e829507f60ea40be80d710e6031c3e2463786f21412187c39b061d110621f844109e10fbe42285ef109107f60fe81ff07dd0d1e1668836849f10941d28347080506fe12781be8b0b1614368446d8abe11b230fc63701c5164e1d98644808b05b4022445982c21a5a1c7c35d071d03d620680f4880f116430f432d880e0cb21f2c1930fa50b3e22c82ce871f0eec2c942f787760bda157c35907c903d61dd82ae81e303c407a407980f20e3a13ec48104fa015231ec5810902304a2e2c22f058107262e281c88b9b007c3dd4533851215541484195832a306a021c153007e010a27ac5330b9a13d408f811d130d17362998981145a048451d45338a6617340838109133d1736299898f021e29d2299c105021a042c4ca44f397f21c0a272c63d0cb206ba0c7c18f09e5110e3e187bd0abe1f021c5c44317350e261c481df0715103e1ec831c87eb10143b743b787ea1bac261437f806226e2196c3b70a6502ae304823b07ba160c4e080ab0b9a2d52058c40f06e60b341dc80b10d021a4419685cb06fd138e05b828a87df0fe41f983b4842b0fbc10a44d38d121e0221dc4e30876139219ec4d3067a20fa135c26b1025134e62786191051133626984cc8cab05f459f457b8ce619522aac2810e5d0cee2ff862a81370ee404d808c85f3076c2d841f58aaa07d42bd42db85b60b3419082f90cf20cea3f9c5630edd1f962f987f28fc71fdc2f487f88f530aec5df468f92ee041c500462b846e0b221c1c56b0f510ce616d8355035613741c1868f06710e165cf87948107020c1c242e78c560b9a3f0c31506e1173604381d7042102ae04380ab0b9a190a3eec581093216e213ec27d0c851f6e39a89828fb328bc4eb816514a91f4e0fd82ac8f9330a45f74633859a26e204dc63301351f1e20a84368f7705fc62947b9876a080c19442cf80220b3a00ec01d013a00d216cc2d516560b6235ac6b50c9d187e1be801100b301642a9861e8f6f05f402647b58d8a00e23d5c79707691b4e2c183dd171a1b4c2da4075883201d45d341ef91f623dc0f788b28f5316fc4bd43c58c0a10da197c3c50abe0cba3ccc3d50c21))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc0908a188507045408989aa81c711ac029800b061a052c14180e3068a227c50d8977139e12bc090811d02c22864507809709020ea43148019142a284c22a82a1035e195c32c869d0d5e10ec26483350b960b9c50f85a100050d16071800b08d60c340a58115022604444d5899b00320d12071c00b050611ac186814b0a92025c24080e3143625dc50a89cf095e047422a8161141e006450982a1035e196435784c90b92172c50f84610b5212a41b484d281c7002c2a48097050611ac186814b022604444d689a71336004c0718019830a0062071c96b08ae269415080e302c21392141c46b0296061c026878d004a03e40478445026a0a0c57d446b8d1e044c07e898287bf06ec19e43978ce619721c5c47508f2290a1a2c9a505420b1c3a7404d830e0132199c32b14f50c36288850915ad0bfe5e581a7972a2cd20adcc0b01f100ee00f817c8017002c0a3814900762884543815b128e25240d38307062e044407e8aa714961a14158c01d0769069e07e81a682b7045456a412d8a6a1f8201dc147029226cc3248a868017002c096803b02862b644a389491442056c56a811902062a9c525801d1792007c050822b0651056e2148a2102b60bfc566415b928e25240708ad50232040c15840e18a861f8201dc12d15b2002c2148a870076056c56682ff15aa042408f8a4b154e007c0ed8add006a2d8c04f8b3101c227ea17fcbe706562b120adc947129204f4534815b15aa042408f82b194962a9c100c01f003a00e418283130f71056e258831502fa0dc41b58b53003e13e4294833513da292c56d80430af6056a01dca87025a251c4a48a210222045407e8aa715aa292c00f80550d0a0804364822b0075069e26d8a4a825b04b40a1812d13662a1c090811d15aa2a9c23281d903b601e44fd8add05b203860708ac4829b009426f8798825b26cc0058a21025a044c543412d95b210a40968acd144226cc4a389490fa6040408b854314962a9c1b78371090218a41d482dd076a1684101838b08f904b651089b3128e25241a9832b158a1f4c08081170dce118c18682ff14962a9c27f848107520ac42d08203094a06cc0f340c98b422c8201bc5a10d71002e3bb8037001603245df841516c200f44d981b3025a2a1c0d38a87177e10545b0803d136602dc0a58107023a04845258aa715aa120423281cd0b8d03263bb8bbf082a00dc0058b61007a26cc0648a87128e25240898107023a04845108a4b154e2b5400a848108ca080410184a907aa122a064cbbf082a2d8401e8139028626cc51087d30202045c5258aa7002a00645a2400b8192002c5d1814d150e2efc01e89b30226041c0908a2114962b542358b58829b2a1c096814b17462efc01e89b3020e04845258ad509022e5a005c0c9025a053411f814714d22efc56c8b390c9e210c5d1803d1366050c51084570016038a0d3c1490c9103260648a87177e2e8c01e89b30242041c08e8ad514962a9c255822d0029060614981a70ca103265df8809037102ae02b87d080971dc40d6874c806f012c055877717761f1c5df8b9f07460d9c57b8b23006e26cc064818103222a1c0838a4a819300dc0288025149626cc0648107150d03262a18806809702ac4a380b30eee2eec3e3841507460f2c1e98af7019e0b4c5628501068a012c0648adb072e29a41ef84c10665137e2ba8008898305543b782cd0e450f7e1df855518521e3a1cbc4c102690cce0dc8a86815b137c3be40ab866602ac056428b80621c8a0aec7110f5a1c82056c0ad082a2e7c5fd860705a62b14145878502b90a2e5fd82d3158a2efc3c38614815b0f7c1458947129202b41d7428b900a0a2c3df40ad87ba160c5c680ad09421ed213bc073075d02ae199850d0a5e182c13b8abd05222f1c05583968a5f06d4315450d88d22e8c5dd83cb05a62b14286852e8c93044c510450d8ede0b34286452f97462eec1e582d30c9111a63698714872f00f44d9870300621d6a199c46906660e5c1d785fd0cbd0a2e145852f1579197e2348333072e0ebc32f87850f0f03642ca478580ae1d4232fc41317f610d416886498c2a2b122cac0570e0d0e5e23487770bfa11a43bb8333072e2e8c5dd83cb05a612ac01e8ad50cbe143602b875e872f2e8c5dd83cb05a62b141e28397154e165428646158f9e0b343e54595813218521cbcbbb174618a41cb459380ae2f6a199c4691312164c23483df07ba1c541998abd171e0a2a1efc71500ae0f7a2c9c5930b2a11a402b82e50ee5165623482e50e2911a6324859508d22efc2c986d380ae20fa2c9c23b05920b140d88593052116562ca864988d22efc3e8459588d22efc1998abd0516021c4a3894900ae0f7c1ee8583171a08cc5c287930da514363c382cd0f091406370836d159909ae3ea826b10490e5e1cb8ad488d3202c3bb864917f610545d182d3170e2b141ea850d0a0211a456e876f053e157c166875e8a0310545c383d517461402286c7d500ae208406c87a08a032b64543850d0a022b5456d847b094611942208a21029606242ca46498eee10545c383d507460e845d184370286251c4a4803d0c921f4a405c7771746182c404803d09562a1c4d9812115a920265d1860b007a12ac403c1430fa5165607e8a4a8b270af4311402f805e0232134c1b704d10bd617a8a7c85e3264453e82f114f5) (ReplayFast.packedGroup 6 0xb620a8bbb073e0e8c16482c707ca00b203bcb6f01660b24269841500ed053e1598ba309a503b607689d5029e2742097c197058d03b60a98158809b09ac006800b067a10545b082b3009a002c19e8bbf007a18bc5fd809f047a076c0ec80ed019204ba076c41501da2ed2026c00b067a0034135841516c20acc2a78367001a0acc005833d177e00f431782d703a6027c11e81db03b207340268bab051a0574150872b156a163455d41d3882a06545b780b317761e5c06183a115ee07640e9821105110b5e19e8415016e01dc04f42b388f61194254402d83b200b2135c00d0016052c13584d3037f12fc211841517760e6c33582c7064a06340df81bc85470634163426b867a10545b08bbf007a0a0c02cc5290f8d00861368270801b002c010800d132609b400c4037824604344c88bc9145d00661388237006d0036010800d1502002c54184fd0032016453f826b177e025c03c8a7104960a8a04bcbbf0c4a2a1460a80970547164441082210f4109ae54085f9029a054603c82c8829b189460a8a84812f076c5384059804201645d184aa80b30034010801908ca002c54080590023076400881db05b229ea02cc2c90bf100862a480590032152c0068a810016025c538871f0a92152c09e8a5509420dac19a846500422644541810b145e05440a689d682a3005c0224097812e054202cc0190a92152c0068a8100160164135830902a109ae005862f02a329ec008c1d9002227ca02cc2c90032152c006800b04d607644f9807903e20da45df862f007a29ec0a881db13221b2c1be8a848023115400881db039a2a1402c8a6c84d71524232854b14e209ac1b48bbf095200f42408991021628ba135c54908ca152c5408a83095e13f419e85c90836177c04b85bf0b8204f453d849b06d6295422a84a9066a2c0c23984810d6e28bc34e816709c1069e0d3833c84a31a643bc4023809e008c35e423b871a0b5a0f8c33d001506be41283ef0bd6211a0c2c01d059100865a98039007a00845df83dd04720dac191880282c30f3c20c8388825f269c071829e81cb0a84159400d81ca003400c800b0a920c3406a813d025e055402182c9047600d4057829700761ca20aacbbf174600f2097c12f177e09c2097c035015e0a5c01d865082231fc43f287e881cb003400c800b061a03942a580d5022218ac2558ba300850446088863904e1048601c803d07ba1b12088c4ab062e10e402140e582fa0c54010801b007a2efc039818481ab08542ed806583be019201bc2c904e1003601b800d019226ac0848982819304840838a42801b002c00c8037061a0034598809701ce0e342a586c30085008e011804e801b00344c189a7020a266c0ed81d9039a038c4d8896f080e265a006c107023a291451f8a37001a11540ed81d9039a29244f88a3500b30df42e5805880f3076c2ed405f8fc61fba021c77b0ee217a43bc403780160c3401b85490ef900de00c800b0086076c2ed805f027a120423280e503b20b640028079006e155c11b8229094a12a400a854b06d2067c140868917b500de2ed80c905421dbc28181fb006e08f45df80d50efe17dc3ba40d58bd607c2064c5db019207ec01b823d177e1d4c30c8750809b279c4f089cd13d6276c2e58406808704f402f803b061a027c0218293009a2cb432b81ae809b013408e8aa514b212cc4ee4043856e0c343a7805f090211940d3854b027a00ec2328481012e0c3406a813d09420e340d7876f0e96195c1668b2d158227840218a5e81c726b42e589b081ab12a41b4833c819300ec0cf872080bf04f418680c903b605ec2ed814d0a92017c16380d480bf0a8402f877a81ab0c340a6854903b6176c0bd80251046002402f806f039a1ba4128826a8193053404fc09f13560474550409f8242047c4cd405f9576172c55b4037890216bc01b404d931626b4021896a80771eec0aa815313d10066026809f14fa0064540803b145e300c53f8be7066500ee00c804d11fe2404504801f007600d401c8009162a29fc1ed806b00be020408c832903f229c204fc019009a28240648a2f180603fc53f8a7102fa006c04f40c9809a006447f8901141200ec10080c794fe04645384019809a2644005804d029628240808a2f023629fc08b8a7100321b3448084810752275c06a805394f20b1c06382a30e21013602980c9143601345008c03020a28645078be7142a044404f80e282232f9c50a8a1b003605f4071c32b142d013600580530192287450d84af113e2284186814b0076286423a811f141e080450b804d139e058419b84e10d3a195c15b81ae809b007c0c3878d006a013432686f9026903260a58115022203f4064812f148628dc5228be7147e038c04fc17d062a008401e8bbf013e06161b585a306a104be005814b061a03240888115003e00ec2a48ad113ca083c49d8aa104022b1c19b803916121d9a01dc01f0016052c01d80550902152c321812f030a00d45df85c504e21f142fc40c981fa044408a801b16a600d40648a43148a2f9c18a8113947e038e1958a4081931b343c6804d154207ec5d2405380a6287408989ae80a711ac14184810016052c029830d01c6152c173889f1436285c4bb811d0656283c50a83a908c61b9c06484a485cf1b34089811112d626a44cd8161066e00644d282a108760e5c0d742838506)) (q (ReplayFast.packedGroup 6 0x46c4d7896b02ea2692022ca1d139e05d45094037806e090200bc00d0366005a01bc14d0206043c4bb4017808a002c00680170a8e06dc0328ad7159e286c53280e3023626b404b803702062912071c69f023605b44d6809713cd019600681b7008a002c00b85470276019401b8053029d00de0db8037191e2e345e44037829e038c01b83d902ba2e3407b816184721f720aec05f075d00de1b5842502b22e341ee876d0c42079c1fb803682b31c2c0188151878e1d6a071c98b135e05b44b5407185c20142032c0170a8e025c2c581b709f204f40a8807105d20d941ec8051004e0c74105838b02ba0a240a6844f092e1acc357806501c60e1c5f98b1a829b28644d581011485038e2e580e3143e046c569407180e205840ac814d071a00620b5c3750749058655f89a7021e28fa0acc7770be21d520a8c077029f1f9c3f785f10ff101de0a78077148e058c533414f94ba2ae40b38a3c827b30a401284de827700340db81f080e30dac169876d08320ebc5fa80b300e2030a04bcb5306ca198a03cca431402046451b407782e205ac5154065895e132427d84571431011609c800c806f0d44207836a80330b341dc401780322b5c50d8139036e29940d98543159224fc49e8017148a059c34f84a1020203fc4d680371545005e4cc84810c86279c4d68017066e011200cc1b7003100ae2158726803306cc09c8543067a126425086e7032e0064089802b06562854499810101fe269c54e8037807a00e42d085af0d8900ae49b80590b4216bc01b87b50079006619e8655002a190c07c85830122001c01582b500320cac5618a5f13c205b434b4019867a24dc03283b50fce16bc00c405380a6291c515816d13a101965658a6102da059c4f189991481014e02982a502ce27a202cc72d153d014e533817313a900de4d48101142d006633f8a17022e2a7a006c00d0032004401b805900ca29fc20985db042a307420985df0b86014a032c413120223fc10a8b190bb611ec27783630bfa2bfa02cc0370022006400684130bbe016453f8b810b86176c029846f172a121c5df8079007a13d2029c13b00c900de0088415006e0064006800b17422a04029807714fe142c04b407788f6119411d40539502052c03b805314fd01de2858625035e2a145fd82c7087e06343344053897e10541504037802210543038011177e01dc2a78369003229fc540800d0016014c09d862f14f62fec09e8a8503b600dc538413d8b1a172c1a381508277052c0c4813a80a72efc20a836706d22a04029862f14f600f44c882f3029e04f40a8c58d0b9620b20a7c3cb071104f65428243087e13da029c14b037e014a03bc00d00b20042029c7550f0217ac3c1402194e20b0c0868193145d0046008862b00420544005800d003200440298a8109da13a403b854f0ae6002c54285cb0b6629fc22784f90b1623fc480814f05d20f642d8813d07622d3c52a8471096229ec18e8201145e11dc24b86b10d6610f433a8553059e29b40e789f2829f053c53d81d9039a27cc2038a6c82a3004431581510043002c010801082a30044315800b001a0064008807704da014c2a78a81027a29542588a7f089e13e42c5815105d20f641b2815d071a0ab45988a2f02b211dc4eb84970d6a191a0a8c14f06d6058453d84eb09ce15cc1dc8a85059a172c0a6c3c7105501de00c800d0a5229f454080110016014c250814f0665014e0a584bf00a606240c68a2f00ee300c53f847b0f8a08f203bc14b00a606245178a81180601dc53f405380a6052c334847b090e031e09d8a7e80a701945408a0900ee29fc06380530277300c5174053832a0ab41f289d716fa014a03bc49d0a52128453e82d50665004600c800b001a004403b85f902a201dc2fc8a810566053453f40778bf2052c151807681ab04044c8407782962a0403281bb0cd2010c23d850b14fd0046005800d002213b4274807709a50046005800d0032004453f813b11fe24040c784d280230064006800b01aa04ec54082c908ca004209dc0650376134a06ac00b001a035427681a709a20cf206ac019001a002c09d8a7f01aa23fc480833d031f08542ed841b00f22c64538842f090e0434517413b81aa11ec23281a681ab0f7c032c14b097e06f200cc00d0016006406a85db00ca15b420d81bb0296177c25d81bd031216fc09d825080cb106c2ef84bb037606f40a58189031a063c03285db058e17e4128847b09de116c57f425184a203f40848a1884a3280408a8a4280cb0194276841b0bbe12ec03bc42f0bb501962ed841b0bbe12ec0dd81bd042a0192016c7c10fcd0066005802d00ee264c00c41d385f216e203bc02d001a002c03b826b0566074c12842b388ca186a135c14b097e06240c6826b082a0a840e982c7035d0a8623d84ab06c613ba135c0430a22286c07e8a44847b0b1c138423b9746128a03bc441047604f430d81d3035e010c16482c70f8e07641f2822900ee0d0407685328477052c334847b09a6055414141d38a22145c567414f88e208ea016c02d0c56053a0cbc93d126a0cac498415d8b0608b44de41598c96198c2244153884e1eaa0a7c04d0015017e3cb8b22809b0adc3aa402d809a09ac005805f005a0554269402d801a00b4269800a80bf002c006826b009a04bc0a7854f00ee04f40a9815500be3154076415389a6) (ReplayFast.packedGroup 6 0x32600880030a3e149406340798166138a008c0030282004203bc5bb0eed014e3aa87810bee1dda01bc237006d013e25080388087010c51780430192260a01bc037130628dc08e8a2e8097012c521811f146d012e0828109154100460088149000500ae0298776803b1e0c2f68776802f12dc3044011814200440638ca50056012c0018185009e01e403b8017003a22ec07e889e80ef031c0088ca500ce091403b847f019a18dc43d88ff12820d3c22c407980960284164404f852e05f4027407780ce12ac18b8be880a71df42f98780805700ac06380110096014c00184d509a5013e0ce819b05020a5c5a980af009e0c1c1a483eb07fe194c164402b8006012c29b853d036a01e43fe82b900ee00aa025c0a1019617e400b85bb0095005e0638011194a23fc5178a09003a005a06ac41b01a9032e05080cb01c2053c3ef8a2f14aa059c54140e189aa000a06ac4990cf22c42065c0a10006031c29a80cb019b29f43fb8a40818f094406340cb8142067400184d506a6032c2a64011802211ac51740cb867a12845a98bbd02a211ac17840c18ace2c42050c1470005027600f809d045e0284194409f89022ff201dc03b0605025e04f8a7f14e2048c4c84091850628244c8811b14fd01ae60681d2808b011431a405981da1f62029c4a1071e00f2022c59d0b4e011200ec5a10b5e0074022c6ad0241010e13e8109020e26aa01bc037020e04144cd40379322042c538401781fe03f4538401188d60354504400d82c6010a005c3d9063e261416f40038022050c006815d002e000c24380110b9a01ac1b7842502560ab407c80290016196c1188583012e122a005c00d0022173424382ad0882129411481188007057401b801100d600341b7842506e204ac00b800b00b218241f583f707fa177c02280030cb6079c04885830915000e001815e808b2f246478643062626dc1714003800604643468044800712044b180150622000c014848b040608340f14037801a057400b8053090e00dc00885cd00d60dbc1b8812b055a03e4014810d0cb608c42c186f1012f227c42d81171239014e0ae801100d600341b7842506e204ac00b80590c120fdc029865b03ce160c2cd406b8256005c006800b002206c40ad80e3020626640b24053802201640298bc9003e323c01c83db00d608bc4b64053801a002c029804280b330a41df87b680a7003400580110222014c02282b90231014e24082fe806f106c0b44017801a004409580e10202005c01b8371062a04f45a04037801608dc02c850f1436291407f8aa2802f040409580e1001a005c1b88315012d005e080812b002204e40ae80e1001a014c00b8729029a00da00bc43102720ae409e847b17ce1ca400b80af019a2c9c06080cb09e1005e00b813b01fe044c5224053820204ac008813902ba0384006805300ee1ca2029c2b90e52014c057801b019a01ac59341018256040407041698bbe12ec278416588f6094c2788441097a2ea430e4101846e04020aec011036204aa070c15d01c20034005816382c617cc2f3877482c716243b9415f82be1fac2f687f482bf17cc2f387ec82bb0384086c00d0086002a070c00b001a106c0ad815d0bb608540708b6900f10386006800b002203845e5861b02190576071810308f62ff20adc00d0ef9053600d8035174a079209ec2b900f104ae006800b04e209b4095410182021f6c51b4101827a040439a8a0e827b25dc07f899a825700342fc800a821b043427e8a1b148a04044d6410d948e287408089ae8207040c564850b158d040e2878515159d038e0718acb09fa2b22071c5070a1e2b5a067c02500a1025e11b807980f2038c55080ff143101965078101146d01160228ad113ca05d455a403f85161bda01bc0cf02990036032800c802f1f0c51b400d801a06dc005800d002e025c295833d006e17340bf82ad045a046201bc097067a162c09c852b0a6213e40d9814f006e04342d9803f03ca1bfc057403f8f2204ec0678451020605345158a4513a2292401f85cb16061adc35d8b2d0d9e04ac633823f146a07dc144410d806e0cf409e81e5015e056c059810c827b053c19e8791027600dc07181030b56167c00e88bd148a22ec08983b506021bca04bc2150bb6106c60e8096819f033c4e8816313a9033e0b781691455025e0db841b0bbe12ec1fe85310366025c0d9841b0a5604f4067415b96a6057c331413d806e079434d80ae819f06cc09c841b03760854295813d019d05364ef8a3d02ca297209ec52b006e176c2b685df09760fcc1fc8215074e1f14242813d0b560ac209ec5fb089600f2067c02d006e1e44071813b003a040c51589d102d228f4067828c8277281c5008165139d038e0718078812f121c0ad84f6802f00340a1800d036e005c006800b0276151c0d9841b0bbe06ec2ed81390ae2025a08cc119143225dc0918a0e823305c408b81191355025e016809702ba04f40a641719542046c4cd414d805a05340228ad114c605b44f2415d87e60fe45e48c8f0c86007c01c80870626119a0a6c05f0519025e01b809700a504ee006800b002e106c2ef85bf0b8206ec2ed8215179632340d9841b027219e4016805300ee0a2406680c303ae16145b48210821f09dc061410d933a2c6a07bc5db042a2da2071c10d0206283a00bc01700cb050c0064045808a))) (q (q (ReplayFast.packedGroup 6 0x158c01b85e7009e16f42f38037042e1dbc2af80e507e1013e24883bf042e1cc43a2835f0f7900ee11487810076013c0508bfb0bca10a404f40a1809e1c3411a80a1009f00ec02786d506a603840588bfb0bca096c1e682cb0aba1f5c57c86db0d261a0c1f187d481c308d43c5803b01632fec2f2842900ad013e058871501621dd40278770816302c406d8717079217cc07086a717ed03862f983c90d421562058c23501621e7c3cd85e7019902c627983c101621c22063c0c70edd00ee01d8780818f1d7c0488632807703ac3bd8235018e038401d85e509221dd420a8b87086e2e8c0aa862905a60a7c1bf876081d71dbc07085e7046a031c01d85e50abe1dc420a843717460d4c03bc75d092a00c403b40e1806a085c070873901d61ecc3d787b10b7a12442af840d01ca0e4a075c0c700ad038606380e100ae1f5c3ea80370ede16f42be82170abe130c072c6db0d260eb2070c03501a3015c38740c7846a031c2148bda818f08d410b8429001a15a406880c70e11034606887170e2615f42af820481a3036c3b784090afa10a42af84f304c102e6139872e80f728cc59e82ad1852295c549816d13b100d60f080b901a2039405c841501c208d405b80c300c21c2410b860b0e361dfc214807b00ae17945d180350ec1038607080e588221dba070c22901c202e420a80b70186018430582170852038c5cf871d0f0201ec210855f17be0bac3b140e38f021a6404e40e18172093438540d5884610041f040cd8f3a015c3c440b981721dda065c0930b2503261ad8760817302ec05c40c781b61c6a05cc0b90183036c38e40b1881217a43ab80b0817308d438540b18ab21df2057c0e903e502862b28736813f015c386409d80ae1c72003c0070071026e2b88275046e07a40a2833a80530a0401440978d4e1a8442484ad105d024624884928113077c0bb407788160bf200dc21f003501ae0c380ce80cf17fc36840598732174202ac3950c89000e0018a8680a70edc3b7404f8bce015a022c0450ea9013619083550161012e2fa85e7105100ee01d87a4808b1df42f787828087157c20684c30dd602e2016c267005900ee3d385e70f4500de206876e806b00c404d402d82ae1ffa014c0890d01006e2be8b9880331c2c00bc0d90e39005620a8b1f086500463af80310e0d002e2ca86f48007028400c80110016000c00b8015015e18dc613801b010e01145c6401b815e18dc613851b00d618f200cc011001600640128963009d0066001800b005200440c88149006a006c19e8271012212840a885350b0603bc2668bbd05e200b40fc82330b5216bc00c83ed0ab500b607287548037004401a80ef000600a400d802d0bf1006e00184d5006a004407780030292024422f801b0b5204ca00dc011006a03bc00181490052024422f84a707b2160c2da85d9099e006a01ac0030292004400580250756024200cc1590032269a016c383172100a6008800b002f0b240bd82c6802b17e426a833c80170284008800b002e000c00a8643090e00a44a982c88053010c01640158022002c00f8017191e258c02c400b806a134c050800b002e0044001872f007612e409f81370122120422f8963002a32340f685850052122c09a85a70391002e01a84d3002e00442438003096a18fc0088017055a000c01b851f001608c404b400b8006148c28f84b5006a005c0058151009a264417a8a7e806b000c26a8035005500de00b804a806b000c26a80770006051c0018011002e00dc22f80150462133c06340178006051c0298017067a000c029801709aa17e200bc0170022000c01b801f029200d403384db030a0f6c02a809d179e0ca202ac20f11fd014e00b801100a6007c02a8035003e2e341ee816101f5019e49d8901022a228202ac06700aa09c2033c00309aa004400b805300ce007c001803509b630345c6862101f6122431e85b10ade04a418c80eb04020fdc3044067803e070402ccb8d006901560088053003e005c30980fb0912189c01a4053802e013e00180378292024200cc01902a1005e01b8053002e004402a801f009d015600180170a6e14d401b8055094205445de804d05e1015600b80cb000500de01b84d3002e000c29b862a806f038400bc00308be004424084a700ce0f6400b8271099e00dc57e8b4f018e03041bb81f90191005e0d8807700060044240806708be129c309862100aa005c18d801d082e2e5402c85dc802f0044001845f0902019c30980cd013e005c26c409f8902019c30980cd0282027c0cf40cd8902019c22f84a707b212d42d68c3d169e1ae2065c45f0996035204fc4cf09ae1204253809f018e2bf406083d9169e07ec1bb80c987ce1ae2063c4810043129c1ec802080d7007c1ee87648097004414a80028087050401d4037969e159c01b401d803a1df2010c56706b9006e06082708023012c0018011096a032405080210196031c0668043003601ac11b858104f20b0a021c0030022028401080cb019a010a063c0cb004202840088003018e0336097867a80b315bc0944037972a156c57e40218006033401b80cb014203240088237004204fc02c872e819b00dc05080c6806f032c05080c90096000c00884b508be11ec22684ef05ba136401b845f025a0d2c1f580c08197012c03b40c98056012e001814901910086025802114fd) (ReplayFast.packedGroup 6 0xd43768015008200b40248b7e805b00dc383802d0ed100de2c3876a806b00cc29f83670a72151401a814b00be062c035866302f100d62bf805f0036017c067866303b213d2019cbfb0ede2e7c3b18415170e0e8c59180410afe018404686910d161b0420a8bd70ed500960128008806310940c1402f936e0292016c3bd08160b6c16686c1012a0cfc1c0400b8766002c57b402b838a022c144402986f2192c1a181528043017c00dc06f008d004620985e0801b15fc016400b8b060a22002c00d001617940e38004801b002c2f2801b0332001401082e50052002c2f280e717460b4c01e80110019008600585e50036066401040298016179400d81990016179400285c900360a4c014802105ca1f1c5dd8ba304960b141d184ab007a06c438582270e3a0efc2aa8b23028e050c61486df03aa082c02684fd04c61ce433880e90d7e13ec51d402980161794002802108520b9407387c717460d4c16984ab007a01dc3b740218056002a006c4ab018e1de2005c00d0016001400d85ff058a09ec13f82c90bc615c413a809b00ce022426b84cf0412111c010400b80161c72006c00d000a106c005801b0bc61c743bb83bf138a181421a803500621cfa006c00b001a00a438e400d800a002c00d85e30e3a1df43c0872f07822fdc02f86a300821a2c137841f0ed5002e002800b0bfe006c16481b1058a03142e782910c4617f4093400b8f02015c002801b0016178c3be80db024a021c24f876f080a00343b183610d4a1a9c587867d005d00360198b6a8017001420d80c50036178c006842905ca181421a800a801b006c00285e30efa1e0400d80050bc6031401d873f078215641e086e30d562fda005c00b0062027c39d40058036003403f860b00860034002860b08520efc003400d801a00141df871c801b1ddc00680db000a097c385400d8f0200dc2c5800c806f1e0c00283bf0156013c002801b077e00dc5bb858e806f1dbc2af8036809f00141df80ab000a0efc2c78561000900ce019870a800b001439f401d80e60cc460440058f06001400d807f0c16010c002801d009e0154305878080ab105405980c300c215f410f8bd50fe5013e002801d006b27143854031843612ac00d8031155a1d7c248875c803b006c002807f0c1610a40714007813a1e02002c73f0eee1e0c02a83c30036001c0278269005210243be801d0e5e02ec1af8bf7098e1d2435286a90b7a02e434986c70ba6157400281a50a3a086c074848d006a0af42d9400580521cbc00d800704d21df4002821b035203a4539865b0e010156003804f0dfe1c2a027c71d01b6001c37e870a806f0cb43b140318036086c0188402800f00dc2b1804f006e158c003400d80360032003c68900b21f4400380590195001e02c8006806f006c01b800d8bca06640064037806e1dda003c007019900de01b8780809f001c5ed40378e7e1e0c02c8055043e006c02d81b70362183c3be80370e66013a02dc05900aa087c00d8725058209ec01b874880b3030402ac70b000f0f442ab8073003601540db81b10286001c307800d191e01640f482a905da02f41f58b1b088207941a686090cda1b845118aa901fe293a02ac01b059217942ab807300b611a402a878080b701cc1248bb280ab1cfc1e083f50bca14ec02a80c9012e10b202ac57d0ede087407a82cd0ec5001e00d814300aa13141ed8006809f1dbc398855f0afa0874102404d80ca266a021c6990f0100d63e48a38803708dc00d8043083602cc01a860309aa084a01ac01b00862fac1df803503ba076402685db028e0b1c140877716b60f140aa83a30c522c8c6148178809b010c00d805b17d500d6021801b17d60efc01a81dd00f601342ed8147058e1554140842900561df4027873e80f72fac0ee841b00b61772026c01b17d6076403781dd08360aec15f85d717de011c31d40438036106c021860309aa03da021c2370e3a08d400d804308520a6c5ad83c50c0a1dbc1e9862906a60554168804d00ef01f438280770eba015c2c6807a80fb0244385876300f700c4319404d8ef200440634043846a049401dc773005602aa00dc2370f06013400d83bf0e7d006e3c0804d007606dc01a82350e9200a4021870b00f61794163855501d201f42b1801b0cce2c3c3b784d308da2e7c3b1407b8ac61e04059821700f501f61328273058e18343f7407b8ede0e4403089bf0eed010e1df8563042e1c2c02180370e7d010e21484d2806f1e0403e841d006e15f43b783730abe1b7402180f505f61b6439783270cca091c057404d846e1e0c03d803b0162028438c803b00f602c402680a18bca17a405087d1082a19ac318843717f61f343e58353065e1f3a058c7810e3a08d4092809c809b179426984150cd618c45fd8769009a1d7a050c5e509a61054335863117f61dac3b1804d809a1dba03dc03b006a08d403d87470bca2ffc20a866b0c622fec21b83530e821d0c197876e80f708d401a86fb01a21d1a01dc2370075013e0d480e900f500ee3c0803b0166013c20a80c300de105402d87c7170e2e8c1d1836d17ea2c8a027c00d0efa00ec02784910ac60efc10b873d0ede1dd42be840506be1662027c03b01660efc0278415018602840ec805b0f8e2e1c5d183a306da2bdc59180d3057230a42bb405b8576016a050c7a91749013e3be803b006a)) (q (ReplayFast.packedGroup 5 0x6400187830016003406f870b0dfe01d43b78ba5176602cc3c082190722007401180610e921dac041802b17e9003606287830eee006c00683cb008d006e3c180430afe105402f8041002a1df4263806100661d8c200876b06b2006c397400b8f0617c402280150eed000e026873f0032000c06f802d0e15000e00c8287003e1e0400587770f02005420a803d011e2c8c2bf83d5002a0064143842700522fd42828025045a0db4038821103ae16dc01d818100060a9c47d404d92f21cfa00fc7770b160054002870b01b2007c5fd80470f05012e06e871c808f17243c0876f0abe1c742bf806101e62c3c36d80050e1600543c080190efa011c11283f0801b005400f8bba800b0014006400f800a003a008c005002100ae002802a801700140054047800a012a022c005008900f60028540807700140dc4037800a185a01ac005051100c60028034805f037c385402d8aea2ecc0398036804715f410c855f06ae0bea00ec57d00a5000e0028a7113220264385800d00e6000c00e8311004615e40044023810201b4054401580320a4c00a401f800a184200cc0050ea9005600680150031007629f837080271e5c14e4011851e00ea007c7810bea1d52006c073001a10540618b7100f100360068023003a003c03981db03860524008400f803e0f5c01186d70efa172420a807316e6070c2a88013005a29e450589f515121174007861e80270f5c0118b7300e6070c20a8551003a007c36b877d012600bc0168a0b1512003c00986410c5a018c03481d114dd00be4fc82ab13e9007e0a383d700461b5c37e8bbf0dda10542118b25007a01cc4da8b7117720fec05a8079027215ac01880f1003e00ba018c1a3090626dc0528031076a0c141b6403d80460f5c36b801d0cee1054039803d16a61004337403d87ae00ba016c1ad0ea9008e00e80230dfa0e141eb8415084601cc01689b48047008c006c073049a2dc400640238dfa1e541c2845305a61bb41b38bbf0a7214fc296803d002a17941eb8415084610a403989b5049a2dc41fd8023008e0294100804d009e1e14221404f807a005414c87fb107101365718a8b02122932023c41500e602145da4043871a1dba01ec6ed0a8a2efa01dc1d7017e095201cc2210e1500de1158505014500d620d810e8067023434381ca8027004c1bd40238846090c21f81f503b61ae401181a1029500b61fd8079010e0294053803903fe1b1200ac015082a181c5cf875f005a00542b180330bca00143aa8b9f0ede15fc030855f01e60eec58786950db61bbc1ce830b101a25e4400402d802a00cc3008b9f0ec1005601986010f061fcc2bf84150c0e) (q (ReplayFast.packedGroup 4 0x1c2c05b841b0186018411280150efa003c00380090ec60db4006852109ae0974008c2f70edd003605b841b0186170c0eb8527083e0042004c0010006002c2fe8781000e0054002870b0032089421180b70836030c2e183e900122c140eb852704b20044098813901aa004c289873f004a2da40c081ee8013170c2678141028e165c12c81cf04462472003c0010006002c2fe8429002a1df40078979000d0006005800316ce16940058003083602dc06180170a42050412c805d0012135c26785190b86109c14280130f2e0124006824f0a0a00941b78bf1015a094c2cb8b4f02d62304187800112ae035c0b384ff16be00fa00bc0030ae2006c3c08003001602dc00b841b17b217942ae80c300c210445af876f00322f7c01c82ee8037000c00580b712f200c200bc00b0eb2000a006c41b1696146401b400b801600643bb802f001a1c743308002801b002c3bb80dd0031002e002870b0032000c005873f002e107c5d582870006014401380150efa1cbc3b584dd0cc600640d580410afe17f43c0800f055e0ce4246876307a60c741c386e50846106c12b855116620fe40fe820703c5002e0f580050e16006400180170baa15fc01080348007006400180170e16003400586fd0f01003600c80030095002e00180050e2a006424787828007) (ReplayFast.packedGroup 1 0x6106c00580b7018601840008015000a17f4385878100321df4112800f00121d8c00386d50021001e0008003001617f400c8781000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19123 : (runProg 6 (evenMask 217) (s19123,get4 s19123 0) p19123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h70 h72 h78 h84 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u20 := (R (R (R (R (R Z4798 u8 8) u63 63) u72 72) u84 84) u127 127)
  have u86 := (R (R (R (R (R Z4812 u8 8) u22 22) u63 63) u72 72) u127 127)
  have u69 := (R u86 (R u78 (R u70 Z281 70) 78) 86)
  have u66 := (R u86 (R u78 (R u70 Z290 70) 78) 86)
  have u102 := (R u86 (R u78 (R u70 Z293 70) 78) 86)
  have u38 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u102 102) u127 127)
  have good : Claims4 f s19123 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5679 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1394,(R Z7402 u94 94),Z1394,Z1394⟩,(R u109 Z2327 109),Z3304⟩,⟨⟨(R u107 Z542 107),Z6152,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1606,(R Z7656 u94 94),Z1606,Z1606⟩,(R u113 Z2605 113),Z3671⟩,⟨⟨(R u20 Z992 20),(R Z6460 u94 94),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1867,Z2844,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z1182,Z6796,Z1182,Z1182⟩,Z2177,(R u107 Z3033 107),(R (R (R (R Z4902 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5783,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1430 20),(R Z7460 u94 94),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u45 (R u43 Z2395 43) 45),Z3328⟩,⟨⟨Z611,(R Z6316 u94 94),Z611,Z611⟩,⟨Z1634,(R Z7736 u94 94),Z1634,Z1634⟩,Z2671,Z3756⟩,⟨⟨(R u20 Z1008 20),Z6540,(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u45 (R u38 Z1892 38) 45),Z2868,(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z1199,Z6844,Z1199,Z1199⟩,(R u107 Z2229 107),Z3087,Z5051⟩⟩,⟨⟨⟨Z300,(R (R Z5868 u63 63) u127 127),Z300,Z300⟩,⟨Z1467,(R Z7533 u94 94),Z1467,Z1467⟩,(R u113 Z2507 113),Z3493⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z6378,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z7778 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u113 Z2725 113),Z3818⟩,⟨⟨(R u86 (R u70 Z1131 70) 86),(R Z6590 u94 94),(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,Z2028,Z2884,(R (R Z4850 u8 8) u72 72)⟩,⟨⟨(R u90 Z1283 90),Z6871,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u43 Z2248 43),(R u109 Z3139 109),Z5274⟩⟩,⟨⟨⟨Z459,Z6006,Z459,Z459⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z7599 u94 94),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u113 Z2550 113),Z3555⟩,⟨⟨Z883,Z6422,Z883,Z883⟩,⟨(R u107 Z1819 107),Z7808,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2810,Z3862⟩,⟨⟨Z1158,Z6688,Z1158,Z1158⟩,Z2066,(R Z2968 u26 26),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1354 90) u94 94),(R Z7138 u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u45 Z2299 45),(R Z3209 u94 94),Z5546⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z5714,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1399,(R Z7425 u94 94),Z1399,Z1399⟩,(R u45 Z2332 45),Z3308⟩,⟨⟨(R u107 Z551 107),Z6168,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1620 u127 127),Z7660,(R Z1620 u127 127),(R Z1620 u127 127)⟩,(R u113 Z2616 113),Z3677⟩,⟨⟨(R u20 Z996 20),Z6476,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1875,Z2849,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z1187,Z6803,Z1187,Z1187⟩,Z2202,(R Z3047 u127 127),Z4932⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5788 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1440 90),Z7488,(R u90 Z1440 90),(R u90 Z1440 90)⟩,Z2435,Z3388⟩,⟨⟨Z615,Z6340,Z615,Z615⟩,⟨Z1638,Z7758,Z1638,Z1638⟩,(R Z2678 u84 84),Z3761⟩,⟨⟨(R (R Z1065 u17 17) u22 22),Z6560,(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,(R u38 Z1949 38),Z2872,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R u20 Z1208 20),(R Z6850 u94 94),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u107 Z2234 107),Z3093,Z5224⟩⟩,⟨⟨⟨Z344,(R (R Z5872 u63 63) u127 127),Z344,Z344⟩,⟨Z1473,(R Z7537 u94 94),Z1473,Z1473⟩,(R u113 Z2515 113),Z3500⟩,⟨⟨Z750,Z6392,Z750,Z750⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z7783 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R Z2756 u22 22),Z3830⟩,⟨⟨(R u86 (R u70 Z1140 70) 86),(R Z6600 u94 94),(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,Z2043,Z2888,(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1293,Z6877,Z1293,Z1293⟩,(R u43 Z2252 43),Z3158,Z5282⟩⟩,⟨⟨⟨(R (R Z485 u14 14) u26 26),Z6020,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1574,(R Z7604 u94 94),Z1574,Z1574⟩,(R u113 Z2554 113),Z3598⟩,⟨⟨(R u20 Z941 20),Z6434,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1837,Z7833,Z1837,Z1837⟩,Z2817,Z3868⟩,⟨⟨Z1162,Z6712,Z1162,Z1162⟩,Z2092,(R u90 Z2976 90),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1359 90) u94 94),(R Z7142 u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u109 Z2314 109),Z3276,Z5577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5746 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1410,Z7449,Z1410,Z1410⟩,(R u109 Z2356 109),(R Z3312 u127 127)⟩,⟨⟨(R u107 Z558 107),Z6204,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1624 u127 127),Z7678,(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R u20 Z2646 20),Z3707⟩,⟨⟨(R u20 Z1000 20),Z6492,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1880,Z2855,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z1191,(R Z6820 u94 94),Z1191,Z1191⟩,(R u43 Z2211 43),Z3070,Z4991⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5846 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1446,Z7507,Z1446,Z1446⟩,Z2482,Z3432⟩,⟨⟨(R u45 Z634 45),Z6352,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u16 Z1642 16),Z7764,(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u49 Z2688 49),Z3793⟩,⟨⟨(R u86 Z1077 86),(R Z6574 u94 94),(R u86 Z1077 86),(R u86 Z1077 86)⟩,(R u38 (R Z1966 u6 6) 38),Z2876,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u86 Z1229 86),(R Z6854 u94 94),(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u107 Z2238 107),Z3099,Z5252⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z5978,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1513 u94 94),Z7557,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2526 49),Z3522⟩,⟨⟨(R Z773 u80 80),Z6404,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1778 u97 97) u102 102),(R Z7788 u94 94),(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,Z2771,Z3847⟩,⟨⟨Z1150,Z6620,Z1150,Z1150⟩,Z2048,Z2893,(R (R Z4865 u8 8) u72 72)⟩,⟨⟨(R u90 Z1337 90),(R Z7086 u94 94),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u107 Z2272 107),Z3176,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u78 Z492 78),Z6116,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1580,(R Z7643 u94 94),Z1580,Z1580⟩,(R u113 Z2558 113),Z3604⟩,⟨⟨Z981,Z6442,Z981,Z981⟩,⟨Z1850,Z7845,Z1850,Z1850⟩,(R Z2835 u127 127),Z3878⟩,⟨⟨Z1166,Z6758,Z1166,Z1166⟩,(R (R Z2101 u72 72) u102 102),(R u90 Z2985 90),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z1365,(R Z7206 u94 94),Z1365,Z1365⟩,(R u109 Z2319 109),Z3280,Z5581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z5773 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1420,(R Z7456 u94 94),Z1420,Z1420⟩,(R u109 (R u78 Z2362 78) 109),Z3318⟩,⟨⟨(R u16 Z582 16),Z6304,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u16 Z1628 16),Z7723,(R u16 Z1628 16),(R u16 Z1628 16)⟩,Z2659,Z3715⟩,⟨⟨(R u20 Z1004 20),Z6520,(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1884,Z2864,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1195,Z6833,Z1195,Z1195⟩,(R u43 Z2225 43),Z3077,Z5043⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),(R (R Z5861 u63 63) u127 127),(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨(R u90 Z1455 90),Z7523,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R Z2486 u80 80),Z3460⟩,⟨⟨(R u109 Z657 109),Z6364,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1656,(R Z7773 u94 94),Z1656,Z1656⟩,(R u113 Z2714 113),Z3811⟩,⟨⟨(R u86 (R u70 Z1124 70) 86),(R Z6582 u94 94),(R u86 (R u70 Z1124 70) 86),(R u86 (R u70 Z1124 70) 86)⟩,Z2017,Z2880,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),Z6864,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u43 Z2244 43),Z3103,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5992,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1517 u94 94),(R Z7588 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2530 49),Z3546⟩,⟨⟨(R u16 Z783 16),(R Z6414 u94 94),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R (R Z1782 u66 66) u97 97) u102 102),(R Z7793 u94 94),(R (R (R Z1782 u66 66) u97 97) u102 102),(R (R (R Z1782 u66 66) u97 97) u102 102)⟩,(R Z2781 u102 102),Z3858⟩,⟨⟨Z1154,Z6672,Z1154,Z1154⟩,(R u38 Z2052 38),(R u113 Z2934 113),(R (R Z4870 u8 8) u72 72)⟩,⟨⟨(R u90 Z1347 90),Z7117,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u107 Z2276 107),Z3201,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u90 (R u78 Z504 78) 90),Z6132,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1600,(R Z7652 u94 94),Z1600,Z1600⟩,(R u49 Z2588 49),Z3652⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6452,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1859,Z2840,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z1176,Z6787,Z1176,Z1176⟩,(R u109 (R u107 Z2141 107) 109),(R u90 Z2991 90),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z1388,(R Z7257 u94 94),Z1388,Z1388⟩,(R u109 Z2323 109),Z3284,(R (R Z5586 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5697 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1395,Z7406,Z1395,Z1395⟩,(R u109 Z2328 109),Z3305⟩,⟨⟨(R u107 Z545 107),Z6156,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1610,(R Z7657 u94 94),Z1610,Z1610⟩,(R u113 Z2612 113),Z3672⟩,⟨⟨(R u20 Z993 20),Z6464,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1869,Z2845,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z1183,(R Z6797 u94 94),Z1183,Z1183⟩,Z2178,(R u107 Z3035 107),(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5784,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1431 20),Z7478,(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u109 (R u107 Z2409 107) 109),Z3335⟩,⟨⟨(R Z612 u80 80),Z6320,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u16 Z1635 16),(R Z7737 u94 94),(R u16 Z1635 16),(R u16 Z1635 16)⟩,Z2675,Z3758⟩,⟨⟨(R u20 Z1009 20),Z6548,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u109 Z1930 109),Z2869,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z1200,Z6847,Z1200,Z1200⟩,(R u107 Z2230 107),Z3089,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨Z320,Z5869,Z320,Z320⟩,⟨Z1468,(R Z7534 u94 94),Z1468,Z1468⟩,(R u113 Z2508 113),Z3495⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z6380,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1673 u94 94),(R Z7779 u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2726 113),Z3823⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),(R Z6592 u94 94),(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,Z2029,Z2885,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u90 Z1284 90),Z6872,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u43 Z2249 43),(R u109 Z3141 109),Z5275⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),Z6008,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z7600 u94 94),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u113 Z2551 113),Z3557⟩,⟨⟨(R (R (R Z908 u17 17) u22 22) u26 26),Z6426,(R (R (R Z908 u17 17) u22 22) u26 26),(R (R (R Z908 u17 17) u22 22) u26 26)⟩,⟨(R u107 Z1827 107),Z7810,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2811 u63 63),Z3863⟩,⟨⟨Z1159,Z6696,Z1159,Z1159⟩,Z2080,(R Z2971 u26 26),(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R Z7139 u94 94),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u45 Z2309 45),(R Z3210 u94 94),Z5548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5716 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1400,Z7426,Z1400,Z1400⟩,(R u45 (R u38 Z2334 38) 45),Z3309⟩,⟨⟨(R u107 Z554 107),Z6180,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1621 u127 127),Z7665,(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2617 113),Z3680⟩,⟨⟨(R u20 Z997 20),Z6480,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1876,Z2851,(R (R (R (R Z4750 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1188,(R Z6809 u94 94),Z1188,Z1188⟩,Z2203,Z3052,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5809,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1442 90),(R Z7492 u94 94),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u16 Z2455 16),Z3415⟩,⟨⟨(R Z616 u80 80),Z6344,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u16 Z1639 16),Z7759,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R Z2679 u84 84),Z3762⟩,⟨⟨(R (R Z1067 u17 17) u22 22),Z6564,(R (R Z1067 u17 17) u22 22),(R (R Z1067 u17 17) u22 22)⟩,(R u38 Z1955 38),Z2873,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨Z1210,(R Z6851 u94 94),Z1210,Z1210⟩,(R u107 Z2235 107),Z3094,Z5225⟩⟩,⟨⟨⟨Z346,Z5960,Z346,Z346⟩,⟨Z1503,(R Z7538 u94 94),Z1503,Z1503⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3501⟩,⟨⟨Z764,Z6396,Z764,Z764⟩,⟨Z1731,(R Z7784 u94 94),Z1731,Z1731⟩,Z2762,Z3831⟩,⟨⟨(R (R u86 Z1143 86) u94 94),Z6608,(R (R u86 Z1143 86) u94 94),(R (R u86 Z1143 86) u94 94)⟩,Z2044,Z2890,(R (R Z4859 u8 8) u72 72)⟩,⟨⟨(R Z1306 u81 81),Z6883,(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u107 Z2269 107),Z3169,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u78 Z486 78),Z6024,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1575,Z7623,Z1575,Z1575⟩,(R u113 Z2555 113),Z3599⟩,⟨⟨(R Z962 u17 17),Z6436,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1840,Z7834,Z1840,Z1840⟩,Z2819,Z3874⟩,⟨⟨Z1163,(R Z6739 u94 94),Z1163,Z1163⟩,(R (R Z2097 u72 72) u102 102),(R u90 Z2979 90),(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1360,(R Z7143 u94 94),Z1360,Z1360⟩,(R u109 Z2315 109),Z3277,Z5578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5749 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1411,(R Z7453 u94 94),Z1411,Z1411⟩,(R u109 Z2358 109),(R Z3313 u127 127)⟩,⟨⟨Z565,Z6296,Z565,Z565⟩,⟨Z1625,Z7686,Z1625,Z1625⟩,(R u20 Z2647 20),Z3708⟩,⟨⟨(R u20 Z1001 20),Z6496,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1881,Z2856,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨Z1192,Z6823,Z1192,Z1192⟩,(R u43 Z2213 43),Z3074,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,(R (R Z5856 u63 63) u127 127),Z176,Z176⟩,⟨Z1449,Z7511,Z1449,Z1449⟩,(R Z2483 u80 80),Z3433⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6354,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1643,(R Z7769 u94 94),Z1643,Z1643⟩,(R u49 Z2694 49),Z3794⟩,⟨⟨Z1083,(R Z6576 u94 94),Z1083,Z1083⟩,(R u38 (R Z1969 u6 6) 38),Z2877,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u86 Z1231 86),(R Z6855 u94 94),(R u86 Z1231 86),(R u86 Z1231 86)⟩,(R u107 Z2240 107),Z3100,Z5256⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z5980,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1514 u94 94),Z7558,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u49 Z2527 49),Z3524⟩,⟨⟨(R Z774 u80 80),Z6406,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1779 u66 66) u97 97) u102 102),(R Z7789 u94 94),(R (R (R Z1779 u66 66) u97 97) u102 102),(R (R (R Z1779 u66 66) u97 97) u102 102)⟩,(R u86 Z2773 86),Z3848⟩,⟨⟨Z1151,Z6624,Z1151,Z1151⟩,Z2049,(R u49 Z2902 49),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨(R u90 Z1341 90),Z7092,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u107 Z2273 107),Z3179,Z5307⟩⟩,⟨⟨⟨(R u90 (R u78 Z497 78) 90),Z6118,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1583,Z7646,Z1583,Z1583⟩,Z2575,Z3613⟩,⟨⟨Z982,Z6446,Z982,Z982⟩,⟨Z1853,Z7851,Z1853,Z1853⟩,(R Z2837 u127 127),Z3881⟩,⟨⟨Z1167,Z6779,Z1167,Z1167⟩,(R u45 (R u43 Z2103 43) 45),(R u90 Z2987 90),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z1384,(R Z7229 u94 94),Z1384,Z1384⟩,(R u109 Z2320 109),Z3281,(R (R Z5583 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z5778 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1421 20),(R Z7457 u94 94),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 (R u78 Z2365 78) 109),Z3322⟩,⟨⟨Z589,Z6308,Z589,Z589⟩,⟨Z1629,(R Z7733 u94 94),Z1629,Z1629⟩,Z2660,Z3716⟩,⟨⟨(R u20 Z1005 20),Z6532,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1885,Z2865,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z1196,(R Z6839 u94 94),Z1196,Z1196⟩,(R u107 Z2226 107),Z3078,Z5047⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z5862 u63 63) u127 127),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1458,Z7526,Z1458,Z1458⟩,(R u49 Z2495 49),Z3488⟩,⟨⟨(R u109 Z660 109),(R Z6366 u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1658,(R Z7774 u94 94),Z1658,Z1658⟩,(R u113 Z2718 113),Z3813⟩,⟨⟨(R u86 Z1125 86),(R Z6584 u94 94),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2018,Z2881,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R (R Z1275 u17 17) u26 26),Z6868,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,(R u43 Z2245 43),Z3104,Z5268⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5994 u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1523,Z7593,Z1523,Z1523⟩,(R u49 Z2531 49),Z3548⟩,⟨⟨(R u16 Z784 16),(R Z6416 u94 94),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u43 Z1789 43),(R Z7795 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2787,Z3859⟩,⟨⟨Z1155,Z6676,Z1155,Z1155⟩,(R u38 Z2060 38),Z2942,(R (R Z4871 u8 8) u72 72)⟩,⟨⟨(R u90 Z1348 90),(R Z7119 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u107 Z2277 107),(R Z3206 u94 94),Z5532⟩⟩,⟨⟨⟨(R u43 Z519 43),(R Z6134 u94 94),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1601,(R Z7653 u94 94),Z1601,Z1601⟩,(R u113 Z2602 113),Z3653⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6454,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1862,Z2841,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1179,Z6788,Z1179,Z1179⟩,Z2155,Z2993,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z1391,(R Z7264 u94 94),Z1391,Z1391⟩,(R u109 Z2324 109),Z3301,Z5661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5704 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1397,Z7408,Z1397,Z1397⟩,(R u45 Z2330 45),Z3306⟩,⟨⟨(R u107 Z547 107),Z6160,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1612,(R Z7658 u94 94),Z1612,Z1612⟩,(R u113 Z2613 113),Z3674⟩,⟨⟨(R u20 Z994 20),Z6468,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1870,Z2847,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z1185,Z6800,Z1185,Z1185⟩,Z2179,(R u107 Z3041 107),Z4928⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5785 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1432,Z7479,Z1432,Z1432⟩,(R u109 (R u107 Z2419 107) 109),Z3337⟩,⟨⟨(R Z613 u80 80),Z6332,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1636,(R Z7738 u94 94),Z1636,Z1636⟩,(R Z2676 u84 84),Z3759⟩,⟨⟨(R (R Z1063 u17 17) u22 22),Z6552,(R (R Z1063 u17 17) u22 22),(R (R Z1063 u17 17) u22 22)⟩,(R (R (R Z1939 u69 69) u97 97) u102 102),Z2870,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1201,(R Z6848 u94 94),Z1201,Z1201⟩,(R u107 Z2232 107),Z3091,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z5870 u63 63) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1471,(R Z7535 u94 94),Z1471,Z1471⟩,(R u113 Z2511 113),Z3496⟩,⟨⟨Z724,Z6384,Z724,Z724⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z7781 u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2731,Z3825⟩,⟨⟨(R u86 Z1134 86),(R Z6596 u94 94),(R u86 Z1134 86),(R u86 Z1134 86)⟩,Z2032,Z2886,(R (R Z4854 u8 8) u72 72)⟩,⟨⟨(R u90 Z1286 90),Z6873,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u43 Z2250 43),(R u109 Z3150 109),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z483 u26 26),Z6012,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1572,(R Z7601 u94 94),Z1572,Z1572⟩,(R u113 Z2552 113),Z3572⟩,⟨⟨(R u90 (R u86 Z927 86) 90),Z6430,(R u90 (R u86 Z927 86) 90),(R u90 (R u86 Z927 86) 90)⟩,⟨(R u107 Z1828 107),Z7813,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2812 u63 63),Z3864⟩,⟨⟨Z1160,Z6700,Z1160,Z1160⟩,Z2081,(R Z2972 u26 26),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1356 90) u94 94),(R Z7140 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u45 Z2312 45),Z3264,Z5549⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5724 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1401,Z7429,Z1401,Z1401⟩,(R u45 Z2335 45),Z3310⟩,⟨⟨(R u107 Z556 107),Z6182,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1622 u127 127),Z7673,(R Z1622 u127 127),(R Z1622 u127 127)⟩,Z2628,Z3684⟩,⟨⟨(R u20 Z998 20),Z6484,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1877,Z2853,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z1189,Z6812,Z1189,Z1189⟩,Z2204,Z3063,Z4968⟩⟩,⟨⟨⟨Z139,Z5814,Z139,Z139⟩,⟨(R u90 Z1443 90),Z7502,(R u90 Z1443 90),(R u90 Z1443 90)⟩,Z2456,Z3417⟩,⟨⟨(R Z617 u80 80),Z6348,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1640,Z7762,Z1640,Z1640⟩,(R Z2680 u84 84),Z3763⟩,⟨⟨(R u86 Z1070 86),Z6568,(R u86 Z1070 86),(R u86 Z1070 86)⟩,(R u38 Z1964 38),Z2874,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u20 Z1219 20),(R Z6852 u94 94),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u107 Z2236 107),Z3096,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5972,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1506,Z7544,Z1506,Z1506⟩,Z2522,Z3517⟩,⟨⟨Z767,Z6400,Z767,Z767⟩,⟨(R u38 Z1742 38),(R Z7786 u94 94),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u86 Z2764 86),Z3842⟩,⟨⟨Z1148,Z6612,Z1148,Z1148⟩,Z2046,Z2891,(R (R Z4863 u8 8) u72 72)⟩,⟨⟨(R u90 Z1335 90),(R Z7044 u94 94),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u107 Z2270 107),Z3171,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u90 Z488 90),Z6028,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1577,(R Z7634 u94 94),Z1577,Z1577⟩,(R u113 Z2556 113),Z3601⟩,⟨⟨Z979,Z6438,Z979,Z979⟩,⟨Z1841,Z7837,Z1841,Z1841⟩,Z2820,Z3875⟩,⟨⟨Z1164,Z6742,Z1164,Z1164⟩,(R (R Z2098 u72 72) u102 102),Z2983,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z1361,(R Z7144 u94 94),Z1361,Z1361⟩,(R u109 Z2316 109),Z3278,Z5579⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z5752 u63 63) u127 127),Z88,Z88⟩,⟨Z1412,(R Z7454 u94 94),Z1412,Z1412⟩,(R u109 (R u78 Z2359 78) 109),(R Z3314 u127 127)⟩,⟨⟨(R u16 Z576 16),Z6298,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1626,Z7687,Z1626,Z1626⟩,(R u20 Z2648 20),Z3710⟩,⟨⟨(R u20 Z1002 20),Z6504,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1882,Z2857,(R (R Z4779 u8 8) u72 72)⟩,⟨⟨Z1193,Z6824,Z1193,Z1193⟩,(R u43 Z2222 43),Z3075,Z5019⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),(R (R Z5859 u63 63) u127 127),(R (R (R Z188 u66 66) u72 72) u84 84),(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨(R u90 Z1451 90),(R Z7513 u94 94),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R Z2484 u80 80),Z3437⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6356,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u16 Z1644 16),(R Z7771 u94 94),(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u113 Z2708 113),Z3795⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6578 u94 94),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z1996,Z2878,(R (R Z4843 u8 8) u72 72)⟩,⟨⟨Z1236,Z6857,Z1236,Z1236⟩,(R u107 Z2241 107),Z3101,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5984,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1515 u94 94),(R Z7569 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2528 49),Z3525⟩,⟨⟨(R Z775 u80 80),Z6410,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1780 u66 66) u97 97) u102 102),(R Z7790 u94 94),(R (R (R Z1780 u66 66) u97 97) u102 102),(R (R (R Z1780 u66 66) u97 97) u102 102)⟩,(R u86 Z2775 86),Z3849⟩,⟨⟨Z1152,Z6628,Z1152,Z1152⟩,(R u38 Z2050 38),(R u113 Z2921 113),(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u90 Z1342 90),(R Z7098 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u107 Z2274 107),Z3181,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u78 Z498 78),Z6120,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1584,Z7647,Z1584,Z1584⟩,(R u49 Z2576 49),Z3633⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6448,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1856,(R Z2838 u127 127),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z1168,Z6781,Z1168,Z1168⟩,(R u109 (R u107 Z2129 107) 109),(R u90 Z2988 90),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z1385,Z7230,Z1385,Z1385⟩,(R u109 Z2321 109),Z3282,Z5584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5781,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1422 20),(R Z7458 u94 94),(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u45 (R u43 Z2383 43) 45),Z3324⟩,⟨⟨Z599,Z6312,Z599,Z599⟩,⟨Z1630,(R Z7734 u94 94),Z1630,Z1630⟩,Z2665,Z3733⟩,⟨⟨(R u20 Z1006 20),(R Z6534 u94 94),(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1887,Z2866,(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1197,Z6842,Z1197,Z1197⟩,(R u107 Z2227 107),Z3080,Z5048⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),(R (R Z5865 u63 63) u127 127),(R (R (R Z193 u66 66) u72 72) u84 84),(R (R (R Z193 u66 66) u72 72) u84 84)⟩,⟨(R Z1464 u84 84),(R Z7531 u94 94),(R Z1464 u84 84),(R Z1464 u84 84)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3489⟩,⟨⟨(R u109 Z663 109),(R Z6368 u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1660,(R Z7775 u94 94),Z1660,Z1660⟩,(R u113 Z2719 113),Z3814⟩,⟨⟨(R u86 (R u70 Z1127 70) 86),(R Z6586 u94 94),(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,Z2020,Z2882,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R (R Z1279 u17 17) u26 26),Z6869,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,(R u43 Z2246 43),(R u45 Z3115 45),Z5271⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5996 u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z7597 u94 94),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u49 Z2532 49),Z3551⟩,⟨⟨(R u16 Z787 16),Z6418,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u107 Z1815 107),(R Z7796 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2797,Z3860⟩,⟨⟨Z1156,Z6680,Z1156,Z1156⟩,(R u38 Z2061 38),Z2946,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R u90 Z1349 90),(R Z7128 u94 94),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u107 Z2278 107),(R Z3207 u94 94),Z5540⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z6136 u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1603,(R Z7654 u94 94),Z1603,Z1603⟩,(R u113 Z2603 113),Z3654⟩,⟨⟨(R u20 Z990 20),Z6456,(R u20 Z990 20),(R u20 Z990 20)⟩,Z1863,Z2842,(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z1180,Z6790,Z1180,Z1180⟩,Z2175,(R u43 Z3009 43),(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1392,Z7288,Z1392,Z1392⟩,(R u109 Z2325 109),Z3302,(R (R Z5662 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5707 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1398,(R Z7414 u94 94),Z1398,Z1398⟩,(R u45 (R u38 Z2331 38) 45),Z3307⟩,⟨⟨(R u107 Z548 107),Z6164,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1615,(R Z7659 u94 94),Z1615,Z1615⟩,(R u113 Z2614 113),Z3675⟩,⟨⟨(R u20 Z995 20),Z6472,(R u20 Z995 20),(R u20 Z995 20)⟩,Z1873,Z2848,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z1186,Z6801,Z1186,Z1186⟩,Z2201,(R u107 Z3045 107),Z4931⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5787 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1433 20),Z7480,(R u20 Z1433 20),(R u20 Z1433 20)⟩,(R u109 (R u107 Z2421 107) 109),Z3339⟩,⟨⟨(R Z614 u80 80),Z6336,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u16 Z1637 16),(R Z7740 u94 94),(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R Z2677 u84 84),Z3760⟩,⟨⟨(R (R Z1064 u17 17) u22 22),Z6556,(R (R Z1064 u17 17) u22 22),(R (R Z1064 u17 17) u22 22)⟩,(R u38 Z1944 38),Z2871,(R (R Z4821 u8 8) u72 72)⟩,⟨⟨(R u20 Z1206 20),(R Z6849 u94 94),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u107 Z2233 107),Z3092,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨Z343,(R (R Z5871 u63 63) u127 127),Z343,Z343⟩,⟨Z1472,(R Z7536 u94 94),Z1472,Z1472⟩,(R u113 Z2512 113),Z3498⟩,⟨⟨(R u16 Z732 16),Z6388,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z7782 u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u38 Z2748 38),Z3829⟩,⟨⟨(R u86 (R u70 Z1137 70) 86),(R Z6598 u94 94),(R u86 (R u70 Z1137 70) 86),(R u86 (R u70 Z1137 70) 86)⟩,Z2035,Z2887,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u90 Z1287 90),Z6875,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u43 Z2251 43),(R u109 Z3151 109),Z5281⟩⟩,⟨⟨⟨(R (R Z484 u14 14) u26 26),Z6016,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1573,(R Z7602 u94 94),Z1573,Z1573⟩,(R u113 Z2553 113),Z3574⟩,⟨⟨Z936,Z6432,Z936,Z936⟩,⟨(R Z1833 u97 97),Z7826,(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2816,Z3866⟩,⟨⟨Z1161,Z6708,Z1161,Z1161⟩,Z2083,Z2973,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1358 90) u94 94),(R Z7141 u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u109 Z2313 109),Z3275,(R (R Z5550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5736,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1409,(R Z7444 u94 94),Z1409,Z1409⟩,(R u45 (R u38 Z2337 38) 45),(R Z3311 u127 127)⟩,⟨⟨(R u107 Z557 107),Z6188,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1623 u127 127),Z7674,(R Z1623 u127 127),(R Z1623 u127 127)⟩,Z2645,Z3686⟩,⟨⟨(R u20 Z999 20),Z6488,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1879,Z2854,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z1190,Z6819,Z1190,Z1190⟩,Z2206,Z3067,Z4969⟩⟩,⟨⟨⟨Z141,(R (R Z5816 u63 63) u127 127),Z141,Z141⟩,⟨Z1445,(R Z7503 u94 94),Z1445,Z1445⟩,Z2478,Z3418⟩,⟨⟨Z618,Z6350,Z618,Z618⟩,⟨(R u16 Z1641 16),Z7763,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u49 Z2682 49),Z3765⟩,⟨⟨(R u86 Z1072 86),(R Z6572 u94 94),(R u86 Z1072 86),(R u86 Z1072 86)⟩,(R u38 (R Z1965 u6 6) 38),Z2875,(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R (R Z1225 u8 8) u22 22),(R Z6853 u94 94),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u107 Z2237 107),Z3098,Z5247⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z5976,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1507,Z7556,Z1507,Z1507⟩,(R u49 Z2523 49),Z3521⟩,⟨⟨(R Z772 u80 80),Z6402,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1755 u33 33),(R Z7787 u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u86 Z2769 86),Z3845⟩,⟨⟨Z1149,Z6616,Z1149,Z1149⟩,Z2047,Z2892,(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R u90 Z1336 90),(R Z7073 u94 94),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u107 Z2271 107),Z3173,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u90 (R u78 Z491 78) 90),Z6112,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1578,Z7635,Z1578,Z1578⟩,(R u113 Z2557 113),Z3602⟩,⟨⟨Z980,Z6440,Z980,Z980⟩,⟨Z1847,Z7843,Z1847,Z1847⟩,(R Z2834 u127 127),Z3876⟩,⟨⟨Z1165,(R Z6755 u94 94),Z1165,Z1165⟩,(R (R Z2099 u72 72) u102 102),Z2984,(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1362,Z7163,Z1362,Z1362⟩,(R u109 Z2317 109),Z3279,(R (R Z5580 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z5760 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1413,(R Z7455 u94 94),Z1413,Z1413⟩,(R u109 Z2361 109),(R Z3315 u127 127)⟩,⟨⟨(R u16 Z577 16),Z6300,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1627,Z7693,Z1627,Z1627⟩,Z2649,Z3712⟩,⟨⟨(R u20 Z1003 20),Z6516,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1883,Z2858,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z1194,(R Z6830 u94 94),Z1194,Z1194⟩,(R u43 Z2223 43),Z3076,Z5023⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5860,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u90 Z1452 90),(R Z7522 u94 94),(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R Z2485 u80 80),Z3439⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6360,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u16 Z1645 16),(R Z7772 u94 94),(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u113 Z2713 113),Z3810⟩,⟨⟨(R u86 Z1122 86),(R Z6580 u94 94),(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2006,Z2879,(R (R Z4844 u8 8) u72 72)⟩,⟨⟨(R u86 Z1242 86),Z6863,(R u86 Z1242 86),(R u86 Z1242 86)⟩,(R u43 Z2243 43),Z3102,Z5266⟩⟩,⟨⟨⟨Z406,Z5988,Z406,Z406⟩,⟨(R Z1516 u94 94),Z7577,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2529 49),Z3545⟩,⟨⟨Z776,Z6412,Z776,Z776⟩,⟨(R (R Z1781 u66 66) u97 97),(R Z7791 u94 94),(R (R Z1781 u66 66) u97 97),(R (R Z1781 u66 66) u97 97)⟩,(R u86 Z2778 86),Z3854⟩,⟨⟨Z1153,Z6662,Z1153,Z1153⟩,(R u38 Z2051 38),(R u113 Z2928 113),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R u90 Z1343 90),(R Z7109 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u107 Z2275 107),Z3186,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u90 Z501 90),Z6124,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1586,Z7648,Z1586,Z1586⟩,(R u49 Z2579 49),Z3639⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6450,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1858,(R Z2839 u127 127),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z1175,(R Z6784 u94 94),Z1175,Z1175⟩,(R u109 (R u107 Z2140 107) 109),(R u90 Z2990 90),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1387,Z7253,Z1387,Z1387⟩,(R u109 Z2322 109),Z3283,(R (R Z5585 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z5782 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1423,(R Z7459 u94 94),Z1423,Z1423⟩,(R u45 (R u43 Z2393 43) 45),Z3326⟩,⟨⟨Z605,(R Z6314 u94 94),Z605,Z605⟩,⟨(R u16 Z1633 16),(R Z7735 u94 94),(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z2666,Z3735⟩,⟨⟨(R u20 Z1007 20),(R Z6536 u94 94),(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1888,Z2867,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1198,Z6843,Z1198,Z1198⟩,(R u107 Z2228 107),Z3082,Z5049⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5867 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1466,(R Z7532 u94 94),Z1466,Z1466⟩,(R u113 Z2506 113),Z3491⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z6372,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1669,(R Z7777 u94 94),Z1669,Z1669⟩,(R u113 Z2720 113),Z3817⟩,⟨⟨(R u86 Z1128 86),(R Z6588 u94 94),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2026,Z2883,(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u90 Z1281 90),Z6870,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u43 Z2247 43),(R u109 Z3137 109),Z5272⟩⟩,⟨⟨⟨Z455,Z6000,Z455,Z455⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z7598 u94 94),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u113 Z2549 113),Z3553⟩,⟨⟨(R u16 Z796 16),Z6420,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u107 Z1818 107),Z7798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2809 u63 63),Z3861⟩,⟨⟨Z1157,Z6684,Z1157,Z1157⟩,(R u38 Z2063 38),Z2958,(R (R Z4873 u8 8) u72 72)⟩,⟨⟨(R u90 Z1353 90),(R Z7137 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 Z2297 45),(R Z3208 u94 94),(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u43 Z531 43),Z6140,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1604,(R Z7655 u94 94),Z1604,Z1604⟩,(R u113 Z2604 113),Z3656⟩,⟨⟨(R u20 Z991 20),(R Z6458 u94 94),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1866,Z2843,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z1181,Z6794,Z1181,Z1181⟩,Z2176,(R u107 Z3028 107),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z1393,Z7399,Z1393,Z1393⟩,(R u109 Z2326 109),Z3303,(R (R Z5671 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19123 ok19123)
