import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s33631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 128105521160359) (lf 7084306408210998558736) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 103365099356196) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971407) (lf 6715371534432717832222) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967755) (lf 8265042170506912530496) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 107764756545596) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059465) (lf 878304193193394216) (lf 114908697059465) (lf 114908697059465)) (node (lf 105016045559979) (lf 94569274638376) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728659) (lf 14161428530) (lf 1728659) (lf 1728659)) (lf 1675403390463279188)) (node (node (lf 86441664369572064459407374) (lf 1144021519950659638) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 7600977387255553949740) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 9932275724) (lf 1810637) (lf 1810637)) (lf 9445881521099733975230))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 102815948431499) (lf 774698309066784784) (lf 102815948431499) (lf 102815948431499)) (node (lf 1044949476249747652) (lf 13691224140) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132506789388489) (lf 101166210285606) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 909820593553129611) (lf 3375485) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1089971177395601554) (lf 9371720695450234617886) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434573) (lf 1008911877969543232) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452463) (lf 127557308317776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 1008900885470511148) (lf 14295408787) (lf 14295408787)) (node (lf 35738222026797) (lf 7084369471799921393704) (lf 35738222026797) (lf 35738222026797)) (node (lf 974919) (lf 950367286265937982) (lf 974919) (lf 974919)) (lf 17249001717)) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 106115691421881) (lf 102266258800686) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564942032) (lf 13959299084) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249067233))) (node (node (node (lf 13221798021) (lf 3490127) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 131951059927056) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 17046683772) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 8781695105466144456742) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 878296495001272336) (lf 113809185431691) (lf 113809185431691)) (node (lf 101717107859607) (lf 113260301500446) (lf 101717107859607) (lf 101717107859607)) (node (lf 62127843385361) (lf 1008918475039309900) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 8781505964177399201848) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 13087719478) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956087) (lf 6715398563727063498796) (lf 69823350956087) (lf 69823350956087)) (node (lf 761931) (lf 8781388844198808289288) (lf 761931) (lf 761931)) (lf 8523849851)) (node (node (lf 88858040197222780681601030) (lf 1008918479804039244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 8265006131814288850990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 7010510423617259749390) (lf 1990851) (lf 1990851)) (lf 3260681))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770743847) (lf 7600977371862391160848) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 1144014369366966326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 8781505956480817807402) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600842263877932630150) (lf 10940039198) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526455) (lf 7600923336363444011038) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556881) (lf 9372026976508780085344) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445818464107210014928) (lf 7674728344649111994430) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1532059) (lf 15033720928) (lf 1532059) (lf 1532059)) (node (lf 106115691405471) (lf 7822239236948668891180) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728667) (lf 8560136001704948105224) (lf 1728667) (lf 1728667)) (lf 114852675792889672121417788)) (node (node (lf 31338833174565) (lf 131952335093872) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8781695092272004923406) (lf 15906676933) (lf 15906676933)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 8855193839290336739344) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754491495030974873608) (lf 139650862661696) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841))) (node (node (lf 13490266249) (lf 3285391) (lf 13490266249) (lf 13490266249)) (node (lf 131404458745999) (lf 756691607138664478) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 8265060184905422045248) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 130854501072956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114358941237384) (lf 92369916493864) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916399583387) (lf 9371729708147047514152) (lf 103916399583387) (lf 103916399583387)) (node (lf 102762089264516544363790356) (lf 14161510460) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543)) (node (node (lf 999903581552459918) (lf 918841538850160698) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588751548574) (lf 9371864818334892130348) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778271) (lf 846766893925957644) (lf 778271) (lf 778271)) (lf 2105473))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715851) (lf 8264925050528321617936) (lf 129204361715851) (lf 129204361715851)) (node (lf 1044949476249731208) (lf 131955220676686) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145161) (lf 127554489745446) (lf 16175145161) (lf 16175145161))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930803) (lf 7084333437505344225310) (lf 34638441930803) (lf 34638441930803)) (node (lf 44535523123217) (lf 1144019866925105216) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017710) (lf 129757942218856) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295408773) (lf 107213927448620) (lf 14295408773) (lf 14295408773)) (node (lf 106115557187757) (lf 7822284270745919422504) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728711) (lf 1153037515835310142) (lf 1728711) (lf 1728711)) (lf 17249001657)) (node (node (lf 10773096719422698307588) (lf 105564056027200) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1153027620231151800) (lf 113261375242286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 17180917772) (lf 1892581) (lf 1892581)) (lf 141304358772929))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 7084369458605781860368) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551661581) (lf 9371783759039157452854) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 103365502009386) (lf 16846250155) (lf 16846250155))) (node (node (lf 96217938927759) (lf 878301992559493136) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925158) (lf 10604216350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595533) (lf 1144026463994871884) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577380161132323242064) (lf 7674701321951836094524) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12416360585) (lf 12886237248) (lf 12416360585) (lf 12416360585)) (node (lf 34638576148527) (lf 105564659515436) (lf 34638576148527) (lf 34638576148527)) (node (lf 614427) (lf 7674611221371986198536) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 96218610196615) (lf 1008919579315667022) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 927837189072076846) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 104463134605326) (lf 7315726437) (lf 7315726437)) (lf 3211535))) (node (node (node (lf 9740205152083120300038) (lf 3473761) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 61026049810447) (lf 8265069165716397735952) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 864793391358541882) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823917) (lf 8781713122063677227050) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187857) (lf 878304192522305566) (lf 1187857) (lf 1187857)) (node (lf 12953526441) (lf 900806795214782494) (lf 12953526441) (lf 12953526441)) (node (lf 132505178546321) (lf 14966390792) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731804368) (lf 8707908142365311565886) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627475) (lf 1335420) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117047) (lf 7379535393577343860780) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 8560145008904202862600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 115457138711704186634747998)) (node (node (lf 57728185999399) (lf 139648916504700) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893181639) (lf 105565599039546) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 103364025614356) (lf 15369543845) (lf 15369543845)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 94567664025616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960348811304) (lf 9445579732637779984420) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 6715389548831227346974) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125297862) (lf 7822347334334842257472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 127556100358206) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 13087637548) (lf 10403094675) (lf 10403094675)) (node (lf 138001528610987) (lf 109962437656616) (lf 138001528610987) (lf 138001528610987)) (node (lf 134704470204565) (lf 14161674320) (lf 134704470204565) (lf 134704470204565)) (lf 2089207)) (node (node (lf 6509813777) (lf 107214866972730) (lf 6509813777) (lf 6509813777)) (node (lf 1581121) (lf 9371900847131911159852) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 11408850956) (lf 1826975) (lf 1826975)) (lf 70927023743073))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 100065222246416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 131955623329876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855486620552901755048) (lf 8781496947082539794470) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 8264925058224903012382) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 9371954905720602493000) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372022478413690945710) (lf 140753327095916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237139) (lf 13087653934) (lf 1237139) (lf 1237139)) (node (lf 105565801365676) (lf 9371810772940340330536) (lf 105565801365676) (lf 105565801365676)) (node (lf 1826967) (lf 9126903816) (lf 1826967) (lf 1826967)) (lf 16443580601)) (node (node (lf 125905692598437) (lf 918844288233209928) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 11677958190) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876131) (lf 1044939574134423564) (lf 1876131) (lf 1876131)) (lf 141303419248833))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 7379562399781945344016) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 864791192335286326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930661) (lf 140748897910826) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 113810124955787) (lf 918841536031588368) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653868811560468630) (lf 819742001921966110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858284177) (lf 9372026966613175435342) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363565) (lf 7674728343549600366652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12349259912) (lf 13423370312) (lf 12349259912) (lf 12349259912)) (node (lf 69823216705583) (lf 116559775957036) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810643) (lf 107761266884616) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 127005875364007) (lf 1080980471888609364) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 1080959576402952238) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 140747018862606) (lf 7315693605) (lf 7315693605)) (lf 3195157))) (node (node (node (lf 110510650499207) (lf 3162467) (lf 110510650499207) (lf 110510650499207)) (node (lf 61027123585039) (lf 8855446040869469945872) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028331806735) (lf 8855364999165921312826) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994218402152620) (lf 103366441533496) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140973577) (lf 954870333990141982) (lf 1140973577) (lf 1140973577)) (node (lf 1531963) (lf 927828392979054622) (lf 1531963) (lf 1531963)) (node (lf 8855378520966094717072) (lf 14966439950) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 8781713133058793504830) (lf 16846332147) (lf 16846332147))) (node (node (lf 12617728148) (lf 878304194132918326) (lf 12617728148) (lf 12617728148)) (node (lf 105015911309487) (lf 8855274919476792344620) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 9445669789237164769288) (lf 6241820749) (lf 6241820749)) (lf 115457101795695841518534718)) (node (node (lf 57727112224777) (lf 86871082516496) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 116560715481146) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535)) (lf 3359023)))) (node (node (node (node (lf 1335435) (lf 3473729) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 7527046280379342618640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 113263388508236) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 8560226089090658467876) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 7600833264370896437278) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092016033906830) (lf 8265096213702441074752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191861423) (lf 114362363281476) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 123156577386536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729171) (lf 15973638254) (lf 729171) (lf 729171)) (lf 16577880247)) (node (node (lf 319523) (lf 918839888039215168) (lf 319523) (lf 319523)) (node (lf 70922862567481) (lf 1080958476891324460) (lf 70922862567481) (lf 70922862567481)) (node (lf 141302345474257) (lf 11945787404) (lf 141302345474257) (lf 141302345474257)) (lf 70926889525313))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 112159850332176) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 15033401440) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 9445588740936546369574) (lf 7181262891) (lf 7181262891))) (node (node (lf 43433863667727) (lf 3506559) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015777091763) (lf 102265185058846) (lf 105015777091763) (lf 105015777091763)) (node (lf 53331750395921) (lf 8265069198701746569292) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 7674701316454277955634) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546515) (lf 1008913530592428078) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 1080956277868068904) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108007568218308758) (lf 6936615357632695353352) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 135256306679992)) (node (node (lf 1026913085091496068) (lf 1080973874818842696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1062963868517138444) (lf 1892515) (lf 1892515)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961386) (lf 864770301614358544) (lf 129754989961386) (lf 129754989961386)) (node (lf 121510062301381) (lf 927841587118587958) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792233005) (lf 8707709972986590625834) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198697607) (lf 878294296917508126) (lf 113811198697607) (lf 113811198697607)) (node (lf 1405158271937331240) (lf 837756400431480862) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 123709085556937) (lf 1080980467123880020) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 8560226102284798001212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3959676955) (lf 13826023502) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 139649520484396) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 130851011411976) (lf 2056415) (lf 2056415)) (lf 68727329366077)) (node (node (lf 8486285992611741450374) (lf 1080987068958376032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 109963377180726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 7674701296663068655630) (lf 16443580645) (lf 16443580645)) (lf 3408159))) (node (node (node (lf 9731907717) (lf 3211625) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 9372026932528314974224) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 1080966173472718906) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994217999302828) (lf 127555697705016) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 44531361882121) (lf 107212987924510) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576115755) (lf 9371954882630858309662) (lf 34638576115755) (lf 34638576115755)) (node (lf 696403) (lf 14161330214) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 9445777915210640457808) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120958896783508) (lf 1008913531129298998) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200551866543) (lf 8265042159511796252716) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305037) (lf 846754799297871884) (lf 15101305037) (lf 15101305037)) (lf 140204578889919)) (node (node (lf 101716168335525) (lf 6420223621556246741008) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 139650460008506) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 6936741473815424745508) (lf 15638257863) (lf 15638257863)) (lf 3506479))))) (node (node (node (node (node (lf 90117) (lf 3178809) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 7527028265980833103888) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 123158187999296) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 104464611000356) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342585993) (lf 3195245) (lf 11342585993) (lf 11342585993)) (node (lf 105015105872015) (lf 6862945487022662680606) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 8855337980866691924032) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324271) (lf 114361826410556) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731948680) (lf 864783498371137576) (lf 9731948680) (lf 9731948680)) (node (lf 138001528627387) (lf 95668786282536) (lf 138001528627387) (lf 138001528627387)) (node (lf 1744981) (lf 14161477688) (lf 1744981) (lf 1744981)) (lf 16443662549)) (node (node (lf 105014031999119) (lf 864793393975787578) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551768223) (lf 8265060173910305767468) (lf 140200551768223) (lf 140200551768223)) (node (lf 794719) (lf 882786895388639244) (lf 794719) (lf 794719)) (lf 9445881521099197104318))) (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 9371720687753653223440) (lf 129205167038635) (lf 129205167038635)) (node (lf 936859236700815496) (lf 139651667968076) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638241481) (lf 103365233573926) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089973376418857106) (lf 95668115193886) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535523155985) (lf 9371954901322555981888) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407143362735) (lf 129756331606096) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14295408787) (lf 1008913530458210348) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311931) (lf 8264961092519480180776) (lf 68723839311931) (lf 68723839311931)) (node (lf 581655) (lf 1071972722542493758) (lf 581655) (lf 581655)) (lf 16577896681)) (node (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 141300197744829) (lf 105564793733166) (lf 141300197744829) (lf 141300197744829)) (node (lf 140752589668560) (lf 15570108428) (lf 140752589668560) (lf 140752589668560)) (lf 17249067201))) (node (node (node (lf 882795696851320965) (lf 3539279) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538124849165) (lf 9664692240) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162629) (lf 7084387493895012302902) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 8781713119864653971494) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 878297594512916496) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802102669479) (lf 116558836432926) (lf 135802102669479) (lf 135802102669479)) (node (lf 62128917192721) (lf 9371954907919625748556) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186193) (lf 9445588750832151019576) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10134659209) (lf 12483584058) (lf 10134659209) (lf 10134659209)) (node (lf 35738356146207) (lf 6862972516317008347180) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007709) (lf 91268592222216) (lf 1007709) (lf 1007709)) (lf 8389615723)) (node (node (lf 88859811120685952419553314) (lf 1080976073842098252) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 8855301942174068244526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 9445480641351349747726) (lf 1990819) (lf 1990819)) (lf 3293449))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 8265060158517142978576) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769924) (lf 7527136375461634375738) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507057873069) (lf 9445588743135569625130) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600842271574581174410) (lf 13087522846) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639145) (lf 7822284265248361283614) (lf 12416639145) (lf 12416639145)) (node (lf 132505178579089) (lf 1144037459111149664) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731837160) (lf 8560172060188781084734) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117051) (lf 8264961094718503436332) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056395) (lf 9445579717244617195528) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276)) (node (node (lf 22542605918217) (lf 131954482577520) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 131953610063926) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 8781713106670514438158) (lf 15906676901) (lf 15906676901)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 756683910557270032) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485877768) (lf 112163608428616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 140748495257636) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780147877691534) (lf 9371702681051725103134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 113813078204559) (lf 8855355995265201438784) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090831) (lf 134153036005436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13959831688) (lf 783720904101576748) (lf 13959831688) (lf 13959831688)) (node (lf 138001394393259) (lf 100066832859176) (lf 138001394393259) (lf 138001394393259)) (node (lf 102762974726248130400632852) (lf 12617244732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800679)) (node (node (lf 999903581552427150) (lf 954870335869190202) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9371810785588751483038) (lf 8265069181109560524844) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843423) (lf 882795691481792524) (lf 1843423) (lf 1843423)) (lf 70927023841393))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 8855220860888101011472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 13825441870) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 129753513033766) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887797121270329483274) (lf 3506557) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339772796967) (lf 7379481342685233922078) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192783) (lf 918844283468480584) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 130857453863016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408773) (lf 1144008874291871788) (lf 14295408773) (lf 14295408773)) (node (lf 12953559227) (lf 8265006128515753967656) (lf 12953559227) (lf 12953559227)) (node (lf 2023635) (lf 1153044112905076798) (lf 2023635) (lf 2023635)) (lf 16577798329)) (node (node (lf 88255274378863047984037892) (lf 107215269625920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 116559910174766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 936852081955274764) (lf 1925349) (lf 1925349)) (lf 17248952545))) (node (node (node (lf 2617368583) (lf 3473749) (lf 2617368583) (lf 2617368583)) (node (lf 103915460059301) (lf 819734305340571664) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947140) (lf 7527136373262611120182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 104465013653546) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124972175) (lf 878304191582781456) (lf 113810124972175) (lf 113810124972175)) (node (lf 9076653869361651925142) (lf 139648580960286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 114912858316945) (lf 954876379022393422) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577380161132323209296) (lf 8560145037491505184828) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10067542152) (lf 12885450816) (lf 10067542152) (lf 10067542152)) (node (lf 34638576148511) (lf 109962706092076) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007643) (lf 101164197019656) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 127005338443943) (lf 113260637421646) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 8855446057362144362542) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 114358739402766) (lf 7047258181) (lf 7047258181)) (lf 3293455))) (node (node (node (lf 9740205152083120300036) (lf 3490145) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 34637770711055) (lf 8855364976076177129488) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815684) (lf 9371810782835944980538) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507057627309) (lf 103366038880306) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9346855575561) (lf 878307491057238046) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526441) (lf 8265060166213724373022) (lf 12953526441) (lf 12953526441)) (node (lf 132506252353681) (lf 1728524) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011597586640) (lf 8781695118660283990078) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12550627467) (lf 1597564) (lf 12550627467) (lf 12550627467)) (node (lf 106115691307167) (lf 7527109346167288709164) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321749) (lf 8781505937789120135176) (lf 6510321749) (lf 6510321749)) (lf 115457138711704186634616894)) (node (node (lf 57727112241161) (lf 139651063988348) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 109963645616186) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 129752305074196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 1044936279962452104) (lf 6715389541134645952528) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 131954818023496) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960214593576) (lf 8560145024297365651492) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 6862963501421172195358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191291231262545068174) (lf 8855365002464456196160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058031) (lf 129755123646526) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 878301994438541356) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 112161460944936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1098999269653364932) (lf 14966980688) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023655)) (node (node (lf 6510092319) (lf 1144021520219095098) (lf 6510092319) (lf 6510092319)) (node (lf 4362592317) (lf 8855446056262632734764) (lf 4362592317) (lf 4362592317)) (node (lf 1843297) (lf 846770192460890124) (lf 1843297) (lf 1843297)) (lf 70927023743041))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 102264245534736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893214411) (lf 14228095060) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 7231979452087373643814) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 783713204902936606) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62127843418185) (lf 1080973870054113352) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 140753461313646) (lf 1974385) (lf 1974385))) (node (node (lf 1302679) (lf 864786796906020910) (lf 1302679) (lf 1302679)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 2023623) (lf 846751500762972168) (lf 2023623) (lf 2023623)) (lf 17248886969)) (node (node (lf 774711505958748292) (lf 927851487487967304) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 565315) (lf 139649654702126) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1071961172301299724) (lf 1925351) (lf 1925351)) (lf 1157564758318907584))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 103365704237220) (lf 7600923328666862616592) (lf 103365704237220) (lf 103365704237220)) (node (lf 114912724082885) (lf 9371810780636921724982) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 9445534699940041080874) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697611) (lf 1080971122617221136) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 132506252353743) (lf 1144027563506499662) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 8560172059089269456956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12349243528) (lf 13691543628) (lf 12349243528) (lf 12349243528)) (node (lf 69823216705567) (lf 123156845821996) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810635) (lf 114358336749576) (lf 1810635) (lf 1810635)) (lf 1144052310303654074)) (node (node (lf 127005338427527) (lf 116561319788628) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377247941) (lf 1144009971320455214) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 7010564466812788293646) (lf 7852564549) (lf 7852564549)) (lf 3277077))) (node (node (node (lf 11342520455) (lf 3228003) (lf 11342520455) (lf 11342520455)) (node (lf 11142112669538808283150) (lf 1008885489690476560) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028197556239) (lf 927843786141843514) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 104465953177656) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638710399027) (lf 954849990743326750) (lf 34638710399027) (lf 34638710399027)) (node (lf 8855446076609906966672) (lf 950363984912433172) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443662515) (lf 9445804926912800079934) (lf 16443662515) (lf 16443662515))) (node (node (lf 14765211796) (lf 878307492667850806) (lf 14765211796) (lf 14765211796)) (node (lf 105015911309471) (lf 837764097012875308) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369941) (lf 8781695088973470040072) (lf 8389369941) (lf 8389369941)) (lf 141304358985967)) (node (node (lf 57728185999369) (lf 7084261372214724771856) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503777927) (lf 123157785346106) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 7010510435711887654948) (lf 7449927719) (lf 7449927719)) (lf 3408175)))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 7600833256674315042832) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 116561923440716) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 8781695104366632828964) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 8264916051025648255006) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 954868682440998976) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 127556503011396) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 151734014066692) (lf 918841537910636588) (lf 151734014066692) (lf 151734014066692)) (node (lf 9224218816401005428890) (lf 131952670539816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 729159) (lf 17181696128) (lf 729159) (lf 729159)) (lf 17114783975)) (node (node (lf 352291) (lf 918841539252813888) (lf 352291) (lf 352291)) (node (lf 8657575997) (lf 9372026947921477763116) (lf 8657575997) (lf 8657575997)) (node (lf 1153045214564942032) (lf 12348489740) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70926889394241))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 113259361976336) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 139653010145376) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 7674728331454972461094) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107957927) (lf 105563719991326) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418129) (lf 8855365009061525962828) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202601) (lf 9445588747533616136242) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 9372026945722454507560) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288981) (lf 7010402333927667777544) (lf 6510288981) (lf 6510288981)) (lf 140753999036600)) (node (node (lf 1026915284114751620) (lf 109964250021960) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 7084387489496965791790) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1153035862406725644) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 9371810759746200797200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 954863184882860086) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630988) (lf 8781496949281563050026) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 113811198828687) (lf 774708756708950046) (lf 113811198828687) (lf 113811198828687)) (node (lf 171528109367350) (lf 9371783745845017919518) (lf 171528109367350) (lf 171528109367350)) (node (lf 132505178579145) (lf 9372026969911710318676) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 9445669817824467091516) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 69823216607263) (lf 6863008545114027376684) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826971) (lf 140746616209416) (lf 1826971) (lf 1826971)) (lf 114852675792889672658419804)) (node (node (lf 8486322021408760414342) (lf 123156242071648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 112162400469046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 8560145012202737745934) (lf 15638241477) (lf 15638241477)) (lf 3440927))) (node (node (node (lf 92918464454789) (lf 3228009) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 1143993478646038544) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 9372026955618059157562) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 129754720993336) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 1144021518340046878) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665754) (lf 1080950780309930014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1745107) (lf 14966636582) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 8781713142954398154832) (lf 2007157) (lf 2007157))) (node (node (lf 14765490324) (lf 1080963977066709046) (lf 14765490324) (lf 14765490324)) (node (lf 140200551866527) (lf 8855337969871575646252) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843421) (lf 855761998686830604) (lf 1843421) (lf 1843421)) (lf 140204578824383)) (node (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 109964048269376) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 8707628904894762926116) (lf 15638257831) (lf 15638257831)) (lf 3522863))))) (node (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 7600815242275805528080) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 131954281152576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 114360215797796) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490069641) (lf 3244397) (lf 13490069641) (lf 13490069641)) (node (lf 131404458746023) (lf 7084306415907579953182) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 900825486912454720) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 127555966140476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114358941237384) (lf 1008898686447255592) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916399648939) (lf 6862972514117985091624) (lf 103916399648939) (lf 103916399648939)) (node (lf 64327135043605) (lf 14966784056) (lf 64327135043605) (lf 64327135043605)) (lf 16443547861)) (node (node (lf 999886538786652302) (lf 878307492936286266) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7084410014100092207262) (lf 8855355984270085161004) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 778319) (lf 765702099425329164) (lf 778319) (lf 778319)) (lf 9445881518900173848766))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649227) (lf 95667175669776) (lf 102816082649227) (lf 102816082649227)) (node (lf 1044945627757707400) (lf 116562057658446) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241449) (lf 104464745218086) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 6715398556030482104350) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 1080969472007602240) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773255855) (lf 130855843250256) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1220741) (lf 1080958479508570156) (lf 1220741) (lf 1220741)) (node (lf 68723570860077) (lf 7084387486198430908456) (lf 68723570860077) (lf 68723570860077)) (node (lf 974871) (lf 1071979319612260414) (lf 974871) (lf 974871)) (lf 16577896633)) (node (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 109962840309806) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 15838576652) (lf 843877) (lf 843877)) (lf 141304358904033))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 139647641436176) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388872717) (lf 8264979114614571089974) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 97867943788586) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858317001) (lf 1080976069077368908) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084153425) (lf 8560226100085774745656) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12416376981) (lf 13087752250) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956079) (lf 100067101294636) (lf 69823350956079) (lf 69823350956079)) (node (lf 680011) (lf 7010510420318724866056) (lf 680011) (lf 680011)) (lf 8389615675)) (node (node (lf 88859811084653856798556166) (lf 112163273277516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 864786794288775214) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 7674611224670521081870) (lf 1597603) (lf 1597603)) (lf 3195149))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 8855355968876922372112) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027697860) (lf 7600923351756606799930) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307900154029) (lf 7674728333653995716650) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7600842271574581174406) (lf 819744752982736926) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639145) (lf 864777998195752990) (lf 12416639145) (lf 12416639145)) (node (lf 132506252353737) (lf 1144046255204171888) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 8781532989073698357310) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579275) (lf 16107462768) (lf 10671579275) (lf 10671579275)) (node (lf 106115691372719) (lf 819749698503360556) (lf 106115691372719) (lf 106115691372719)) (node (lf 1663131) (lf 7231979435594699227144) (lf 1663131) (lf 1663131)) (lf 114852675792886373586534460)) (node (node (lf 57727112241189) (lf 1144046257687216240) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 12214829110) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845)) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468516) (lf 9371702673355143708688) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485861384) (lf 113263120072776) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040680) (lf 7231970443788607258660) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 6420241643651337650206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405532717199) (lf 918839885421969472) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090799) (lf 140750105870396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 878297596391964716) (lf 3422724115) (lf 3422724115)) (node (lf 105015911276715) (lf 102265856147496) (lf 105015911276715) (lf 105015911276715)) (node (lf 134705007206597) (lf 14966816828) (lf 134705007206597) (lf 134705007206597)) (lf 8523800631)) (node (node (lf 8191210140077751713934) (lf 1008913531397734458) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588483047582) (lf 8855364991469339918380) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1827023) (lf 1062939679260966924) (lf 1827023) (lf 1827023)) (lf 70927023841377))) (node (node (node (lf 2483134469) (lf 3408201) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 783705508321542160) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5302231115) (lf 139651802185806) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 140748629475366) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 7527055295275178770462) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412305) (lf 927851482723237960) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762365821102) (lf 140753058660456) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 8855301938875533361192) (lf 12685107373) (lf 12685107373)) (node (lf 1728663) (lf 1071986467847127148) (lf 1728663) (lf 1728663)) (lf 17248985321)) (node (node (lf 10773348923200854310916) (lf 1144019869408149568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922748) (lf 123156980039726) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 1062952873400696844) (lf 1990885) (lf 1990885)) (lf 17248952513))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 9371765723749927010320) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 7600923349557583544374) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 114360618450986) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113811198713999) (lf 864780748316999696) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076626847213796245654) (lf 6863008537417445982238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573321) (lf 8855446074954330406990) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577380161132188991568) (lf 8781505966376422457404) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12349259924) (lf 13087801408) (lf 12349259924) (lf 12349259924)) (node (lf 69823216705591) (lf 112161729380396) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608356753915930) (lf 103363220307976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816699)) (node (node (lf 100616656707719) (lf 113262784905294) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 1008901982364893230) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 129751902421006) (lf 7047258149) (lf 7047258149)) (lf 3375377))) (node (node (node (lf 9731907719) (lf 3514795) (lf 9731907719) (lf 9731907719)) (node (lf 61027123585063) (lf 927820696397660176) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 900822188377571386) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 114361155321906) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140973581) (lf 900827138461597726) (lf 1140973581) (lf 1140973581)) (node (lf 1581241) (lf 8855355976573503766558) (lf 1581241) (lf 1581241)) (node (lf 8855446076609906966728) (lf 1826828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1990771) (lf 9003056047545201262654) (lf 1990771) (lf 1990771))) (node (node (lf 12684845205) (lf 17046986878) (lf 12684845205) (lf 12684845205)) (node (lf 140200686117039) (lf 7600896322462261133356) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 9445588724443871952904) (lf 6510321741) (lf 6510321741)) (lf 115457138711704186097745982)) (node (node (lf 31338833158153) (lf 6198817656675055681552) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 112162668904506) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 140747421515796) (lf 1892455) (lf 1892455)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 6862963493724590800912) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 13422788680) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 8781505953182282924068) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033287691) (lf 3506545) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 7379472335485979164702) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 927847084676726848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 130854635290686) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 900814494413422636) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 113260972589096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 990909030104334484) (lf 15571083368) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023607)) (node (node (lf 6510092305) (lf 900825489529700416) (lf 6510092305) (lf 6510092305)) (node (lf 4362592313) (lf 1008900882853265452) (lf 4362592313) (lf 4362592313)) (node (lf 8657838161) (lf 936842186350477324) (lf 8657838161) (lf 8657838161)) (lf 70927023611969))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 105562780467216) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 139652204838996) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 8560145025396877279270) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789811215) (lf 3441023) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855654) (lf 9371729702649489375262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535388905489) (lf 9372026963314640552008) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 140753863966836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237127) (lf 878307492130979886) (lf 1237127) (lf 1237127)) (node (lf 35738356244535) (lf 1008898683830009896) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630359) (lf 855758700151930888) (lf 1630359) (lf 1630359)) (lf 140753999134952)) (node (node (lf 1026915284316102818) (lf 954873085252239432) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 614467) (lf 6863008546213539004462) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1153025966801928204) (lf 1990887) (lf 1990887)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 8265006115321614434320) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323595) (lf 900819989354315830) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 7010591503803715354666) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 107212048400400) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953558569) (lf 7084387480700872769566) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085573265) (lf 1008922873085821012) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074449) (lf 8781532987974186729532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 34638307647519) (lf 131952938975276) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413)) (lf 70926889607229)) (node (node (lf 6715398561535624495238) (lf 1144030866671910996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747289221) (lf 102266795671606) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 7010591488410552565774) (lf 6778560549) (lf 6778560549)) (lf 3293461))) (node (node (node (lf 13490004103) (lf 3309923) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594819598) (lf 9371954874934276915216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929465414) (lf 8855446063959214129210) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218401956012) (lf 107764488110136) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435957263) (lf 1080971123556745246) (lf 5435957263) (lf 5435957263)) (node (lf 34638710399019) (lf 8855446048566051340318) (lf 34638710399019) (lf 34638710399019)) (node (lf 8855446076609906933904) (lf 14161313828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577880243) (lf 9445669822222513602628) (lf 16577880243) (lf 16577880243))) (node (node (lf 120958896783508) (lf 918841538581725238) (lf 120958896783508) (lf 120958896783508)) (node (lf 140200551866551) (lf 7527172396562072010796) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369933) (lf 765690004797243404) (lf 8389369933) (lf 8389369933)) (lf 141304358985919)) (node (node (lf 10920724715757726105608) (lf 8264852992934283558928) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 8781397866791225835556) (lf 16040927463) (lf 16040927463)) (lf 3440943)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 96218878664843) (lf 8264916043329066860560) (lf 96218878664843) (lf 96218878664843)) (node (lf 128106595131529) (lf 123158993305676) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 93469628776486) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 837769598262853778) (lf 8855211861385427648542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 44535523156041) (lf 9371900858127027437632) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485231) (lf 129755526299716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 151738241949700) (lf 927836092177694764) (lf 151738241949700) (lf 151738241949700)) (node (lf 9224227823600260169882) (lf 11275305000) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974937) (lf 950363986925699122) (lf 974937) (lf 974937)) (lf 17114783927)) (node (node (lf 417827) (lf 927847087293972544) (lf 417827) (lf 417827)) (node (lf 8657575993) (lf 1144008871808827436) (lf 8657575993) (lf 8657575993)) (node (lf 123709958095056) (lf 12616957964) (lf 123709958095056) (lf 123709958095056)) (lf 70926084087873))) (node (node (node (lf 11074183301) (lf 3440975) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 116557896908816) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 16107143280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 8560226090190170095654) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669491) (lf 109961766567966) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 927853681746493516) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8560145035292481929272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 1144021519413788718) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211759) (lf 1144006672785571880) (lf 35738356211759) (lf 35738356211759)) (node (lf 5973385289) (lf 90169080578056) (lf 5973385289) (lf 5973385289)) (lf 140753864818872)) (node (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9371783754641110941742) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1153051255569743884) (lf 1925315) (lf 1925315)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961380) (lf 8265042144118633463824) (lf 129754989961380) (lf 129754989961380)) (node (lf 130306960662733) (lf 1008906380411404342) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824881924623630630956) (lf 9445579735936314867754) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 6420178585566483398790) (lf 878296495940796446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 171528109367336) (lf 7379562407478526738462) (lf 171528109367336) (lf 171528109367336)) (node (lf 114912724066449) (lf 1144030862041382996) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347153) (lf 9445777904215524180028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269907) (lf 14228676692) (lf 1269907) (lf 1269907)) (node (lf 106115691405495) (lf 7527091331768779194412) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 7231970428395444469768) (lf 1728715) (lf 1728715)) (lf 114852675792889672658419772)) (node (node (lf 8486322024707295297670) (lf 123158389555296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 113261912113206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 8781505941087655018510) (lf 15638241445) (lf 15638241445)) (lf 3473695))) (node (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105904783) (lf 6420223629252828135454) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 7600959383852160712768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 140749837434936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957257) (lf 11275624488) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550600218) (lf 9372026940224896368670) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728707) (lf 14161362986) (lf 1728707) (lf 1728707)) (node (lf 68727329415253) (lf 9445795929609149972560) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302559) (lf 1080971125167358006) (lf 1302559) (lf 1302559)) (node (lf 105015642808479) (lf 900814491796176940) (lf 105015642808479) (lf 105015642808479)) (node (lf 14832804045) (lf 1062927584632881164) (lf 14832804045) (lf 14832804045)) (lf 140204310388927)) (node (node (lf 128104447402149) (lf 6715371526736136437776) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 97867541135396) (lf 16577847527) (lf 16577847527)) (lf 3162419))))) (node (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 8264898028930557345808) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 12885917760) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 8264898036627138740254) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858267791) (lf 9371846814931498893376) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567834670) (lf 129754989428796) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13959831694) (lf 1008913530189774888) (lf 13959831694) (lf 13959831694)) (node (lf 138001394393267) (lf 783718702461075496) (lf 138001394393267) (lf 138001394393267)) (node (lf 102762974726248130400632900) (lf 12617146428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706416615636)) (node (node (lf 999903581552459926) (lf 900827140340645946) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751548590) (lf 918828890305691692) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1040479) (lf 11006148620) (lf 1040479) (lf 1040479)) (lf 9408965512754617893054))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 7084333429808762830864) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044949476249747592) (lf 123159127523406) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108474212521) (lf 114360350015526) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 6862972508620426952734) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 9372026958916594040896) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 140751448047696) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1745045) (lf 1080971124496269356) (lf 1745045) (lf 1745045)) (node (lf 68723839311917) (lf 9371783751342576058408) (lf 68723839311917) (lf 68723839311917)) (node (lf 103367511432038938879508502) (lf 1098994320306765886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249001705)) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 112161863598126) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 15972810764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358904001))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 6863008529720864587792) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 837769594571014198) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 101166478721066) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (node (lf 7010591510958326464662) (lf 131951999451166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085573325) (lf 9372026965513663807564) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577380161132323242088) (lf 7231979464182001549372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12416376969) (lf 12885426211) (lf 12416376969) (lf 12416376969)) (node (lf 69823350956063) (lf 102266124582956) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 8781397851398063046664) (lf 1007691) (lf 1007691)) (lf 8523833403)) (node (node (lf 100617059377319) (lf 1144026468625399884) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 9371810776238875213870) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 103363622961166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123585067) (lf 918813497142902800) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472298815690) (lf 8855301948771138011194) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057823949) (lf 8560226092389193351210) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7600842271574514024582) (lf 878301993499017246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515703) (lf 9371810767442782191646) (lf 1515703) (lf 1515703)) (node (lf 123709085524113) (lf 14161084424) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153054011731837136) (lf 8560226103384309628990) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12550660251) (lf 16107724912) (lf 12550660251) (lf 12550660251)) (node (lf 106115691372703) (lf 9371765739143089799212) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 7674701293364533772296) (lf 2056347) (lf 2056347)) (lf 2089087)) (node (node (lf 31338833174537) (lf 1144046259834699888) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912860231) (lf 139650191573046) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 7231862348601457147924) (lf 16443547813) (lf 16443547813)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 1044928033423917192) (lf 6420241635954756255760) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614661) (lf 116561655005256) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 8707709969688055742500) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 94568603549726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532684431) (lf 9371864829330008408128) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735783) (lf 114361960628286) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 11544059948) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 105564391079976) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510330671253) (lf 14161526846) (lf 121510330671253) (lf 121510330671253)) (lf 2023667)) (node (node (lf 4362330129) (lf 1080971125435793466) (lf 4362330129) (lf 4362330129)) (node (lf 9371806279240076607646) (lf 9371873825534146887724) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2089183) (lf 11140382732) (lf 2089183) (lf 2089183)) (lf 70927023841345))) (node (node (node (lf 4630618117) (lf 3424585) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 9371729694952907980816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181295691) (lf 123159530176596) (lf 7181295691) (lf 7181295691)) (node (lf 15638012073) (lf 7010609516003201613862) (lf 15638012073) (lf 15638012073))) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772698647) (lf 7822203200455068467230) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434513) (lf 1008916276016054344) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762097385646) (lf 130857722298476) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691241495) (lf 11678277678) (lf 3691241495) (lf 3691241495)) (node (lf 12953559213) (lf 864783495753891880) (lf 12953559213) (lf 12953559213)) (node (lf 2023647) (lf 1153051261139943532) (lf 2023647) (lf 2023647)) (lf 17248985273)) (node (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922744) (lf 131953073193006) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 936853181466918924) (lf 1876163) (lf 1876163)) (lf 17248821441))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884139) (lf 9371783738148436525072) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 7822284278442500816950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 129753781469226) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 878307490117713936) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178595529) (lf 1080977168588996686) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 9445588753031174275132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101165137297544) (lf 13423108168) (lf 101165137297544) (lf 101165137297544)) (node (lf 34638576082975) (lf 113261241024556) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827037) (lf 104462731952136) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 100617059360903) (lf 1008922877850550356) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 9371954891426951331886) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 130851414065166) (lf 7315693637) (lf 7315693637)) (lf 3178773))) (node (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049777679) (lf 954842294161932304) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 918836586887086138) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080994218402152652) (lf 129754318340146) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361898509) (lf 918841536971112478) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515689) (lf 918821193724297246) (lf 1515689) (lf 1515689)) (node (lf 8265082710607389065360) (lf 14161133582) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852679219) (lf 9445777905315035807806) (lf 7852679219) (lf 7852679219))) (node (node (lf 14832607381) (lf 17047249022) (lf 14832607381) (lf 14832607381)) (node (lf 140200686117023) (lf 8264979109117012951084) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 8707800026287440527368) (lf 8389402717) (lf 8389402717)) (lf 115457138711701987074490430)) (node (node (lf 57728185999397) (lf 6346391609265000529936) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 113262180548666) (lf 15503843527) (lf 15503843527)) (node (lf 7449944167) (lf 8781505944386189901844) (lf 7449944167) (lf 7449944167)) (lf 3195179)))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 7379472327789397770256) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147913) (lf 139651399532616) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 9445588739837034741796) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3277173) (lf 10403045515) (lf 10403045515)) (node (lf 63225878470707) (lf 7527046288075924013086) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092566125265038) (lf 9371873836529263165504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735727) (lf 140750240088126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 900827139401121836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 116559507521576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1098999269653364884) (lf 15839420524) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17114783987)) (node (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 9371954890327439704108) (lf 4362575929) (lf 4362575929)) (node (lf 106390194929471084095537232) (lf 1062942977795899404) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70926889525345))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 109960827043856) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 131956428636256) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 8781505954281794551846) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863553039) (lf 3473791) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 100066161770526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192781) (lf 1144024264971616328) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202605) (lf 9445579740334361378866) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1499287) (lf 918841538044854318) (lf 1499287) (lf 1499287)) (node (lf 35738356244527) (lf 9371954888128416448552) (lf 35738356244527) (lf 35738356244527)) (node (lf 2023575) (lf 78074452492296) (lf 2023575) (lf 2023575)) (lf 140753999134904)) (node (node (lf 8412490009117514285188) (lf 1008916280780783688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1062957271447273484) (lf 1892547) (lf 1892547)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 129753983303844) (lf 8855301925681393827856) (lf 129753983303844) (lf 129753983303844)) (node (lf 130305886871749) (lf 918834387863830582) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 7010609518202224869418) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 1144021517400522768) (lf 113810124955783) (lf 113810124955783)) (node (lf 1405158271937331240) (lf 8264979101420431556638) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 132505178595473) (lf 9371954912317672259668) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 9445615774628938547260) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080595987) (lf 13825761358) (lf 2080595987) (lf 2080595987)) (node (lf 69823216672815) (lf 11543740460) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810587) (lf 129751499767816) (lf 1810587) (lf 1810587)) (lf 70926889558125)) (node (node (lf 8486322024707362447522) (lf 1080987066810892384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172896167502018) (lf 105565330604086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 7674692289463813898254) (lf 15906709733) (lf 15906709733)) (lf 3359007))) (node (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105904807) (lf 1080943083728535568) (lf 105015105904807) (lf 105015105904807)) (node (lf 100948774286038799349235726) (lf 9371954898024021098554) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 114361557975096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1140957193) (lf 89620801880094) (lf 1140957193) (lf 1140957193)) (node (lf 33539064487979) (lf 1008893186271871006) (lf 33539064487979) (lf 33539064487979)) (node (lf 8855446076609772716176) (lf 14966620196) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16846315699) (lf 8781713136357328388164) (lf 16846315699) (lf 16846315699))) (node (node (lf 14765490330) (lf 954870335600754742) (lf 14765490330) (lf 14765490330)) (node (lf 105015911243935) (lf 7600959372857044434988) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101305045) (lf 9529573388) (lf 15101305045) (lf 15101305045)) (lf 141304358887615)) (node (node (lf 10920940896786378440712) (lf 711647914283483152) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1646665) (lf 12483264570) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 93469494558756) (lf 16577798375) (lf 16577798375)) (lf 3457327)))) (node (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 8855211853688846254096) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035209) (lf 131955086458956) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145189) (lf 6936741474914936373286) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 774706005648179230) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412365) (lf 8855446067257749012544) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452495) (lf 140750642741316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220755) (lf 927848737165393964) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 139649252048936) (lf 1548349) (lf 1548349)) (node (lf 729111) (lf 1062965522885083192) (lf 729111) (lf 729111)) (lf 16577781943)) (node (node (lf 1351843) (lf 954870336271843392) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 100067235512366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668572) (lf 12751192076) (lf 140752589668572) (lf 140752589668572)) (lf 17249067249))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 123154966773776) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 139654083887216) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 9445669805729839185958) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 774708755769425936) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091751) (lf 112160789856286) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750363153) (lf 8855446073854818779212) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084186217) (lf 8707718987882426777656) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282224791) (lf 12215148598) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 95669054717996) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288969) (lf 7010501413119470108680) (lf 6510288969) (lf 6510288969)) (lf 2056315)) (node (node (lf 30239724216359) (lf 927853686511222860) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 7600923345159537033262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 900799098633388048) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9371954895824997842998) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 7674701312056231444522) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7600770206283894702214) (lf 878297595452440606) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953526455) (lf 7527136360068471586846) (lf 12953526455) (lf 12953526455)) (node (lf 132506252353741) (lf 1080987064193646688) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314385) (lf 8781713131959281877052) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269899) (lf 15033172003) (lf 1269899) (lf 1269899)) (node (lf 106115691405487) (lf 7600878308063751618604) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056403) (lf 7674692286165279014920) (lf 2056403) (lf 2056403)) (lf 114852675792889672658288700)) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8707800029585975410702) (lf 16443613413) (lf 16443613413)) (lf 3490079))) (node (node (node (lf 11342520453) (lf 3342697) (lf 11342520453) (lf 11342520453)) (node (lf 131404458746027) (lf 92369580261406) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858300615) (lf 7822320312737077985344) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 104466221613116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10035389073414974177288) (lf 819747502097350696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105016045559987) (lf 1144001175227432990) (lf 105016045559987) (lf 105016045559987)) (node (lf 1990867) (lf 14966669354) (lf 1990867) (lf 1990867)) (node (lf 68727329300565) (lf 9445804952201567518828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 4228112399) (lf 107214598537270) (lf 4228112399) (lf 4228112399)) (node (lf 140200551833775) (lf 9371846803936382615596) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810645) (lf 738671705165299724) (lf 1810645) (lf 1810645)) (lf 9445881521099734106334)) (node (node (lf 101716168335497) (lf 6862945479326081286160) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 113262583201856) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 101166076067876) (lf 16040911047) (lf 16040911047)) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p33631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412638a82e70e75411e28085388b43162c2d05045907220aa284c4f90a11410e44586caa0830f8c20547f791261fdc13a503f8e221cda81ec5d70b8d3e062c78f809a8f14d40a5484d90da21322cfc58b0b3d35066b98d4103ca351a41cc8b1107140ee2fa86a69f93068c7e450399f8a222a7f8c7351fe23eaa28fc51f0a3a0ada289c4fb0a2522464498890a06f14dc39b50358e26185439a503386f6163c7d050319a9e38940f18e029e1b16447864f159c5207cc78a47fb903e1fea817c1bf056d40b613a88b72057224c3fb502991462052164c4330ad10b1e16385370591409e0938fa8a04b15542ab831686e716441b94f8186ea3e02811c48901c540860428150a03f3c6c0b9501d80f201b400f40bd8b22056c0c28f2f017a04047df814a90172294405501b89f20efc28350198e823f023ffc8b10ffd405e34e90149fab3f540a948519162214429350158e2e1c6c2e34f4389f63d0a40ec81f1039404e45b883f912620fa2d0c4eb0b4140462c8837b1e193c4e38a81371e263ea429c841f024a014c0454fd98b0e0d6c7ec500f86ba403619583a69faf056c7eb500b8a7e12f42cb500989fe15a2803c03700da3c6c0bb5005819e007a7dec58b1f79125e26b8496a0071c5439b50018b220d847864fff819a3c627c2c4fb1f091f8640f87e09ffb15e4270859c9ff704040a84801913620027fcc7130e1e171a7fbc8af11623fda7d3cfa7115d3fde409839e9feb163c1b78f089fe71d2c3a485c69fe313fc3a486f89fdf09a47444fed8b1e1d341bd87868a2f13ec2be85169fd713ec28b4513878e144a7f4c581099610cc2314fe78bae19c27f2c4fb0a2521ae436886a9fc7163c1c186970f093eae30f8faa9ee717d42eb8f729fc31a7435085c69fbf1d14191875e9fbb0bb41d84fdb8d121a3c2e34fd98cfe1db27ebc59106ce04fc0c34fd580da3f4e03c8f1a9fa3056c0bb4f2f827a3cba7e7c165017a06127e6c57b02e93f2e314873a9f73162c7dc4fc98c8208ba7e3c8631f8b22c44574fc38b0e1c341a0876a9f83161c38683590ed53e9638683411f493efe092811f003d3ef62bd859e9f770fa421348a3914a228a7dcc57b0f5e167a7dbc40d108f211c7dac8a510593ece1768fac9093226c424437386e604fc7864fa58b0e1d043c78fa50ed63ec645188a511653ebe3a687110b1e1e8c1b187809f5b04cc0a648419082228a7d5c7110b1e18542e3874b0d121dfa7d4c13702991f7e43687de9f4f22c44094fa58f1e3e8e3a0875e9f4304cc78646798b1619e20d5c03503553e7e2bf85149f3b191c3544f818e9a1c743c04f71834218147b842c383423e7416185390c0a3e027cec1a103ae3c7e3898f1e822b16ec2df811505453e6e11a86709f2717ec7c94f998bbe19da7cbc09d0ad111ae300864708d607727cac5bb0ce13e4e02b81dc9f2304dc7894f8f8e221ce27adc1a51eb53e3606e8f8b80aa14e27c4c113053b069414e4f878bea1aa27c2c5770a2d3e0e31787389f0301740ec4f7f8afe05da413c861104d3df62eb866e9ef717dc2e3465d8d6a19727bcc3ed003d0f0e1d9850507853dde19c8335156d3dd62ec86309e4f3c9c3184f738d9e18c27b8c05d03b53c7e3028538913300fc78f487b913221ea7b7c63b0ce105a60b58169003d1f1644f87c49edb0da43544f6b84f2015c11785b303b93da62f186708307060c06e488591322212782c3b30ba614141e24881833e3c1222bc45f08ae15a23fec89d0ff921c62b184668cbb18cc2f7865c8373067c0dc465d8cba169c440889d10e106e62ee81b89ecf178c7b2c19f03713d8e02c853887bf0edc1ef489780ba14e23dcc5f50c611c0641287b9112e1c027b0c05703b13d7e0ea81d7001e16cc1194f5d8bce06d60cf81b48faf067c3eb4f5b82263cfa3f3c89d0fcd3d660cf80410bd206e23dac7b50fcd3d5e1dc8059091e17fc1fa4f558cde3d4e31e863f0ad13d460b785688fdf050416747b58f6a21dc30647e98fd2227c3f741bb833e001c0dd4f4f833e06ea7a6c3b7008217a41ed47d5876e01042f483dc8f771eec3ea4f4b833e17740da446b801e08ba232c46b0aa611927a4c3b707be007c2c08f47886e119a7a2cf1b02f13d0e2bf85169e831f1c44c88229e7f1bcc15141b3833e06ca79ec19f008217a40db47e391321f8a439c64b013e08c23ebc5e70de60a8c00481ba8f6f1edc43985a68cf315dc2ce46758cea16ac33c40e591621f5a071c0e3001e039279dc1a502ba05841514f39809217c40e24f3782be3cd604f85689e67026432082329e63162c273859c9e5f030c7954f2d8b161eac2cf4f2b82b60612794c27b1e493c9e20885389e4b191c3554f238c861a9a790c31b0e9f1d443a785c69e3f0edc28885e507bd19160cf85e90375190e32286430ad13c7621c85690c86126278dc15d02be007a309c8650c23229442345a58c2616943084841914a21923bcc58f0a721de42b447bd8f7a210278cc58d07d210cc26284929e2f1d343c144618866118278acd431a9607a46aa46af8c8e08ca356c6af0b661ab2789c2e702a13c463ef886d11710c56115822f02c21924325856886130c2404e823086270c542b383129e1f0a1c0ee4f0d82ce061a785c53301121092784c15b030d3c1e2df85ab1e0b00f40dd4f0382260a82780c1970355) (ReplayFast.packedGroup 6 0x169c41383c0a2971c7434f914a9e8b001c7a251518e9a0c5a7a2c5811e89453e14386aaa29b18bc39d4227844e0c628a5c3691fe61e02414c8290fc9452674f85051bd9451e315873ca28b1a7c34d85c6a28717841ed514182ca03440c2513f8cfa1d047e290e10eda02c4199818aa27b1cbc0a9513b87ea14e289cc74510ad22b609790190e1a214c45a480f901e22b289bc7a1207d44d621b8468a26704d404551318e9a1e1a897c3e9092144b609b8150a25704d40a5512985023c9287ac073026a43d2893c08502a544962168856a2471c3c37c51218a6e052a88fc2ef20c2446288ec56508cd446e1f18faaa23318ac177873aa14315ac29d84b1077e428288bc0c7003d445601f83dca22718ac177873ca22316047f48433221f0f742f08466a21b033c06a801e8533015c14c44618992118231ac63510ad442e3cf91098e221cea883c3fd0802354a882c2ef2207020c0a951018c9e11a287fc1331f9e3cbc7df50fd8e221dfa87dc08302a143e63869098a1ef18942e350f585de053a879c5e907bd43c60998f2aa1df14dc0a850ed907e21a2875c13302a143a624f8faaa1cf18a421350e5826a41f2871c3e909e543867e288390e8219f43b4852108f502f609980bca1bf137483d50dd907e22dc3b74fb7877e15c47db8508a1b7184483a8508a183430445b50d981ae3caa86bc57b02ed435629b8186a1a7158c23450d186f6433e3a68780a19b20fc3ee50cb8cfe1db2205c7390c12102a864c425218f14cc39d50c59f8a20aa861c5470ed11a2e1128318887310e43458490a18320fc23c50bf8f7a22aa328c6510eb51236321848d087942f61f48492a17710dc23150b987c611da85bc03b07b142d62ef8738a167177c33850b1886a15a2857c7ab0b4542b62bd8f309127050444950ab8f56166a309c6130a0d407e2c0901ea153021c3179068a14f404c23a50a5877e142422588371095428e23d90130ed94286284861110ca165a84fc15b02e522563de88949f6b10147da844aa13b15ec80f509b8272007a84cc7410ed5425e32986c89ed718bc7b58424a12b214c45a8770a12717941ed509188661242847c68108f542362bd859ca117056c844c57f02e5421e09c8116a10b190c3554fd98e3a1e023f7c5db07b507360e687ee8c8b01043224fab885a11d27b5c5330e713d7e2a387609e9300fc1ed4f398cfe0d5c3b74f1d838e0b1a789c4550ad13c3e33e847491631d047ec48a58e2a1ce244fc0370076145244ec1411137014c29c43d387a63f92449c13b003d22262508653110f112c23a88391065220e1738f1290ff00fc7a4431583460c5243ac79f1f5521b62c68f1c892f163424b41ab8baa06aa430c1a31ebd217e0d18f6a88d7068c235481f83d63ce20e0c19903810a660d08f0e8433067414c41c5833207120e1c1990385066e0cd821887830ecc1e043c587660f120d6c197035911de2c284768a1713e4285450789f2141a2cbc5830b2d1dae2c3876a830316240c0476d8b0e1db23b4c5870ed11dc62c3877088fb161423e447b8b0a11ea23ac58508e911e62c284788353065c0d4480f903e203a42cc86d10b120c643688309043227c41047d1913e1f4242ec89f110520de449883690a7226c42947ed91361fb242ac8a510a920d6452883490af22c442b4809916220223f8c8b10fe12046408887e9053204441447cb90c21f2a3e1c8610f85201e44488068fa722243e9485b913a221a2d3c8750b4d153642e854c90b3217c2a6485790b2153242ac85b0a99149e42a852690a7214c293483190ae149a218c8310861402e2c1900aa107005c15145138afa144a840c15b20ff04cc0c3476f8b0e1dba7fec58b1ff93ea61738fa89f3f13ec7cf4f0580663c127c9c1a11f253d860d08f609e5f16447974f2b8b223caa799c1a31e653cfe0d28f3e9e5318047944f178b1e3c5a357c1a30d5d0f5e1db83d687bb0edc1ee46f989fe1be2184c1a30611045e2808116836f067c0db41db8342076a0eec1a103b908ae0d1822a8b3b162c2ce459b8b16166a0ecc1a103b1075e0d081d683ab06840ea451589f6145221ec3bb08790f661db83d887b70edc1ed44938b1a124a2d1c58b0b450fd61dc83f48467068c119422d834608b2118c1a3046108be0d1822e892b163424a44918b1a124224cc58d09311e1e2c787868eff163c3bf47838b1e1e0a151c1a505450a960d282a485430694150429f834a0a7a781c1a51e05062e2c8818a830b16440c241878b22061a3c0c58f0f011e162c7878490e7068c439507d803e3efc098814aa0f7021408545a18af6168283cc7891f7941de01d8462a0eb04640b9507389ba042a838c15b027e0df40c6c59103193c262c88f08a0df0fac29c506d8b0205ca835c4b70ca63bf2834c3e909a2109a833c43308cd41963148734a0c703240b38377031316440c443818b1e04fc1c08f08a0c314dc0a6505f8b1a0fa429c505d829a054c29b805f0e721824206505b90161f6282cc14d02a2048480e4fcf8b223f3a829c4170a7122162c5905289cb162c3d584e4904722144115057909a22aa82ac6fb0e793ed67da883489cb13942d150538af213642ce4fa18b163e82828c4a5208120be44d882ea09f04cc042814a970712745c148af9162161c457876aa09b3d6c39c504b8e8e161c1a6870d0ed5)) (q (ReplayFast.packedGroup 6 0x1a4e1ac835316b51a36349868d0b8d293e1c581c705992936527834b14994ab60c88a14a557001400380e6a5530f74231481f834a068c18d41998332207a953c5b3045d4a963f2860ca547068c11885bd003d4a8613e810299ef17ec0eb490799da33dc1218d0c920b241c482901ca53f163c2c5929d8c561eca94dc5dd041200e40db528f84064a3a42dc85b10ed49be672879519bd074e10f821d03a649bc0ed5299851618043534d058c02076a674cd0519ee07b4674529786ca0e9a0d6c0a50359074e2db81d3003d345667b8ce903e2345294ac5fb03b54a4e028804d051d49969328ae6a5230d4c6214cfb9a0a33dc0f08cfaa51f17ec946c05103b54a2e650819115c92f2633e8bc8a51318040eb528780ae0752942c35b18d54a0e67d8ce903c633da940cbbf016a289a32fc6330cbd49fe3cd878f179d49f65e0878d178d49ee01b808aa4f301440ec527780a2075293ac5fb03b11f8e67b8d1503ca33ea0d4c7e3035149ce1fb84ec98ff14fc63f5271868e0d0419d8acc814b46cc052526f802a171a936c21d014149ae1a98b30a4d30cec545526786b20d3456a525184f249422f9c0490be549961a58c6aa4c71e743c9879919c509be025826f0be52c26028801e960b127c4574a7d960a2c241a98a7ca4c30d1c593525f8bea16342c7863b0d9e1a9a2f9c5f303894976359923aa4b719942e352598dae1ab292bc0990d5d495602680de9407127c50152538c023d820d4c02d035149462c685910132493e02b80e6856b341468a81ef19ed0ace15a85250565493604c8279045d492e01783c11e82029a307c5ef0b9a183c924514f8c7618043698489229d49260168f00a48f3d341ed803b0425491620d8f4ca4870a04117524186d6470a91fc6850ed948f61f184a508ed0b1629b877f0f02180414282c503b948ee31d866ea0d71e5c83546918d220fbc2485239883a176c01d83dca46f175c2ef8734a46b14fc25285968223044404b801ea46714fc2b785968cbb172432e515d8e8e4572918c4ab0cfa48bc3b4851d0a42165c8768474a45f22dc45c883f10d611d428d8596a45b19f4787870d21b904a603c8129029542260939088a45714fc25e88aea42b367470082471d0d396612e822c9c1f189439c4dfb8076176c20e83da9bf309349084dad824e14526a1c89110d134f669e81f103ca350a69ed2151a79365e70582431b51364e34a84ef0dd536266cb8dad1b2608ec6c44dad848237e26cbcdad1c1e08e472c4d8d9b1a08f41218dfa9b1b365c11b8d8ca453079470052278026005480a4d83806200d40168d82a44b1afc2e4865aa44709ec0eb4df9848e37e2910c34b06922a8a90fc27b2431487610b8df6a4372eb410b8bf2a433191c116521780fe01cc00f521583d637c2909cd99047237f2908c5e303690a663008298a41f15dc2cf520d807e007a905c7830f0a1c6c7f951858c5a4612904c56d0b2d481e2b684b70b2d48162b684b10b2d480e06b80d1003d48060d0819f041d47fe01e80410a2947f62db85bd0d5547ee2d586aaa3f315fc7f251f78d2a135c37451f58ade15b461051f3a3e619543298b4ca3e7308432b8b56a3c7478c0c051b78afe46da2a2c7dd107e1f6c2c480b507c6214c2a28476a11705840bb50058cfe3a520c4c54708e904e609c908b1e12056c0c4812b027a40128f8c357214d05ee2bf812b02f5429e34283e3085a429c3b851ef864a30e28f6cf1b1efd47ae80a8784a3d302fc062801e80f7057c0ae807b00de007a0b8c1710aae05ea8f3c7450ebd47967f990178f02405c3c151e38a9211e2408c0cb020d183e30787e590221f928f0c58102e9477e3a388aea3bb059c0c451db8a6a10928d7c087235d04e60b18139030d4766274810aa10f058c84351d782b605d26f5c2471bd54756307806523a71f0c43e51d180ae07728e7c42d08f147360d89014a13704f484d4f0f896610b41f18f0ea38703240c450d58af2470a3d4c7a921a9472e1b580c90315435686a859ea39309747998252a1ab155c2aa836f21aa0dbc3c051c78d2e1b8a8c3c579230d471627385a2a38713842cd51c18e8a194c3b051bf81b606228dec0b9219b43340c051bb82ba05d28dcc0b91b8d46de0b0832b02e9216642c88aaa36b1d2c3c351b38fc61f1a8d8c6590ec146be31684e9085146b68d691af1c92090c6c851af846e08e46ce51ad9c02361c11e8df6a35700f48d4c5e71e9d469e01f83dea34b0334084509587c642528d1c76f1f8e165a2fbc5f90bee14e28d0c56b0a15467e2598fb6a33b1c34457c8af0b2d466e2c8858f071d466627c83e31159465e1df8508a32b415c7d1519390d6165a8c8c6f51e05463e003822ea31b086c18c518b8b0205da8c4c2230b8d461e26f859aa30b0fa42678426a30702248c0c2e3225945fe1e7812b1f3d45f634b8784a2f70b8438a9166915f22bc43144218c5210828bcc5fb03b945de2718104a2eb0d941d4517385c2400a852c53d2149110622088568f6f026400f44318f6e10c242fc09910bd45c625e8b7e9ed319047b450cda19a11ea8b7c74706a21daa8b6c3bb0ad145ae34b8f16a2d30ef423151678f5a3f2a8b2c6950921458e2fa8ff2a2c314dc0c6515f8bea17642e3515d86a2432a8adcff30efd45660e4820aa2af177c8aac63b0b8d454e3d1903e904f) (q (ReplayFast.packedGroup 6 0x12641f484f6a36b48ec8da866ea69b085c17e534b880211429a4c35323bd4d1e0b0832d02ed49c6448881898930cfc19c8c4895a749c45698adaa0530e7c814875ca68b1a048e788950d914d0e25d8681239e225484b51cf8d02473a9a0c1230256007a99fc32306422d5a99ec1a321394cee1bc874d231b0584196918ca673057c0bb5337846216ac7a75335877213f429c53338cae1b22998cdad21264c3a08bc131022d4cbe2aa932d8ace05ca8d2c4d7234935b66b68eef03e2385a995c15f08760282994c1a503420b32993c52b09fe0a8c1665325820e1b5c148439387260e5c1ca8e7e872739cc1c98e7095a70ce45695323884e108c2ed83dea64330bc0ca8a3c94d329a40c7931f832a2b12534ca3f032627c2035c4bb096e1284534406989f215c442a400180d20004035531d8d3244ba98dc67d26331dbc80991cea273056489c41299b5a4c3c0949092a62f04dc04182e302a1239647288e7003d4c5647b88f9003d4c4e09a807502954c4603c806d21394c3e0938f429e1b0ddc78650bd819a134485e530d899a1672985c13f06fa3c22984c67d09421b22983c4d50b39465e2b89196a5af16e40d081a30b7e1a9c1464ad3866a0cec56952318f2248c28e0c5752381467e29e919ea1c31e2c8704fb78a7a3eda95ec2eb25ad499e1a092669e731c3479c48b18f1622c2920c58f24814ade2b592bca56b179495b52238e824ad285dc60124450b1602d82c48357160485d4197832e06aa235c27b08d54c160999000831319f40c4876c8f07402c25e88690e37224436647178e361c5c7f98fdb0f054c0e27d8538a60312941f18474891b15a404d848ca5ff014c20983f4910f10b44434889885a15d444452fd82ce061297dc13302a23f3c80e52f9885a48f2920c4fd07721c4429c51c3864647027b5c15b238535ce0ad9240936b0edc6d685c10b6e16bc3838f6b136a449c8818d73029a18c429b87389ed70cac7b592f58f5a0ec27b5c1610656462c7b583b71b5a17042d78707139a3ee497a8789001a16bc7b283bb0b7a0ee4337825d122225744b5895512ce25bc4b191f50a7612dc2cb886911224acc33d867d0cfe256449880cd09313dae1958161076e36b42e085af0e0e3ee404191031ed604641d8878902ee16044ae895512c642844a852f1865e0ec2494d2f11252271432b89e29ae71eb46b952f58b6e16bc39e87370a6e40840a892f3810618c2950c3b7077616042718462936b26d411a83b71b5a25144ae896b064a1d14950878912d615cc2de85af0f5a3ee4338896712c64b7c8f9853b12aa1d8425b92e5a32622aa950c74505da0edc6d6895d0ae604641dd8fbd12c614ec4e6873712de14dc38487150f1a40844a08951069a42841d888af12aa05bc24d8462936b244497985bd003626d4119800d0b5e0cbc95082531eca020c08586dd0cde0cbc1db85811fd23f4497252f38b7a006c4da8233001a16bc488832f0762094c1748f64936b26d41978910936b16f400d92f525e608c495089b525ef0bb41d349b586660d941b5836d04fa041c081814907621e244da52f5801a16bc7a78f6525420ba404183b1074e042c3c4833306ca0dac1b689b58dba0edc6d685bd0b5e19bc26e8ffd136a23c447d88f511f223cc47388ed0e821c342b9922aa5e7094c48852a1801a16f400d85af065e096412e82331eca0ba404192a1074d4bc697886530cb2249a978c9c30caa246a96fc58125c136b62bf8dac9beb0eec2de83b90b6e135496f8492923f247c496867d124d35ce81b814c9a8335cc6a081eb03e237d2977c5790b3d4bb617687110f461cea975c4dd25a54ba62708462a5cf1d4c2b449c99f7227228ccc8910d9127262de85af0cde16048cc89c8a5cb00342de801b0b5e005411980e704a6040c0418f64a3330edc2e085af1b5a1c1c4e6c2ed22a527264da89630322231a4dac3b70b7a16bc3378581077619c4231849b065e3fa426e896f136a26ee3c48fdc936b05dc0b089c90ab605540b884fd077226d443180e51f8a3f044dd87090a4a27341a981810162040c0a18538939b4b444b849c98e8e1d044c849bb8ed63f041998353074e0b844b849b5876e16246d692d1136a27744e489b7139e25e429e9198936b26d44e689bb13a615ac91a49b58ade48cc95e89b4a5c708cc12952e1876e0eec23452df819a1aa424852dd8d5212626f0c67d016a3782720c6851275386e340867d127935ce6b98e4103c6386a96dc4e925a54b661db83b908494b5e3158210a5ab069c6c482451b194b3e18785689cb3396412a49bf85d60ec24d9c71d259d26c64d8849f096226ca4d8c9bf094a26c2969c3b70772021421152c989ae45961dd83b922c934f669e8d551c0e078c7144421876e0ee4210503fa5921e443ce87970b8e1e244d5903f13d60edc3888f9f0e0e0bb439b503f8f221e5c3c4903ea5a313f41dc8715259f04dc29c503f8b8e27ac093870705da40fa966c2ed02994b2e38a8784a593258c2e352c786be0eb2962c99b077e267a4dec9c7137a0efc4ea52c3818210ec24952c18f3e43f295fd23b0cde18f43bf52bd8a76165a84bc4bb212d4aee2bb8514a573071c1b882cea56f14441ee52b58f1e3f0a87bc379219d1d9630d90f68ebb1d742a18764a567195436452b1831e2b2a921c0990c8e490a957c7890761) (ReplayFast.packedGroup 6 0x527e3b78521031152763cf8f80a93708940504fc79f8e48fa653d49b19521e5c653549b8f221e346525499a93231043cb8c3ea9331e443c68c3ca92f132c08245a78dfa1bfc2d353e386b648fa961c49f27c5188626892c28c2f188430b5495869e310a30bc6170b8d50462719410a92710dc05054918cd6119c21a939704b145b627e916ca91f08f472854879e3615a2641d48714a2130c641548d8b520fd2a45c46908ca10cc27a5489826e0b8c5275487897e12f452b4fa38ade3e8aa42c2e32571520e06684cb27fb10cc24a482582c24ff23e9c7d3104952062b58506a8671d1432a9432a8ff10cc26484668593163416443d587aa145298ec43326394d9e0699366a2d345a4284547d904221e2a33c5810cda09742f484688d2341dc0bc44c58866131489744618ac6119c26d85670ac6519c0bc4439899210cc348858d07d210e4804866707921182804c5c70e9e4022a3dc71d06d21e129e7d3cf08c551e64a4894d1e355136253944ca8ef47a4081480b901622caa3ac0bf1f7d3c467888180a70715b49c15473824e054a345c1690d16007aa38c3bd02321422a37c08720e51c5e38b8780a8db071c105480b90160bf2a35c5e107bd207e0b0881ea8d343d428a83d5003d519e23492b5807e4ad25dac33f176951962719440a4c3308c8508c34a1270ce49304feb8a2a424c7f55463907243a2a30c03d036544462659110a8bf040c08580b1093611da624c347189151760d281a30625516e01e9374a8b3033434c8496a8af19ac12e545589d64232a29c3e3093a101aa28c05703b540be0978355205d513e2f085df1fc951361f1944b81721a04a0750cd894e0f8c05c90cca893178433854478f021dfc34b8384a88b0d3c5e352a98b6619c27eac58120da054c7ea856500f216c4954543f82c250fa7eacfd520d9510e1b49378a883020c085543f8656462a83bc5810aca41dc78d543d86d20ebaa1dc56502ed50e62df8670a19b0d3c34090cca86f3d6423454359b360904723508f87c6423aa19c3250ec13e2e02c8f8aa86322ac435900aa85f2244363542d820e042c05f804d003d50ae26e8426a853138c0854a6f94de297c1df8a66a84f155418d510fa21e118a8bcc08302a2084c105813522f150962718464949f293c16554238b5e007a5dac343176950862718106a83f10cc265846689bf15e426f859ca83b14cc3bf511b893a446aa0dcfe127b950661e38daca25742240938dad02be05741ea801f203a44aaa0bc579282b131c2ce541382c2462aa08c3310cd6119aa07c6cb112a11eaa06c5750ec2151c225540b89d21baaa04cf570a71501e0c788c4a80b0ce419f8bd4a80736b499881270076054a948c359252150060c78a40a7ff36a46ad80eb1ba146160449184a7fb0cb40bc53fb8e3a0dd489853f98bc20f5a9f8c12722fe4c4c6d683b727e14fde1968170a7eb0fa42689322a7e70c7c1cf53f19e3642228d8c575064e46c29f7c5751fbd4fb62158854a7d734f458053e98d3212529f0cf4d27c20f6a9f3c64b08794f962bd9346a2d70de48b553e38a423eaa7bcc3b91ef14f862f08254a7bf12ec9a247bf8f8a1efa9eec71d06fe1e1a9edc71d06fe45f29ecc4bb0146195c22753d7a70a09729eac71d0efd1f6642a87d89e6b1d043a28c6a8f4b1e942d043159e6a0c529e9c42d00d14d762ba935ca78f15549e353d18392083a9e7c56502f1203e3a28575101d2ee61a1833f1771473e25080b9239d4f3635793972797057c2b453718d2a4dc29e4c10b0912040a9e3c56702f14f161198256a7873c7c0ed538b8b524e2a9e0c5c10b7a0eec973443b877610ec7df4f9384163e4c109489d82be158409b9329266a22747df52dd8b6e0ee42de83bb25b92f3e62f8355179d4efe91d828ca77b04dc16753bb809a03729dcc36d22f94ede16782c70e320a8a8ecc08523b14ed620d8419042643ce02090f2a7670f6401f8170a763190411953af87b20f5c7a6803b0bb6084a9d6c06911651536429854ca75700f47b253a984fa3cca9d3c03d26f94e9610b86571c9d4e8e2d585ad0ea54e8608982a2a73f0fc429c539d83aa075c02d8f1ea5773e1484992baa737106c44f83daa733028c6d25397813e08ca9cac3ed26054e4e4398568a7231904118515980de456263bc19f0346094a228c32f0ce91136226854108a1311662283530696317a622cc7706b2311238dc71b11511fbe20c87eea71f05843a68318a71b1904337538b8b6619ba03bc3ed00ee10929c4c35305f92936526835306b2291a9c3c7450e822c9a09dc2c7059e04ec1514c7b8e8a1d0463d53858b5a16ec33751398b1244e29c1c42d093e1a14917876ea7031904116537f893e48229bec5e31e9d445e0609116a6f7033408353798f4e0eba9bbc22106314dd62f38f64a6e702c4081537189ae12529b7c3f109314db62bf8568a6d71a640668494a6d3086c146536781b2007a1b1c3631e2d4d9610b8e50a6c70cbc0b8480fa6ba0c9410b880ea6bb1d149ae53618cc6171a6c9cd930dc54d7e37d8612901f203c17e535d864a46c29adc363219d4d6632c80a3089d4c76267931ca6af43fc827497d81963caa4bdc97b12fa007a871c42521c610a29aac741115d4d2e2b684b126954d4e2f091a6a5870fa4961535180a2022a309c4b1077e184c2cb534f892a)))) (q (q (ReplayFast.packedGroup 6 0x56c683090ef0232017c7db55af90e619047cb8230ab5b004c00c80e0ab572b241918ab8ab532af41df8ac2ab4f13fc15155a5826e0b3c0a8814d2b47014493d55a1886e3efaacfc133030915162a28180ab3b1574050559b824a05caaccc383210135666d280f71aad2ed66d380f71ab12b3604d80e0954b2ed4acc8acd066e2a92accc335067a2a9a7a0ce911d2a1ad474940ad9e8202b2acbc0f101da34c2925c4012495564647088e32b2126ce2c789b2913704d444d4bb586722ed2acac1db028e3c7aac9c08f01da06b22e8c449249506b612385d1035937de1208df6a55316a49545591826a42725dbcd3701ee35da240cbbb15520d2c5db443d8c86120421e558f8cfe1a145c6558d9f722d22ac5cf812b1353b490c877e8fdf138c3f755878e2a14e2ac2c12702e1560e2fa863b207d56060898f0306ba0a8a9bbc01f02d24ddaabfd4d30bb22732abec06d010a051c89d557b8e2204cc2c887a10b3e15442aa85570a7243f47ab8184aaf30bbc8a655778daa5572161d39d05820b0a97ec13325f9430634280b721821da2abac67d095e1d0484b888b1f5720e47e28fab2ae714843b4557185c21c54165556f826e0b2aab6c2df201d55ae2d485fb237b1c1c39c518787c646f23d8c7b1230d482629f84b126ba210642092088f0b1e8c3c291530f021cec35085d91fe555a60ec80511f21559e1b283ae9a5334a49ce8e38a69b1d14192934caacb5594ab383a11cf9559e74b9565874a0e8c73950cb8e82432aab1c685085a48bc91f447d8a4211f2a44c1372912460c03982a30b6a13fc37b85390ad211fc1fa55618af63cb2858d0b10b8d061e0c3818aaabf01740ec555d90ea1d249604187aa16061aaadc2ef1f055566a708862aaaf04fc7845555826a01d40a84fa79f4e412aaa9c6670b8d3fae44f8feaa57715dc44f92baaaa3175c39e54e9893e4824a748862904f0ecc413554f8e9a0cc2aa6c22f06be08c2aa5c051083e49ec0a68137251d55263888784994f1ddc14486ac9943329c64f8ca30f163282380c5db07b90f0e28287010785551e160953eaa8b16cc3184b938f362e4aaa1c5fb2a7d55063358464aa7f3dc40ed805b0a7154f60078007011536360a481709b0b36246c68249047e3612a9dc78f294954e67bc801f00ea108aa9bc10b020e05dc0b8807d00e20442a9ac78b212d54ce1978fd0a37f0dac8df553186b248b2a97cfbf1bcd54b63c6919caa570b7c94b417f9f8a20e433e94e102fe527aa94c653268941d63089074a73704cc0a892fb0202058c0c2530789aa4c1a899c14d2266054a33cd30f1b5a1794093857f02a64e6c33c5527a7e244ac09451b7824e46da98dc4a12635549615c829caa47043408d552183c638b2a8fca69157628d40c88c02aa3b358c2008ed6aa370fac2125517800e545a194c35f0651546633e94e0aa2f0264a555515813208caa89c213041a01440ee551186f6059c8678f170a6e490c0c6550f9ece09640d9550d82663fd2a85c151029a013401b81108187472c0618931125e007aa84c941127e44345cf5423833e508c7b25507807206e2a82cbe1175a540e0df8b18aa03026411554ffa206020c440820aa9fb3ab435e8ea68fef22dc0df87f6a9f71bcc14f5075a0ea465aa79c159025e0d2c0c044398b0210e29d4c047004603ac0325161a2c209749d48252a2c300f47b38f6504b216ac04c827d0465091612294f2891b12348b0548782a60544092852d0a6204d4a4354f9832223d2a7bc59102b645b2a7ac12502e1538641c8fc529c14b0e2c082c90606462a90ac2df204d379e84091d707423eb26c5c1bf04e9360e7e288390d0a4b0c3b445158a2a1c1a6bfc08f015100ae6c1802b1afe00cc6c5402b805600bc6f34245848a36941219214848b09141238d9ca9e738246c38249242953c678f913aa9df00540098011000a03648f484eea9db1924116432986520e9aa75c6f127461c1aa74c5850ada4492a73c70d0f2a22baa72c4fb09fe1c1aa71c71d0f0d538623d84790a42430aa6fcf810e3a08cc324877ea60f032c98385530aae124c29a8184a9bb0b7c810418b8266062aa6dc74d0efd536601185c90892535e20083c0a9ab09349be54d385da1ceaa68c7a10b3d533e388879f2231192e325822ea99b1e847de54cb978a1e5c5e154c9826e531e38a82e72651506e7f9941a8c47188c30c8ff2a98b31ac33e8c66a96b52d43ca879b19b952d664d878d1939321ea5a878d0f36321a624c56f0f2e50ca1e9c70507a52b4e6248ad2a3871e648e151a18a764682a40c53b2901465e29e9196a72f192c9cb50db8ae2436a0e9c1a103a544fe3c5913e920b020c482522b8f2248aa2a2c4a90a89429e24e90a6a3e31c348f851ed82f647b2456c5871159470e2ba91c2a893512423153b98e221e8c9dc54c38dd2116c371464d886a1932a60c6f30e0d31c626184ad18e145d61709174a97f52fc3ca879d14f152fe52d879114ad0c5e18b831b04fa0e32a5ec66b08d152ee91c803b07ba179439c54b98e7252de36f86d908c94ae61938b4e839f0dc495c82cf039e022a8f0c161065a4782a5acc850f2a32daa59c379226152c634b92c0a95f12ac95954ad8c161e0aa55c2591ece094aa54c5dd1101529e2ef8706a94b1d043b054a38c56084aa41c6a5290552861a183471765) (ReplayFast.packedGroup 6 0x30e43c792cd180510860fb81331e56034486c84210f1a259c7e6c96912d63efa4b3c1f708421e543c690e10ece04cc79580db210220949668386904b40046034421a1c207dc3b381331e56032c06d80b121020ccc0ad8421029a0b4c17682ef070e573c33cc6790e1a57ac5eb4679a3ea19e45eb8a3517462c3c6038bfd037e1d0484c84b9116a22bc400851e8cf306545188a2513f6290c51c81bf0e82426445988b5116e22ec4518801205620748d882b304e60e7c5088295042a0c7ca138824884307dc0998f2b0196034486c80db21020ccc08c81272bda57bc210892f12b63f342b5853b260a0bb44a1874722de22bc45984c3097e18444b2894f23421eb43149054884357bc86c81331e56034406595ed024e07dc84083331f7e257429d856b032a253433c88af0936130c25f896708422542af7d0e103ee04cc79580d121b21644384870d266a24fc7df55ed918e23147df55eb832a28c2ae7c15b20d957362b78c328cf34c140fb87410cf1379e2bf81271bcd43860998f2b019631ecae795cd21c22582ae6c1331e56034486c8c7b2bd6258cae655ebab9e04cc79580cb01a243647d48fbf032a231aaf4c195146d573e840836702663cac06890d9129a2524ae6cfbf1f5107de0fb81331e56032c64180d121b23fd44b694099f7e3eca0fbd40903ee04cc79580cb1906034486c8c0912925732a04c1f702663cac0658c8301a2436463d940912c230ecae6cfbf02960204388801f0a02417aa04c1f707d204cc79580cb1906034486c859128123efc0a58081003e140429c87112b230654522540982663cac06590e1832a23120fbc1331e56032c6418c7b210207dc4b68961118a0dbc7e6c1951291320e63d908112de258c463836f032a25320fbc1331e56032c06890d901b631ec840815b1f7e3f341b7838121c2053485f814b05a61cbc39982ef0f3e4c3c943817302e2160418f84f703ee300c5d18bfb17ae2c3c6028c83037e182c71e41f782663cac0658c7b09ee4364045803b01b60e04943805f21020ccc0fb8a3d147e28c451b8a2513f6290451c81bf097a4c6e1df8e3a83ef0e7c40b87ed032a304458c9505186e182c0fb5301832a290a870c1331e56034486c8fbf0f1242fe0998f2b02b61644388932f02e643f42a894089f9b04cc63d8c3b18823f343cd92cd18113f3684081331e5631ec61d80db019629140ca8c09260a03440b88bf917660cbc1d1822b26ca2d62680c195181131eea6681bd188206f4846849b1f7a1e242bd81331e5602c484083330f5625a44b58c3d18f630546808c2b0cfa0f8c23d883f116e1db43b787470e1a2fdc1b98be49a0315ec0998f2b02b6436406895cc98f722149868c21185610b433e931b08f21c3441f8be5116e0dcc3b686798e8e2fda0dec57b1e5a53347de817d037a25b47e6895b261e1cbc33c41bd9f72423424d8fbd0f1215eca6681331e5602c4840833302b616440be8d0126160b9c7d48f9125a20dcc33c811f020201347df80d1013605dc18f81bd180a30c461f8bf5175e31ec6148573247e1a1445988b7114620fc7ef847b26020f8c4428c12837b1c540de8bb3144a2ea4870867d2aea222c5d386c9110a193ca5d8468837b1c540de8c35185a29145fc857326861a043a28c23110a52ec60b846907c6193c23d90bf0ec106f638a90cb0cfe22dc815889104ea1b2c0de8609059a3cfc39c4d019f72423424d8fbd0f1215eca669081066604cc795815b2b223eb4092811f1a022f9c4a08be32a12573c865867f116e05dc448832d25662d12680c1331e5656440a8804d1f5a047c092817d0cf23ee42bd94cd2102056c2c8817729ee573c8868fbf06060bfc04d85690a5613fcaf48d031a020aac67c55e9aad60772a7bc15b0b2213f4a7b8303278156467dc908d0af653347de81331e5642040ad85910e521ccc1779335017a573c1bb95c3250e5644092814902ee0cb40d98d3d163e2c6c4fd8b030cfe2ed2ac8c57b213d3f367dc8fbd0f1242340998f2b01624204199815b12922594a63893f21f2564445d8119103a05347e682d327e5564624d870d21f222cc45b8611107e56444ab931b0cfa254c23d888507c6253aac8c4c7099a254c8cb894e9f430ddc7d053018df642347de87ab158e25944b3813327363eb4ae78f2b02a21c5402687391f7e107c06884f08cf3049c2bd8679029a3eb41ea9590a18748d4342886310723f148619300abcf211441c911aabcb1e84af1c711219d578638890d0abbf1ebc2d155dd8e221e8486855db8f5e167aad8c73d0e6e1824ad852fb85da4beaaecc03902a5575e1b682ed0f0957561df8e98aba71e8487b55d1a61e1cbc33c55cf8af653440ad81331e5642041c380cf01aa57367df8172ab9716a42fa87070e69558e2b6849f2ac554ce2c09532ab9343940a855c78b02056c87f8172ab8b44ac9f89330ab87122435655c18b024d1a593c581287611a2545cb27069e0d445454b2795060d6c59341878266061a20bc539082e0542adfc1a503420b1aa6bc7910f162cd2732c5cb29ad1ed60b3874d06f60c620e2c7b50389352673284011a911b86aae86e0ab7b29543c68a5aab771c5417390490e6e1764a6055b981120542adbc68104e956d602b827903a956ce92089aea1b304d486c505d877e14f42b885972142219c08c882f20b9)) (q (ReplayFast.packedGroup 6 0x3f141c8833326160ddca84836f209625121b7c56b0a761d9c71d910d0e8e250a0d3c11703ee25644ab90ff1476069c81681f706de30b408b8127184a15ac29d908106663f5c9828bdd17de1c343a38b05115d40b60fb836f185a045c4ac895721fe28ec0938c250ad614ec0948c0d0232126c25c8c1906ce0ef428488451f8a06545ff8fd7260a2f745f7904b160b1e34615436f83ee045c4ac895721fe28ec1b7908086cf047c09281ab2a7104a608b81f7210204a44ac895721fe28ec1b38c2d06df0dbc0d3482585de05421b3c1f70252045c4ac895721fe28ec25f8127184a15ac29f83f721020ccc3b38c2b160a1d04457870d17ba06541b38bfe825314fc1fb8117024e04640998f2b0162420419981f502521e24582836f20660e04acc8f89248220943cd8797129230045f48bd717463014a678b0f037e3fc437d92b50a1621143f8883904e64be491e821717fa10ac5a4858129793fc63888ff0a003218c43287f10c2209d48d0867b18e31bec4b3482587ee2c14099908106de490408b8c0712d22092582cb0517f2301c3ca8c4097f31e343cd8c08960b4204a4c8789022e047c09281331e563f5c1b582ed02a201344a0927b1f9e26d47e6901d12d71e344b6494185da26fc88c862b065e1c4c39e91a92a2504a608b812703ea04640998f2b01624204199923510c6202441c8fc5247a15242a38129260a3fd41b58941188248fc5d849419fae40b49308bf9176654cc9a68b58825304cc79580b1022e049c0fa923510c620e491e842b0a8e0f8c252847b25f2219445186111f8a14fc84083330b222c14094896f12d643e49688940825314fc08b812703ea48d44328611114604cc79580b110c620e497c83e3094a11ec91e854708562c141fb811f024a046484083331c7604a463886fb0a163404619412982663cac8408333022e049408f853f094a049c0fa80b1246a218c41c923d0a8e219430888a325f20f8c23d842b160a38ec7e283730252301c62094e717c904a61b9811721020ccc80090ff025240b687c923f173d40064b690f9127d38ee12f930b221a54244b694e7129131c608b812518f604cc7959081070e531c87f82e70e2a3e4439b8739009a4a740454b05822e049c0fa811903ee04cc795815b206656649208b051a021bec63895ad125e254c3408581231650444b24c7182664904acc811721fe31c2680c50b0ebe30041918bf098e331c43f68ba298e319ec3408967180a065452049678e22259a582c67b176225a461986810e22468461e86fb12cf1e7caae8734904b43fc980411782664b3408b46798e1a430a210c951129e127c2568c0b2b8e28da0fac56b2b99045e0fb8c7b02663cac0ad85911f5205340a582ef009a19e408b8c3b184e1084acc8711147e0384943950502e654f42a885810a72307420a84a31c4d045e33c81331e56045cacc80c902533404522411783ee045c0948e3a834f06545ff412982663cac0a5804d03ee045c0b8815b02e616042a8814d05de0384a9e80991f524a1c33c82d3016242041998129104a4c04ac8831f00be04cc2c890330e220cc429c83e1082a069c3cf8195146227ec5128a39037e127c71f41a78ade1fb41cf8813102a57ac41c88a303ea069c12b864f0ec2151c3a2847718e228ca3f6c195144907d61cf88170fda07d40ca89fa83eb06fc0fa41178cf204cc0a682ef02963ea40fb908102b61644836904f1f9e01e40b981710aa2045c8198711217e0cc4abe879f0b5216cc9c58f652789045e4b7896d070e407417f8116904b1e243cd9301209e42fc6204129826605341778fa91e564a1c33c814b03ee02c4840833302b616446048bd717462c3c38881bf0252209499781730f1215442c090fd0a722ff433d83e121d2362c3fd8842825304cc0a58f2b02b641b4827810102522ff45fd90b71802127c98d48258e222e8c02680b101c228d40b9953d095a15442c0853917fa301c20a93431c7e1e7c60246798266053417782d31f5207dc79580b121020ccc3b38967160a0e1c8008679104a2f5c5d18b0f0f1a43e434287f68cf3420419981f71f5204cc0a682d305de259c5828767070e400479580b102b61e54816906d0cf140b63ca90811f5204cc795814b009a0534169833302b616447e7807902e20c7c17f81171fee40b4384870d266a24fc00f502da1321dbc3428bb0a0032ffc5ee8c2b0f2a1c3484c88bb103a0e7c9fb92b8960b259c09981f71e5603245828e3b97fe065451d4b0582663cac064908106ee259c5828a3517d212b471d8fa38f1a301a71dcfa917ae259c0ad904b116622e4451886b256e30049878f7f180e1bec18f8fa2960b259cae791f502663cac064908106ee3ea4199815b02e615fc0ca8795146228cc51e8a390e1a1d1c29d8b0492cf04cc0a682ef05a63ea40fb8c7b1e5642046138c0312ce2f8405883331c760ddc5f9904b117620749f981709c772f843868333175a541461c8685205a4262210cc7b03ee309c4b0896302660534177814b1f523cac0ad906d209e032405e9089183a304485b92872a0a30bc1df849d1c7507de63d9081066604cc79580db21b203440fb876721c210844b1896117c23efc3868c390e82259c84c88b3114640041c38c032b9e30748d893f716a540060998c7b08423cac06890d912c625847df92cc92cf) (q (ReplayFast.packedGroup 6 0x31ec061896312c209cc60880ff21fe28fc0fb8c27095e30dc093908120660e045f98f8917c204a440a88a3187230bc4b08963066615cc1578fdf0eee1bec7f84129826631ec061827318220e045f081a720662fcc8408333073e0c8c61c40ff818631ec61c8c7b03ee030c613812907ce148428d8273022e258c4b090ff147e04cc795811f024a44345d68127185e257c08c80b10ae60ac461d86850e82538486087cd108a10b421785090a16174c37e8827005e00a407f42b198f6045c09380c3185e15cc290851b0a4609cc608896312c204cc795811f024a44341c8811921020ccc819838117e62f841918745034e0e7c40988150ffe184445187111a021becaad9505056d069e16982d502a2022458c4129818631ec1398c11022e258c4b081331e56047c092910d175a049c61781f7184e02c4840833302522fcc158847b1076210c451881d0ff609d461c857306461d147ef839f034e1bec1698c3b0e220e047c19504856331ec0619081066604cc79580b103ee309c4b18117023e04944b0910d175a04a45f982731822049c33d86850d0230ec61b838117c230e4157cc2f12c2258c2b98323055e228c6388fde855f20541cf82d305aa442c3178b1884e7030c63d811712c6258487f8a3f02663cac08f8125221a2eb41c88127185e13e40fb8c27023202c4840833307c614f4254812917e630e41918745034e30ec1c08be104e619ec3408c37055e20541cf82d5299e2c62157cbf30e8a30bc2b9896112c618444518c711a0109ce2c2847b107a210c40e87fb073e09d415782b110a5069e34290a2825340cc1b98c3b17c21a1438690dd08f5030e08b81290fee1fcc0618bfb129e43fcaf440c38fe6030cacc87f7022e069c5d1892f21fe1fb20d3c7f3018656641c090330fee0dbc0d38117024e07dc0998f2b0162420419982731292256cad69021127e250c17788fd05664adc25591d912c91fce061842182664902139c7f7022e049c63d90ff04e64c846004273822e43fc061838120661fdc1b781a7023204cc79580b121020ccc29d856b08421fcc5198a311096126c255849f148228e41b383bd0a12211442787f10ffe20744a0827313f52506a6780c29097030c1c0811721fe1084518903314661fdc3f9836f023204cc79580b121020ccc95b88650c22468437d87110566556c4fd42b390de207443187ff0fe209ce0df82d5073e09cc17b82b28843030c1c087f7026642041998f2b01620dbc0d384ad256e06545eb81170232219430891a10df61c44210955b161d108643187f1037e56dc8008c0481871fdc0618c09032a10823fbc36f0186069c0948117024e04640998f2b016242041998fd71fea0dac5f38c35182e10845d9853b0ad612b42cb886310ca1fc430891a10df60bb40a88089163e06fcadb8c3f0f5a18a439e436f8186069c0948117024e049408c81f702663cac840815b0b221e241b78fd7260a3fd41b5896f12da30d460b842121fe14ec2b59499188212b41768629128255547e5873d28b60384295870f0df653ac04c809b0e0e142c2b485df109616040b7825b106e308c5ac85e5885a4d621b7c117024e0dbc600879b18650dbe1b785e50fe7045c4a4894d21fe28d22f2c79b1486045c0998f2f1f9e3f32210c11712de25b487f8a4486df06541b7867b018603a464181a7095a15ac29d8789022e049c08c81331e5602c42c88c09129256645d18681180a259c37d850b108a20e438890fd0aaa157c2b187490a721c1c1f085df0bca11dc234842d17f90dbe061836f032a3024acc8ba286df06540d38789018604a408b811902663cac0589081066630245fd838117ae12b43889579161e06fc6c587f30ff21fd430887bd1002468423d86fb0a46148439b82d3056d030e0d38117024e047c09281f702663cac058908106de030c07484ad08421fdc4a68c01221a2e8c3428fa312a3556495b47f7834e030c2568129022e049c84083331fae4c141b587f712a238ec6078bd90a7615ac8ce47f78f1a1e24840836b260a3f5c3b381a7022e04940998f2b01620ccc5fb949917622f943a389410d0a1c3458e87f70ee138ee840836b260a3f5c0d380c3022e049c08f8125066604cc79582ed02a202244a881f51c7525462a3874717422f5438689509c7712b40588e3b0a3a1c342cb8fc72a1138ee25688af0ed614ec45b8bdf17562c5c81586851b1525763a3919c92a312b434290c10ede150c917442192920dacad640c386de04a409980c3118a25244a782ed2041030e09481170186254487f8a3681870dbc21080c312a71e345214421822e04cc81090ff05da2532061c36f018625742b5853b034e42041998a351fae4c145188a330e1a1d1c9c188af093638ea061c117023e04940998f2b0186443487f8a248187006c4a680c3118d0dbe0d381290f2a0dbc24d84ab093e12b4210895d0a7615ac4a98e3b9c764b4c46349538ece07dc0998f2b0b7206840cf85bf118a254c4b280c9010a519449786b111fa1a143148d409c77257408b811f024a04640998f2b01624204199910d21fe289451c868506ce0ef4284884510723f143b6876f160b151c23e436f8f2a069c0948117023e04940998f2b016242040ca895d256e218ca70868506de2894497893126ae2e924aec117024e25744ad90ff14790dbe3ca92b710c6) (ReplayFast.packedGroup 6 0x4084a8692cd16ae4c1458089232536248431849238266472c15382ed02a249dc03c90212a1a4b345ab9305160206cc49189218b5e16c49cd95df1a0224845ca8b96924704cc176950d259a472c98290550f5e2d64490c13320421c345a187411242248c493905d122d248609990210e1a43fc3a08921124a245482ec56f24554156176813320424b34a69873d0e1e4ad46d68706a09f04cc2544951895619f44a8504386ae4e0a816c67d2085288e0c78a229feb109c21483cb1ef13f8e0f08e788d17207c3454f0d8e2a18ac172873a973b1214356429b8e320a6c1654b658ad614fc258935f20b92a7e16f912c942f3f1441c867d095e527a272c089104906f650b8885056e06f47dc8b491e1a063ca66857b09ca4c347fa8a9f17122e3c55092fd16fa02c459f934317392a7e4428fb916923c340c784e50af64c347fa8b6506e62a7a5b2cb49031e3fd4a668a9f16fa40b45b28fe316b92a7e0c78a9f152d40b65a48341211a53347de8b3f24b2563c74a8c7b07193fd6846849b299a0adc54e8b9b170a2e34840837325fa2df45f1833301622cfc386958f26313c368568a1096ff128432987412a7619f4510cfab114106f67dc81bc90b321648e041bd942e3c34a6690ad169206f450a818f0af62dfc54941bd837a42b45a4857b211a4c3424d8b7f1442288c5c3c18f1541288615b8a9f143628844f7817f1142470a54fc2b7031e2a7caba8a98837b42b45a48885170e28640c781bd152d3c3650b90ad1692139450f857b031e2a745bfc15b066205da5bec1331e19285e7dc8b4916fe285c7fa81bd16f93fd60c78a9496ff3ef43d58b7b16fa53345bf8741211a126c15b8ffd09aa2dd45bb86531fe9400644586c887070e0c7b54ff58cfa3eac44593089fc70adc5af957516cd3f7e3298efe8567514c02f82b2822f02d408b47d982b21f64a794fcda3fe46a27e3c1a1033e083215bd079056d3e8e2bc94d0858b0b147c1c89729e10e761ce8e709eeb3d6c1664f3b826e0b341ae8f5a9e5f04dc0a8956724f139d609a81509ccb1c4c30a873a9c770d9493c48438e261c3c4214d019cee38140f08e2690871bac8ab86e8856f0adc4214c83823205c2638c3bf1ce92d0e1ab834d16852e662da871f05470a8c1654b95a2e22e6a5c9c19114212e0e04290212aaa054c098920c856f0adc5ab45d98bb22dba5bcc0291cc91fee38886230e750ade5a987fb056e243c5bc42b78f362d24a8682b711ba06444da88c096f31c4415b87890f362d24abf950d25da3ebc5b7836916f20ccc5b18fcb0cf61a545478b45168e16540ac812f167e2d3c8c38b4a96f31e5c5aa4b7389ba119a5b7c7112a92458c3c047fb856e1fec3cb879b16920db438893b9124a249c3c247fb856e1e2449089230ff61a5c5b1c7112aba1cea3fdc92312421fec5a4884b8e22575a24bc36d075d0ade3c4884b056e41e41768b490ff6125c3cd8b52892f1c447f1849717292a6e7118dc704c6392215bc84b299a0b9c42582ef0f12287415b8b3e943b163c944939d0a93157c87e42b790961c441778b0105a61e2450e833316de4d6ca6d837b169219ec3fd8695056e1e6c24bc193153d0ade5b18a9b171606fc097849704ea1fe43fa87df0f7a20040c082b708fb152423e4b6f85da0bbc5808b4916de1e6c5b28b73037e0cc499f8e2296df2c045b181bf16922e545b783230662388a50ec84b05de2c043c495e3168e2d140df83491c49256e2b389418aaa05da43fc2852511213e01f83d890971e247de884396a62d643c68b56907b0cac963413986d604e224bc0b1016602e450e8b8b0d2a4dc424b8563283920a60a28538904f2d140978a8e8f631ec433b4823a67e2d1a3fdc7fb172a1e745cc47fb8f322e4a3fbc7f7094a2e0a3fbcb79093e2dd23f9c5d70d9e19c23f6c047080201948e985a480cf009403347d398061e3c61d451f8a0a147a32dc8230cb507162f881c48f9b4e8479d81728ef300ec8a145458a661cd2291d47d0b49147e3e9811c8953020c412447b826e5212226c71505ca4532217c829032d0f9eaf3919687931eb41d74381819241c21b7d09b0a710d9e38a90491eea1cda159c3e3085a517a158c0a30cb21132139c083020507de1b69378822f04bc38683590a8903fe84081331e560ccc0588c7b03ee045c092811f0186258c4b08c27221a43fc5d68a3f01fe300c7eb93051fea2f845f98c3b0e1a1d1c3428771116e20fc8158d8b16320bacadc8c1102530f8c254847a81ff030c63d811712c6258487f8a3f02663cac08f8125221a049c61781f7184e046405890810666056c2c880ff0f1204a481983811f122f8461c85730f3230dc38894cf1fe22c64a8286fb05aa09cc1588c1107c612a423b847b085610b433d8c1d258216042af87490ef23e2ca4687068563045c63d80c302520e0461c896302663cac08f812512c2443407f8799186e533c8198f890f123fc458c945b250e1c443148fcb029234f2139c83b107a184440081a78a3e142a094c0ff18f6030c61d878f187103fe0618c7b022e258c4b090ff147e04cc795811f024a44345d68127185e07dc61390810666056c1398c1101fe126c25784a3186e30742c08367079204a461d8685034e003c43f81771872193c18f85730e821d84157cfb10ed9069e4b080e11ef201348734129822e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b1441a861110c6112ca4085970eae26aa468c5bd0b6e1eb47d7883d0d61230e4748837832626ca2f2c98b00d2256400d80151186234406f88d30bca4a8441b8faf0322235a41bc67b12b212b40c888ef11f223ec3c687410a39179692c85e5032223a447d86d18e221e7ca6d45e58bca06443a0878d095a16f42d788ef11d2147434288df2462237433b8659014635f22f2c4ad016a4ae447788e911f24e0c2b688fb0f1a1d04368851d0cf648c446e85e50cb2028c41b8dbd11521eb48d888ea8a3b15b4216922f1f561da4431851d0b2d1b4605a88f90f1a4ae425685bd0b5e19dc368923184360a441af88d68da31b4c3688ea691a7234c2c984f3002a006c06f8959118612b42de85af0cde48c46ef94f903224b1e477865311f148c605a88d7832a23aa469c59309e6005400d80df12b2230c256806911a63ebc46b80b511de23d46c1c8fb12ef483c47c48d7895a372a469c5af0b7a19bc4c4899111d2263c05a86531bbd23464c588c300d2006c00a897725fa4dc2467c9c7244625d2461c0691196234491888d3119e3ebc46b87ad12b2127c1db88d5065636b43c68741258e28f495b88c31b06218a918c95911a201a446588d5241e235c7d788cf919e01a446593352601483e2b6842d0e8248c24c5d20f1316231a907c191241d4e6e44592b2a7071c443cf90f6a57302d495c53798cfa1c343b45371832a2612950c19111d1262e96f806912b2262c4d9d1571309262e2e085c50b5e164c2de85b72542263c81f92eb130e12941db8dad13164adc4318fc510720f8c4d989710312264c210819311d106261a08188936717042e285af0b2616f42db92a1131e40fc9758987094a0edc6d6898b256e218c2b584fd077245c44d9937102fe264a9b8c3b707764bac9688f91262e23b42a7805f11b214fc252923508c6219c271882f11ea182c82053618e2243da9afc2ed075d4d6e47c879b11d54cfe388933f23fa3fb29acd3590f2a1e6c4f5535993561e344d753439f8a488a99fc7110f3e434296fc5bd0b5e4a8496f95c10ce14cd600d801525fb4bf45be80e0a6433ec43b0531b85be510a98cc217037e387295cc0b711bd483e07f88e2a1ab1e4c95c48598e8a16142168858937b435490789bca5d315ec1db83bb0b7a16bc974866ea6170324acf53018326065445e52fb832623ba96cc4e32a8143360ac90cca5ab1e7c9ed5259832223e2309c53b0c2546763d183b0a1c315d44ee4f2f85c2559a6c2d2d51b09274e8708e0292ef04cc4e9406980d225dc797925925b2050c4e9919ca5b301a44bb8f2f05da43ac8ce529d871e0e9a92cc2ed1f5a46764b188c70322238a87dc3bb09fa3d460b68f5093a7006c00a919c80d33cbc4bb806912b20edc4d188cf095a43ec4758dad133e14ec4e989aaa1f706444d15079811218bc96c4f3b8f5a4462797c06922ae25324ead31713aa2f8a6f7c7ad05da1c547d48f2f1e7645ca4eac7ad05da446429b90fa93a715bc3a29171026625ccad9834d2a5925de0348fb9129920ce33e888880d320cc034929d0b164b444bf483380d24a749808def02b20ce44ac82a7106625dc2168585076e3ef46d694cd0f56274c97d89eb275a49624bbc9c51ffa063c46a4833a0f24a72034d29d0b164c046f7895925a201a4419879917c62556a2a818f119120ce191858b25a20edc7de8dad299a1eac4bb8be3130215cc0c78b7f11923ff44ba4069a53a4c046f7895900d2063c4638ffd12a901a63a281590b0a10b42ba883309f201a489c88b31142488c8e18fbd0f421eac4f34833831e0c8c1db88331f7a1e843d58dad0aea27545bf89d090671e243cc920f13a2515451e45078aea13e41df853d227220cc422844b0eae141a94ed29d12c54c0694e896305e24be2930d2611ffa51544e152fb8e8e1d144f552f98b2213f42bd815b1f7a1e849e0518785aa0e7a772c7930f3227aa6f7d29d11e6558400e800d002a006c2c592d111ca0cd417893150646461c47880150036003400e93150ae623d4472858b072225641db85bd09fa16dc2bd94cd11f61a9c1c493c10cfa3e947728ecd0a0a05b46f7529d81864a7295cc33b24814a760c988e2a4c3234426f88d2a4b3412c5f192418e8e19f43b6413f93be260409f920ca47b1d348b6c58b0af605848b6520d8e2a472a8ffc1610711474e2c8816722d9472e2c59334a3430824a83519da1023cac1b580e0a30f0edc6d651718e2a164409f9334a2c704647d4515785da26d28a6c55f0ab214e2874c54f0aa217da828c53f20a1439e03e810aa1c3367c11c8e4aa1bb190492650c3992e1a045e3459b8af2166a860c5af0b7a19ba85fc66926c1428e7a98fe691130f8c1df8888a0e308149ba505d9ce6098471050598cea18ec33885a90bc23fa435550558cf64d3a72cc5bb270a3962218c70d26a90f961f183e50861411617695b09ff74dd439a447787c60efc2169453208a11da428c7ad1fb9149e6c78d9b03c2361a159c3e309f20efc4288527105620fc1594b979ff642324bec13312f92e5633586e69243056c8c5490d837e3892485cb01056e0a9c09991cb12420bb496687ad02a249dc48690ff1246242a486cb01056e2434491c1bf1c5924860998fcf0b220bb449085a90b6a16dc2dc871325f6416428087070bee1ce2490c13323960a9c176815124ee) (ReplayFast.packedGroup 6 0x1e04aa485550b3e24048be86a500d21e140d281a12b7e250c4b088e1127e25944b4834b0f2e3b0c71c82ab1d752406498892f16dd225e8cd81dd00b6225a474c5fb040638ec94748e58e2617ec39d48df8e26186c39d48d983a20b3a46bc575087e515461f8653211a42b424d84d5182e30b421683e32ba2235661a853d077e42947da81190c16441458f48d18b0215fc1ef48cf850e494a1eac57d07a9232e8a48eb48ba7389c70281e51d410f0e2e983c283d307a478a8e2103d307a46a581eb1cf107a60f481e71aa907be0f788cb1bfe07a470341ef9be238840f78e28919707947f148c98c823e62461c49f14d522f62dd85ab0e0d20de0da81b30b56001c118465b8e1a48aa2e7c5cf0cb60f123d4c0f71b411dbe5068a070f1a282a273c28124ad112e3cc834521950e5627e93c0856739ec1ca8e92854b1a141a2876e827f3fb429b901080d30acc7dc813f00d20a9447482b312b223acab088f5089623ec33e879322da1cfc47c84e7211a3ff49f2849b11de23747d588a12361139e152813f00d223a415989592ac2112c47d88f911ea23ac3c988bd2aea23bc2bd95c10b7a16bc33892e0854b0acc2bd82a5129a576c15942a58566162c96882b300d22564006801d00360054152897112aa25ec2258981068e19f43c9897f0e821db445988a3031e23249f28ffd122646c44ba444b856616f42db87110f42536cae986aa854b0acc0348959054a53344c88993067e1e3c2bd818f0b3a3cb446584e7131e3ff44c3922d13110a9615282b308960de4af245e58cfa1e4c3b7444b88960acc4f5895922da3ef4846873f0f121eac24d8fc113c622dc33e8891031e23549f28ffd16ae4ccc4e2444b92de0cfc0c792231166228c46385bd0b6e0acc2bd8f2d0d4e45b43a0878f12b24f947fe92e91252112c33e891f23624982225cef106063b7c1938910854b24c400a85b703ba006c09f80e7067e0e4403489590b82007405c844b054a0e146e98dc1055606fc6ea82ef1201112e4ac80b9067e0e44159923d002a006c09f80e7071a3722159c2b312c504fe1598069027e112c99a898c8b33028c6dc444b827e4cd497c42638f1655d209fc2b3027e258c0348ffd04c6112c2cc89af2bba26122ccc5af0b7a3ff4a2a866f00d225641db85b70f521ebc4c986a713ce27ac8e289bd20c6386c3298ef68897271c3d4899a84c745c47fe945500d225642de85b70ece1a9c131899b138627144c4897506c21ebc33e878b20c63bcc1ab893684c745c47dc92f922da42b4846897320c61cfc4cb849b23e224d209fc2b300d2256409f8263087e112ca2a917125f245b49f290ad211a3ef4831873f1252126c3c485991f56222c9848be3127647c44dc45998cfa3902225c95900d20acc09f82630ece16f42db898d06e6418c4bc89390d621c341a08685087e1d9c1c885bd0b5e27743c78741214e26dc96d89d90cde1ecc7ef426384c6263496f89c084c71d9ca2a8ffd22e226244e189c51dca233c45b88910af619f47fe859d09364acc9f2891a827f0acc09f826313be3ff44e34263856601a4225898d1f46262209fc2b300d204fc22592f9131904fe21f82b300d225642de85b70b5e00544ef8993027e515415389e70d4e418c0ee84a11dca27ac337893d1c36194c19e8eff1df64d147218ef10b32098c8e983111cd10ace06182b28897418c99f42b38bca262c159844b106e064c468483793161794159844b00d220dc2d785bd1316179415988d711861c444ac844b1f5e19bc46c94b30cf6237c32985c10b8a16bc2c985bd0b6e40fc24f83b7032636b44cf92b7233221a246fcfaf11bd23667d789590036005407391fd11b2237e0c989aa91b3194c0c9893501721a046f148d79186112c034898f1f5e064c4d348c38896230c0c99157134d234e1af900c918716f42db8959093e112c2c983b70b8217142d7903f22ae064c4d78dad02fe267c41ec863256d112e47a806911d223bc4ac883d118623ec388844b29661a0446f48c392ee23d2225c83d003a003400a801b089623944ac88ef093e23d403488e90b2616f42db85af0e2252cc33792c711be077477d8e4309da06fc83c88d8907b17042e285af0b2616f42db88f5207e2564477849f00d223a41db867b0d4e1aac3a6837911f236b48c688f111ba4adc6a194ae889716f42db88f512b223bc03488e908961a9c2c792d088974fec6c142b38bca262c034895925b626c422588c3056623bc47486d111f61a1446f92db11da003400e801b002a234c47288d711d61eb441e48d78e1a14fc2b68795068222bc3a088f891a74b6c47683b711ae23ac3ca82e71b5a2d9447842b392b201a44c585e525b6112c1db819311a2234c29f89b30566235c0b092d11b5a3e442a7899f258a017c83a882d905a514a46bc7ad05c20d741d742b383261b441599157135d0ace96d819311a60acc46848d3a2ae265a468d15713350ace8ab853f032616141db89731b5a04bc38682b3133d230e96d88c30da223440c99157132e266c29f911b1072218c9ac937e91a34b6c47788ed11f615b488d883910c6234491a444ba5b601a44ac867b1186112c47788ed0ada446c41c8863246a4d6c7d788fb11a31e3447c444b8896064c468899a88974b6c2b68959085a19ec4d883b7032623444cb853f223636b441d8839133e)) (q (ReplayFast.packedGroup 6 0x1e40a94e699faa04948884e5d810653fc10585dd0421390e24884930cf602c478887709c830a7ca7d86f50e6d1d0e174921702a518d63a186350ec138ee099814a954b382472782391b490c2618493928c4f189c7854481954a120471d834906aa2b5271dd495159d1236295848c9c531c443cf90649c4f14ac3218ff8931f0dec4c7465f8d6a197a70dc09901c11efe24484f0815317340f88f0080cb02a43df80649987330c3c78cc09b13163c2c686ac9797539439a4bc19b122f045e5879917991df62c09066812f17d431d86a90efa1dec92f85db0a72060c04b84572475060e02a81829b7736ec07b8d709b13532c3cd879d17a133e603486ab23ca1a9a5cbc5e304a22202420c7971081095612a8d89056d2e4613c810296c31d243a58fe123d50a8e9108b61156d04ee3a4874d0e3a04eca3d860103b200440a082a296bb3b3c5ae8eb6970f06840d1828c96cf1d243a58fdb23d52d861a5834f173d2d7617c8e5c908312dc42091c0904f516c4134b5b86d20b7c1d740098012022a46bc13729b9216e7bb940515711a1e2e486330c1a216c34348c184a646b415b48bf8bce3fca365c58f29924b443654883a03a052a413cf590bce14520dcc03d03711feea2486748d971d243a5855f0b1e04dc17390490ff62d8c3b285f706cd11ee6a681eb1d090fe628095a6830f53344138883030e0fe4a2a81bd1ffa2d5c8468fbd09361354396872f168a1b2c88291ab08f5220e1fc8b571ffa2e2446b8fbc904f0fe40de83f7072222fc7d4447b8106084a1fcca1106fb03fc23d418786fa2844846849b261e5584a6683f9160206f45ab8ffd09aa061c5c48b9b171e2e4432985750c160f8c216853d077e3ed20c3d08d09aa55847fe849b030e0fe40de8b570d970adc1a090f9116e22445808b55056e182c36586cd0cfa208e3298b8086fb0fe458081bd00c2063c0c382d5072215ec1be882306623534738814923ae2a3a1becb7d151d061e413818f07f2209c0748b01118204dca64871505ce483439c8737030e0df42bc82e70e2a162c7d48f91110a167494d927b2a96226c67c8d0303c233d21bec7ab153a03a45ab858b0cea2a5c32984bb1d46345c441418786fa061a460ca9102662df40de8b5b07ee55ec5b388c12ac22f8a460c1bd16ae0adc30584c10e362d742bc859d098e2d7c89f902c8e37194c38d91c2904f0fe42c58391104e423409281bd07ee2d1409b871505ce3e4439c88bf039e220caa585d4917f1c541738f91113a04dc90694c9211a047c2bd858b172e401c26a901d0662089405083710aba3e0c16748279f0a2d5ca669561211a3ea40de8b6717c62d845098ffd09aa2d744198b5e87f30bbc1fc910321ea209c45f88c102a601fc84e48279c4e11ee0c78a8e87f3389c17791371c3611ec7148a11054e06f408c8b57056e049c8468b870b0e0d0487c870d1c7622cc45a8611104e2d4427c85730a7a14241fc88529c772d5415b834116ae43e445b889109361b34365867d23e6131c5a74e2985de44dc70d8977010643bc707808302a204c40928f4f04160684a3b447b968a0bbc1c881370e2a071c23d82cd02263e4438a82ef0b1622742bd94892119389e1778133104a01cc099814d0266056c0c2890f01b601a40678fbe9c371eac8a34e0784fa54026fac41b216d13f60d184ff09fa190481e4de383b2003c3574dd589fe13f48af4ca789121b5c6534dd38c020a140ee4dc183f649e26dec52b0e71360e29681509afb179c39c4b658bae1b6c3184b038bea13fc27e85d722a929ae31d86aa85bb201c16e49eb8326030c547426b8ac215440bb41c1809609ac0e0424193d609046c8823f1b39090612482411c9127ae6d28e4f047a3a1a4f3d4351cf5271e33f9096938b16a42d586a8937b13ec9b649b3802a006c06e49b18a7a406a4d7c581221d1fa6299877d0921122e2c68529091615a231bc38527aa0e2a2f9c7150e220e320cdc63704ca02442f987e903350c4618892ce80cb008c07c80648e331c647bd49939b3637fc11c8e469323264475586bf1d5d264635b86bb1d51263e0b3915089a7134c857498d823242824c5cb57143e194c50c49898a6e551a240caa5090106b601681ac8f5300b4ac940fd81fa1ea24c3c4dd21cd261638e958a92031c44abf46138ada184a2eac5011201167e00d859e806b175401a4981849a3da24bfc56d21c11fce31d87f292f74b7403449779bea01a24bac03920e125c604f93e68c97027c32543d38afa0f4a4b7d16500d12566964806892ab09e47b085b3249924f62be946892774c5c8bc489d8ab6227249cc647279924de8a5947a926b1e64959491f816e4f7a489d3b5275d240629693268ebf15c4852459f80323d121e2c347252100d601a83c4894b29040c881e781fe2b1a094c769202604a20d2c71125da1e8c17681a506da0da4498892f299a2eb42cf8baf0c5639947e595772aba1a540eb8b03174a2ea42528d011c4e39dc8d081e71aa5167e0d2836d125e24c417691530df61e8c388957f25da163c2cf877f0abe1cfc3a487fb1fe62ec43838ba50bee15bc3cb900b026a2194451875f063e47b22cfc1a506da167c3cb8bb091531b2c6a192b68b3f4bb433d81a506da3ebc5d082ed0c121e8c5d892f1167e312432a942f115106963d187112afe54349768faf05da) (q (ReplayFast.packedGroup 6 0xd9e4728366992719147e68fe491b31c7c46c4c7398e6195432b8c8c98e7329432c8c8a98df2ff41df8bfa88f302e4340847898db195c77d4bc39e1e404c5e44a9f98de31b4a988c7291d30bb409b8715153e47f4add88e920912efe5e1867f0cfa2efa5e1cc930d0a2f0a97cd4c518c93b061ab8ec0a5e74bcc5d7867d17514bce33f868518514bc65eb834d17d14ba63d683a8a5c7091c75852df951a0d1455052dd88063a0a967d4a115960d1455152c9a4f20412963cd4d1d060ffc74052c380d2032c7d1897aa5730f742344ce1800e3382950c34506762a9a887c5051d0142de2f1923a9f6b19ac85b8fb499c310dc8874b7f89424a8228ec49f0a391b862ba8b7e88c31e7c37043c38cd61182019c033078510f62ae843c913b052444e465f8b92197a4c4c52d131132866708ca08153009c05448c9849e2322480c7a31201167e007859e87cb1a3c344869500d2171a0c4c79303110ed61da83e49a5716d4ab54d299a5634a23c2c7110f094a863cc952896ff1e3c5bf4b83876e2e0a5b1c79f16c51b867ef86e088c315542304ff18f3e3fc2948c2032a9549be2eb9582887b154c21e526382c24b0a930c58b110a505c7c1416b82d610dc80450b9a10e220a7a3c4e31e8d3f3e21690b8910704cc7e78882a4b73fcc3c3501787720eec8524b6196c2405a5cccb9924f1496621b926ca45f01a426b8fde8e0b1c1430f8734a173127485c50b18c5248ba326d01d28ed15f62be864d23aa3f3266bccd7296a1e3c66a4f238f3a1e6c53b4e278d2a4b023a7c74f216117fe7138f230bfe14e266bd4b519ad495e92b879d0f36331292bccbf0f323302929c4ab183149062498068a2f3194c8bc523f8f3230e291ec66525c53d4e7a9867088ef14f424e8476a46b19f41f3512580d247a22c2c585224948c61df8e80a45f0214274842685970c0418282caa31b1c4c38790be9c432c2c8258b0c98bf46345f04b0585ce1c54a5c9002854b0d1434282a5160a48fa62ecc5d18bd318653d879b14e931763c7879518b9317e630879b18bd340e681939d1c41488638a956ea42f3c7c166520d826a01b40a850d5ab522afa800c4af0cfa285c80050c5898e424278fc5391e3e557a7d3cfa7230d1ffe86a90c52081069e40988150ffe18440d351eb95f62bbc54491eb15d146568ca850a99c3498c67051fd8e2a04dc17395bb05953386937879b0f1e33828f8c62d281547ae305919ea3cb182c20651d58cda496a8b2d1650d993e162538f84a3a708bc00381b6a38b013470d4fef9b8e3fbc72451a985ce01a43cf87110b1e18a439888751fe213fc14e913b802204c489d46c38d863a0a7f0c6a500d23f82365c6cb21f946667f990fca31b0b5458c517daa062f822ecc58f20925324968837f0bb2400a555d0a1155545e625b86c8a2e71a94a595171a282035c00f4f5f86f6477223cc6c91116223441c88a31ebe11e28b6c08527e945963048f60a2bf0d7c1d3515789ae4daa8aac86b1ed1454e1f586b0a2a300e4129514b8e2248dc95f50438e1a410a8a4d34f09e544fe39e870f0e0d390e0ac874706a6390a5b3c6bd1d091c5e5b38716825319f40945137a9da43f287ac3652ae1439e17087a3287937be3d68deea0070b9c80150e1807611a27a2c70d1e89432e2aa856308c542de271866b25b248e4375508f810a4bca6f7d0490c560bb47328dee9f6b3ed412b4f2f8f5a3cba0f6c1ed03dd3e1605c908e9bdf37bc7c250af886e05ac05f949a8cc31984aa94d7d8bba35f2853d2d91eb2515a852c49900d1210e421873ca12f199410f8258a1071c443c3507985d60e9a78bd5110f6912363a681670b220dec868848d1e2d3d86042906899a70a0c7b0497192e20c4218ad4ed06292f261a99240959b2b34669868117a52b3633f8bc8891725c42b4442f80b214a42b4848b159900d62178034a0e307bc0f4906580723d9a708cd631c2207c476e503d8f2a1e6c6204c99a96a3262598cb310f1a2caa81cc0cb09ae041a816c1491fd508de7268e05046e3a0a80dc2e9220539169098e44a01b4a1c93b81028fdb01242f891d4805300a43f64fa387763e8a7f6c5530aae028273ec1fd0bf651420f6ce0b03da4a3c73e81e11c593f8e70581ed9ab607b473e4fdf87720eec24880689fb739c46cd82491cf53f6604c8106936315c44d84b8b83461a3435747f78fee2e2c5c084b116ed3e8e1dc8fa300d1365e6cb8e8c8d1b1a64034868c9fab16149e94fb5820a139c3734ced9a1a33b411e8cfe9f47135c24948e991d20b327c3c03926f93e168b981371f523d6cab84f1d826e3c740e38f7ba76e0b3c08990609eef06cca308e769ed31e449034f458e8e085c1a8880b22dd39461a68359157137de01c929b23521cf26c3c03903f606ca0ddc22d045616ac0dd47d79bee3c0416387d71b0d37de38a873a9b0f1c5481b82ce9743382c72882391b512a9631d86cf1f0d08ee552823b048e37da11dcd87047636425cfcf4517420d345cf4f4586a20d5c5ea4f158e2a0b3a788c0890c5e084a785c5ab0b5a420c1184f0183fa3d2a77fc03903653bee216875e9def0bac1094ef189861b32772d45b23421cf276fc5b10b861c1a767c03d274216b47b24ec389864b9209dc13b1fb12a2e388878094fb2a2c53e4431896e10c275bd039212d39e63cb8b3c9cef) (ReplayFast.packedGroup 6 0x322209ec58125c231d2056c0ad09ee1b0a056cf4d09ee3a042218e82808b3f7474693c1089a50ec2268e8d02ea04f49f98d9d008a1c4434786951d0a4f046848e871a1a02b40748e8b1eb2371c740808f249635340b8945b2afa1cf2056c1750d2a1c447438e850b92364c24183f71c52408c6e38f5d0082023c11a8e81089202b2226ce8d02ea04f49f98045278221740ef8e8d02ea04f49f98d9d008a1a3c34a8e871d0a172435993c1089a03a48f886b71e9a371c740808f089200bc01480a71a9a1f1c6e0887b1c4617c4306444d9d1a05d409e93f31b3a011438886950d124f043198d931b8e38a47e5808f12ea19742e84045a7e6367437593c11d0e01141e184c9221d0f0e661807788923d647404045a7e6191c6ce8e871d0a172437586b32782342468681df008a160426484db0d6216a42da85ed0bfa183443c882100ee114c3ea8b8b02c2191481a83c3137901de6ce8e851d0e3a04a6c91e11a9901160ef8e871d0a172437586b3198611247408f4d248a0fdca0584cf008a353403b8e230046371c07587ec80cf321c65740458d66077c74283f70b4a21f43e1844d0c0207ec0fc81dd1a9a451c86480451132019c6f44c9fa87a330a221cc9f0886495aa2fc1e31a9919760758d4c8ba33a1c74285c91d1a09540ba8d9307ee174474085e921e615fc32e544f84f60a047118dc7038b012c0e2543781e6371a12ac19f03460952a13c6a500d2068c13f8b6ea80b1c0c39b53e78b1e1604325822d045e11a45b9874d02c2001c2f489bd07b94f967c58f1aa72b16d42fe95caa1a717a48694c758b0210cc34f91451fe613fc63a53598072541c9ba873ca44b16d4ae551e1840a1cea52bca711e46295a63acc750f01172e2e581c4a39b26fc650485d8d2e160442e864b0c8a11a242ec19f0d2a01a434786970b1e160442e510f8c8e1ac42d491d32756167e2cf91e10465426e3228b26945f28bc516878d1451408e9ba8e289d171a5438886970b1e139c04c95e12116039c2a88f8a8d6f191c35b4e6b947e1e6c5214c7584fe24e61888938827b3a349e0862b0c3e4fd203bc6470502386c63a86b1027a01dc2c885fd272a43ca64ccc81077e326263ac2812045319e4ba873486df16441b74971a6b2277c4ee878f12e1063684d818c96732cac0c88a84966756f452c45158b8214524b8d359134521760d883e51fe613fcae08938891b408c24684e68d6f01a42c7819f09ce490c04c908b2bc206c42a880e7202a3e2a343c00f045d197634a80690d1e1a5c2c783e51fe61c5c27f865c8cbf261423542c58d2a01a434786890b1e0f9480a8ff309fe0b1232ec971127118ce034819f24864734241c0e321a2139a1b1c36327e50ece14483ac86c709fc1d6419d841a1804a89417582ea4bbc0ba84831d1a4f94a1d89bf0b0210fc7438e890d6e067c4f18ca10ece43f438894db0e961d240ce9437104e1cd20cec6330d6e077c3b28e850b9217bc306868710f2097c42e865f244a08d4a768e49042e31d43cd8c6682eb3a349f284831f7a3a1c74486b7284e2ccc7428b3907620b847ac8e8107664f9c88790fd06c615542b38749053e05d44138e6b28c23a2c0ce86ef046a1d5c32e510f8d6e50143c6910f198950168878cc6a7cf3d647408cbf221f11246ce4b39937e509a599d4271d121adc2ee89bf16661cc49d58e8b1e863d646f48757221e3362599c3b1284d2cb65968b330f362ce24f1c9a713c61e6c4ec53b591260b322e7c449088e3a049da8e8289074f94371943d0dc618ac9f286e71d0e3a243198e8d0d6e4ed474084830bba1cc49d58e8b1bd236743ab85ce890755841d886e70dc64ed47408d091d0e067c6ce93f30892330caae90fd2a9216f41dd90a50aaa120c0344cc399865012057c207076102ae0208468800702ac00180ae9ec7026406f93e71ec55126a2490fc94f329e453b878d14e151262b3918aa887442465054378bba1604970819f21fa466430d9436a87b18aca1dcf59164d50de2c08563286d2cee59c8b3b166550d61bf92caa85f181c8ad5427994250764ad90fca8234eac9e34c81990e3202661ccc30f361e546645405991a323c3c68c888307026413e8182a7eb4eac0b845cf889200bc28285cea7e7096412082b68907163413e8483062254529f7c89b01154f9e02a80dea4fb49f45e24b3b8f1a2cea9b5c5fb26d5327e52b8c8b0972168c64f53e5a7823a329efc27707594f4e0ff83b0a14b0ee485243db87ee0f6a9e6c4431d014f1607480dca783091412e82b6813b02748c55393846a1fca5bcc04d2725148e2918b7883530a1467c40a583521f1a013c027014a02a29dac4191e9929966a192069187230c53253af846a19121e0c5e30c82093433b40ad805e02b41e053ad807a05c29c9c10101154dc62a9943aa4971724224924aa6db08d433a536b8e5654fa96fcb3f06864b7a9add46102e14d3e30889b0a50356ec90b4edd8b564eaa529d51d1db919263249514816f02dc94080b30172294a05bc9f315c202dc55453458c824e5c7cb8232a67f056442c53358aea5292993cadf0ca62b92980c6fb27dd2b6656c904b15a13e562d68f94a02710b433e84a120254bf63a38fd511662f22973d2610599404e2c38855107622ccab9847497172e2c323809d25cd3f96a278f529f9b3bfc0d9803d02a5)))) (q (q (ReplayFast.packedGroup 6 0x1acc2e6cd9d190e388c70085cd1d0932260ba8e80945b011408886410cee177c8898a01815e25066438fdd08851a467fc94d2888b28045068795140d02be0888045088a1a4465080af1bf11a46022862b1bf1065e3c58c3a805b38046e08dc71d0200b40cb91b31afd1116222894102e205241d844459942250402281110c82068c36d861509fa34347418691145a19ac6fd8cc31d0211146ce4a2d808a19042eb86770db63f7c0d181072316013483b46918c52019c2eb86db1fbe3fe431593ef113600dc348866b198612d42588c9f16651a4636d8fdf0bae19dc2c08690928328b44a082eb041525064a08b2b0d8528b665089419656011431586db1a72042c3b7426599ae1e4464441119fba23040888265194246842fec7110bda081488445ed80723fea132c8c1022200e40cf82650e2217f4917955d0bda08147fd45fd8e221524a67887a84cb230408880451c36099408091a10dd1099602689710072067c089819904ca099e8c6911884cb00e40268113040a17f20ccc0390bc6067c0db918d1ff5044e31586290115044602288c10222178c65090fd0ace1c448c592be822350740b882671c3625c446080451bc611ec6f48a2d035e0844172819f033209941e180c528ee032408881130712250418b4267851a099c1e14199833209941e141999c36011451688c1033e25c48c68de308f637a40d7866b04220b9437485e304be0a340cc84ef29de121c06d80d3003e0444303838902263c820ccc045145a23040cf8971231a378c23d8de90d66066270dca9b051e0f0a516c045145a23026f4c5e30886504487e4de3808a23042f1819f0c561b6c31486151fbe466403392110cd63d34963447b88f6388a6e0ce81088a3a0a6c9ce890d763a126bcc8c1008a35862f193f49a7335346ce80f91d05256e90880448cc7198c80a895b0efd28b62f1888102e11fa624887e907de456a514d015285d289e5138a290f3628b2699c2eb0419335e53d8797191132c6a5f8a70993f29d43c78a729917177caa84c8994ea29c43c58a7284cb388c72482651d11321e71192291d092cae5958e2299031e645394c7594aa1e5c52c487d90fa33da5e9ce851ce207cc6a64b8b9c0235340f88e8488d711ac1ae921e840308041d840299a9a371c74080291d092cde59b8d4c90fb49d402e887c96c349d467b800f29be3282410c8211f391a1e2d485ab0d0e076259dd04911ca077201ace01006a3a02186c30d2a492cb65968d4c966f50dc7414b3587ee13da598c03926e92cb607b8d9c8e471c8c82993ee9657517c70049d78caa2cba319c6331af203c469941b3836a06cc2d5918e90e3155443849a18aae447243dc58f0072408c9f746c390f62cea35fc6c30d7d21e643c8b2c917f109c7dd915290fb016cac3487ba9ae39e459b487990f21e643ce8b3490f32cac3cb8b2e90ef1604a0f48218c0242ec41081d882770da409d485d9f5e2184a3d86011bc520860078f810d5d1fb6812908a8c4b1c446c48647034617d43128c750d551236388848c8fcb526461b47c78b820eec7f090a48f873e7c38346eba42a23a236ac36f1f191b0e36187990f3a276a361c9a10f2e26a235fc9e113ae1e6c4d246b780ae386a34dd5490885019e0338c808a47100429145ed833e17b2347c68f1da6100c6ae468f87fa0ffc6b0465d8b2a281a221c44316621e6c3c78b368c6703b407b8d388c1b075c0ea85a9000a06da2fec73d235605c22f7c95b27a917b638890fd0e7a431c30388be8ba321840ea81d70446536c2d49226815317bc05445cd8be2173430687e52491173e368864921f916964de87068b3f07540eb800f254d12363bf94db29d9114e3689136889b39940ee4067990e019c3c78cb0815317340f892a50151110e59a8b3d0f2a2cba1e1d27d24fe2f343ca8bd284cf0f0c1338e3104c2396a1e1ce571d9a099471743638a92163c965939c84cf09b41338e1e84ab126421284ee82eb32641df8cd6815b40f461c407784fe2d82022c077008a3a341b1817480ef02b40228e8d02ea4f04743825507863a1435f8ca10e221a84352869d088636749f9807704fe16043c090d319f1110e7428e870b921afc221419983be3a141fb85a50e7621dc0fc82050fce388c0cc8d4c878702b40228e8d02ea4f042ee8ca1284e4fca056cfdd008a05d4746869727823a1c056844d1b3a50ec1e1444d9d0e3a142e486b30887097c0ef944f27e504f60148d4c815b4f0474386d50c56327c7418f59279901167ee80451d1a05d49e08e8719421c44056813d1d0a1afc6ce93f30c8e01dc39a945b0b3e3d7203bc077088504f674681752782011465087110279111e34d9145207e278a056ce8d02ea4f040228ca10e223a1c12a81df1b3a4fcc323813d1d0a1afc2e489e3015a10fc2c0844701d2507c9f38f25046a17b4001860d10f61f1a223ce850c8e36740ef87111a1a111c1fb85a50e761cd443e89750bce1f0c6a68c75275218cc6e344478b02522c3ea86450e6a14442cf40ad9d0a172435f81df015a03a42218449088e3a047418f4d248a0fdc8548d4d1e52008c3f68e228887495c64540ad9d0a1afc38880ad14ae0fdc2d2873b0e6a21f44ba85e70f86353487193a901f201044688dc7091a3a0a09ed3f31b3a3a1c68682550bea1774792813d0b9e495c6458c8d0f2e) (ReplayFast.packedGroup 6 0x111c15b8035033200b402283b303f6080c8d686e90c82138c23dcc8b0ced0ece02281990d66077c074810522ee0eca223c1991f4600b40d08045088e080c22fd18d0e75111e0cc80450cd61acc0ef80e9020a0ece36d84e904263d340144035833200d40224199805a025c0cc9017239a00b40d0804504d617ec884426b991646620ccd1cd005a011404b8198840b07e446041a984f623020ccc6010c76322c91d80e70d56132c21981050926080c86340e78c02068435281a8815f14cc91b409783fe040a016c097033202bc01686950d2e039c10288c1238a0114057802d040a23043678c8703321b4c08894cf04d508160738097005a066402280af0da625bc31d819f0bc60f9480a84ff10f60114057802d0332067c369896f0bc6039c102863b202a1b3c39d426b833202bc0168697012e27e434a8a05140e0114369826b24323c5c8dc89ec84d719ac5018e8281cf0114057802d0d9e11ec3698d39012e3a0c32e802d299e066204bc26b033202bc01686950d2e025c02683b301ce23021d9c26b0766419402243b3833202bc01686950d2e011436780970766083c460806f01cf139c04c95e101cd0ece1358205015e011401686cf22160662135c02d008a02bc369810a812f00b402280af006b1b4c083402d876602bc022802d1ee618ec2fa85d71fba09ac03286bf0332117c01a86ab0912111c2e0809716dd117e088841f0c6509ae13583b39fba00b44a0887884d702bc022802d1ee618ec7be84dd0bea066413586ab20e610747f4426b8bae00d4a138105234223020c1c08f004d025e01a87110c7617d47b98b030d56123c82f80970846060c460814726b1019652b8c751e463202016c1991fba1c440578045005a09ac01a80650d8a0ecc52b8d390e76081446084e7013224e21d9c26b00ca1b1401680af0766230492182350b990ece13580651fba01140578199005a00d431d85e30ce219bc0d783b30d5625c446f43b38e221afc34f8447086642a464f89ae80cb01140578199005a00d47ee87110d7e163c31d85d70bea2c0c31786ab1eae111c2e08b6f0766019446081830a7101961d980af008a1fcc11a863b1efa10fc7ee862f04d61afc0ef89810412081c69c806514ad0ece0cc80450bae3f7435f80af0bea18ec01680350d56111c2e08f7d0c4a08249e440358d4a00d2135c02d03323f743888045015e18ec2448069006a1aac2d485f5271619c422e845b04d613d4241877b118109ae38886bf0b1e040410781af04d64f940bb40358d420a2414083b3118100b60cc8711008a02bc31d802d246e19c2016c035022206647ee87110d7e077c02280af0c7608d453c8a570d8a49bc2fa8f7d0f022f043558a9b08660934016845f0d851e0602280af0c7600d47ee811114f2295c3628f7d033229542eb86bf0c5e49bc3888781284e230410381af280a1c044128153026a06ac7df4a79806a041a3c0c5d70412509c4604035808a02bc31d80350ce20bbc6454035808a06647ee914b08b6115422e843f0e22077c057863b046a19b453c8bc11536093436187810d564e5428180348f031afc34f84468d8713fc3a486c30f0129e613981990e2202bc352957909e901de3528069034601da49cd0d127751dee88482052a35189631288c0805b00b46ce406583321c44057804524de50147118e491a9a367474187d50122008c02492c700c91b0e2c7877b12711a362f1866e87871c4439a43b38c76067c2f18cf8833306644df8c8884cb099453c4199808a32c42f183c3008a02bc0cc868d19120ecc23d86c2996332243468199015e01141d98cd6945b3b646af84011da10ece1d98aa48d1b066434686c28d8b3a0c3628e84928328b4022468d808a25042f18cb10d192506658894099af321c3614cb183320114057863b0bae17d47b986a71e3219ba644c199194128b66b08c8692e308140854111822236720ccc85103311a36643847b078700e47b24267963a2c7c3c68b188333011405786d30d9e099c1e186690cd625c4661868d145a067c0cc918d040a3f2c9238c668d1b19ac66186d30d9e18ec23d88bf0886083c7a68c6687870f0c02280af24863222133c045015e1b3c34c806919621a3466b819f04ce066266bc3c3015e0a04460468d808a32c43358cc30cd202bc34c80690da61b3c23d8443041e06bc900868d231a327c1ef8c66996302bc1e18281008a32266448f871181322605780450da634e40858cb098cf37046ce43c3808a02bc36986cf0c762954516819f0bc6335c126866b1536330c7fc83c30d1a327c8798c891f96319c2144cd7808a28b47c380af008a28b431d85e30cee18cc8bb8cb19cd62cca516c045015e1b3c3488a2c991332240334c9f8e061cd253ac15b23fd29561dc83bb248128b605780450d9e321c2214a01800e5352057d41d015d173e2e7827d2a91199e36d810682cf3f248b593908223371c0778e82815f011408880af02ce2602057c667015e34cc500466782ce3282187ccb1297e29543c98a7482cf011408880af0cce059c37484e30781059e05786e902220114333824d0bc6190433b84c908ba09342f194d5110200140038fc927220c3c06f816702f10c3e149830f02f1199e05786670d230bbc1064667808a28b405786e9099201a46438667022219040d18691088528b65168235015e)) (q (ReplayFast.packedGroup 6 0x14459d404783fe07ec1019049033900d62d4847a805318cc0538047005a011401a80230052016c36880a9144e3fbc2f788608153068480b955d25d9016e319901703421dbc5178fef0c8217346868b8b0bf6175c93a8cf709fa1c6402d8f1e808f029c80b8029004600d40168045008e111c42e90fd1fde059c6c986331455029e016802300524a2402280a70d9e4122053c023005200b430081d9002a4a24022863b03421aac3548047033224da014c029202e18cc0118035005a068402280a70e2243f4a6d85630c7a1d243b289bf00ca289c3748fef08a608cc334866b217e001c302825507be0f0c28893c6814f00a431981df004600d40228265145e1acc3158fef014e4e047e4864b1a1a34246e38e891d0a02a400382711d0239fc2f088d10621029e31982650c5608d41268dc71a9a367474281831c0100a63198023006a00b4022863b137e019435986cf014e039c15b865f235a178c3228677087e00a2073c633006a26fc03280a70e2201143698a550d9e00b4300863b034219a433590bf0e2e327c073821305ca374c002805d26460b12073c045006a01943358a55005a06840fc90f303523a14740910714de29743cd8a50814f011436986cf0c76008c45f80671a9a4b7474240299a9a3a140ef85231d01008e011802d0052029c0738d0d035f014482481db0b52399481a94e5090506a66458ff91f95039e01680230052029c0d480e7194106a60d495490e2209dc2f688c0835301448248d0481cf00b405380510052008c8ba81db0c0617b424640a78352029c0148023005a039c5c588c104ee1a6a073c0230052029c07381a90dd200d401680450bc606bca0894b0835f18cc2228bd32422178c9d5866b049a3d6414882bf14ea3dc40bc855304a906a601480e72772008c01a80450c661dbc6b08b8a81cf011c31980a70046364c014803514120bb45e940a78052008c01a802d0342011431d8601014e1b4c34b8a55166e039c2228b8b0bc64eac2e38ff9193e06a433585811e7a4f3a0d4ccc321e6319a073c02d008a45d40ed80051ece2e2c3b740a7805a09ec022863b006a18cc46085e301ce0992014c045005a068401480a70352405c0ff8c8b03f623043208ff9223106a60fd81a8814f00b401481ff008a072c0d080a7035e405c1358ca0835f322c1b140a7805a4f4c014c02d006a0aec4df81c70c6600a4aa48200805318cc022802d0342008c0e580a705761ba480b86b3137e071c0ef82771182178c0fc91990e7a29d40d791ab005205e422d850d122506be01681f90d66077c0d080450cd646340d78fcb27c200a215dc0a7137e00b40e38035008a1b4c34b8285166e08065998c5d1cfe0d0463040a7937e011e01a863300c9008e022830f0d9e405c2eb802d0bf600d40d0802300a24a3c08982e7200600e4460864104ee171c379922080470c3c02286db166e1b3c80b802d03420ea4aae862900ce08042eb825f0576371c7448d4d258e3a0c6ce808f08e2011c0118f3d017623043e486410f8a19dc21f80a68577011418786db005a068436790172aba0ea43148067040217ec33590bf231a13fc2478d0d0a921cc415d82c10df23e0c2b193e88a9350149fc92c6891f019c94a800522864b1a1d4c201005a01148ba9295000a175c24781b71a122304686827726d60ea2247c201061e00b40d080450d9e405c8ba9295000a17ec85f84ff091e2304686827726d64ba2247cf670089110e4618a70861f011401685fb0bae06841878443202e4664650430f805a068402285d70bf608048ba9295002a0c3c8cc928f006a111e3198264861f4a5400a85fb0bae068431d8b0324be3fe4a9f42018c5608042239017005a080c02285d70bf600d40d091990c660c3a223c201005a0114221c5d706c718ec2474201840200b20ccc2e11915059e0d085fb0bae188c318403586c6066401a802d008a059c2a486e909c6110c22385d1118226142cf45d18bc6183433b863d27a9059e1b18199202e00d401681a1008a110c9ed844702ce1c5c13b88c1036e001401c81db22ee11ee2d9867682cf16a42f181db1182003c0b3444786c6066401680450cd2405c0d086630887111c01a804508f617442fe8443242218922e8c47b088e0d8c01a80450886199c2e886259b1a2e2a2e8c045005a00d40cc901706c6199c0d0918d0bda040a23dc363033200d402285d10bfa1ba4271895b1182190423d45fd86c6199c02245d186c6066480b802d034201148c6873b008a0d8c223866b19861b6c0828dfb18cd15262fd86db259112369ef88c086c7066401a802d088e15245e08fef0c4a0d8c24685fd057e17422fec02d16c2510a2a4c199006a00b4312954904ee230432e94350a92163c9b585fd02051976022802d0332111c312954904ee230480b8035034221e413587110bf617b45e94625888e3282241c0512b29111e22383b1006a120c01645cd8c8209342f191d289070b848064447805a4f7c01a8d78876735844604199806a00b4022860103321b4c082927904f641944604199805a00d41d980450c7623042f18199088e120c247c0e71941120e30086ab24f2525a223c3b3216e23021d9c60104f620820ccc02d006a011431d83ad0c0221fc1428f6c827b47b40ba40a9827a371a04bced51c1a3b4c0548d5c806b00d404b802c806b) (q (ReplayFast.packedGroup 6 0x3e4409282ef028a51848e595970476068c112907d058237346bb82471b7d0b06a308b4910be3e2c69e89d71a2d0afe8758fb90f560d8c054832d05820afc1d6832d06020ea21d6c57b0b3a0c3e18786748753279c5a4439d8e8e202a1b1c2c11f723e441c4430f89c228d2162cfb129490b067dc857b01521eac2c582c102b63c24296853706c60cb45a482c5061e0e74654430fa11a062caab83a918a20c3c5e295c30cfe3b02187d063061d0ea61968b49073b195473d436385823ee40548c092aae4bc473941298252499462942c5a14642d47a942c185823ee405487ab05890c4627d8fe4858b15ec2ce832d169205842bd858b058a3ff426a867518e6347c0c489e6861f0afc52c42c5857e28d2160cfb901520b02094c3c502510b0655d8be918120d4c73942bf9a9603dc6cd42bba4864772094d267159d02a615d90ad025215ec05487ab0f4230fc2ce8c171ffa126c26a8c23185a15d4329842d07c605d446a42bb81fe04a43d082b1a5622912143d0f121020cb45be830128c219d4943823b27d509ae41a88a3281909565c781f981722dfa0c4c30b091504a605487ab0f120c7c094832d031242347fe84d5093609ac13880ff1f2206740fc9223116609544518203183109c65a786e1169909ae7fe874116aa307c8d888a11f8a488c7c88be284cb2a5c3708a98831303fc7c8818884ab19f40bf939a840b19f425792b28407194c99a4201830e2cfa0c4c129065a058405487ab0af60c7c0c4859d261a505c24d8175035207fc91188b3031e20d45478abf21aa0ac20ffc18f156d06a651b8a31147228f429e9223077e436c45941898f12059c0ba81a9151e2adc4f88ac10caa0d04800412981fe0624054831f211a3e440948ffd09aa06640ce81f9244622e43ef937329e507e65ed86e117b904a60548f9102ea06243c4831f0ece0e441c48ad30252505c0e38ab9156e07e455f41c7838e063c5188a3903f3488c7d891c2838f063c51941298e8206a44f88ac1033a2adc442870d157a04a407680f11a6906a60e386e1031e06a44428a38838f063c51d41a9831e28dc5188a3d07c613e429e88ac833b2b043708abe83332fbc3708bec831302a43d5908d1f222f8c0ba80ff0307488c4598741158e2fd40b38c3102b23ff426a8c1f1faa30a20bad30f024e44f20b3d401158d04f60cf823a815342342bd94cd0f561e2405481331c7643ac84090f1024a047c39994f7194e04f467289e922e202f48868acd176a29ea09ed4cd0af64204a7b8e3b023e0494099882521e243ac0ad8f91211a126c09e816721fe4c2c98381a1033e24245668d4082cf02c419982d307220c7c1cf88132a32059c1c39287065a290ca308bb51a7a19fc5834167a21a036c4e5413d9c76047c092813321e242344f09171017a44346678a7717a21a145da40a98f5653343c48c3d18823e44846849b063e04f40b0832d16ae02a416981530232049c56480fd1ffa42b426a816718b6315c62a8c6d18b102a60c1908d093615ec0ba839f1ffa42b426a90890151060e1a0834715a102a640a80a90cfa32f46569075199505d6846817513ee2b441a0839f102620547e28a17106a3f0c57885430a8e131c9ec8aee82eb42342bd8347073e204c40a8fc502ea1c342f2818f14da505c2668a6714be422483a8a3c827b3e44564813d01f905d60c78a4a827b42347fe90ad09aa04f40b3cc2b184254c460a413d988e316462b8bc318a903f60c78a4281cf12bca8c40a99026206441c8fc511224ccc65e8cab18ae0f8c0c440978cae025a053c5292121025e78788952611024625d86570b31019e07e8d5301f634c202dc5751835011e2b99194808b03e46bb40278122009a021c0431b2a03cc6ba404381d603e46e2402d93f2282433f8a0c80533a34011c02d0046015c0148043250e49d48244043805a008c014804504f20eca014c02d0046011c02181ff00ae00a40534043808e18ac014802d137e016c0fc82e5015200b401182990dd2015c0ee86030c0a16dc2d486b30342011446085cf0d6e437492884c9099e08d466180431e9205c2021c0671182026404b817509f61b549a080428153011401680230052011c315805b03f20b9414c86e900ae07742db85b30b5226fc35981a109c613a433b88c1046a173c66180a923da4fe2054c067027a025a053cf0d0899016e023862b00b626fc596839d22122cca032c68f1459016e022802d0046011c3158c8b0052015c0d0805b0dd248bc27180650cee16cc78681dc80cb18ac22f405b805a008c0538044808f00a4016802300b607ec0ff83b11942011c38890fd29b61924460405b805200b40118057008a016c17582e5053207742d486031942512495f405b80b60ec4596806480b70114014802301523e4c02d8f811e662302054c3b1005a07f402d88df008a00b401181a1014e364c4f1826a814f453c085405b87623282014c023005a09e4053802d004609e4102802d00460a1c14195490052016c5968393166500a601680290045016e016802304f2016c053c1fb1181016e016802305060a1caa48029019a01a402b81a1014e016c1098ca10dd2138c2748cc31e9a0e4c74091ed1931029e016802304f2081202dc1c704f239f4460402985060eb2011c02d0052008c02d805124ea412493b405b805a008c01481ff0406) (ReplayFast.packedGroup 6 0x49c08f848f085e060c198812702da052401b80e307661d9c1c58069099201cc22a847b297611a421b93971f7e067c12b447b824e1c9c7e38fbf086e11ea22ac07302da01a422a824f0cca02847df85c30ea61436687856889930ecc3b386ad0716132412891a11e81060e0c18be2891f1c5491093b707f249821e2c88500d215ec013817302be05741e2930f113e1cb439791331f8e24f21e2c0ff0f561ebc3b3830b00d20a2c1e28fa90af605cc2b28561110a009c2c5848f029a418402794bb08d20944264807f213a501c47044c981c60ecc3b386ad071649dc016cd9f1b923a547398e031c4a03b40f0802c891f038c1d987670d5a0e2c394873305de120c44d808b007212366cf8dc91d2a380c7488e2501da079401643c58f5e0cc2145c8850f5e42342bd80270b160cc422680370292050c0b68127023e0b145698389078a4964093814900d24b5c7df805105160a4c10f86a70b5216d438985f523790f1644280690b16495400c821d013611eca5d84690cda343c034858b24c20f1223dc52b0e261c3c2b491d527464ae2162c143029200dc034871529920b1423d848b24b2007a245c0510baa226a23dc03724aa2de4141809b149e175422fc5690dee4e82226c88500d215ec3d780270b163ea40b983890ac2057c0ae925525ae1134987889f127a1c849f7444d8af605cc2b2888500d2009c96b844d08d200ec1ee909d0b5216ac02886a705251136127866525320a42185c0690f5e1d9c3d580ff211a15ec2c58161065a113422f86ad01c611ec23a81cd071a122c1858166839b009c0a18149211a0584844832d110a15ec2c587152976073417f8303059a4b9c948855d091a11a20e6d4c90e2a058444292212b4a0b3c0e6830524c256747df448b8402563c74a447b8ece4b3a22fd08d02c20cb4034857b004e162c0c3847508f60c04181845f091512367ca8455294e36f42b4448b891608ea22fc037033e3bfc22f80732b41122e22a8b970ad233f4675823919e911ee3d5844d065a061c0138885039e03fc84681610682059c23a857b0b160c2e2388d0f08aa2e5c2b4830b13a511d60b0857b02e511c632a8e9288bf19149be846886830d1c1a08ab6839f1c5409b8fa905ce00dc0e7444d81fe10ba223c1330a02047c29c87291f5910be07e8ac887670d1c95043a98b0a2112143c74123620a1a162cf1d2b490816951823a8153056497e40279f7202a43d58c05076608143c480a91f721e843d5802705a60b1215fcc9d0e820afa162c57b0b3a135424d90ad063e51cc8758153058a046419683a9169231cc5fe8c0117f60c462ba91970ebe21242a388a70ec10b162bd859d09aa126c4bb90ad063e3e44a39815302a204a408c816d024a0ea479a82bf058a2b7c5708add264e3bea162cf35057e15cc27c812d058a1d8445080e510123f1418881592272060417e845f085602c410a89ad014243921d9cffd04090ea66548c9b190a325491a8c8c862331ac63192f91f56319215fcc9d18360afc6484205840a009c16990ea850f52942b98c1a840b1e841028fb9004e02a414342c58ca62ff2102cfb9015228d47dc87ab0152081433a8b4918e6356215fc67d1442080a102cfb9004e02a43d0820505a643ac143ca35065a0b4c89683a8840b3ee405487ab180a3ee43c487ab01521e842bd859d0936505c2c58c09180e28d45a486550662058418f820506223562102c7410caa0f0c959888b111a20e47e288a30ed2529429085410ae611d464840c997fe1d04102888b1f8a039c9bc80b5159d009e3d08fb90f56009c0548c04804f009c14387ab1f7202a47fe930701d215ec2ce8103019205d435682bf065a2d2433a83b31d5d0afe08180c921023e441c34287804e0b141b982bf02b615ec0b987ab1f72167439987290152162c84090f11f4204cc1778303194e10bc1438539282a05d468c42c5857e009c0ad857b02e61ccc7dc80a90b160e541624351ab2e2eda162d08121e23e441778125023e0e1c8868283033e34f448142c186a60d44554429990e608c423485ab222908964f98a5b14b2292451e90190ae60b120bacbbf2185009e15f82e705820cb411a87ab1f7215ec2ce8225057e1ccc0548a3509aa3ff40ba938b049e09440818027161e514469e402782520e241078c0905320f0c6b58db31dd638540138e6082eb3ee43d5878901520894160832d146a3ff42bd859d09aa25dc85682bf0e660bbc0ba8b0f02520e2408180b1088e067c22680bf018a3efc0b9814b02aa04b4749932703021f8445d845f1952194c647445f88be412c80c8a9e88bf31346258c4325fa313a226c1290712570c7a0444784ae1116ada8d3c878b17fc146430f813209e492742c18f5602a47dc82250af6167418787ab01523ee4112857b0b3a2d241d982bf0e660cc40b0817305de518416043c38cfa2ffa1d9cc730caa138452c42259f72089419682bf01520b9c1d443ad950a49ac59243a9871204a41b1411798022fa45eb8bfb17fe14f40ac811686c7367c07b8d4e85832c3c7548d5703e23822112c0a91f720afc3d587330e5215ec2c5822525520cc40b08173274e3e441779597161e34f4a288cef2a7d08962bd859d169203a41128d5918e6195444284c719522b9464a8c8505de038c3568de10c162cba112c3310af605840b98b490b16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c40448eff016b345c0b3407f9ffa1e843d580130af61ebc013819902fa01fc44f8885211a4c3c6d681272112131c39783b702be05840ae9133029a0cc449e812d089a26944c18995133a4334499407f833205f4009857b0f5e009c84684d9098e01fc19880b502da047c0648c09022e28d2064c1430292131c26c858b091e0b141c540b58f5e01fc19880130f56066484684c7180a05f47d4844d02520e2405b86ad01c605d46ee407f863e1e243d780130f5606646028027065a2d240648c09211a131c05a807e81934234263806909b206640be87ab004e3ea40e780e3039902d632a817d0192089203fd08d098e01a426c849b0af6017c52c89a91936321464a853d016a19f41f1940f01ce182c415888b165e101c364807f00e60ef4327909d226a3efa0ccc7af0026025e07f8aba80b715cc02d40138af6009c3c4831f00261eac04b90ad0f4225dc2ce8ffd093613540cc80792662071c0ff81191846194c60b8311186907fe4b69310838f42b403c933112ee017c65a89e519b6331c66893110ae60efc29e81190a12211ca29419992ee42b402f8199196e27a46649311010604640938b3d19ba182c7db41b1a6522c249da400ba0da002c2b28005135d06663d08ce4812f1e8404b4189826e53247d482e71e360f120c1d0f1210213c406980db29920e1a07ed0f1009a04cc840815b070e3ea417383c481a704cc278909f22823efa04bc0ff0562004e009802700f21d9c3d5897701a61e2418f809701fa060c8568ffd00f24cc484684d50936020c02f819903621b843298c0d12ae30940c483108363306c5898c0b1832182c29e87fe83071d048568ffd2662423426a81831f5204645638c3118262fd460f8c2909f215cc8cb8159075103f68568ffd00f24cc484684d50ece25dc02f80fd03622fdc6198c21015230aa0d8d0ad1ffa01e4998808300be2bcc47b91eb0313046498840fd98f22bec6628ccf196633643a381590a7a0efc7ea882c812f1eac009908d09aa009c7fe808301a615ec18f8161065a05cc33a8eff029206c404b80fd068e09c411d830108e103f618f8265047603f418082b2812f009c0098083065a3bfc3d58ffd0cea058484684d501a642b42bd87890b162d5c04b823b068e0c0468781888363009c009908d0af605840b98119065a42b47fe80792662126c3d58789063e06c46188c1316aa307c32c831083631eac61e4167831208ea04bcae915e22bbc04b8afa81fb195432c8aec801741b42b29077001626ba069c027002600ce846810121e100b63a382fc8027009c009807301fe1eac0b3858b0f5e15ec3b38033261a067407e8127030605b41ca941706620e24569908d005a067c125825123423efc99587bf1e8100b63b3816701fe162c01387af0af61eac019930d033a2b4c1c480fd0292343c009807302da0e54a0b8143066242340168539090e11fc2b493a31eaa367c7498e030f523722016c7270e263f1ca898fbf01a608749954013804e15ec019930d01fa49ec0298037211a2de4a9e80ff0f56059c2c587af0ece06740938183282e05b4198838915a600b429587270e1e004c436875304a215a421e8f40805b343c44d4013804e15ec019930d01fa49ec0298013006e42345bc95a32a7a03fc3d581670b161ebc3b3819d024e05b41ca9417109e0524198838915a614ac39387210e261c3c43687530b8e15a42f5843d049e4a4c01640fd863e1e2407f87ab02ce162c01387af0af61d9c019930d033a505c95d818303fe0534027853520c20e24198817302ba057c2b2908d1bea0a1c03f81b101fa4e2c14580dd2a262a9424c41b18af6067c8d081b1213a145439c40fd81fa095c99e81c711c50a2e9c2824f294e1ce4707928f277d03f607e9314850f10bc3b38ad3038e2ae455b8fa714fd060e8468183187907fe013858b0af603fc3d587af0ece00cc9868167033a0e240b985610e520bbc9f78039211a051c29c8485090e120c3998ad3052612320d4c2471c05067638a813729923ea4173848b087605b493d8a4f07f2117a0b3c57b00664c34a0b87af0ece1eac07f8789063e05841969089033a0a2c1c68187085e059c32a828711423f1491181ff03510a2e07f87ab065a00cca0b8161033a009c23a81430cea0d0484687670af6162c1458201030e059c33f8e951a1e2e7432185390e261aa2145c42f08e2059a0cec02701fe1eac3b38033065a11d40a18149282e19d42bd930d02c242342c5871529924b440ce82ff06020c0c16680511b0e3efc21d823b265615a410087bf02ce19fc68c419d804e15ec98681cf29921c540a18149065a05842c592212b4a0b3c182830700e6361c11d843b25be1432019c7af0f5603fc84680270b160c7c034828b09e2022403a841b083e10546d6830b006605240a1816d06620f142178183038e06721e2c71529921ce429c8fbf29ca3d6c2ae85d50b5248840ec8cd324d900ce185908d004e1eac14584f1083636b420a841f00ea02041fb80690f5e1d9c07f858b1f522b4c1c4803320c21ce476f909c8067051c394872f0a72349c1fc8cf31a42347437780328617423401387ab051613c404483f701fe15ec2c58161065a19d40de8eff08ea052411d8301060a062491083411a1d0a2e3d787670f5603fc846857b004e162c442830b05160e2c1e281490286) (ReplayFast.packedGroup 6 0xbb41948359147e15f461b90f9116622dc45c883511221f7c60e8bf30aea12ec32994f3016203b4227842b04c6309c82a95348b33166447985ee8b3316042f789c925c1141e21883570bd6141c51f8bad0b3e0cbc17692af186e43e445b88910cfe54d460e45078bd60cbc17695c1253910c62f58c3b06af03fc2f684310bd60cbc1768aff13ee4bd457d850709860d5c56c88b910d64adc2f28af286af1c3417691b72b820ca45798599156614ec33f8357234517b619782ed25ea030c2f6843113e21d04386878d0ade0cbc17683a7066643e445c886b11c2238c56384c324564adc55e8ac30a923dfa2f7c32f0b02462c84b933902e231dc2b0855b0aca519c7fc84e48bdb10c42f580c315951736197885089cb0bb42c28fbf11365722218c547065e0bb497a84e50bd615f40c8832f05da29342e684310a7628f46d68f7f28060edc46285488b9b15bc1978581231605c42b28119024e28f429d8a450e1a1d0487c88af1166126c308916889cb17340c885ec888f18bc2728447011243cc8ed45ed865e17b47ee4431886229022f6c5eb0f5a290c0be832f05da4a748db95c1147a14ec5128a4106aa1e24218c56f148a10c451c45eb85da0cbc8ce45e5865e56122eac5b50c361c4c8de45d1a27e1cea2e7c0731ce9173617683288b871cf40f48b3103dd167e2cf835706b22ac22cfcbcf15f1065e0cb8c36890f121c39e8737234243ba2ccc56d0ad6306a2c2c32f29e91526093917f0a9115f63f2878b0f2e30ea2a6c58109ba54da2a4d3131e35151e0c88a42853b3e248dd829c8a1b12e428645439d760bdc73142699c4a218494492871c963a541348dc88a83075c67b939d0b521c4c5e545239ab6548470544c988b6097206ed51701b9005e8a894aa800f006c0078007002e132228ec355121914664d9897a899351749bb414f80d2033426440099eb63cfc004814e829b19ac27192d9025a5084a208f590299145646c941a8a2304dc87a400980220022286c4c315d9141e2458aff0f222bea273cac90f1a3ebc56544cd9f5e5262264c5af0f8d123e78c916c891b1eb48b386291085122e3cb878d15f9121ea2d8b3102a5121637f8650890716dc2de86a91fbd018603091e488ff12c491940cb8196220a23dd04d242d11d64a98a44878b25ac4b441638d6a3a92065c1330b22058c8438185053e032c2da86f5078911ce8b0810288e30404680445f8e8e196a22ac71320dd114e8a3862b2a26179c7a78df7000a077495e444d94662914520915d144902a60548519108104fe1bd813e85771a1428e41cb839609ec92d413f827e0aec3da41758d6605d219dc793067511263c88950888f0bbc788405b893a016a21ec2e7244110be3879404882b14c44c4440b8b6615f20b5c6152351006600c816a880b0b843eb433b86763e9a1e2c50122750b8e1718f1c87871e6438d43b58e2634aa1d4c36d0f090e560ef907085d30ba472e40db81b601a488642278ea2089a1a0d1ad2722091218ac79722f1008e3c48022862312f4805922b10ce1c24290882f08150c2e6c88ceb06290c1e6f787ad071e4d7a181c66b09c62682180d1a522ae51640668699010621cc7b8828e84cb14f413242c58a7a0d4c3a0857304c90b0626b937a84cb04bc38684f90b0e099484a42bf83da4a347f142b3846a2e849c082b19c164b8c6d442af900e1f02145c4e30dce1ba430a8660850f0a24372427186760b02132c12f09f2056429e83e310a615343ed847329e50946a188c48849f1c4439d9127265e1ee487e4225a55a2a4a101c53b18fd07fe3f9823a839f1e5c0cc41178f2e045a0e6c4bd0c16071e1da8404833b1e7c90c845283334adc6a192b2831312ac34088a8816b056405a41838caa393a0b3c581059242120a6c4e704ad04b62718b94825313e42b98854822f15bc62484ab25c903f632c85750ec5034e3cb80d281470d2c0ac80b301464d32073c8ab097e464a069c56f1d863122064c217243a391c0f08e1c816b0d3c9a640a98aea2162051d05b29e501fe6d4807f1d61016e1df857100b5020624d8fb68027004c7de407f88923a7a02dc3e3110d00ce216849d0a0d009e56981288027162c18f8789004e1ebc2bd801300fe020485694cd211a020c03c8033093613ac26a93310146301405a80a900b60afc27c80c9191e325c99f8c6a819302a415f80b501a63ea408c8bfd0ca6080c18888a102fe31f2054cca90152323205acadf15ce2b745708ae310662b92051c161065a2d2433a8eff18e602d2040c7a100fe5744846807f002615ec3d780270f12162c18f80a30f56020427880c9033a3024069cbfd180e2aec602820311423f1480c8bd6819313c40ad90d9072a060a040c7ab0146423403f80130af61ebc01387890b160c7c044808100ea4c3420f841500d20324198818918122ff409480a91e6a301410183c3055d02a66348ca5193632540548ae4819301a48788447066203f488689ad119a26944d4899d04c62662051c027211a01fc6fa849b002615ec3d78789063e0cb45a487ab18e6032426680d301462ff40738a3d14a208948b1831081cf0cb45a48c7317fa19d49cc40a3969231cc33a8a591936321464683bf014636da069c32d0cea420486c94f7060204f406940c980261ebc1968b4900fe1eac639867502c242342bd80270b16)) (q (ReplayFast.packedGroup 6 0x35cc4858b43010e22bc83984b716d506f63a0818b0e1a02f429d856b056e130c0c885970a9a2a4c4318b4302b63f148df937916d9062e38686b300c202f429d856b056e0d348ef84c3096e12ac5088b4d169e2d2c26288771ffe4162030c0bd0ad60adc0de900b10c63f141128061168e412c5a24061844a0eac05e856b056e06f480588631f8a0cac5ab836120f22c040c59019260a01820c5c0bd044a0eac509818b03222a420c5c1bd017a15ac15b900b10c63f141128b5706fa12fc1b08161031646fc058844916bd0df6982837c897f0adc5a09019260a2a321b0c2b706660d841af90f906fa2d02112d56d1fae0894547406193de02f42b582b7201621a44488867105e12f435983f70a76164c30580611de20ef41df864f152e1604a454225837a02f42b582b72016218c1d58fd7044a12f41fb853b097e06449a48a0f0e120d9417682e32b4912fe95680bc844b3f1405e82b722ba08921d5c0bd0ad60adc0de900b10c63f145ab83ab1fae0b8480784bf167e22c48ae8a92897f02f42b581bd16ae0eac170900f1fae1d0415b900b10ca228c4318fc5252e0c7c3b0864f168e2a3c8f98bc910ee2d3a1d5cb57017a15ac15b81bd2016218c7e280ff168a4064547437d856e22c479c8a90857f0adc58081d502d23d2c2e141bd96aa1d9c0de817d05da0afc183c85106560c1a15fcb5506fa2d5c3a081bd07ee02f429d856b0a0613e42c982b7136a234c15f82a706b21c344568301115e0f8c48e800b0fed0afe15b87ad13aa3cbc7328f77057e2c021bec1bd04032e4c05e41bd837a03fc1fb8503017a0adc4f788db11ba002c54b84b10c261bec3d6904480171604271942919c201b47df800a837b02f429d856b056e12fc2cb88631f8a03fc0c38a910e1a412c549832b0f5a0bb41d58b57066615320c3c2df1bde0cac1ae92e8817b2d4cac680bd0bda2d4c5ab9561030e3ff484681bd0936135410083470e820adcac7876d116e20fc448837d170a446c5c6437d856e3e1441186c8830f2d4c0c3908c84ab1a8c862418789362d4c05e85ed2ac22d5c15b81bd06fa287c0c38b3f0cfe112c45b883f11223e1450d86c9098e262a05ec5eb16a615ec00985ef0bd6288c2f58b532ac22e6c0c38b3f211a24ac4968b571ffa02f426a8b8904aa2a822f7cfd1154117b607f8a8e8bd753345a945e586d2040a2e6c13705be3c522c2c711296515362b793548a33004cac2450da00e3e42283d555224e18847df44e5899639a225ac1a32311122e38f85b5059e0b3417f93a0890753f4759416382c63a8475486b91d55058e0b186c10d7a3aba0b1c1631d4510d621a846685c70d94171432f826e2e64197447b84923ac2226d2a90bae423a223c6552959105e181918a802f173400b432f826e3dec1634017865e005a1b3c715026e0d9c7ba900282d307b493b8fe28167180446792790205005e07f8017016631dc9b194f5023e05a41b4844c82d302cc176920d18ee4d8c4da8fbf26721544a7a8f1b23160e9c1d887a31f720e3c38a813711ae4c5c20b9161020d005e05993470afe154ca1f82ed11a631dc1d887a326c63ee4a7a89b5023e483400b8fbf02d2545c060844709d9115691e825c889b02cc17683a704e60ca4081441785da13b42c692172b023b3c9eb4369819a449200bcc770906042c00f80830442005a0b4c97b003e05a42f6432998ee52ac10e827d04fe405c80e4263a5d615320d8c3b71fd201a206ec8e503ad02ce7dc826301ba02cc1318fd703622bdc7eb88f9065e0bb490a8fa90bfa4a5c579811915de55b4850841715d106c6176832f25ea02cc1318fd7065e06c41948af50f160da457c4329865e098c0d880b31fae0da424541b18166098c7eb832f05da06c44fa8af50dd617f43d1929715d62be4558956d0bca2b5a0d8c263065e0bb494b850704c63f5c28c80b3065217fc2868715065e0bb42c28137299248547d48f912ada046408f83a71596105c27b81b10b9e3efc99c854f0aa214e422a844d158d11565568aab155d113633f8da11d4a03b47ab8dca8363098c19782ed2a7a06c4ac08ecf1cb1105e7d494c9026e1c548c195551f7e4ce42a78551082e11ea194c263065e0bb42fe8369252e55b422640b384c602cc06ec7890dd502ce131832f05da4a5c19782ed25ea13941948a7304c617f466080b3195e12d427b8caf19820cbc90a93b32baa3352059c32909ca2f34197826306d2338c53980b313b627748bd8cdf0cfe098c8bd832f06d23f5c17681371f52460caaa8fbf01ba4ce47f68dcf19e233bc22a8f9c8653098c19782ed252e0ca22f2d15d0cfe3ada194c4e50bde17942f585ff17e60cbc17692f5175a30dc8ae88b711220ca22ffc2630bfb1c541978fa91f2222748c545ef89ca098c1978369187517b611080a08bd728fc272c1910a0e098c19782ed252e098ca64832f05da179497a84e5089b485451e853b148a29042268a3922aa22e2272c32f02e2462c2ad85610b024ce41318fd705da4bd428c871509c91796ab682628b3f1c5409b92151f221666167857d876a49e2283c263065e0da617683690f460eaa227c1911871098e7dc82628863320c8cb426381fe098c5f08263156e06445184357896e4ada131c35704c630e2194cc1d138e30da131c0ff065e0bb497a83570bd610c42838599158a) (q (ReplayFast.packedGroup 6 0x310460a845f187901fe0068b1d06562fdc4b480ff1592005c0309215261e15fc0938c932b8a2f9473b889f06960e843988103088a274a034ca4301fe2b24009844e803b003480d8083023e0494a3b401b94ca0c5200ac2051d1900361d5894d001a10841dc837c801b044c034858d25a2003449883ab057e16f42db86a925860e3400a8449068a40140c988f4802b0ee44b1400d8b8a044c0a7800d075606c41dc82bf00d216341db85bd0b8216bc00a866f0f6632843a990fb1f3e1c1c03f88cb183500562e28113029e00341d581b107720afc2de85af065a19bc262400d801a044c15f81b1218100360898069002a131c006401582260cdc0d883b9057e27644e0865313b9003619b84bf0326134c1dd8113045e05c408c825d0362003400e801b002a4cc41cc9423209e23bc85088f089a7044c034897d11d912fe1d5811303620afc4d3899b0ca626aa19bc3bb022605c408c83ab00d212fc19b8997098f134496943378772044c0d883ab133625fc2db85c50b8216bc2de82bf134e40fc4d1900b214221944cf88a3066d0eee117817104ba16bc17793aa866f0eec4d5422f8756044c0d883b9057e16f42e2801b066e08bc0a784c592521ecc6508eb0866f018400685af066d12fe74383971cf50e661d5811303620ee415f83b70b7a17042e285b70b5e40fc01189a7138626e44e8839918e10eae15f8113036216f42d780170ce6003400e85c5003600541d5822f25460da4469832b1b1a040a237c4011d390ee615f811300d213544bb87a10b450afe03484d3057e0ee4034811328b22564961846f060e268a237c46f057e0ee4034811328b224c44ac92c309ae16341db81b125a236b4183838d12e6266c96284b11dc20d54475446f857e0ee4034811328b2256496192db060e265a15fc113077201a4a2c895925864b6c15f89b7032623b215fc3b900d2044ca2c895925860afc4ef8449832623ea15fc391077201a4089945912620d1415f8449077201a4a2c8959258606c497d444987220ee4034811328b224c41a282bf0f2a14fc917867b12b24b0c2c6897f0962064c8d1870d25a2239a1fdc53f24090afe2c383b900d2044ca2c8931245e19ec4ac92c309ae16341db801d003616dc00a88f325a236b40d8844912f20afc0ee838d139e2704097877109f20efc29e88b91c663b8441881bf07f624146b244498e82277221cc3fd1ad10eee034858d076e0eec8fc86fb0eb61cfc3a289bd02c225121d5c01700c200342d78f4f04750cde7a78d84840b523c6d441138b5e0cdc00b800d1e9e0edc6d682ed00d216342de85c1002a1c1c4e68439040a174481b81131fce0eac9664205802e018400685bd003a006c2d780150f5a19c412c832b040910e62d785c1076e36b438389cd002e00347a782ed00d216342de815302a243bc81b87390f5a3f9c1d5c25906561d4c87d433781fe0cda1cdc01321ad096612280608483090412c806086fb238c0c9896286c30e6c0114337918e25340c788e2857f25e438689de84b7096c6c2806081a303445538bbd068e2eea068c0d106864a12068cadb068a2b5205ec339066e2ad2030c06116b203445a487a31f5e1c44488890f017a03fc17689cd25da240442590e7151e2dbc0c88a11241a539415f82e90c36225a15bc2e528d904260bd95c480c303445a4806116a202f46f3810903222a3a084c0d1169201845a891b7242a04243498a1101a22d240308b51024e36b415b901b16023cf44878201824e36b41db930f0afe44ac9f895c528063fac0bd83a507421cc46b6410980c22d440688b491bce2a3a068c9eb017901862f680611692064c05e406180c22d2c06888d7040203447eb8a8e81a304244318fc5168a034419582b716ae43e419992f682130adc05e92b701a2018408483ab06c20df21d5c2b7017a4adc29d920709560eaca1f8b7487570cac0b08503231628640c58b8086fb0cac05e853b0a060adc5bd8a1f287e062c5c2937f17190d860688225865621420c5d4f522d9042605e8191098612e4256930502c22a6446d8a9511ba2a7421c8a9681a303440c58b4502122d543868061017a14ec2b5850309f2160c15b8b4720960d3445c91df037a2a3c48583611695042603080bd0a7615ac15b81090b2e218c7e2904b044a2dc2084c061017a15ac27c8583056e126c0848b7b16e22e3482583e91166035c4088a9c81af1d1c38680d68213126c030850316ae08940848a8f12160d844088b7686c346bc31680871dee41cc8794109856e412c45c87df11661d0424d870d017a14ec2b584f90b26160c0978159115a53cc42a83e1016210aca1081091c8602143fb4225a3b22da2068c0bd01a228540c880ff1525034605e856b0a762d1438682b7069a477c0c580d1095a28420dec7df025e05640c0846f106103460688a1081af04bc0ac93ed1c85034605e819101a203fc54c40d1817a15ac29d870d056e0d348ef84b9032201841b08581044a06f478c8925124e2a7406b80d12a5d089654a8917122a08921b0c91912362a5c112d0d902664504a0441bd817a15ac29d870d056e0d348ef80f50322412c45b902b098a19ec98e918501fe2c046c58a8c83172d1403080bd0a7615ac15b870d03162da45ab8741037a28541128a9306b222bc24d907a844b01840c58b690e1a02f429d856b056e) (ReplayFast.packedGroup 6 0x2ae455f8ac92412210455e853b27e22b0a018c01700c247d4195823b042a0c7c0c8839900fe00c45f681590e8a312445088ab101221ac17e900b0696302c46b8bda8063005c030832b03220e6403f91f506fa08ec8f9831f006204748938345295a2faa08ec119024a049c08f8bf121422fac0429555042e040a018c00d002e018411d8215027a0e440ac87451892482442080a9114214ec404920d05fa0d2c16d88050fa200c418881271f7e30943108c0e806300c408e4399801a04f418f8a43147228cc9048841146e14ec51e857f024e15240b9437d802e47cc7044345802e018403f832b0026449c80d8b1116322c4c9048b0c866f3ebc0f3432d85da027c228832c83cf004c0f3432d802e47cc73d43119bd63602185c54f0ab605ca183c01704760182170cb972bb24df2035c06b05c20c1c25184ad197d0c1e221806b80d60c1c25584af14c50c1e0358a61098632e2170cccd118612e465d42a785d6528a09ec0c9027a252212bc25700c104f609e80ff054d0b7eae08060857f0d147fb844a854f064c47042658e9a207a100c57b0026422a09ec9610026068c0cf8c77235a0182064c5bf019216c400b8265002e01840d1813c81930afc47e80c90402005c1538060840325a4100801312c2005c03081a303420f143cb809f05c23ebc9dc893f12864c6449740c9857e23f44b482010026258400b80610346067c0d082df03da0f143cb809f1f5e4ee406442df802e01840d1819f034256fc1b2835d019324bc0648942857f0804009896112d215bc00b8061033e0684175820d0c1218ac317809f129e1e5c32a8782854f068c0cf8ba084cb1eb4338424f802e01842df81a3033e16c46c287b10ce1080600b80610346067c8d641e7a932065c61c409f83ce00341008c3f013e30dc0098965049e30142bd908d1f7a1e240c78a411e62042426a8c13186230f4614853d09f20f8c4568be30a1a3ea2127c09f1f7230da100c09f299a30da0c5c5a923f502d699d8060813f027c60280ff03262b1a04fc4a5001a027c3c4801700c2259461e84cd293215bc5fa8b5b2a1a27344258745064a2f8c56386fb175e02d440688090fbe2284a79876301fa02e43278c1f10ee30a204fc4a5001a30f400b806112ca03fc563818b17ea027c618912b27e2307c9048c12813f003461e80ff158e062c5fa874502b2005c030896509f214ec04f8c1f241253a46098c2905da141a04fc00d002e018407f8ac70316027c61f89650b020bb43d189cd109606c48d582b2813f064c602800d03162fd41a9801700c2259461e84a505da48341278baf045e2c6c7e68201186213e429d826517c61c548968fa911ae54ac1b28511297604647df8c1302de274c9d0809f21423e542348c1e84cb15bc0c58bf506a6160c80c870d115a22cc45c91df07c2126c0de80d71851093e006818b17ea0d4c61e82ed094a005c030832502b2259412f8f45101e2f8c4ea8c1f242a44b47d488e90b3e16041d190068317093c60281911482133461e832b287e46dc60f8c311f5e0bb461f915f02e21d045d7811906b6558c8508c290316304a127c39103263012117c00d05de020c88285cf28ea040a10bc00d03461eda102c1ef16621ce20ead211048106b6006806d035906c6006920d02a606b67e98172829f467c89a8c1c82930c847d34113801a25a403f8c0701fe2b240898c3d032630e40098ffd211a3ef4a6690ad09aa04246108789188230546158c33068e19f491683e722c62f9209dc00d00260e6c0b881251e35044e03f8c0701fe2b24a2a8193187103761968060811b4fdc030407f85da005c03f8fcd003a2ec407f8ac902262f9458e808d241a07540df801700c2149c6f881690a3a090c1d18e22811b003409d801d176201fc58e811317ca06fc00b80611f9a25a407487891f7a30e4266949917ee163c4e692ed120226ec12780dd042e4834a728fbf02da05bc04690a3061637c40d68e2a82770034089807f002e018400e80ff1f9a25a409d878907620ebc195838f25da06740ff955c8277007403f8b1d0226005c7e687ad02d1044e00e80ff02264c6c18341139f52003403f8b1d11ae305461e860b0292409c00e8bb101fe2b244b48119024a3c6c1cd8c3902261e2409d9498822730cc60a90a1289a044c610414980da3e42089d111185501fe04181131f2201fa089c083002e406c03488810b5200740898f9103b9044e80d8017010601a402b827280ff020c00e8f9304e501a610894a904150076006801d2a562f944b4810901fe2b241d383b111a60ccc1b6878917ee310403487af187101a682588b9116a22cc3868747025e30cc27c858903ea14ec4578853093606f41f080d71855007600680ff00260cac61c8ac912d22fdc034801d00fe30cc0fa853b02262f9446b813705be0d9460a83af0f12212c9668f2f1f2214446208c3d00be3d6c3a383530621044e0068013187201a44b4801d00fe07d4619832b01fe2b2400b8113023e04948f48103020e0524042849b182a0ea45fb834b054e14ec62087470e1a22bc1329499060230aa089c0ff15920cac5fb834b054e004c61c806912d2007403f81f51866005c089836d0742310489387470e1a3054132922b18560c0461e4113801a03fc564832b17ee0d2c0098c3900d225a400e807f03ea0bb442591270792)))) (q (q (ReplayFast.packedGroup 6 0xbe0068035027a3efc092801700c200bc13980990476075c440402f801a00d409e800b0002476400990ff024a049c08f8183001e005c03094610476085c08384d7003b044c58c8b0d14fe2c5c5888b15162600cc904400b801a00d409e8fbf024e10dc00e91d90015007601a816f002604940938183001e005c030806310ee2dcc23487d507ba08ec2d5802f045a007458c8b0d162e027c58a853b022d00d6006815300da39dc01a8013049e427201ac00d02a601b48308e772036060c007801700c204f47e6901f02e200043d68def079201fc39b803503ee232413382b083070cac0f9817080630e9c1d8801703064df47838fcd048200c413941f386560ec408f94f5287e005c03087ad0cea48340f3c24504823f3410b827283af16a4041912d001a440c08f8083002e01a4139947723a106b62d89438830f005c9ad400f85da077c00b8fcd001d00c604c954c80573aa474282491b4500863bb89c4801f003c00b8061048a00ac0ef80172552008401881ef2ad2075a018c675255211342eb90730c61008600b802b0cea4aa400783a703be0d9490681db03de3f9c22685d70fe618c42df864102a20a3c4c381ac801f003400783a3027a077c00b8f77005600c4030943f22561604010823b10e6381c2348b73020601e491c83dd03de09dc343400f801a04f40ef80171eee00ac018806100c6061c0f7943f2256160411d887312aa11a45b9810300da01e480f83dd0286003c7859570830f00ac031813d03be005c7bb8031001a005c030943f2256160411d887308d22dcc3808125036100ae0c3802a801f16a42d58231001e076a0e1c83703a906b6098836880571eb49af8225005504364c981e10a4e08e470e402b801a077c17687ad090e483473281db03de18a430f8cfb027a214400b806100fe3904180803507ea381c081810700f21fbc36d8f1b0056149c1238e7b03c238aa015c01710e60bb46ff8cf51bfa06b4966802b265e379481b9523021a16943e786ed0ffa08641558df0835b00347df8f51028608a47fc914c83070e8c00b8061235a091432086dd1fb255320a0c25d04b100660068581003104e61fb863080f709c4a228ae680c70cac00b80631fce190401083a31f2a000403085810f9a01ec5cb816d1326274c72282a902720be467f8cfd214504e621e8bd480f7005c7ca8021000216043e680631fce19043f983a3027a004c0b9815b05c201ec5f98ab9032206c4519407b802e01844e9817302be05740ad8561061604f403d828d0522015c006817302a606b4948907680f7003409e82a3058e1d0c43e4063801a079c27d807b002e01840c1899300420e8c4e98f950002160419587cd1c8a0aa409e806321661e8c31e863f027255c42988141137a3d441ea8f1a8273003409e8bd517ce0d4c5cf8139156d018e04f81e700f6005c0308183132600841d189d31f2a00042c0832b0f9a391415481c300c6144c4528be517aa2f642b7825083cf01ec00b80610306264c01083a313a63e54000858106561f3472282a903864aa4a53809f03ce07cc452801700c2544c5f28bd517be14ec3d180d317ce28c41a98f6b156d07ce4528b0b251a07ba0f3c0171f2a529c87787388387060c00b802100f60e8c03089d303831e8c0ddc32b00262fcc61d8353069a2b147eb8be08307005c170407b8042005c7ca80010c8242cc3d18641002e160419587530e7214ac29783088043003403180171f2a0004030813d004242cca53863b0c7a19042058ba08043005c010806300c22e843208fe70e7900860318017000219149be8b97004210fc6f68eb51d3e147c7824063802e1e24645806303cd00d600b8061235a0e840fb83a304762e84009807b006a060c08586db072a099a0c1c00d002e018411d91ad00f600d41d081f70746322c5d0813d0306138ca10848d05120a2c217800a8307003402f801700c246b409e8013047619dc31f863b22ae0a3c94980b1017e04042468779030647e413384710b2a30446178c1d08ee309a0c1c00d0b7604f4a539341009100d61418103284200d4946407b801a005c03091ad07460e8411d8c8b027a18ac8a382a722b20834043807b050650849238677009216ec31f94a701424d0208ec08328821b6c109407f9bde466c03f811d0e2203fc1c7411d801a005c09381251bde1eb47328453027a01848b3873b0e6e4ad430f94e50e0e16ec116823b16ca3e640d5800b27de572203fc0171bde1eb40308fb320c24cbc1c7873b21fa06740ff4063801a4aa433885bf0c764662024c5bb0f8500be00b8273249a0ba2000c03108a2027c00082ed03ce0cdc0098789002e01841d7836d037601fc3cb8c2117624e945fb400188a200c400b809f23e619141c8811d074a0e8c73d8e931d3a00bc75480011b0e3bfc71581df0be20ab416c88030fce07040e18dcd04c209b472792431d5d00061c88d590002355a017cda5002e191474e802f1cf60e448d08f011e9635646ab8e2b03be01241568063055e0b5a08ec01723e63ac2000c1f30802000416e87c080ff30e490d81828063114400b8061047600c419b81e70f120bb438884972b1100c619682ed013e114400b8061047608541588013063e0cac07f8031183a30e45f98ac50aea05643a294330f46228461d8809271100c600b806101fe0cac09e831f0062) (ReplayFast.packedGroup 6 0x46c41538abe83130cc4084cab700262b1418f8017157603745648ab910b615bc3cd874502122afc2c082a715960cf4432886f114620748f387610df6193c987871114d2507c5608189013e114427191d90f3e1f542624189a61e2b0c0098ac5027a0c7c8c38a7f05de08bc39c8aa30c12062219ec013002e04f419e8ac30452547a19ec017157616040098ac515921e6c09e92b7093629a419e89a120ce119c8368ac1086e047c25581e72852027a19ec0171576004c5348ac515921e6c2b7839921be027c8058abc82d716043a28013158a15bc18f86111146479c3b086fb0c9e4c3c0b58ac2854f16040098ac50f3615bc18f92231f4a22cc45c86fb0c22228c435930f294a2b0c327816b8a764adc24d89a108ca51c40b94109802e2aec5648ab7087e042407e886326862b2a07ec013158a2afc2b6813d063e03f400b8abb01ba2b2455c879b0212219445191e723821bec04f87110f3e1cd413987370d2a05aa084c013158a005c55d8ac90f3604f423f8abd02124fc48ec8ac306ae027a084c013002e547a07ec109065603f2084cabf067a0424153433d956e027c3888013158a12dc55d879d089a163c18f8ac9066206540b089f10a4e14bc560917315460cf41cf881b211221ac95b8ac28a5f004c56284b70f3a0c7c2978aa3296619ec00d89350a36518c445452f867a1a041cf92711269149e0098ac5027a0b4c16a8a7f010642248818d83241a2b0c1178f51039e2a8c21d868115810a9e55d844d157e2adc3cf8a8b1c4e4b041998ac10cf62b2415382d5299e29fa153c013158a1e6c18f9029073e1bec4098e291072446c55e40fd95722b243a28001157e0c7c38889cd0df603f4455884d054e2b0c4d88abd05da459a153c7110f4e04f43828703054e060c1d091088a3f372c0758da08463191c118451d8bc63e6a28ac2ad08d1144e2f184168a230aa4981450d8c0e00ba283c6470d61140e1e48464863b004c3e98c3883eb07d45d18bfb18122f5c33c8bfe850f138c085942108ca21c491c86e5050e0a0418e833104ae3d64a3787d4870f08a42c081371f220b9c7d4902100da33840eb40d790a60f8406b423582b641fc87891d7070e03540eb40a7846a029a1a2c235068906ce11a81b2827f08d409f4417846a3dba0d6c2350359007611a801c80d308d403442e1846a0b82030c41700c10d0611a834086530ca40304337866e018222ac45500c113968e48060829b053403044c989920182239c47300c1001e0038060802f005c030419d846a0672181c30300c104b6096806089a708d49544299846a0a62235c23508d5133611a935a898f08d47ca44c59f6a0182156c2ad00c112fe11a8f52897308d47e444b5a12e0182257d0a700c1101611a8404895b08d46fb44a5846a56ba251c2351fcd125e11a8e06891b08d49c84477846a428a238c23520b1117e11a946088a708d47a54451a5b20182227c2351eb9113611a954e889708d4a764449a6d20182222d16100c1110e11a864a8863515c030442fa9220182210c235274d102e9a3806087eb08d499b43e7846a4a6a0e9c1d300c10f5611a9242879308d490843c5846a46aa1ddc23510bd0ee611a8880876f08d479e43ab8cca01821d4c2351e9d093612680608497092c030421f843e0182111c22300c1087610e8060836b08d40da41b7846a06da115c23504550e66335806086fb08d433b4231846a08c21b7c66d00c10d9e334806084a7094c0304331846a0cc210dc21b00c108861108060869b08647a142c9826e12a41738fa920420d9a053c58110ee132c21980a70c7a1fea053c58110ee132c1649059014d0c1e0a98171027a0004031858102e6159487080348353367c0d48e9285c7000400b858105da018c3d187af00160c1c1a688731f221734171846908ce106c9a8434d988a0644526422d85da002c00b92f70002018c2c0822d060e0d16a3088810c8a35f4313948a845b04f4093812529da08b443982510b5611a4233841b07b9075609e81d6838708d40e141b383660752084c659159100360068108866f003425a432d801a1392188c00d26cd0c2e00690b8861300349014301801a1452065c00d0195072e00681ca85f30034a1642e9801a28a216ec00d0fd10b6e006920a85b300341b7418d801a063216bc00d23310b1e006874e855f003432642ad801a4752154c00d1ff10a9e0068716852300345b7428f801a2d8a145c00d2b910a0e006911684e700344b34271801a3fc2136c00d1095099e006955c84c30034abb425d801a1a2a12cc00d26ad09460069486849f0034a854247801a185a122c00d2a4d08e60069008845300348954225801a439210cc00d2681084e006889283ff00348f641f7801a43fa0f9c00d20f9079e006901c83af00347df4183801a21d208ec00d2029045e0068ff2806b003478d4031801a3c82017c00d0b8d007e006801e803b05c49d3909a801f1844218400b85da003400b8035023e049409e800b241a3c6c8c580310cea005c0f38060801748340068035002604f487f81270306003c00b80611f7e002c00091d9005e10ec04d8273003900be0068035027a002c0008fbf02da43fc092811f0306003c00b802f05c2047408b8369020e028436e86db11921cf208bc01705c200049c0811700fe0eba08bc01700c20e8c3d38a7d13a5)) (q (ReplayFast.packedGroup 6 0x14ec27c874702b205f4009951f01ae2ffc0b594e881af15ac29d84f9181205f42c184d705822e8c1c5816917ae1c3406b916f02d72fe460340d78e1a04bc45980d7116905a61738fa91f224c5c08f832e829b15ac29d84f906a61d1c0ac85831ed21e440c884b72026218c51a91df17fe3f1442b870d22ba10ac5eb8ba3217a3ea44c68bfa812b02cc0008095180d039e3c884ab02fe20f204ac5810002034c0be813d00260cc4a8f8095013e0e64a10942906063d1c02681d702e50256069817d00260004084856b016601fc6048bf92a3e160429d84f906a61d1c2c186b3029a05a43d983bd059214245eb8119025e3f0438688ad20da22e42a683e10aca06f424d8e4317fd01fe00080d302fa04240598013063e01fc3c4879f013e301c2b780e7180213e429d884117fa1604a8f814d02d20ef42848095290105a6059831f0a7621045fe858109f21d142b78fe917fe12ac95b886310ca44e4451842b22021d820a6c7450ade02cc18f88450c22212489c8865114e10ac805876117f6193c5b940958dfa1bfc059831f0a7621045fe858109f21d142b78789128e056409e81190a0a3ea40d8906d220a2f5c399815d02be2c3c1a581e71a8e50ac5fd900b10c6219c0728809227220bca7982fd0c7202540e640e78ade02cc09e831f261e1bec8f388ab10d6402c9f88bfa80ff1c4400080b3027a01fc6038797013e039c60087050afe049c987870307ca4cb496040e7800201fc0598c070f2e027c198810901a605f409e80132a3e05348ec8bfd17f600cc5ff80a98d2a099c8fb407f81ce027c03f800101a604240598c07066205a49978a8b0e220564059831f265e1dfc14486a517fe06440548a3517fa040c836807900da51e20b4c0b3027a0c7c0b6811f024a049c600853b0322210451a8bfd06d20abc10e949281cf01fc09e86972962099c3a486e304e6529c093932e80ff01fc08480d3016600045d1834f02b205f409e8013063e547c60383310ade1d148ec814d17f62ff423f886310ca202445182fb01ce479a03fc7110002034c0be8109016604f4009831f013e547c1648385180e552454585550ace1d2c997959b2112047c60092250a761aac4208283091e44445fe400182d2000403f8109002e4ee40ce87ad26ca06920b4c00100fe05a43d6816b0566005a0b5c1690212034c00087ad00fe05f40b58def071d05ae00b840505463a5a0b4c00100fe1eb400b80d302123cbc0b4816b0312069c175862b075e12b437182852579069e00b844f08a63a5c1d0873c831305ac000807f0f5a0ac400b416b8212034c0008f2f02d201fc3d680170c9e05ac1e48189034e3a5c1d0827703d9069e3d68ba1002d05ae00b82eb05c205aa0c4c31f163e2c749c38e210ade4c820b5c7ad002e0bac315820d075e09dc5d0416986960d4c5f3407f80021eb400b80d3027a064403f800b08e90006069809f001600043cb8546800305ac00580010b02005c00982ed00c605a41a282b082d7002c0008581002e034c00983a3074a018c0b4822d068a06a409282e282d34b3409a8306821302cc5f480d301fb002c0c88a3281cf0a5437d8270816702cc0be80d28167064c05940d381fe02ce09e8013158a039c07e80d3026e02cc19881610e2a0b9c165816b0df64c3c561810913e212a490690211f223ea455e80790232075c850816882d7039c09b871501a602cc19882e70596058407e8013158a547c1738137027a0914254920d20423e447d48ac3157a01e40eb861302d32afc1c38b79292502ce06980132a3e039c173871501662b2c09b80d301fa2b240098ac5027a0c7c12290211f223ea45618abd2976046429d804721421bec55f9003160a1eca059cac901ba2ae43a280e7026e03f40098ac50ade04f418f810913e20914561853b0166027c4208abf067a219443388a3105e479c3b086fb0c9e0b9c7c88877114a408402f8ac10c12414455e40b3821227c40738137027a091438e94cf05ce0a3c3cf92d5016656ec166410981a62aec009931e80131c742c78137027a533c173828f0f3e4b54885868920063f2c6ea8009242d034e56480e700262b141958ab9002e48540058ac313e214ec0698def013d03f656480e700262b143cd878d1576439c56540e78212004c562813d01ce1e2407e8ac909ce1e5c3c6809f159601fea6793b925da0bb448089cd089e01fc14840fd80262b1455d879b1591039e0098ac5063e06240058ac913e215bc1958ab902d62b2c07e8169261e506437d8abd23ce14fc073416982d62b2c08481891592004c562800b13e20cac55c8ac30a76034c04f87a727724bb4a6782ed08a605a453f416b83120cac55c810915922adc3868e51213222cc45c88a310d64d740b58abe83132adc0098ac5027a2aeca8f818904524fc48448abf01fa2af40b0856d159614fc2588ab910b625720c4cabb0212004c5628ac30312027c0d38acb01fa2b241988161014e2b0425581cf0cf61a042c28aa2814f520c05341a7854e2b220c4c013158a2b0c2b58abb156e0c7c0c486fb034e2b2c7d28ac8834f062407e84e3288229fc55d8ab705aa03f437d8013158a2b0c2b58109063e0cc40b087110f3e4e0c83690cf1546046419981bf034e461a0c4cabb027a062456482a715961c443cf90cf05fe09c2153c109156e488c3a088b31146) (q (ReplayFast.packedGroup 6 0x28c5f9833902b202540168be114d230e43a2813d1026205407288091f8a228ca7982fb203202c414a8c3b284209c49808c1c8127004c000801b180603fc18f8ac501462fcc19c8159012a00b45f08a6918721d142c4895f027a461c4098815102e039440488a3105e53cc17d82fd2382024c14b8c1d0b0208a461784f90ae604a424286350ec210ac327846716e611a424d8c11077a182c29e81c6805b000400980ff158a006c601802d031e28fa016c02d013e000400982e70e2a04dc07f8ac50036300c0518bf30672025409e831f262e09148108f911f522c646178c1100be52ec08c853d0c16467c1cf8c1d102e0e1c7f4882f09364104613402d8002004c0518009005a30ea004c79f001100b604a831f0002004c00d8c0301fe2b140518bf306720e7c4098fc51012039440a82e702b2162409e87470ed600b45348525042a3ea4813920d0302075c0b68c2f187202c4050842b0251028e04a8001002603fc562801b18060c7c06e81611872028c09b82e7014e2eb41a1839f102620547e288a30166027ca4e8c3b031e1d0451f91b127c642248108c1d065a309a059c001002603fc562801b1806029c5d6834301460b9c61c80dd012a0c7c32a82bf205230ec37d837527f622949c98ebe814f000400980a3026e1c5417382cb0036300c06e80ff158a04f41b8829b014e0d1c61d83011afa264a053c0a306e20b9c73940a38026000400d8c031872025407f8ac5027a0c7c5f0833f0146029c04f93831876488c45d881d14d2461c1178b18814f028c000801301fe2b145f0801b18060cfc61c816101ba025409e831f0caa0e7c534881310323f14448901918761c448b994b3184e19ec95986c7093612842538609183a3044857906d010a047c7fa40a38002004c07f8ac517c204bc00d8c03067e30e40b080dd012a04f418f8bad031e28fc1cf90891026205461780e50fe23f144518573203230ec2c7874d0146027c32a87610a96060405c8c27014e4db40598b1909524414296813508763d42059c1df037e340c68b82c31c55028e3a68001002603fc562801b18060cfc36894cf1c4e19ec58c8c270172362a04ac001002603fc562801b1806028c04f831d299e2c6404a949d0e9a1b449c18be11c4e19ec5dc8bad025e309c8be80b904ea1fe43fa87df0f7a20040c0847d205d0256000801b0146027c18e87110f1203fc09e8009288e159c3a4829f030609c404a86970dc64224a534095800203fc00d87890146027c18e8009299e0e1404a4009a99e1c442c7813d0bb21b2c09b82e72092400c0048689048a375494040a38002004c00d8063a47e300a02dd11b00b620ec3ab934e8037006c0098001002e30e4051809f0caa02cc069956505a6018c75840d38166000400980ff158a0cac5f9834b03762d6c5f040b3802e004c00080a3013e30e432a83a3074a018c0e08e9281471eb417683af002600040518c3b037603fc562832b001637bc059838e8147000400980ff158a0cac5f9800b147e006c00b8c3926361e9c5f0834b01462eb41b68e968037006c06940958002004c5f08bf3175a0d248be826880370cac00580130002006c00b8c39032e2fcc51f8095175a028c6f78be0812b004c000801b187630e40cb81bb0f120254059c3a11e5e004c0008a3f17e639041d0800100262f840978159063e02cc016880d0fbe06040768d911b36366413b82ab1b1d02ce0598e650002004c5f08017042a08ec4c9921319160aac0848b19029a1b6c033928d021a37c20a6c0b329a60ad41ca81af21dd0426315911f024e1742059c017090e12b48778f3a812b1e249af401ba1ce00040098bf3002e30e409e8be1001628fc051826d1759000606980010166004c18f817d0656547c60380dd0ade006c6048bf90e820254084814d17ae0d647e088b31146529432786590caa2ff404f9425275e06a20a6c13d02c242240098fa9087a47f408f8125060a1ecc1b493248213025400081612112042438a82e71f2204dc98b8598821302cc6038c090e822fe400081612112300429d84f90ade037418f8bd71f8222b445983e11146529432786590caa2ff404f858128fe42c40fa40958166301c5fc800102c242242b780dd05fe02541b8871505ce3e4409b93170afa0b3204acc0718121d040be831f17ae0e347e088b31146529432786590caa2ff4143809e803702cc000817d0656004ca8f8c0701ba025400d83750211006e388816121123004af191310f3e19ec04f853b180e066400d84ab17fa029c5ff41098002037422680b3180e0584844856f063e0de45d18109013e19540a6816726da029c5ff84ab08f1059e00080dd0caa02cc0b09089180214ec18f81670d022ffc43b8bfd240e12dc432886904d622448b28c6e82cf195429d8199003634b42558bfd24c62ffa0a6c09f180e1954388858f180214ec33d8777244a11c400d8d2f02ce2ff2084c0b300020de45d18bd70f3e533c5878a1d1245025638887890f2e16549b08f812bc6536c04f8ba317ae0ccc33d8695299e04bc5ff8b0f0172362c3fc87df0f7a478a03fd3af08d10006059813d00260424069817d000201fc6048353012a30042bf951f024e4c3c11493f1211206c47d491050e06209c8168c0714ea1cbc3988b0f17f235b204ac00101660424069807f181202545fe814d013e) (ReplayFast.packedGroup 6 0x409e83711f223ea40b7807900da047c2aa825c836351540d441af801606a60308a3503070004428414f813212e20a4cc2b06462fba09bc0ff159102b62c980ac80c30184ab08127872202b607f951e811b058424a855302f1018600080ad02c2462c09e800d28aa03fc0308391024e04dc6178c1d187247649d9808d18220c9c9184137832604da046c161027a02342058125023e153c2a88555033a08840f3828b03ae3e440818f8b02fa0c5a09bc001015a05848c5813d001a515407f806115962b145618abf026e476455e41378f2a0fec850886302323f147d48ab724462b22093c00101fe018409e8083072208bc1778f91071a0e4a056c0ff00c2000409e80ad072208bc177810987160e4a056d561021202b4093819300c2000409e8b19187600346178c39029e05245f0813705ce3e447d4902102de04646088581183a4d7482b9196829f0424093819318720c8c09e8001001a30bc19c80ff00c20e4425791d902e230749d98c11024a047c1df8ec707160ca42394127821202b407f8061000204f45658a7f2ac200345628ac3024e12bc8ec8171157e263455e4127800204f40a48ab7026e0b9c7c8902102de2b2455e858124122afa056c06100021e242d08023064602b2084c0ff1572558405cc19317e5018603080b92ac230e205cc009299a0184a67879f0e2200041b080b92bc6536c9c1887f029a45f471640b9800253341b080ff0722547c03094cf16321e7c388813d288e2fcc2aa85670e920c8cacd816f03063fec708406181fe0182034c32706422fda030c0610b2629a2030c0ff0172000409e80690326018205cc001027a0e0c0c9810900c32afc05c8060821300042c9838306c2064c09e800d15861a5c8ec8abd0c261bec13940b9801a1604271826328ca049a034c593000204f40c9800d00362b0a02dc5670aaa00b600081768037163c0a6813d001603fc00d81a91576016c38880090f3e00b4a678bd70a822ffc5878355037e02e424f8e391c7e370c1c2826102121cd49ba806880b7002c0d4801b029a00040118c070f12002c07f8abb0ae213e409e87550e2200240168bd717fe02e4216814f17d2536c33d805b23b22fea0d4c01b0002064c1b080ff0b1e0534004879f299e2adc2a0892314fd006e089809f01fe002c29d843f029a000409e8797240e218c4328839001e06a455d8bfb239e2ffc00d84d1229641aa0d4c53b013e1e5c90388691122194c0008865001e12dc07f814d0d921b34340860903262af47b08ac0829b0534512800b174603fc55181a903262eb20d4c13d029a2894000800d175651547fe908d299a42b404f8ba709aa2ecc5d28bb117524bcc444414d835205345d641a99f722e8c63d818f154505360a680ff1746064c551414d829a03fc551414d8322002c51240af9c4e158c3cf869508c21244057814c8013527400441a78f1e0afa024c5ab0091052619a8148834b1e342a6419daa1e05fa0ccc0852855065e2358016831308ec12b417fa35a094a0bec2bd232105be03c806d02db00d40bb40cb84b207dc7d681331e120c2c15c817105fe032a0b3c48d0531053e2c487d8829b0b7416d40dd877e0372097c1e51a8904a612084212359049e8458ce106820edc28140a18aee42aa04dc04d042d01160228d53014234da022c09b0089045e246824c821b17240e24109a06643dc95540dd893a3bd2069c1eb1a9d02ce6918d25058502a61778738814f045c3c340a383be34f468a8ce7058502860778d30813703cc28f4045808a372a04ac12503ae226c145409388ba3c4a040c103229101a62e981011a79011e08e94b2805b1e7c054401b810a13441f48f610c42108c3998b828003004c000801b180603fc534802d05a60004009801b180604f4906806918be04dc38a912d204e3ea4810805f185e04640b781d7182252ec04080470c12187c2eb814f013d011e0008013005a0b4c906809300d202540ec801b1806317c8138c2f026e4084608853d187215cc7d481190e2a0c7c39c873b0df61e24023850b1876212496a837f114e027c21e875d1eb6195406e40818002004c01682d3241a024c034809503b2006c6018c5f204e30bc09b9021182214f47d481190e2a30e418f80810e721cec37d870729821e2402386f1087a30ec14293dc81030004009802d05a6006c601806918be44b403c8fa9023e04f49068093012a07641b481372042304408c9027185e017c30486312842041c0408c1c812b024c00980010036300c016806918be3ea408f82d3225a01e409b9021204e1c5407f813d059a0b3cadd82ff1eb64e8445285ad0c62002436f82f90715024e0008013005a006c601806918be3ea41699027026e0ed42454069805a0b4c882812700d216a42ea4069a20a024c041802d05a604f41179317241a077403440938026000400d8c03027a00b4169920d220a075c0b78125024e4c5c5f084a9026214dc1178bad010603fc56280dd1276040c5f98d7d01620a0c04d85d529e6309c12887dd0fc2045c41f88bb18760c74152402d8002004c07f8ac50036300c09e80a317e60ce40168a690662024c58c822f09520bbc882893b0b9e2eb41c28537024e35f412585d51caa077482e40938026000400d8c0301fe0c7c56280a317e60ce404a8093013e0e7c00080130036300c07f831f158a))))) (q (q (q (ReplayFast.packedGroup 6 0x15842ad8567094a04a20b3ce4d047a36820a5c58102ee422c0af8116827714a427f850c825f065457b411b8d6a369a084c08303ca02a206bd2691505034e0b08581058d033e2ed8f26816f00d40b940b382fa4482057c009013d028e0008240811b0ccca71848080bb094c9a281408037067c0d1825a80273ef484694cd0af6004c2c58f2d003604f428c80af05de0b9c39987290e5e046c059805d04020a74013838902ee05c49b8813b0ac2159c0af815d024a051489182af0a723dc47bc83f301ae02340b382ad08d23d6405b80a3165d02de09781cc811b004c0ce405d8af6004c845805d02be0e6a02ec13d011a02bc17380b3299a0e24013805d027a046c00d814b024a047c1578363146902ce05782e7027a006ca66857b00263e8409980cf0469017605782e7299a017453a839a80bb0e6c057813d1f7a1ca408d872f0e660b9c17794cd0af63cb404f8161004e04ec0ae815f02c2158409e8519299a004c2c58005026a14e41f8805d1ef202dc0598acb14fe2ae455b95ab067502ce059812f0c16384c7658eed1ece1d6477440b3963e2c2c58b8b0d058a2c52057d4cd0af63cb409e809f1f7a004c2c5908b02ee31ec0b8813b0ac2057c09a85cf2aaa483404a824f0e2a1c9c53a80270166034c08480af0c1627ec0c78a7e8213009c51a8b0f0c1636c40768dda81a72fec05bcb1117d6305c5ec8323067502ce60a8027180e02bc3058b1c815f004c76583971d79028e0ec8a0a8037006c2bd8f2d1f7a5334009809f18f602bc05980d3000a01cc02880a30e2a1c9c2f98b0f072a07bc7b289c51e82422c24040a3a99a15ec796813d015e02cc009816f01a601cc028807500a631ec051801b0b16226c2ae8cef016e12644e287b9040a2c3a069c13d027502be09e801b015d02ce63d801b299a004c1cd81610211028e2bd801326724eea00dc0a3299a0bbc1738fbd0036046c399858b01fe0e349678e9101a6343c1618e2481470bbc2bd8f2d013e006c1698b1d299a15ec0a68b1f034e0c9c191840b1619006e1778b0f1f7a046ca66857b1e5a027c39982e705de42340518a3509aa3ff463d86ad02ea006c1c6840b004e02cc7758d6b03d638da08dc0131b19028e7de82ef0e660b9c2bd80130b16028c9d68f65267216ac84582330339035e00883f11ef213c2051cd3d01460b0c94380f119dd006e009811b01ae0bbc00d41e58e5243ba08dc57b1e5a4db409e8013023606cc039813a83c7075c09a8073104905ae0b58da0830b0c449b7801e82cb53d409640cf82ca033c0c241d9831e2a22023c37902c2089c023412f825e38d40f18d68825f07c409741cd839a384a0e7c18f032a2a1a0e6cdf303d634fa0e3cca303222b9a0e2cceb1a12090c67a41c18002462a0dfc391015906f62b0889b006906ee0008022836f33ac68482491a2d05e60008178836333f4675823d1a1106be00b81a980124db20d2c001002e04a40c1c00102e105ae74182431c090326064812c80ff15ec0b5839a80f3110c03c807e830316048c5816ba116057c11541698c823e6a0abd3ad036d05460b8918b006e00d2096c58102d9046e2bd80130b16422c12d81770ac20396221844b1f2e08aa00dc57b02ee422c0af801a81af04f4057c151011b04d409d407d8af21672004c183001101e650084b880c300a423d8da8806747bc5f94025884205c200dc1c30681002603080092ac2300a004c00901d202b2004c061035e025c03081af0362300c00481a9027a006c5ff84d7015e05aa00dc061035e06c460180090f1206a4000813d180e2fe40128bfd001a300400d916b23b22fa40198bfa804b01840d781b1180600245fc800100461e240d484e30b02504c5f48325025a1a5c2174009835e0184603800900f206bc0d480610002009460487a5180605a4600801b28262ff2012c079029a06bc0d480610e82009427584d709c6300c5ff82bb17f900960d781a900c2000409e8025001a3002012c1af00c21d0403c814d0362300c06b8abb06b600040d4800928262ff4ab18bff0b1a04f40dd8bd70e2a0094314906900fa18841f480710426411c00f402580c206bc3a081b11806035c55d80010012504c5fe853b00f205341ad956317fe252c4a38bfb18de0fec25890a10c26218c43381a5023203947e2882f0a4a1484385876d080e19ec3418025011a169c05887bb0302055c08d41bb8a7613e403c814d06b615bc3a081af0352018438688ad115e0f8425890b117f5035e0048079029a06bc0d4806100020dcc81c892117ae2ffc8218bfc801306bc0d4806100125154601400980c206bc5f48079029a03fc55d834f01ae30243cf8009299e2f5c1c28b0f037e34a206bc1af00c205a4600853b01ad05a60d48001027a003206bc1af00f201845f480ff0ece0e2c55d81a909f215ac06b816917fe06ec5eb407980c206bc0d88c030352000409e807917ae06f40b090632706462c55d8c0917fa0d64386800d23b22fec10184b1034a301a0dec061035e2fa403c8bd70362300c0d48001027a03fc00682c1157630045ff84f90a7615ac0dd8c090d2e09cc3cf94b104ce1bc4a5391c683770d2c2c1870d20964d240de88b880f301840d781b1180606a4000813d25aa0e046048abb00f22fa43a38159001a0b047c88c0117fe05bc27c853b0b0253a45fe40798352) (ReplayFast.packedGroup 6 0x25c60e8581048e2fcc61c832300fd03760d38fbd01ba039c613843f012e049c00b8c2f04da45b4009823d077e3a7a073c0dd1f7a025c0938017032603fc05784b7087e069c07392b710ca2b04136916d001e004a073c0ff15850376057846d087e3ef404b8127001204f4073818301fe00341368113023e2b1461780dd010a17940fc814c825b0c9c0c340e7812e064c7de80e7005a15542bf80ff012e064c05784a11f7a005c5648ac3241e4adc565886921fa224433d831481cf056c0b080adab5601fa04bc00b015a025a06ec017002613b411e80dc815b002c7de8c03015a005c09e800d04da30040968bfd01ce2ffc8b68013032e4282073c00b1f7a300c056813d001a300429d8017015e04b45fe920710c620e42b584f9085a039c8e78c09029a4d84603913917d104b60058fbd180602b4136813d038204b42b0855b02ba057c09a920d050e3de429c872b03310a1e0058fbd180604f4056858102de005c136812d026a209458781c102be057400680af0026444425e860b17fe0f8ca2582af02990a162148012811302240094283886609d6897801284e7098c36e806484e3028c346817e84df04f4065426b80161acc3d9807e8027002c009826b04dd09561f7825484df002c5fd426d824a060a135cc11032606fc09e80cb157900a636c86db005108ce01c80c8806708740bf4029846600a41ff8032833b06740a0817e831b056c0c641b98372060a018c1610061041e5b2810683db002c0f68013164507b60058b2103da064c54041ed80162c8447f8195019627f20d7c1ed1d4505ae005928a80c715fc12340219e4a062200bc00b00c602ba005c02126be05ac7dc800b287e06bc00b80c8817716acaa24001800202ea032c00100c9052e000814a82e700040b9417b800205ea02ec00100b9071600081c4836300040d84269800233b20b6c00102d9011e000804682a300040a84267800236320b7c00102dd099600087ec804b0004012401d80020072131c00114a50986000933884bf0004218425d80020992007c001001d0036000800c84b700049b8425980020d0212bc00108a9094e000938e84a30004272424f80021322003c001000d044600081108497000469c401580020052124c0010969091e000908a833b00040ce424580022d72121c001131d08de000823684830004593423f8002111211ec001276508ee0008392846b000448341ff800207fa018c001006108ce0008ed6845f0004740422d8002375a115c0011d1108a60008d08844f000476442158002341a102c0010631080e0008e848403000471141fd80023a0a0fdc0011b5507de0008d5e83eb00046ce41e9800235320e1c001063506ce0008312826f000472440fd8002342a019c0011db500a60008d628047000474640178002005c1af82eb0365002e0008017001600cc01180290002005c0108d96805307a40e1400b80420004005801701fa0c9401440fd81fa03fc55c400b826e002c2a3409d800202720f8c0010a3a260431e863f19da06c42b4409d813a12320a9c1531aad07b60008e83049236820dbc001036d04364c8810c83d7352473341e9804226fa0f3c4372795035e1d6909301ad04c6098801e82ff00040bf41d9827a05960008164839b00046cb41778c820df20b8c00102e205dc2a8882880c3000403041b580022caa00dc00100361b9c371824709dd069e0009584825b000409641a587ee4ad20cbc0011905061e0008e8683030004490413f800204fa0b5c0010761058e000816a827714ac09d40e58aae15840b080e482b3032430f862b0369050600093ac825343b41fd410d821a3ab208dc0c5009a4a0c7b1410d9d621ad475940c98002050205dce8316ce3a2205cc3910025023e05c8ab880ff0004014406380fe1e7403140819f72004a03fcc070f2e300a025cbe9064a301a015c02b1ace3b842008ee6805700ac6b284031dc500ae1ff8438804300840008129030e0502010c2eb03be02040d280010252005c1d3815907ce07ec010825f04fa09fc0648fb900de021c047801701020f9c09480010056012c03f82491aee04346c7404b8002005c04083e7025200ac0838dcd1c56012c04f84e31e9a172c74e408f81d2006c35981630056046c6d28dcd1c563abc047804b04de1fac3e580bb08da054427640c980020e9c0d2802104fe0d9413e835f010205640fd801707ce04a47ed802b02e23e240648181015e046e35a811b1d1106066e68da51cde03b452582ab1c55046e124811a8193000400b80af0caa3a1c6e68da51c5639bc19280ed0556291a03fce231b8e043474340218102056401c801707ce0004044807301920ea43d68001002e0694005807f074e04a427b802102c6027a0acc00102520502040c0010252050400b800101020bac2664081801602020a9c2491a61020604080170bba0ee40a94081810200041d38333034a085400b8789042207a40c0836d04fa0d941b5835f06a227fc50589ed141a27f41928159073a412a0c0c01702af00040d94081802e000404085dd03fa055a040c1a500020e9c13b80170302069400083a704ee005c03f81a500020e9c0948197010205d60b186e5013d02060d28001074e05d400b82770886065c3d6808082eb005c24b835d077505ce726823f1d0504a600081af002e05c48c5858102c2)) (q (ReplayFast.packedGroup 6 0x23a173c6d909be054a172c2f7011d0b8e9fd808e836706cc047417d8af605f2073c11d01cd023e047808117e50a5626f809e8117226c29c808b0449023e047819505290b861cc809e847b15bc223408f85c209bc040808f04790b860408bf303260a5216ec0c502050b6e0dd8538811f2fcc047819504dd0b56172808322590b4e27d807e83ab0b1c00940f3a1b20752074c0f30b39022e074808a85a303a459a42b381d20aca085c0e909e5037e07480de81c303a407040e381d2038a05cc10b017108b611680b8845308a405c4087810e02e2038c071017102b605680b8859f138c05c42cb89c202e2152c4cb0171040608080b8819b033405c406f80de02e2062c0c50171031e06380b88183030405c40bf817e02e2137c26f017106f62ad81bc82930524152404b8aaa012a0f3c58103cd011e12e804681cb156c072408b87ee022a159c3f709e90ac61fb83d6855f0fdc1ee429987ee0f62009c427002509961e7801284af133c00942518832004a121c41b002508fe1e38012846b0f2c009422d89ba004a114c4d1002508962098012844710440094217881e004a103c6290025021e043801283f7187400941f7879a004a0f2c3d10025078630c80128397107400941c3883e004a038c071002501d603a801283770fb400941b987d6004a0cec25904ad039e0d080e6801b003405c418f84a602f41ba8f02828b05146b8417d80263cc405c41778c5e004a041c08301710086535802081e7136400940ef81e634d40778d3a81e703cc07c8d7a81d737646d780eb1acd05ce44c8178808b0114082c105017105c60518217020505be0f08e1882db36a423d802282cf059c0fe416b828206120a9c017039902ee214801302a605ac05d8d5282d70ff42018d5082a710a40098ea11aaa0ffc74d414f82a600a20a5c45b28d501ce0398164828b3be42008ef48237046c613414382e63a8a097c21f02fd0236046807a823702bc25b9252821b0434057410982d6063c09740d1844a4e7c0f940bd82c2070a015c02b050901ee05e807b01a102f61d980bd01a1041e19a834b053101a6034818681cf09dc0e540938b1e024a06ec19f0b0205040b640db82960052065c25b08c502ee74c84011d4101fe7c5821880c307dc030822c80db0a2403f406181e603ac0fd404b8abe15642b384be806f109400940298306020401481bb00c2032402583c508be0ee40f28109040e383a014c029004a05fa014c0bb005200dc03285e102d100de0148981009600a40368037019608a411a8289013a024e3a681610125032e014936c80db00a4025807f006f13849b640298176012c01b80cb09d201b42758013037607347a68028819704141ea86e8806f02ec02586dd00ca039c01b40bb8096042c32086db0945012e0f4804b017101b622d86db0dba01b2042c4db002501b626d84df01ba004a035c773051101a6034822a809703dc0fa4037820a012c2f081768037002400d813d006e01b40a88085019601ac040818305121c4406d8739037202ec7be80c881b7516c04dc0c90bbe06fa01bc19d0306006c01b8081023e050c04d8f2b05610366004828881970674059806b0306006c0658ee50192322c09e8641055200dc0a187370e76539468d8722819701ac00d81831dca0324645813d033a19041548037010a01b40b7811f02861cec10b90e9020d02ce040801680d7099c00dc081027a060c08180b30b22056c01681c10aa20b2c0ce8099023e049484081d701b60c24186823f1f16053c121870f0e261ca41118507066e006c06580b8803703a400d801709e601ac6dd401b86ce006a059c2cb0236040c09e8183033a026405980d903ad046e165810300b6020409e8183023e04940a2819d01320c3c10b8059016609f414082af01720d8c0e78171023605f47c88711004d05f63c382d1004d046e187817d07f23b3c08d41718306091c0b082650a9e05f40b840b38206060c08f8125033a085c02c814f04a2091c0b0854f02e202cc159826484a3094476e951482af1b74144414f82ae053c064423f892e08fa166c73d1f1e0a22165c19d0206026409e81831cea075a148d0830511040e0818290857f2e4413c829186a202e2139c7110511080e1099542839f073c15f4029805209ca034c6b50405019621480650025002e034800a837f03249c6817e81730a4405c81bf147d0b263cc80ae837f06fc14842c787d2004a162c0e7073104b632a812c84eb126c259827485870a040bf42c18b1e26841d5811d0a71078676281e11c79012e37283d50145002e005804a811b002c04642bf80162ce20e3c00b038d01ee005807a81a3002c06840278016009a06bc00b01ad0af600593268577002c63942b9801618da159c00b0be50ac6005951e855b002c94f42ab80162ff2153c00b19210a960058bfe8547002c64b429f8016327214ec00b19350a6e0058b0e8533002c542429780162ca214ac00b17d10a460058a34851f002c600428b8016300a144c00b0f650a1e0058ca884db002c1c5426380162b8a11ec00b15a907e60058aba8333002c1c2419780160e220a6c00b1811049e0058bc68227002c65140e78382155c2b0855b0ace039c9d7817f02c21292073d3af019103760dd8262815b021400940979f7a025c06e80e7032603fc55f8581048e02b2073c0dd1f7a) (q (ReplayFast.packedGroup 6 0xe54106829a80cb05a400a40618db20bf4a5b40598442023a01dc3f1018e124a019c13d003602e4179815080070294001402f80c2023a00cc58127fa4244219852900b20fbc9e2802f0132057c0f380190dee1d2401d808f00f600ca028c581075610d201dc56904721dd413640339d72089c17b8e5e8023182c0b7400d80ae0104008801f001a00ec06b8d3c801b015c00f801100ca010405b800d0b16163c15a87e3002e04f4028807f0e5e0a2412f83df00660d32006c057003e0194020812f0142003409e813a801b015c020812f001a019409e82a8801b029c0088057016e01940ef8069011614e42dc81b9001a0aba053c041003e004405081ef028e02da050c057016e01940088041018a16d40e8817f03be028402893c30342029a062c05700ca00440ef80b7008204bc0d082a9018a014401781db09fe14e40198212818b14d4294860500d102de02b801f0022010406a8d3c814f074c08780b68143010428081d302fd01fe24186e9013d01a629c808b044a4bfc1ed80cd27f9007e053805700ca0104097813d003e13ec27f82af0489007e05080170082004402b8065014e031400f80cf0a461cb4941812f027a0aa40bf821d00d20abc7a1807f008901a602b8065014e031409e8041025e033c00880a1003e005c29181e1040e08fc14480eb00d1033e02b80650022028405380c5003e0104097813d055205fc10e801703be072c91c84fb019e00bc073889b026217da073ccfb0e66346a067c5b504be04e200fc041025e04f40bf821d00ae17ec13c802f008a014491c801f02421c0c28b40c5814e015c03280a1002e00440ef8041025e37ec1ef83db09f6078410380c503420aa4017870301ce1ccc20a8d1b019d039e0d081df008233a40d9803304050316053805700ca0f7c6fd80a1002e004402092830a461c9c396813d1e8600cc1698044814f028400b801100ae010401d803f01ae032407385230db20c12050c01100ae0194020812f014e00ec06b80c902fe06d410d80a1046a0026004866e8143031418080a1056103160ef84df0b36027c09c873304aa34042538148814f015c03280a700fa0f6a053c223008204bc02b80650022077c09e82a90b16078401784ff0a72072ca66817f043a086c16c82030426065c01390308023029c008801b00821a42008c04100ae01940538011051a2e1c149821d024603140648183007e08649a99239055e03d205bc8d1016d048e05380110892048c02b81cb0496023c0bb829a824701040648123014e0044224828d043a0a4c02b8065034e0ac491c82af02960e6401f85330bf2027c09c932f0f0e130415b80271d1d052e15882af2122001406f4123a1020046053801101d7010409780e7008205fc0d1805700ca00ec91c83df02ea04ec1cc908d02ea00ec032801702460aa414481bd0b1e1dd422b401181ce00ec2bf8041006604bc09e8011003e014c027805700ca04f4844855b0a21039e020817f00ae09f402240a78082015c05380d7807603560bf82790089029e0d0805700ca0104468817f04f2029c05b80510089029e02080330342006c0e481d680d3047405340658bc2176c0ba4057808205ec121825100ae05fc15f830280af015c2bd826100820bf412393b102fd015e17e817b00ae095c22d85e1008206fa02bc17b048608a4032845b02161b74128804100d205fc04c80e100ae0c0a034c01727fd01960bd825104860104183806504f20c0a032c307034608740bd82430082094403493d1043e083c032806d03ca07ca036c1a301cd0196183817b048609440208069041e09ec12780650452085c004810b09320c242f08289021901a6020824f00d208a4004810a80d30104032817b045203ac183821b049e01b40a5808f04a2095c04f80d5053601a206ac17b0082093c11480eb060e01b410e81a304fe0632036c0170486079406493ff0dba06fa032c17b04a20104121822901d60c1c10e821b04ca08fc03681a300ca042c0c2857f02e501960bd823f04ca07dc18380eb0452094410b824300821acc10f821d043601b40d180170afe032400886dd003e0bfc17493ff27a2035413e80d700c901b600b827b0502083c03686d727fd01b6047810b0d4a0a6c036418d831a073a0b9c173261d0c262b28553234e05e2183c04102fd0c16997829085ff05fc13c93fe85b70afc0bf422982f608a4121804104de0bfc16d817e85ff05ec128824300820c0a14dc2ff05350c0e107801a860303242f081be853300fc22c850f05310bfe1918b1c830b15940ae81848573159c0b0815b057105ee17e85e108b60f6c0bd82b085fb01040644123a986120c04f40118022048c05b42fb85523e2a17ac2a903790bce03780b8808317a402088d11eb2067c13081e303050b961bd808e848b078401741b38e72088c29c4061857201820d6c4090a361032075c1df003500c672681fd1cda00c41724061848a0bcc0d940439aa6018407582f5008506260cf81ad03110a1613c80a2828b051414242f38a860bd41798e5280cb36d470b8ef30c1e3bba015c02b00c907ee0dc81fb006d0b6e187810284a740cc04741eb8436023a09ac13505b503d611680b881df03d407d8d7681d703bc075402b850a00ac260825303d50be60dc8012828b13040a242ed8bea04e2175c0870171094e19982f504a6) (ReplayFast.packedGroup 6 0x3f3a008c18305ba02fc0eb400d85d6006a002c00302ce058c1e081ae8007001403e8019000a000c00b80110b02003412d846300820b0c0324011803e0044014800d803a006400680248023007c03c87110022006400e8005001a432c3c34011803e01e400c801d000a02d402f801905860014022801f003201e4352813d0e22011c133801500e6004200ac01f016605fa008c01f000613040c0800500224ef40f6829b020e089a008c01f0006130400a80050021007e00e81308033007409880050006007c00c84c101de0a0c02e4019800a000c6d0801901da372a00cc003000a0054750801f1d4a1aeca7e8d13003a02841d5836f027a01740c08018803f007400280a106de04f401a801f00f200840a881c1009e014c2b082c0803f00d400f4021805600840c1402b806a005c00e8015000a000c02080eb028a01e4014802a80430054002803f03aa0be4010403f80860014025803f055e17843be812e8087010c0d2804a8087000c260813d07a613ec01a80dd003a0054002800300a20aa439a806b0052079c03182d30156010a025c015000a02ea01ac00500f900a63bb8078804b00140454015802a4bbc00a801f802e00140018ea701f636a200ac029002a018400f85810006009401a84c101d100d605b8003000a00d2012c061002a007c05b8029000600140128035846e372c1f380f11aa5009600a8029003e00940028003098647bc0884029802a00d4030801f016e06c401440358b16163c03c402980c200542eb801f009604742c08025000a000c06b81e702b600a414184c1014d00a600180df009a00d4014401f800a007c0bf805f8082022a00fc08100be00142c0825b08c6018400a802500f2023400f80450bea1a94072408d849a1604130811480bf00142c0825b08c60ef4030864f0f120054304800300be072c26081ad105e223c3664061800a028200ac02500c203e414a8017000a051c07a82e10356045c00a4025804a001404f802501a6023409d40d380f60a540a980d3052a005c0b64131800a027a07cc295002e00140b6809e81eb05a417040d3884241b2012c0d3004903ae0028041049a1192069c13101a602dc00184c1000a119411f9239000600140a7804501f20f546d286b91b4d034e0ab80a30bae03ac07a81b104d2034a098c005004a344c6888131046e050c0cf85dd01d603d40694131804a00140d780b78bae04c2047c1bb006d015602a808e813f02dc04f40218d660082053c6b3014d05a6173809e80c3018404f406b8d6601aa017c2f1005d018e031808e82cb1acc16641398d6604e20b0c6b305a10566359927282af1acc0c4410b8d66042a0a5c6b3052105260c7808e828f0b1404f40bd817a023a04dc6b30135012e359804a81a7034c04741418d6606fa09fc6b304e104ee0ac809e82631acc0b4400b85e2002a097c6b30315045e178811682471acc9b6412184ba023a08ec6b3082d0456178819c800f001c047410f827e023a07ac6b309a503ae35984c681cf1acc15d40e58d6644a2070c247011d03763598d8881b71acc7aa40d78d6611da06ac6b31ef9033e359938a81971acc8da40c58d664e1205ac0b5011d02e6178811481671acc79440ab85e21aba052c74d011d027635986aa81271acc353408d8db2027a042c205011d01ee0b0808e80f31acc144407586f2023a037c377011d01b6178819880ab40447af805501c10016040800480cb37440768da880bb000c0c080e2804b0b7c0474005827a059404b802500ae001402381bb006e1604042802500ae09cc14481e10b1e04d427f855d0a29011e03a81d8800b160401280570006011c159843308d20dbc1d5813d0382059400282f50b02009402b8003008e0acc2198469027a059400281c102ba1584130805b048e06041d5836f002e01940ab805d09120c4404682b906c5019600282b30b1a0474068405da7fe000a023c02500ae0e641204025804a03240518581038215940af816101560fd2012c0b30102011c02e8157004a05fc0e28093013901760e685e300c9011e26f86dd002e036c0e64035864a009a019cfbd002d009e04081088007000c00ec1c102be1604123801d04b1000e00d813d0172009c00d800305ba037416d820e804f00cc02b824107560dbc0e0855b0ac2016c2c0824700ba006c09e8141006a01bc03d40038006011c0524003803603140ef8079008e00cc0bf821b019209bc1658017087e01b40ab82b7004e065c6da80031c2d031609e80b980de0542036c04700f203240bf861b09fa09242eb813d055203142c782d700da02e2062c04700f203242eb803302fe092409e82a5059e08b481d8b0324be01dc13d82ed023a02e6399820b1136054203cc04700f202962ee819f0066015c00d81c10282090410485610ab600d41d5807b85f6040a03cc581008e07042b0855b0ace058402e404780660b3c165804700f205fc0a982890b1e160407281c508ee032203cc3e70052011c01982cf0b0201e40f88161001501e62c080790145011e01982cb002e0b3c11680a50bba1604023851305da01ec05181b7055a01ac79b823102c20ee40bc404787ce00a42ee800b002e058402381f1051205b2052c0a5019102de1cc80a0814f058c4c08166814b175c173816902fd028617e846481171604065407b82da144c0e640698002)))) (q (q (ReplayFast.packedGroup 5 0x1bc093805f00320a8a003c593002a001c0c1803b0032007a01dc25300e2005200fc037038d001e01080150b26005c020807b016e064400f8efd01b200840468db900ea03b400380e31bbd00562c98047002a1c4407085510a9e060c056811f026a04940b84015802a003e010856d0b26005c027800f10c9005600a8593002e00ec01e8063053a020c0268297016a01fa01dc0210ada164c00b804f10ca010403d81910006007c77e800f01b2094c8448262802b00842b68593002e013c434889110ca20d402080150322000c00f80911ade03dc9a5401f804200dc025808b04a60a1a00ac03d0242007c00a825b0306041401d80c103ad005600f8105004215b42c98017009e219430880b1002a03840c1857f0232465c153401f803e00f6010856d0b26005c0278865006e003c0d3829e803f1c440908593017e163400f80e10306028c0648551007a0164068401f80fa00842b68593002e013c4348891003e038414c8182803f00842c980170082355c237801e810b060c09e81d701060b7203bc003015d01d605281eb00ea0212009c089002500de3b38081008d004e0098057006d00ae01b85450056431a023c0d9012d009606480a700c2175ca894021804a0204010402580ee09bc012804680ff1c442c78183027a016c0708551012a01640a485bb014101de0ca8046804b064c012407381fe01c60c881f8809b0bbc00d403380e2023a015c0330e4a1cc4397802b0126177c028807f00ae346c024c5df00120154a5394e5027a01242bf812b00e6057c0de82d3020500ae064818312ea179c3978731009a516c05d8fbd0056028a01ac003019d00ae086802b0912040a015c647017e07ec0158077006900ce397803281ab020c00d40d38af60382067c0b700ae0b1c01b40af858e02da014c029015d01a603480ae8197059405740c5827202ba001c00302c202ba05fc0af00060562000c001015d02de0578003021502d611e80ae8167052c057409b815e000c04d40ab84ea02ba053c0af00060502050c003027e02ba04fc26b015d0276001811a8127000c0d440919de202ba046c091015d022e00182bd015d01f6057800301cd01e61e180ae80e702bc00180da80d7000c9a94065800603540574061815e000c067405f923e02ba02ec0af0006032a02ac003018a02ba029d1c3015d0146057800324b9013e80580ae809b000c44c404b8ca602ba004c0030011011e00182aa808712840574041896e02ba01fc4bb015d00d604e80ae8057024c057402580062afa010c0031839007e36680ae803b000c057812302590066099914101e5001e08782e5014a001c02a40158252) (ReplayFast.packedGroup 4 0x4dba009c0210096002c0c385df0bae003e02680ca8017001400e8323012e0364026807e800f01dc0018012800b0094a66828b00e6001401294cd005a15fc003828b001e0a3a003c0070036009400a804d0e2253342c7800d02ee021c02b80cb020608440248284800b0054002815f010a006a003c00b000d00162b38565004a533400a802b000a01dc05b86a5093209f484140058056009400a813d0e2200141408045006200e40de40318042005401580050502044413d803f004a1c44003809b014e03242eb85d301520a6a002c0210056005401f8005043e159c012813d0e22001c841827d04ee011413381bd046600e403280688057008401f813d000e02842d585b3017200c400a8025299a028434e813d02fe05740af856502d602da00ac015004b00dc0a64015a99a0a2c0618007002a002e049807d0016061a00ac01b002a01c404140158306047c092801b0e220bbca66800700560b5403680250b9e00540b8402b8036019c0018177006900562f1805c800f0054a66800705150056003803701a6044a003c007002a060c02a8093024202940a48059003f078c00d40158306008400380150232164c00b803701c203642bf80d500d60a7c850802b003305dc00d4015806e00542c981c6802b0084003864f0b26005c01b826f2102)) (q (ReplayFast.packedGroup 3 0x8bc10a80fd088207d2000c0210096002c0c3800100ca18fc2eb8051000607f402180ab0139000600282c9009a000c0058001004600a411d4003800a002400e8003000e006a001c00900060062004c01b000a0084007800b0096061c030801300121904012809f0056182431f8051093600740ef8177017e005403c81e9045604dc17181dd0402066c0fa402b8042003c025800b030e004c004864100c2009408180cd017e0062012c1c302fe0824062400f801e0014010804b0016061c0098009003a01342df8057019600cc0ff88bc801f0084025800b030e004c004863f0b7e014405f801503fe22f40074015818e) (q (ReplayFast.packedGroup 2 0x154006810100b6060c137813d002e4604008811f054202f4017806d0165000607f8000801f006c0448102801704f404c801f030500060008108801342840104007800230e2002c0011865000e0138001800642340004003800215ec07080050002007402b839b000a008402988a10e8a0c8c2ba81550042) (ReplayFast.packedGroup 1 0x81034e005c0008183000a001c08c8008800300040be8c7b00050006007800b0002028c050863b0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33631 : (runProg 6 (evenMask 217) (s33631,get4 s33631 0) p33631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h70 h76 h78 h88 h90 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1024,Z4789,Z1024,Z1024⟩,⟨Z1853,(R (R Z5611 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R (R Z7425 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3810,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1190,Z5196,Z1190,Z1190⟩,⟨Z2025,Z5756,Z2025,Z2025⟩,⟨Z2797,(R (R Z7653 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z386,Z4272,Z386,Z386⟩,⟨Z1494,(R (R Z5314 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6450 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨Z750,Z4512,Z750,Z750⟩,⟨Z1617,Z5481,Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3260⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z1076,(R Z4811 u126 126),Z1076,Z1076⟩,⟨(R Z1884 u108 108),(R (R (R Z5630 u26 26) u90 90) u126 126),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2666,(R (R Z7502 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R Z244 u70 70),Z3873,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1304 u90 90),Z5221,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2052,(R Z5781 u126 126),Z2052,Z2052⟩,⟨Z2831,(R (R Z7673 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z489 76),Z4350,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1521,Z5353,Z1521,Z1521⟩,⟨(R u43 Z2222 43),Z6602,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4570,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1652,(R (R Z5510 u26 26) u90 90),Z1652,Z1652⟩,⟨(R Z2485 u80 80),(R (R (R Z6976 u24 24) u70 70) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R (R Z4834 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1950,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z7558,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z3992,Z330,Z330⟩,⟨Z1394,(R (R Z5240 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2068,(R Z5830 u126 126),Z2068,Z2068⟩,⟨Z2852,Z7745,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4424 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1579,Z5419,Z1579,Z1579⟩,⟨(R u45 Z2299 45),Z6790,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z957,Z4632,Z957,Z957⟩,⟨Z1754,Z5546,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z7087,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3355⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z1159,Z4876,Z1159,Z1159⟩,⟨Z1990,(R Z5707 u126 126),Z1990,Z1990⟩,⟨Z2763,Z7609,Z2763,Z2763⟩⟩,⟨⟨Z349,(R (R Z4202 u26 26) u90 90),Z349,Z349⟩,⟨(R u124 Z1446 124),Z5270,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2090,Z5865,Z2090,Z2090⟩,⟨Z2887,Z7797,Z2887,Z2887⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4450 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1601,Z5448,Z1601,Z1601⟩,⟨(R u109 Z2324 109),Z6851,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3182⟩,⟨⟨Z991,(R Z4714 u126 126),Z991,Z991⟩,⟨Z1784,(R (R Z5593 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z7164,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z4795,Z1031,Z1031⟩,⟨Z1860,(R (R Z5616 u26 26) u90 90),Z1860,Z1860⟩,⟨Z2628,(R (R Z7430 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z187 76),Z3823,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1194,(R Z5206 u126 126),Z1194,Z1194⟩,⟨Z2032,Z5763,Z2032,Z2032⟩,⟨Z2815,(R (R Z7657 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4306 u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1500,Z5339,Z1500,Z1500⟩,⟨Z2177,(R (R Z6458 u24 24) u88 88),Z2177,Z2177⟩,Z2999⟩,⟨⟨(R Z774 u80 80),Z4524,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1621,Z5487,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6937 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,Z4821,Z1084,Z1084⟩,⟨(R Z1889 u108 108),(R (R Z5634 u26 26) u90 90),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 Z2671 124),(R (R Z7507 u24 24) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1361,Z5225,Z1361,Z1361⟩,⟨Z2056,(R Z5788 u126 126),Z2056,Z2056⟩,⟨Z2835,(R (R Z7678 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z500 76),(R Z4364 u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1547,Z5376,Z1547,Z1547⟩,⟨(R u107 Z2232 107),Z6626,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z904 u26 26),(R Z4582 u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1673 u88 88),(R (R Z5514 u26 26) u90 90),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2506 113),(R (R (R Z6981 u24 24) u70 70) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,Z4839,Z1115,Z1115⟩,⟨Z1962,Z5662,Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,⟨Z1408,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1408,Z1408⟩,⟨Z2078,(R Z5837 u126 126),Z2078,Z2078⟩,⟨(R Z2864 u24 24),Z7770,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4430 u26 26) u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1583,(R (R Z5433 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u45 Z2310 45),Z6812,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z968,Z4656,Z968,Z968⟩,⟨Z1769,(R Z5570 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2523 49),(R (R Z7110 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3384⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3761,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1164,Z4884,Z1164,Z1164⟩,⟨(R Z1994 u70 70),(R Z5715 u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2773,Z7627,Z2773,Z2773⟩⟩,⟨⟨Z353,Z4212,Z353,Z353⟩,⟨(R u76 Z1456 76),(R Z5283 u126 126),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2094,(R (R Z5984 u24 24) u88 88),Z2094,Z2094⟩,⟨(R Z2891 u88 88),Z7808,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1605,Z5455,Z1605,Z1605⟩,⟨(R u109 Z2328 109),Z6858,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3232⟩,⟨⟨Z998,(R Z4730 u126 126),Z998,Z998⟩,⟨(R u107 Z1815 107),(R (R Z5598 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),(R (R Z4800 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1866,(R (R Z5620 u26 26) u90 90),Z1866,Z1866⟩,⟨(R Z2653 u60 60),Z7460,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1198 u88 88),Z5210,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,Z5768,Z2043,Z2043⟩,⟨Z2819,(R (R Z7662 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4320 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,(R (R Z5343 u26 26) u90 90),Z1507,Z1507⟩,⟨Z2201,(R (R Z6470 u24 24) u88 88),Z2201,Z2201⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u16 Z786 16),(R Z4548 u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1625,Z5498,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,(R (R Z4826 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1913,(R (R Z5639 u26 26) u90 90),Z1913,Z1913⟩,⟨Z2677,Z7536,Z2677,Z2677⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1369,Z5230,Z1369,Z1369⟩,⟨Z2060,Z5810,Z2060,Z2060⟩,⟨Z2839,(R (R Z7684 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4372 u26 26) u90 90),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5381,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2237 107),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3093 124)⟩,⟨⟨Z922,Z4592,Z922,Z922⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R (R Z5519 u26 26) u90 90) u126 126),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z7011 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,Z4859,Z1139,Z1139⟩,⟨Z1969,(R Z5670 u126 126),Z1969,Z1969⟩,⟨Z2745,(R (R Z7577 u24 24) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z341,Z4020,Z341,Z341⟩,⟨Z1412,(R Z5256 u126 126),Z1412,Z1412⟩,⟨Z2082,Z5849,Z2082,Z2082⟩,⟨Z2868,Z7776,Z2868,Z2868⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R Z4436 u26 26) u90 90),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1587,(R (R Z5437 u26 26) u90 90),Z1587,Z1587⟩,⟨(R u109 Z2314 109),(R (R Z6822 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z980,Z4680,Z980,Z980⟩,⟨Z1773,(R Z5582 u126 126),Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R (R Z7117 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3413⟩⟩,⟨⟨⟨Z174,Z3765,Z174,Z174⟩,⟨Z1168,Z4894,Z1168,Z1168⟩,⟨Z2006,Z5734,Z2006,Z2006⟩,⟨(R Z2782 u126 126),(R (R Z7643 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z358 16),Z4232,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1466,(R Z5296 u126 126),Z1466,Z1466⟩,⟨Z2098,(R (R Z6124 u24 24) u88 88),Z2098,Z2098⟩,⟨(R u113 Z2924 113),Z7812,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4472,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1609,Z5460,Z1609,Z1609⟩,⟨(R u45 Z2334 45),Z6873,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3237⟩,⟨⟨Z1005,(R (R Z4771 u26 26) u90 90),Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R (R Z5602 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3617,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,Z4805,Z1065,Z1065⟩,⟨Z1875,(R (R Z5625 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u124 Z2662 124),Z7474,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u26 26),Z5215,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2048,Z5774,Z2048,Z2048⟩,⟨Z2823,(R (R Z7667 u24 24) u88 88),Z2823,Z2823⟩⟩,⟨⟨Z459,Z4338,Z459,Z459⟩,⟨Z1516,(R (R Z5347 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u43 Z2210 43),(R (R Z6482 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4558,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1638,(R Z5504 u126 126),Z1638,Z1638⟩,⟨Z2475,(R (R (R Z6971 u24 24) u70 70) u88 88),Z2475,Z2475⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R (R Z4830 u26 26) u90 90),Z1101,Z1101⟩,⟨(R u109 Z1930 109),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),Z7545,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z320,Z3885,Z320,Z320⟩,⟨Z1387,(R (R Z5236 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2064,Z5818,Z2064,Z2064⟩,⟨Z2843,Z7706,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z551 107),Z4404,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R Z5413 u126 126),Z1575,Z1575⟩,⟨(R (R u107 Z2241 107) u108 108),Z6739,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z933 u90 90),Z4608,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5527,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7023 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4866 u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1980,(R Z5691 u126 126),Z1980,Z1980⟩,⟨Z2754,Z7601,Z2754,Z2754⟩⟩,⟨⟨Z345,Z4192,Z345,Z345⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5266 u126 126),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2086,(R Z5858 u126 126),Z2086,Z2086⟩,⟨Z2877,Z7782,Z2877,Z2877⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4444 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,(R (R Z5442 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2320 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3176⟩,⟨⟨Z985,Z4696,Z985,Z985⟩,⟨Z1779,(R (R Z5589 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z7146,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3794,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1186,Z4900,Z1186,Z1186⟩,⟨Z2020,(R Z5748 u126 126),Z2020,Z2020⟩,⟨(R Z2786 u126 126),(R (R Z7647 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z366,(R Z4248 u126 126),Z366,Z366⟩,⟨Z1477,Z5306,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6354 u24 24) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,Z7836,Z2942,Z2942⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4496,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1613,Z5476,Z1613,Z1613⟩,⟨(R u109 Z2357 109),(R Z6892 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3250⟩,⟨⟨Z1017,Z4785,Z1017,Z1017⟩,⟨Z1840,(R (R Z5607 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2604 113),Z7414,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3581,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,Z4791,Z1025,Z1025⟩,⟨Z1856,(R (R Z5612 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3811,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1191,Z5197,Z1191,Z1191⟩,⟨Z2026,Z5757,Z2026,Z2026⟩,⟨Z2802,(R (R Z7654 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4274,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1496,(R (R Z5327 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2155,(R (R Z6454 u24 24) u88 88),Z2155,Z2155⟩,(R u124 Z2975 124)⟩,⟨⟨Z767,Z4514,Z767,Z767⟩,⟨Z1618,Z5483,Z1618,Z1618⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6910 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z4812,Z1077,Z1077⟩,⟨(R Z1885 u108 108),(R (R Z5631 u26 26) u90 90),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2668 124),(R (R Z7503 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨(R Z1305 u90 90),(R (R Z5222 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2053,Z5782,Z2053,Z2053⟩,⟨Z2832,(R (R Z7674 u24 24) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R u78 Z492 78),Z4352,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1523,Z5358,Z1523,Z1523⟩,⟨(R u43 Z2223 43),Z6618,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1655,(R (R Z5511 u26 26) u90 90),Z1655,Z1655⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z6977 u24 24) u70 70) u88 88),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3688,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1112,(R (R (R Z4836 u26 26) u90 90) u126 126),Z1112,Z1112⟩,⟨Z1955,Z5653,Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z7561,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,⟨Z1395,(R (R Z5241 u26 26) u90 90),Z1395,Z1395⟩,⟨Z2069,Z5831,Z2069,Z2069⟩,⟨Z2854,Z7747,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4426 u26 26) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1580,Z5420,Z1580,Z1580⟩,⟨(R u45 Z2300 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z958,Z4636,Z958,Z958⟩,⟨Z1755,Z5547,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z7094,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3357⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3758,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1160,Z4878,Z1160,Z1160⟩,⟨(R Z1991 u70 70),Z5709,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2764,Z7611,Z2764,Z2764⟩⟩,⟨⟨Z350,(R (R Z4204 u26 26) u90 90),Z350,Z350⟩,⟨(R u76 Z1447 76),Z5271,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2091,(R Z5868 u126 126),Z2091,Z2091⟩,⟨(R Z2888 u88 88),Z7798,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4452 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1602,Z5449,Z1602,Z1602⟩,⟨(R u109 Z2325 109),Z6855,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩,⟨⟨Z992,(R Z4716 u126 126),Z992,Z992⟩,⟨(R u43 Z1789 43),(R (R Z5594 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z7167,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),(R Z4797 u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1862,(R (R Z5617 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2647,(R (R Z7433 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z190,Z3826,Z190,Z190⟩,⟨(R Z1195 u88 88),Z5207,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2035,Z5764,Z2035,Z2035⟩,⟨Z2816,(R (R Z7658 u24 24) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4314,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1501,(R (R Z5340 u26 26) u90 90),Z1501,Z1501⟩,⟨Z2178,(R (R Z6459 u24 24) u88 88),Z2178,Z2178⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z775 u80 80),Z4532,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1622,Z5489,Z1622,Z1622⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6939 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1089,Z4822,Z1089,Z1089⟩,⟨Z1890,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1890,Z1890⟩,⟨(R u124 Z2672 124),(R (R Z7508 u24 24) u88 88),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z271 u14 14),Z3878,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1362,Z5226,Z1362,Z1362⟩,⟨Z2057,(R Z5794 u126 126),Z2057,Z2057⟩,⟨Z2836,(R (R Z7679 u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u78 Z503 78),Z4366,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1548 78),Z5377,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2233 107),Z6628,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3087 124)⟩,⟨⟨Z906,(R Z4584 u126 126),Z906,Z906⟩,⟨(R Z1674 u80 80),(R (R Z5515 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2507 113),(R Z7003 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1126,(R Z4847 u126 126),Z1126,Z1126⟩,⟨Z1964,Z5664,Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z335,Z4008,Z335,Z335⟩,⟨Z1409,(R (R Z5246 u26 26) u90 90),Z1409,Z1409⟩,⟨Z2079,(R Z5841 u126 126),Z2079,Z2079⟩,⟨(R Z2865 u24 24),Z7771,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R Z4431 u26 26) u90 90),(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1584,(R (R Z5434 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 Z2311 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z969,(R Z4666 u126 126),Z969,Z969⟩,⟨Z1770,Z5577,Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3388⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3762,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1165,Z4885,Z1165,Z1165⟩,⟨(R Z1995 u70 70),Z5716,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2776,(R (R Z7634 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z354,Z4216,Z354,Z354⟩,⟨(R u124 Z1457 124),Z5287,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2095,(R (R (R Z6054 u24 24) u70 70) u88 88),Z2095,Z2095⟩,⟨(R Z2892 u88 88),Z7809,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1606,Z5456,Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z6860,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3234⟩,⟨⟨Z999,(R Z4732 u126 126),Z999,Z999⟩,⟨(R u107 Z1818 107),(R (R Z5599 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,(R (R Z7234 u24 24) u88 88),Z2574,Z2574⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u88 88),Z4801,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1867,(R (R Z5621 u26 26) u90 90),Z1867,Z1867⟩,⟨(R Z2654 u60 60),Z7463,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1199 u88 88),Z5211,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,Z5770,Z2044,Z2044⟩,⟨Z2820,(R (R Z7663 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1513,(R (R Z5344 u26 26) u90 90),Z1513,Z1513⟩,⟨(R Z2202 u108 108),(R (R Z6472 u24 24) u88 88),(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u16 Z787 16),Z4552,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1628 16),Z5499,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2435,(R Z6962 u70 70),Z2435,Z2435⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1094,(R (R Z4827 u26 26) u90 90),Z1094,Z1094⟩,⟨(R u109 Z1918 109),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),Z7539,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z3882,Z308,Z308⟩,⟨Z1381,(R Z5233 u126 126),Z1381,Z1381⟩,⟨Z2061,(R Z5812 u126 126),Z2061,Z2061⟩,⟨Z2840,(R (R Z7686 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4382,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1572,Z5408,Z1572,Z1572⟩,⟨(R u107 Z2238 107),(R Z6722 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z930 u90 90),Z4596,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5520 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7013 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4861,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1970,Z5671,Z1970,Z1970⟩,⟨Z2748,Z7587,Z2748,Z2748⟩⟩,⟨⟨Z342,Z4036,Z342,Z342⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨Z2083,(R Z5852 u126 126),Z2083,Z2083⟩,⟨Z2869,Z7777,Z2869,Z2869⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R (R Z4438 u26 26) u90 90),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1588,(R (R Z5438 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 Z2315 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3153 u126 126)⟩,⟨⟨Z981,(R Z4688 u126 126),Z981,Z981⟩,⟨Z1774,(R Z5586 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7120,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3769,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1169 u24 24),(R Z4896 u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2012,(R Z5736 u126 126),Z2012,Z2012⟩,⟨Z2783,(R (R Z7644 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨Z1467,(R Z5301 u126 126),Z1467,Z1467⟩,⟨Z2099,Z6202,Z2099,Z2099⟩,⟨(R u113 Z2928 113),Z7816,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4476,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1610,(R Z5462 u126 126),Z1610,Z1610⟩,⟨(R u45 Z2335 45),Z6875,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3239⟩,⟨⟨Z1009,Z4774,Z1009,Z1009⟩,⟨(R u107 Z1830 107),(R (R Z5603 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),Z7403,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z4806,Z1070,Z1070⟩,⟨Z1876,(R (R Z5626 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u124 Z2663 124),Z7480,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1293,Z5217,Z1293,Z1293⟩,⟨Z2049,(R Z5777 u126 126),Z2049,Z2049⟩,⟨Z2827,(R (R Z7668 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4340,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1517,(R (R Z5348 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u43 Z2212 43),(R (R Z6492 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4560,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1641 16),Z5505,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2482 u108 108),(R (R (R Z6972 u24 24) u70 70) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z4831 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R (R Z5646 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z7546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z323,Z3886,Z323,Z323⟩,⟨Z1388,(R (R Z5237 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2065,Z5819,Z2065,Z2065⟩,⟨Z2845,Z7711,Z2845,Z2845⟩⟩,⟨⟨(R u107 Z554 107),Z4408,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1576,Z5414,Z1576,Z1576⟩,⟨(R u43 Z2243 43),Z6740,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z934 u90 90),(R Z4616 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5532,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7026 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1146 u70 70),Z4867,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1981,(R Z5696 u126 126),Z1981,Z1981⟩,⟨Z2755,Z7602,Z2755,Z2755⟩⟩,⟨⟨Z346,Z4194,Z346,Z346⟩,⟨(R (R (R Z1436 u12 12) u26 26) u60 60),Z5267,(R (R (R Z1436 u12 12) u26 26) u60 60),(R (R (R Z1436 u12 12) u26 26) u60 60)⟩,⟨Z2087,Z5859,Z2087,Z2087⟩,⟨Z2878,Z7786,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4446 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1592,Z5443,Z1592,Z1592⟩,⟨(R u109 Z2321 109),(R (R Z6828 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3179⟩,⟨⟨Z986,(R Z4702 u126 126),Z986,Z986⟩,⟨Z1780,(R (R Z5590 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z7147,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3463⟩⟩,⟨⟨⟨Z179,Z3795,Z179,Z179⟩,⟨Z1187,(R Z4903 u126 126),Z1187,Z1187⟩,⟨Z2021,Z5749,Z2021,Z2021⟩,⟨Z2787,(R (R Z7648 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z368 16),Z4252,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1489,(R Z5308 u126 126),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6356 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z7837,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4498,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1614,Z5477,Z1614,Z1614⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6893 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3252⟩,⟨⟨Z1018,(R (R Z4786 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1844,(R (R Z5608 u26 26) u90 90),Z1844,Z1844⟩,⟨(R u113 Z2605 113),Z7419,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z4792,Z1029,Z1029⟩,⟨Z1858,(R (R Z5613 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3813,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1192,Z5198,Z1192,Z1192⟩,⟨Z2028,(R Z5759 u126 126),Z2028,Z2028⟩,⟨Z2807,(R (R Z7655 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4294,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1497,Z5329,Z1497,Z1497⟩,⟨Z2175,(R (R Z6456 u24 24) u88 88),Z2175,Z2175⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z772 u80 80),Z4516,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1619,Z5484,Z1619,Z1619⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6933 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z4813 u26 26) u90 90),Z1082,Z1082⟩,⟨(R Z1887 u108 108),(R (R Z5632 u26 26) u90 90),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2669 124),(R (R Z7504 u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3875,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1306,Z5223,Z1306,Z1306⟩,⟨Z2054,(R Z5784 u126 126),Z2054,Z2054⟩,⟨Z2833,(R (R Z7675 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4354,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1528,Z5363,Z1528,Z1528⟩,⟨(R u43 Z2224 43),Z6620,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4574,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1664,(R (R Z5512 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u49 Z2490 49),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3298⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨Z1113,(R (R Z4837 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1956,Z5658,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,(R (R Z3998 u26 26) u90 90),Z332,Z332⟩,⟨Z1403,(R (R Z5242 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2076,(R Z5833 u126 126),Z2076,Z2076⟩,⟨Z2857,Z7754,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4428 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1581,(R (R Z5431 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u45 Z2306 45),Z6798,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z959,(R Z4644 u126 126),Z959,Z959⟩,⟨Z1756,(R Z5549 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z7101,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3373⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨Z1161,Z4879,Z1161,Z1161⟩,⟨(R Z1992 u70 70),Z5710,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2770,Z7612,Z2770,Z2770⟩⟩,⟨⟨Z351,Z4206,Z351,Z351⟩,⟨(R u124 Z1448 124),(R Z5275 u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2092,(R Z5871 u126 126),Z2092,Z2092⟩,⟨(R Z2889 u88 88),Z7800,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4454 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1603,(R Z5452 u126 126),Z1603,Z1603⟩,⟨(R u109 Z2326 109),Z6856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3184⟩,⟨⟨Z993,Z4718,Z993,Z993⟩,⟨(R u43 Z1792 43),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),(R (R Z7190 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1037 u88 88),Z4798,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1863,(R (R Z5618 u26 26) u90 90),Z1863,Z1863⟩,⟨(R Z2650 u60 60),Z7454,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R Z1196 u88 88),Z5208,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2038,(R Z5766 u126 126),Z2038,Z2038⟩,⟨Z2817,(R (R Z7659 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z414 1),Z4316,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1503,(R (R Z5341 u26 26) u90 90),Z1503,Z1503⟩,⟨Z2198,(R (R Z6460 u24 24) u88 88),Z2198,Z2198⟩,(R u43 Z3018 43)⟩,⟨⟨Z776,Z4536,Z776,Z776⟩,⟨Z1623,Z5490,Z1623,Z1623⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6942 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1090,(R Z4824 u126 126),Z1090,Z1090⟩,⟨(R u45 Z1892 45),(R (R Z5637 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,(R (R Z7511 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R Z272 u14 14),Z3879,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1365,Z5227,Z1365,Z1365⟩,⟨Z2058,(R Z5800 u126 126),Z2058,Z2058⟩,⟨Z2837,(R (R Z7681 u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R u78 Z1553 78),Z5378,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2234 107),Z6690,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z908 u26 26),Z4586,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5516 u26 26) u90 90),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z7005 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z4848,Z1128,Z1128⟩,⟨Z1966,Z5665,Z1966,Z1966⟩,⟨Z2731,(R (R Z7572 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z336,Z4010,Z336,Z336⟩,⟨Z1410,Z5247,Z1410,Z1410⟩,⟨Z2080,Z5843,Z2080,Z2080⟩,⟨(R Z2866 u24 24),Z7773,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R (R Z4432 u26 26) u90 90),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1585,(R (R Z5435 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u45 Z2312 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z970,(R Z4668 u126 126),Z970,Z970⟩,⟨Z1771,(R Z5579 u126 126),Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R (R Z7114 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3763,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1166,(R Z4887 u126 126),Z1166,Z1166⟩,⟨Z1996,(R Z5723 u126 126),Z1996,Z1996⟩,⟨Z2779,(R (R Z7637 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z355 16),Z4220,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5288,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨Z2096,(R (R (R Z6056 u24 24) u70 70) u88 88),Z2096,Z2096⟩,⟨Z2893,Z7810,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4466 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1607,Z5457,Z1607,Z1607⟩,⟨(R u45 Z2331 45),Z6862,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3235⟩,⟨⟨Z1003,Z4768,Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R (R Z5600 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,(R (R Z7237 u24 24) u88 88),Z2575,Z2575⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,Z4802,Z1042,Z1042⟩,⟨Z1870,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1870,Z1870⟩,⟨(R u124 Z2659 124),Z7465,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z2046,(R Z5772 u126 126),Z2046,Z2046⟩,⟨Z2821,(R (R Z7664 u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z449 65),Z4334,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1514,(R (R Z5345 u26 26) u90 90),Z1514,Z1514⟩,⟨(R Z2203 u108 108),(R (R Z6476 u24 24) u88 88),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u16 Z797 16),Z4554,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1631 16),(R Z5501 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u16 Z2455 16),(R Z6965 u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z4828 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u109 Z1924 109),(R (R Z5642 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2687 49),Z7541,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z309,Z3883,Z309,Z309⟩,⟨Z1382,Z5234,Z1382,Z1382⟩,⟨Z2062,Z5813,Z2062,Z2062⟩,⟨Z2841,(R (R Z7687 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4384,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1573,(R Z5410 u126 126),Z1573,Z1573⟩,⟨(R u107 Z2239 107),(R Z6723 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R Z931 u90 90),Z4600,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5521,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7015 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z4863,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R Z5678 u126 126),Z1972,Z1972⟩,⟨Z2749,Z7589,Z2749,Z2749⟩⟩,⟨⟨Z343,(R Z4044 u126 126),Z343,Z343⟩,⟨Z1418,Z5258,Z1418,Z1418⟩,⟨Z2084,(R Z5855 u126 126),Z2084,Z2084⟩,⟨Z2872,Z7779,Z2872,Z2872⟩⟩,⟨⟨Z618,(R (R Z4440 u26 26) u90 90),Z618,Z618⟩,⟨Z1589,(R (R Z5439 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u109 Z2316 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3162⟩,⟨⟨Z983,Z4692,Z983,Z983⟩,⟨Z1775,(R (R Z5587 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z7129,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3773,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1173 u24 24),Z4897,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2017,Z5743,Z2017,Z2017⟩,⟨(R Z2784 u126 126),(R (R Z7645 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z362 16),Z4240,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1468,Z5303,Z1468,Z1468⟩,⟨Z2100,(R (R Z6302 u24 24) u88 88),Z2100,Z2100⟩,⟨(R u113 Z2934 113),Z7822,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4484,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1611,Z5473,Z1611,Z1611⟩,⟨(R u45 Z2337 45),(R Z6888 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3241⟩,⟨⟨(R Z1010 u24 24),Z4779,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1833,(R (R Z5604 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7408,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1071,Z4808,Z1071,Z1071⟩,⟨Z1879,(R (R Z5627 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2664,(R (R Z7489 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1301 u90 90),Z5218,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2050,Z5778,Z2050,Z2050⟩,⟨Z2828,(R (R Z7669 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4342,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1518,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1518,Z1518⟩,⟨(R u43 Z2213 43),Z6502,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4562,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1644 16),(R Z5508 u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6973 u24 24) u70 70) u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R Z4832 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1939,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1939,Z1939⟩,⟨(R u113 Z2712 113),Z7552,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨Z1390,(R (R Z5238 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2066,(R Z5821 u126 126),Z2066,Z2066⟩,⟨Z2846,Z7743,Z2846,Z2846⟩⟩,⟨⟨(R u107 Z556 107),Z4420,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1577,(R Z5417 u126 126),Z1577,Z1577⟩,⟨(R u43 Z2244 43),(R (R Z6781 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨Z1731,Z5541,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R Z7033 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4871,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1983,(R Z5700 u126 126),Z1983,Z1983⟩,⟨Z2756,Z7604,Z2756,Z2756⟩⟩,⟨⟨Z347,Z4196,Z347,Z347⟩,⟨(R (R (R Z1439 u12 12) u26 26) u60 60),Z5268,(R (R (R Z1439 u12 12) u26 26) u60 60),(R (R (R Z1439 u12 12) u26 26) u60 60)⟩,⟨Z2088,(R Z5862 u126 126),Z2088,Z2088⟩,⟨Z2880,Z7790,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4448 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1599,Z5446,Z1599,Z1599⟩,⟨(R u109 Z2322 109),Z6849,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3180⟩,⟨⟨Z988,(R Z4704 u126 126),Z988,Z988⟩,⟨Z1781,(R (R Z5591 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z7149,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3464⟩⟩,⟨⟨⟨Z180,Z3799,Z180,Z180⟩,⟨Z1188,Z5194,Z1188,Z1188⟩,⟨Z2022,Z5754,Z2022,Z2022⟩,⟨Z2795,(R (R Z7651 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4262 u26 26) u90 90),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1490,Z5309,Z1490,Z1490⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6402 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2952,Z7839,Z2952,Z2952⟩⟩,⟨⟨Z724,Z4500,Z724,Z724⟩,⟨Z1615,(R Z5479 u126 126),Z1615,Z1615⟩,⟨(R u109 Z2360 109),(R Z6897 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3255⟩,⟨⟨Z1019,Z4787,Z1019,Z1019⟩,⟨Z1849,(R (R Z5609 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2612 113),(R (R Z7423 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z4794,Z1030,Z1030⟩,⟨Z1859,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1859,Z1859⟩,⟨Z2626,(R (R Z7429 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z186,Z3818,Z186,Z186⟩,⟨Z1193,Z5203,Z1193,Z1193⟩,⟨Z2029,Z5760,Z2029,Z2029⟩,⟨Z2809,(R (R Z7656 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4296,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1499,(R Z5338 u126 126),Z1499,Z1499⟩,⟨Z2176,(R (R Z6457 u24 24) u88 88),Z2176,Z2176⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1620,(R Z5486 u126 126),Z1620,Z1620⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,Z4816,Z1083,Z1083⟩,⟨(R Z1888 u108 108),(R (R Z5633 u26 26) u90 90),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2670,(R (R Z7506 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R Z269 u14 14),Z3876,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1360,Z5224,Z1360,Z1360⟩,⟨Z2055,Z5785,Z2055,Z2055⟩,⟨Z2834,(R (R Z7677 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4356,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1534,Z5372,Z1534,Z1534⟩,⟨(R u43 Z2225 43),Z6622,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3083 124)⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R Z5513 u26 26) u90 90),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R (R (R Z6979 u24 24) u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,Z4838,Z1114,Z1114⟩,⟨Z1959,(R Z5661 u126 126),Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z333,(R (R Z4000 u26 26) u90 90),Z333,Z333⟩,⟨Z1407,(R (R Z5243 u26 26) u90 90),Z1407,Z1407⟩,⟨Z2077,Z5834,Z2077,Z2077⟩,⟨(R Z2862 u24 24),Z7769,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4429 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1582,(R (R Z5432 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u45 Z2309 45),Z6803,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z967,Z4648,Z967,Z967⟩,⟨Z1768,Z5550,Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3760,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1163,(R Z4881 u126 126),Z1163,Z1163⟩,⟨(R Z1993 u70 70),Z5713,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2772,Z7618,Z2772,Z2772⟩⟩,⟨⟨Z352,Z4208,Z352,Z352⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5276,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨Z2093,(R (R Z5982 u24 24) u88 88),Z2093,Z2093⟩,⟨(R Z2890 u88 88),Z7803,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4456 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1604,Z5453,Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z6857,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3211⟩,⟨⟨Z997,Z4720,Z997,Z997⟩,⟨(R u43 Z1801 43),(R (R Z5597 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),Z7195,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),Z4799,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1864,(R (R Z5619 u26 26) u90 90),Z1864,Z1864⟩,⟨Z2651,Z7457,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R (R Z5209 u26 26) u90 90),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,Z5767,Z2041,Z2041⟩,⟨Z2818,(R (R Z7661 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4318 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1506,(R (R Z5342 u26 26) u90 90),Z1506,Z1506⟩,⟨Z2199,(R (R Z6462 u24 24) u88 88),Z2199,Z2199⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u16 Z785 16),Z4540,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1624,Z5493,Z1624,Z1624⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z4825,Z1091,Z1091⟩,⟨(R u45 Z1904 45),(R (R Z5638 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2674 124),Z7531,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z273 u14 14),Z3880,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1368,Z5229,Z1368,Z1368⟩,⟨Z2059,(R Z5809 u126 126),Z2059,Z2059⟩,⟨Z2838,(R (R Z7682 u24 24) u88 88),Z2838,Z2838⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4370 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u78 Z1559 78),(R Z5380 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2236 107),Z6698,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3091 124)⟩,⟨⟨Z921,Z4588,Z921,Z921⟩,⟨(R (R Z1676 u80 80) u88 88),(R (R Z5517 u26 26) u90 90),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z7010 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,Z4858,Z1130,Z1130⟩,⟨Z1967,Z5666,Z1967,Z1967⟩,⟨Z2734,(R (R Z7574 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z340,Z4012,Z340,Z340⟩,⟨Z1411,Z5248,Z1411,Z1411⟩,⟨Z2081,(R Z5848 u126 126),Z2081,Z2081⟩,⟨Z2867,Z7775,Z2867,Z2867⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4434 u26 26) u90 90),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1586,(R (R Z5436 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u109 Z2313 109),(R (R Z6821 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z979,Z4676,Z979,Z979⟩,⟨Z1772,Z5580,Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3412⟩⟩,⟨⟨⟨Z173,Z3764,Z173,Z173⟩,⟨Z1167,(R Z4892 u126 126),Z1167,Z1167⟩,⟨Z2003,(R Z5730 u126 126),Z2003,Z2003⟩,⟨(R Z2781 u126 126),(R (R Z7639 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z357,Z4224,Z357,Z357⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5290 u126 126),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨Z2097,(R (R Z6122 u24 24) u88 88),Z2097,Z2097⟩,⟨(R u49 Z2902 49),Z7811,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4468 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1608,Z5459,Z1608,Z1608⟩,⟨(R u45 Z2332 45),Z6870,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3236⟩,⟨⟨Z1004,Z4769,Z1004,Z1004⟩,⟨(R u107 Z1827 107),(R (R Z5601 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2576 49),Z7269,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z4804,Z1044,Z1044⟩,⟨Z1873,(R (R Z5624 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2660,Z7467,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3847,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1267,Z5214,Z1267,Z1267⟩,⟨Z2047,Z5773,Z2047,Z2047⟩,⟨Z2822,(R (R Z7666 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨Z1515,(R (R Z5346 u26 26) u90 90),Z1515,Z1515⟩,⟨(R Z2204 u108 108),(R (R Z6478 u24 24) u88 88),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1637 16),Z5502,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2456,(R Z6967 u70 70),Z2456,Z2456⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1100,(R (R Z4829 u26 26) u90 90),Z1100,Z1100⟩,⟨(R u109 Z1925 109),(R (R Z5643 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2694 49),Z7543,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z310,Z3884,Z310,Z310⟩,⟨Z1385,(R (R Z5235 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2063,(R Z5816 u126 126),Z2063,Z2063⟩,⟨Z2842,Z7704,Z2842,Z2842⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4392,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1574,Z5411,Z1574,Z1574⟩,⟨(R u107 Z2240 107),(R (R Z6736 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z932,Z4604,Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5522,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7018 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4864,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1975,(R Z5685 u126 126),Z1975,Z1975⟩,⟨Z2750,Z7597,Z2750,Z2750⟩⟩,⟨⟨Z344,Z4048,Z344,Z344⟩,⟨(R (R Z1434 u12 12) u26 26),Z5263,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨Z2085,Z5856,Z2085,Z2085⟩,⟨Z2874,Z7781,Z2874,Z2874⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4442 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1590,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1590,Z1590⟩,⟨(R u109 Z2317 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3169⟩,⟨⟨Z984,Z4694,Z984,Z984⟩,⟨Z1778,(R (R Z5588 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2549 113),Z7139,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3460⟩⟩,⟨⟨⟨Z177,Z3793,Z177,Z177⟩,⟨Z1185,(R Z4899 u126 126),Z1185,Z1185⟩,⟨Z2018,Z5746,Z2018,Z2018⟩,⟨(R Z2785 u126 126),(R (R Z7646 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4246 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1471,(R Z5305 u126 126),Z1471,Z1471⟩,⟨Z2101,(R (R Z6304 u24 24) u88 88),Z2101,Z2101⟩,⟨(R u113 Z2937 113),Z7827,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4492,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1612,Z5474,Z1612,Z1612⟩,⟨(R u109 Z2356 109),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3246⟩,⟨⟨(R Z1014 u24 24),(R Z4782 u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1837,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R Z7411 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,Z4809,Z1072,Z1072⟩,⟨Z1882,(R (R Z5628 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u124 Z2665 124),Z7492,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1302 u90 90),(R Z5220 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2051,Z5779,Z2051,Z2051⟩,⟨Z2830,(R (R Z7672 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4344,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1519,(R (R Z5351 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u43 Z2214 43),Z6554,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1647 u24 24),(R (R Z5509 u26 26) u90 90),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6974 u24 24) u70 70) u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,(R (R Z4833 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1943,(R (R Z5649 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7556,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,Z3990,Z329,Z329⟩,⟨Z1391,(R (R Z5239 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2067,Z5828,Z2067,Z2067⟩,⟨Z2851,Z7744,Z2851,Z2851⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4422 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1578,(R (R Z5418 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u43 Z2247 43),Z6785,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3105⟩,⟨⟨Z941,Z4624,Z941,Z941⟩,⟨Z1742,Z5544,Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R (R Z7070 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z1148,(R Z4874 u126 126),Z1148,Z1148⟩,⟨Z1986,Z5701,Z1986,Z1986⟩,⟨Z2757,Z7606,Z2757,Z2757⟩⟩,⟨⟨Z348,Z4200,Z348,Z348⟩,⟨(R u76 Z1445 76),Z5269,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2089,(R Z5864 u126 126),Z2089,Z2089⟩,⟨Z2883,Z7791,Z2883,Z2883⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4449 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1600,Z5447,Z1600,Z1600⟩,⟨(R u109 Z2323 109),Z6850,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3181⟩,⟨⟨Z989,Z4708,Z989,Z989⟩,⟨Z1782,(R (R Z5592 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z7159,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3800,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1189,(R (R Z5195 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2023,Z5755,Z2023,Z2023⟩,⟨Z2796,(R (R Z7652 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z376 u24 24),Z4266,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1493,(R Z5312 u126 126),Z1493,Z1493⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6404 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2963,Z7850,Z2963,Z2963⟩⟩,⟨⟨(R u16 Z732 16),(R Z4508 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1616,Z5480,Z1616,Z1616⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6902 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3258⟩,⟨⟨Z1023,Z4788,Z1023,Z1023⟩,⟨Z1850,(R (R Z5610 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z7424 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33631 ok33631)
