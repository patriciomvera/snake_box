import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s22094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7526983229984559317008) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 92363272126504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 950363985986175012) (lf 64327135043605) (lf 64327135043605)) (lf 3408183)) (node (node (lf 92919001325701) (lf 900799098767605776) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987412501) (lf 954857686519414828) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990891) (lf 8781695088973470040072) (lf 1990891) (lf 1990891)) (lf 3441009)) (node (node (lf 14295408787) (lf 7527091320773662916632) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 112158508154932) (lf 102816351084699) (lf 102816351084699)) (node (lf 110016382146554406048989228) (lf 7231970434992514236436) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878304192522305566)) (node (node (lf 303139) (lf 837756396002246686) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 102263038017594) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68727329366077) (lf 8560145031993947045938) (lf 68727329366077) (lf 68727329366077)) (lf 107214866481210))) (node (node (node (lf 1335435) (lf 774698308261478416) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 7822338313941447966760) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038938879508502) (lf 1062965523153518652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3195205)) (node (node (lf 11476787339) (lf 711652307095502872) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 927841584031383598) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906709733) (lf 828753594659684364) (lf 15906709733) (lf 15906709733)) (lf 3359103)) (node (node (lf 12282159239) (lf 83570400428056) (lf 12282159239) (lf 12282159239)) (node (lf 12685099180) (lf 837769594705231926) (lf 12685099180) (lf 12685099180)) (node (lf 16040935654) (lf 6936804524210208047140) (lf 16040935654) (lf 16040935654)) (lf 900827139401121836)) (node (node (lf 1026915284316102818) (lf 819742002056183838) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490495625) (lf 113258154016832) (lf 13490495625) (lf 13490495625)) (node (lf 3350935) (lf 8560145037491505184828) (lf 3350935) (lf 3350935)) (lf 13087244352))) (node (node (node (lf 13221568645) (lf 918813493921480720) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 927836086473228332) (lf 34637770711055) (lf 34637770711055)) (node (lf 1007699) (lf 6789068426640514777096) (lf 1007699) (lf 1007699)) (lf 3408207)) (node (node (lf 43433863667727) (lf 774702701878804504) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953558581) (lf 113258019799086) (lf 35737953558581) (lf 35737953558581)) (node (lf 15638257831) (lf 1071957873766367244) (lf 15638257831) (lf 15638257831)) (lf 819744752043212816)) (node (node (lf 1269787) (lf 927825094578389016) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 918834387998048310) (lf 69823216705583) (lf 69823216705583)) (node (lf 16846315699) (lf 9003074047650059616292) (lf 16846315699) (lf 16846315699)) (lf 10939662382)) (node (node (lf 1035927981061849222) (lf 7527172388865490616350) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153036) (lf 109959619510344) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3490073) (lf 113260637323342))) (node (node (node (lf 13356032135) (lf 7379535378184181071888) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 94565516705836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778271) (lf 8707628889501600137224) (lf 778271) (lf 778271)) (lf 3440987)) (node (node (lf 1140973577) (lf 954846689523777560) (lf 1140973577) (lf 1140973577)) (node (lf 34638710399027) (lf 102262098051124) (lf 34638710399027) (lf 34638710399027)) (node (lf 7449960491) (lf 7010564466812788293646) (lf 7449960491) (lf 7449960491)) (lf 878304192119652376)) (node (node (lf 1302559) (lf 7379472335485979164702) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 102262903406650) (lf 565315) (lf 565315)) (node (lf 2023669) (lf 7010591503803715354666) (lf 2023669) (lf 2023669)) (lf 13087244340)) (node (node (lf 11342766217) (lf 86869875228702) (lf 11342766217) (lf 11342766217)) (node (lf 1695949) (lf 116556554960980) (lf 1695949) (lf 1695949)) (lf 3211559) (lf 6715299469142098378768)))) (node (node (node (node (lf 155659) (lf 711647914283483152) (lf 155659) (lf 155659)) (node (lf 1053944578930204834) (lf 819747495453573160) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 102762974726246480931749908) (lf 950360687853895722) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3359035)) (node (node (lf 6198790635083801870468) (lf 918813497277120528) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 64325255864357) (lf 94566456623148) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990819) (lf 828740400519954444) (lf 1990819) (lf 1990819)) (lf 3277173)) (node (node (lf 954846693886673028) (lf 819738703521300504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 113258154016820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307833233612) (lf 6936723459416915230756) (lf 130307833233612) (lf 130307833233612)) (lf 918841536971112478)) (node (node (lf 1351843) (lf 927828389891833886) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 954873077803057216) (lf 13490512007) (lf 13490512007)) (node (lf 14020088513050675216444) (lf 7010609525898806263864) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 102265521160250))) (node (node (node (lf 7158066364012550996100) (lf 819734300642885648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 819749693805674540) (lf 15906218155) (lf 15906218155)) (node (lf 2023623) (lf 1098994320306765886) (lf 2023623) (lf 2023623)) (lf 3342661)) (node (node (lf 909820593553129611) (lf 711652308303462424) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015642841255) (lf 102258876825646) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443613413) (lf 846770192460890124) (lf 16443613413) (lf 16443613413)) (lf 3473791)) (node (node (lf 3825410069) (lf 7600959361861928157208) (lf 3825410069) (lf 3825410069)) (node (lf 35738356244511) (lf 954863182198341686) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407344877774) (lf 7010609514903689986084) (lf 131407344877774) (lf 131407344877774)) (lf 94566321848355)) (node (node (lf 1368103) (lf 7600896314765679738910) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8322416704) (lf 1663051) (lf 1663051)) (node (lf 3260681) (lf 8707746011679214305340) (lf 3260681) (lf 3260681)) (lf 109962102440008))) (node (node (node (lf 1105927) (lf 79173159125008) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 819749694476828716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608356753915930) (lf 6936714436824497684488) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3539279)) (node (node (lf 87420906365063) (lf 7527046284777389129752) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953558553) (lf 8456634414) (lf 35737953558553) (lf 35737953558553)) (node (lf 62129454243913) (lf 1071960072789655564) (lf 62129454243913) (lf 62129454243913)) (lf 107212047908880)) (node (node (lf 1269907) (lf 83571340345368) (lf 1269907) (lf 1269907)) (node (lf 69823216672799) (lf 927841587252805686) (lf 69823216672799) (lf 69823216672799)) (node (lf 68727329169461) (lf 7010591501604692099110) (lf 68727329169461) (lf 68727329169461)) (lf 100066497314868)) (node (node (lf 57727112241189) (lf 900806795349000222) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756131049668) (lf 954875278705459276) (lf 129756131049668) (lf 129756131049668)) (lf 3490079) (lf 116561319690324))) (node (node (node (lf 22541666230281) (lf 837748703044780048) (lf 22541666230281) (lf 22541666230281)) (node (lf 1089971177395601554) (lf 7600959372857044434988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 876647) (lf 7010591485112017682440) (lf 876647) (lf 876647)) (lf 3162467)) (node (node (lf 1187983) (lf 819738698689445912) (lf 1187983) (lf 1187983)) (node (lf 94902964506261946789871642) (lf 112155286831156) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15906726059) (lf 8560136005003482988558) (lf 15906726059) (lf 15906726059)) (lf 918841536568459288)) (node (node (lf 105014031999119) (lf 774706004842872862) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 900822188511789114) (lf 1613893) (lf 1613893)) (node (lf 16443580601) (lf 7010609518202224869418) (lf 16443580601) (lf 16443580601)) (lf 100066497396790)) (node (node (lf 11342749833) (lf 774711499179786280) (lf 11342749833) (lf 11342749833)) (node (lf 1695889) (lf 950352988990685192) (lf 1695889) (lf 1695889)) (lf 3195179) (lf 7526956208386795044880)))) (node (node (node (node (lf 1204357) (lf 756683910691487760) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 837761893963087912) (lf 33538124898341) (lf 33538124898341)) (node (lf 134154714497172) (lf 1044951123436044330) (lf 134154714497172) (lf 134154714497172)) (lf 3277117)) (node (node (lf 7379454317793767399558) (lf 927820696531877904) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1499191) (lf 112155286732846) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 801730896981164044) (lf 7852597349) (lf 7852597349)) (lf 3219847)) (node (node (lf 3691241495) (lf 7600896311467144855576) (lf 3691241495) (lf 3691241495)) (node (lf 68723839311931) (lf 8322416692) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307430383788) (lf 6789167521225479897124) (lf 130307430383788) (lf 130307430383788)) (lf 107212987826206)) (node (node (lf 1351717) (lf 6863008537417445982238) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 927853678659469376) (lf 57729259970569) (lf 57729259970569)) (node (lf 14093884496544902398014) (lf 8707718987882426777656) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 112161125400640))) (node (node (node (lf 4630585349) (lf 954842291477266448) (lf 4630585349) (lf 4630585349)) (node (lf 15906349229) (lf 918828887084220460) (lf 15906349229) (lf 15906349229)) (node (lf 5973385289) (lf 846751500762972168) (lf 5973385289) (lf 5973385289)) (lf 3490121)) (node (node (lf 9887797105876965343236) (lf 7822131139562495524888) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802505322663) (lf 112155286831150) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443547813) (lf 1071950177184858124) (lf 16443547813) (lf 16443547813)) (lf 734170311808974864)) (node (node (lf 84122774184073) (lf 900803496814116888) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 7600959378354602573878) (lf 69823350956087) (lf 69823350956087)) (node (lf 202317723713640) (lf 8781496945983028166692) (lf 202317723713640) (lf 202317723713640)) (lf 94568939765804)) (node (node (lf 88859811084653856798556166) (lf 837756400565698590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 918844283468480584) (lf 15772278987) (lf 15772278987)) (node (lf 3195149) (lf 9003074060844199149628) (lf 3195149) (lf 3195149)) (lf 954875282128011340))) (node (node (node (lf 9597689991) (lf 7379517363785671557136) (lf 9597689991) (lf 9597689991)) (node (lf 1409168) (lf 819749697698054188) (lf 1409168) (lf 1409168)) (node (lf 1663131) (lf 8707601867903835865096) (lf 1663131) (lf 1663131)) (lf 3473749)) (node (node (lf 7600770206283894702214) (lf 774702707247513624) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953443865) (lf 927841584031383604) (lf 35737953443865) (lf 35737953443865)) (node (lf 108807456308923179341512744) (lf 1071961172301299724) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 89619862355984)) (node (node (lf 10671579275) (lf 6715371534432717832222) (lf 10671579275) (lf 10671579275)) (node (lf 12819316918) (lf 100063880544310) (lf 12819316918) (lf 12819316918)) (node (lf 2023543) (lf 8560136018197622521894) (lf 2023543) (lf 2023543)) (lf 112161125400628)) (node (node (lf 31338833158153) (lf 918821193724297246) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339945998) (lf 112158642667596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3277089) (lf 13087244400))) (node (node (node (lf 79791760605864921497911300) (lf 918813493921579024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579237) (lf 7600977387255553949740) (lf 31339638579237) (lf 31339638579237)) (node (lf 1892581) (lf 8781478916191355863048) (lf 1892581) (lf 1892581)) (lf 3309929)) (node (node (lf 10134659219) (lf 918817891967991832) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559987) (lf 8322023476) (lf 105016045559987) (lf 105016045559987)) (node (lf 16846250155) (lf 8781505941087655018510) (lf 16846250155) (lf 16846250155)) (lf 83571339714584)) (node (node (lf 104464276177038) (lf 819741997224280094) (lf 104464276177038) (lf 104464276177038)) (node (lf 97926681115943859833552900) (lf 918836587021303866) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523849851) (lf 8707718980185845383210) (lf 8523849851) (lf 8523849851)) (lf 927848737836482614)) (node (node (lf 128104447385737) (lf 7822194198753371848744) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646737) (lf 1062965519663857672) (lf 1646737) (lf 1646737)) (lf 3359023) (lf 684626316653428752)))) (node (node (node (node (lf 1204359) (lf 774698305040252944) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 927833887450071080) (lf 59927477723179) (lf 59927477723179)) (node (lf 679959) (lf 855781791305809970) (lf 679959) (lf 679959)) (lf 3440961)) (node (node (lf 1812045835) (lf 79173159616528) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855654) (lf 8321925166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315693605) (lf 882795691481792524) (lf 7315693605) (lf 7315693605)) (lf 3441021)) (node (node (lf 12282175639) (lf 900803493190172696) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311917) (lf 7527109351664846848054) (lf 68723839311917) (lf 68723839311917)) (node (lf 69826572574767) (lf 8707628904894762926116) (lf 69826572574767) (lf 69826572574767)) (lf 107212987940894)) (node (node (lf 88255274378863047984037892) (lf 7600878300367170224158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 112158642372672) (lf 13490512069) (lf 13490512069)) (node (lf 3219847) (lf 8707908139066776682552) (lf 3219847) (lf 3219847)) (lf 116561319460928))) (node (node (node (lf 4630683653) (lf 819734300642934800) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 94566321864748) (lf 61026049810471) (lf 61026049810471)) (node (lf 761931) (lf 6789041405042750504968) (lf 761931) (lf 761931)) (lf 3457357)) (node (node (lf 1171471) (lf 6346436649659320827928) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 8456241198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7449944167) (lf 855785088431357964) (lf 7449944167) (lf 7449944167)) (lf 878288798419763216)) (node (node (lf 101165338640532) (lf 918817895189413912) (lf 101165338640532) (lf 101165338640532)) (node (lf 34638576148527) (lf 7600977392753112088630) (lf 34638576148527) (lf 34638576148527)) (node (lf 8255332403) (lf 9002866882067200196644) (lf 8255332403) (lf 8255332403)) (lf 102259078152238)) (node (node (lf 819747502366670982) (lf 954849988058808350) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928551710789) (lf 954873079682203720) (lf 59928551710789) (lf 59928551710789)) (node (lf 3162383) (lf 8781713133058793504830) (lf 3162383) (lf 3162383)) (lf 112163273277516))) (node (node (node (lf 10134610055) (lf 819734304535265296) (lf 10134610055) (lf 10134610055)) (node (lf 32439284441139) (lf 900814488306450476) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (lf 3424599)) (node (node (lf 927828394254614662) (lf 83567179055128) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416639129) (lf 102258876825652) (lf 12416639129) (lf 12416639129)) (node (lf 1049465172316979368) (lf 8781388847497343172622) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 878288798956634136)) (node (node (lf 12617728148) (lf 756691607272882206) (lf 12617728148) (lf 12617728148)) (node (lf 4362592317) (lf 918836583665762362) (lf 4362592317) (lf 4362592317)) (node (lf 2023655) (lf 8781713119864653971494) (lf 2023655) (lf 2023655)) (lf 116559171977268)) (node (node (lf 11342766245) (lf 927828393113272350) (lf 11342766245) (lf 11342766245)) (node (lf 16040714383) (lf 954876379156611150) (lf 16040714383) (lf 16040714383)) (lf 3260709) (lf 5829855753602429288464))) (node (node (node (lf 84122371432583) (lf 79173159223312) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538661834773) (lf 7822347323339725979692) (lf 33538661834773) (lf 33538661834773)) (node (lf 1876131) (lf 8560145008904202862600) (lf 1876131) (lf 1876131)) (lf 3342701)) (node (node (lf 1220629) (lf 83571339853848) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 109959619084340) (lf 138001394393259) (lf 138001394393259)) (node (lf 68727060930637) (lf 7010564470111323176980) (lf 68727060930637) (lf 68727060930637)) (lf 89620801290270)) (node (node (lf 4362280977) (lf 86868935163934) (lf 4362280977) (lf 4362280977)) (node (lf 8412670172896167502018) (lf 927843786276061242) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523833403) (lf 8560118010396182773810) (lf 8523833403) (lf 8523833403)) (lf 107214598537270)) (node (node (lf 8560118005452542083208) (lf 92363272077352) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1728707) (lf 950352989393338382) (lf 1728707) (lf 1728707)) (lf 3227955) (lf 6715326490739862650896))))) (node (node (node (node (node (lf 90117) (lf 7600770206279531741200) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 918826688061014056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400632900) (lf 950352991003951142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3424567)) (node (node (lf 110511187370117) (lf 7600977371862391160848) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538930286629) (lf 954857687324721196) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925315) (lf 8781713103371979554824) (lf 1925315) (lf 1925315)) (lf 3457393)) (node (node (lf 10268876933) (lf 7600878297068635340824) (lf 10268876933) (lf 10268876933)) (node (lf 138001260109995) (lf 112158642372660) (lf 138001260109995) (lf 138001260109995)) (node (lf 110016824868412175078228012) (lf 8707709960891962720276) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 89620801388574)) (node (node (lf 319523) (lf 86865713987614) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 102263038115898) (lf 1630279) (lf 1630279)) (node (lf 68726792364093) (lf 8707718984583891894322) (lf 68726792364093) (lf 68726792364093)) (lf 918841538850160698))) (node (node (node (lf 1597579) (lf 774698309066784784) (lf 1597579) (lf 1597579)) (node (lf 59927477723149) (lf 954855488435683368) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728711) (lf 950367286265937982) (lf 1728711) (lf 1728711)) (lf 3227973)) (node (node (lf 13624270987) (lf 711652307498156056) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091751) (lf 100063074762798) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443580645) (lf 846767993437601804) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 83571205734424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 900819985864589366) (lf 1564735) (lf 1564735)) (node (lf 131407344877774) (lf 7010591500505180471332) (lf 131407344877774) (lf 131407344877774)) (lf 918841537910636588)) (node (node (lf 8412490009117514285188) (lf 837756396404949022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 116555749425216) (lf 128106595131529) (lf 128106595131529)) (node (lf 3514795) (lf 8707718990081450033212) (lf 3514795) (lf 3514795)) (lf 10939777088))) (node (node (node (lf 11074183301) (lf 927820693310439440) (lf 11074183301) (lf 11074183301)) (node (lf 61027123585063) (lf 94565516607532) (lf 61027123585063) (lf 61027123585063)) (node (lf 1007691) (lf 8707529810309797806088) (lf 1007691) (lf 1007691)) (lf 3440975)) (node (node (lf 81604190059559036492267526) (lf 6715389545532692463640) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772813353) (lf 116555749425198) (lf 31339772813353) (lf 31339772813353)) (node (lf 16040911015) (lf 882808885621522444) (lf 16040911015) (lf 16040911015)) (lf 878301992559493136)) (node (node (lf 3959676955) (lf 954846691403137048) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 7822347328837284118582) (lf 69823216705567) (lf 69823216705567)) (node (lf 2007157) (lf 6789167522324991524902) (lf 2007157) (lf 2007157)) (lf 13087146030)) (node (node (lf 1384489) (lf 7600959365160463040542) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601103884) (lf 7822347340931912024140) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3359007) (lf 113262784806990))) (node (node (node (lf 7305658333200028598407) (lf 7527109330774125920272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 94566322012204) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 843877) (lf 6789203534629336137736) (lf 843877) (lf 843877)) (lf 3490139)) (node (node (lf 1140957193) (lf 83570400280600) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399019) (lf 102262903357492) (lf 34638710399019) (lf 34638710399019)) (node (lf 16040960235) (lf 8707691943194918322190) (lf 16040960235) (lf 16040960235)) (lf 89620398735384)) (node (node (lf 2080595983) (lf 7527046288075924013086) (lf 2080595983) (lf 2080595983)) (node (lf 1614019) (lf 102263037624378) (lf 1614019) (lf 1614019)) (node (lf 2023609) (lf 7231952432688632627242) (lf 2023609) (lf 2023609)) (lf 10939777076)) (node (node (lf 15637749927) (lf 86869875327006) (lf 15637749927) (lf 15637749927)) (node (lf 13893214353) (lf 116556689178708) (lf 13893214353) (lf 13893214353)) (lf 3227943) (lf 6862873421732043227152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 711647914417700880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 7822239234749645635624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 134704470204565) (lf 950362886877184042) (lf 134704470204565) (lf 134704470204565)) (lf 3391803)) (node (node (lf 7379382255801213173892) (lf 7822347307946563190800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538661720085) (lf 94566456721452) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929278100447367282850) (lf 846754799297871884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 1237015) (lf 837753097870065688) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 116555749425204) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307833233580) (lf 8560036937906308562980) (lf 130307833233580) (lf 130307833233580)) (lf 927848736225869854)) (node (node (lf 1368227) (lf 86868935213086) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 109958679560256) (lf 13893165191) (lf 13893165191)) (node (lf 14020088513050138345532) (lf 8560136028093227171896) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 107214866989114))) (node (node (node (lf 872488965) (lf 837748699420803088) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 837764092583591980) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630359) (lf 1071972722945146948) (lf 1630359) (lf 1630359)) (lf 3375433)) (node (node (lf 42332338626565) (lf 7379409281792660979736) (lf 42332338626565) (lf 42332338626565)) (node (lf 105015642841239) (lf 102262098051118) (lf 105015642841239) (lf 105015642841239)) (node (lf 15906676933) (lf 855777391849848844) (lf 15906676933) (lf 15906676933)) (lf 3506559)) (node (node (lf 31337759285257) (lf 7822320290746845429784) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956091) (lf 100063074844726) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129856946281) (lf 7231970443788607258660) (lf 62129856946281) (lf 62129856946281)) (lf 94568939749420)) (node (node (lf 30239724216359) (lf 7822257243650597011486) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302231115) (lf 8456634432) (lf 5302231115) (lf 5302231115)) (node (lf 3293449) (lf 8707908141265799938108) (lf 3293449) (lf 3293449)) (lf 109964249923656))) (node (node (node (lf 1006706695) (lf 79173293342736) (lf 1006706695) (lf 1006706695)) (node (lf 11611218065) (lf 7379517379178834346028) (lf 11611218065) (lf 11611218065)) (node (lf 1728715) (lf 7010501413119470108680) (lf 1728715) (lf 1728715)) (lf 3375445)) (node (node (lf 113810124955787) (lf 7600833261072361553944) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953542185) (lf 8456732718) (lf 35737953542185) (lf 35737953542185)) (node (lf 62129454227529) (lf 1098981670956531724) (lf 62129454227529) (lf 62129454227529)) (lf 927848735286345744)) (node (node (lf 1269899) (lf 83571340443672) (lf 1269899) (lf 1269899)) (node (lf 69823216607263) (lf 954863184077553718) (lf 69823216607263) (lf 69823216607263)) (node (lf 13724904574675183108148) (lf 8560118003799113007142) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10939269172)) (node (node (lf 31338833174537) (lf 7600977379558972555294) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 954875279510765644) (lf 1695823) (lf 1695823)) (lf 3522847) (lf 116561319788628))) (node (node (node (lf 40133852274697) (lf 837748703850086416) (lf 40133852274697) (lf 40133852274697)) (node (lf 1089973376418857106) (lf 900814490990870572) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942183) (lf 7231952413996934955016) (lf 942183) (lf 942183)) (lf 3228003)) (node (node (lf 1187977) (lf 837753097467363352) (lf 1187977) (lf 1187977)) (node (lf 94905178124558541550665770) (lf 113254932676660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16846282987) (lf 8707709957593427836942) (lf 16846282987) (lf 16846282987)) (lf 927848735823216664)) (node (node (lf 87421510402190) (lf 774706005648179230) (lf 87421510402190) (lf 87421510402190)) (node (lf 46734412161093) (lf 7822338323837052616762) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908921) (lf 7231970447087142141994) (lf 1908921) (lf 1908921)) (lf 107214598045750)) (node (node (lf 15637749925) (lf 7379472340983537303592) (lf 15637749925) (lf 15637749925)) (node (lf 1679561) (lf 828737103797354504) (lf 1679561) (lf 1679561)) (lf 3244331) (lf 7600743184681767469072)))) (node (node (node (node (lf 1335429) (lf 774698303832293392) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 837761897989619752) (lf 24741897609229) (lf 24741897609229)) (node (lf 729159) (lf 1062965521945559082) (lf 729159) (lf 729159)) (lf 3350935)) (node (node (lf 7379454317793767399556) (lf 954842293356625936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339772796967) (lf 113254932578350) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258149) (lf 828752495148040204) (lf 7047258149) (lf 7047258149)) (lf 3375485)) (node (node (lf 10268893331) (lf 837753101091291160) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860085) (lf 8456634420) (lf 68723570860085) (lf 68723570860085)) (node (lf 1957999) (lf 6936741473815424745508) (lf 1957999) (lf 1957999)) (lf 89620801880094)) (node (node (lf 29140078370853) (lf 819741997895434270) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098123534404) (lf 954875276826345536) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 14093884496544365527102) (lf 8781505964177399201848) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 112163272884288))) (node (node (node (lf 1409392645) (lf 79172353769488) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674276) (lf 927836086473179180) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5973385241) (lf 855758700151930888) (lf 5973385241) (lf 5973385241)) (lf 3375437)) (node (node (lf 9887797121270329483274) (lf 711652311524687896) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7010591510958326464662) (lf 113254932676654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369543845) (lf 846774590507466764) (lf 15369543845) (lf 15369543845)) (lf 684626312694005776)) (node (node (lf 101715094462601) (lf 7600977376260437671960) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356146207) (lf 900819988549009462) (lf 35738356146207) (lf 35738356146207)) (node (lf 202317723697256) (lf 8560145024297365651492) (lf 202317723697256) (lf 202317723697256)) (lf 107213927465004)) (node (node (lf 88859811120682653817520134) (lf 900806791725056030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 918844283602698312) (lf 13893197963) (lf 13893197963)) (node (lf 3244301) (lf 8707746012778725933118) (lf 3244301) (lf 3244301)) (lf 954875284275494988))) (node (node (node (lf 10134560903) (lf 7527091316375616405520) (lf 10134560903) (lf 10134560903)) (node (lf 1376400) (lf 819749698503360556) (lf 1376400) (lf 1376400)) (node (lf 2056347) (lf 8781388844198808289288) (lf 2056347) (lf 2056347)) (lf 3490133)) (node (node (lf 927820697673220230) (lf 83566373748760) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11511025036863824265240) (lf 100063074762804) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 13282128667113555558440) (lf 1071986461069115404) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 107212048400400)) (node (node (lf 12550660251) (lf 756691603112132638) (lf 12550660251) (lf 12550660251)) (node (lf 105015844192414) (lf 100064014762038) (lf 105015844192414) (lf 105015844192414)) (node (lf 8523800679) (lf 8707709970787567370278) (lf 8523800679) (lf 8523800679)) (lf 112163272884276)) (node (node (lf 57728185999397) (lf 918821193858514974) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920488879339913230) (lf 112158642765900) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3178789) (lf 10939777136))) (node (node (node (lf 79791760605869319544422404) (lf 927820693310537744) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638579221) (lf 918828889500385324) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925349) (lf 9002839845076273135624) (lf 1925349) (lf 1925349)) (lf 3342697)) (node (node (lf 12013707411) (lf 927825091356950552) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559979) (lf 8456241204) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772246187) (lf 8781695092272004923406) (lf 15772246187) (lf 15772246187)) (lf 89620399243288)) (node (node (lf 2080579601) (lf 837756396002197534) (lf 2080579601) (lf 2080579601)) (node (lf 117111478853765) (lf 7822347331036307374138) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389615675) (lf 8781713122063677227050) (lf 8389615675) (lf 8389615675)) (lf 954870335600754742)) (node (node (lf 12416524425) (lf 774711502401011752) (lf 12416524425) (lf 12416524425)) (node (lf 113263389507728) (lf 116009885581324) (lf 113263389507728) (lf 113263389507728)) (lf 3457327) (lf 6346391609265000529936)))) (node (node (node (node (lf 1335431) (lf 7379472327789397770256) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 954855485616947240) (lf 59926403964941) (lf 59926403964941)) (node (lf 974919) (lf 950363986925699122) (lf 974919) (lf 974919)) (lf 3473729)) (node (node (lf 2885787659) (lf 79173293834256) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 8456142894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 1044925280483049484) (lf 7852564549) (lf 7852564549)) (lf 3473789)) (node (node (lf 10671546515) (lf 918817891968090136) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 7600896327959819272246) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129856700463) (lf 8781415881189735350308) (lf 62129856700463) (lf 62129856700463)) (lf 92369916493864)) (node (node (lf 88255274414891845003001860) (lf 7822239229252087496734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 954876376337989696) (lf 15638012103) (lf 15638012103)) (node (lf 3227907) (lf 8781713129760258621496) (lf 3227907) (lf 3227907)) (lf 10939662400))) (node (node (node (lf 4630814725) (lf 837748699420852240) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743823) (lf 94566456082476) (lf 34637770743823) (lf 34637770743823)) (node (lf 1007709) (lf 6936615357632695353352) (lf 1007709) (lf 1007709)) (lf 3490125)) (node (node (lf 25840603766799) (lf 756688304577249304) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651826838) (lf 954875276826345518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 882806686598234124) (lf 7047274535) (lf 7047274535)) (lf 878296495001272336)) (node (node (lf 828746454143238280) (lf 918817895323631640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576148511) (lf 7822338321638029361206) (lf 34638576148511) (lf 34638576148511)) (node (lf 16846332147) (lf 8707745998485074772004) (lf 16846332147) (lf 16846332147)) (lf 10939269166)) (node (node (lf 1035927981128999074) (lf 86868935311390) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551661581) (lf 954873080621727816) (lf 59928551661581) (lf 59928551661581)) (lf 3293455) (lf 112161125810252))) (node (node (node (lf 11208351879) (lf 819734305340571664) (lf 11208351879) (lf 11208351879)) (node (lf 63225878454323) (lf 918828887084367916) (lf 63225878454323) (lf 63225878454323)) (node (lf 8389369933) (lf 8781397851398063046664) (lf 8389369933) (lf 8389369933)) (lf 3490135)) (node (node (lf 1187857) (lf 900803493190025240) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 918836583665713204) (lf 12416524441) (lf 12416524441)) (node (lf 1925227) (lf 6936723447322287325198) (lf 1925227) (lf 1925227)) (lf 878296495538143256)) (node (node (lf 1540250) (lf 774706000413687838) (lf 1540250) (lf 1540250)) (node (lf 4362592313) (lf 927843783054721082) (lf 4362592313) (lf 4362592313)) (node (lf 2023607) (lf 7010564482205951082538) (lf 2023607) (lf 2023607)) (lf 10939662388)) (node (node (lf 101716168335525) (lf 954849989938020382) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813078204559) (lf 113258020077646) (lf 113813078204559) (lf 113813078204559)) (lf 3309861) (lf 6346364587667236257808))) (node (node (node (lf 92919001325703) (lf 79173293441040) (lf 92919001325703) (lf 92919001325703)) (node (lf 64325524299827) (lf 927836088755142700) (lf 64325524299827) (lf 64325524299827)) (node (lf 1925351) (lf 8707718961494147710984) (lf 1925351) (lf 1925351)) (lf 3285391)) (node (node (lf 46732801155093) (lf 6863008534118911098904) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276715) (lf 927853678659469364) (lf 105015911276715) (lf 105015911276715)) (node (lf 68727060930605) (lf 7010591491709087449108) (lf 68727060930605) (lf 68727060930605)) (lf 107212987334686)) (node (node (lf 1297071879068254224) (lf 86869740470302) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 7822338331541218279556) (lf 954865383100809274) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846315707) (lf 8707691962986127622194) (lf 16846315707) (lf 16846315707)) (lf 100066497904694)) (node (node (lf 1400875) (lf 954855485616799784) (lf 1400875) (lf 1400875)) (node (lf 1990867) (lf 950352989795991572) (lf 1990867) (lf 1990867)) (lf 3391797) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 90119) (lf 7822131135164449013776) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 92367298658344) (lf 129205167038635) (lf 129205167038635)) (node (lf 102762089264516544363790356) (lf 950363986120392742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3522871)) (node (node (lf 92919001391241) (lf 7822338300747308433424) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524332597) (lf 954857687458938924) (lf 64325524332597) (lf 64325524332597)) (node (lf 1925283) (lf 738668406630367244) (lf 1925283) (lf 1925283)) (lf 3482023)) (node (node (lf 14295441557) (lf 819738702581776408) (lf 14295441557) (lf 14295441557)) (node (lf 7010609527555859234970) (lf 113257214492724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 130307900154029) (lf 8781505944386189901844) (lf 130307900154029) (lf 130307900154029)) (lf 107212987432990)) (node (node (lf 352291) (lf 900806791724957726) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 918844280247222336) (lf 5302198343) (lf 5302198343)) (node (lf 14020088513050675347548) (lf 8781505960878864318514) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 927848738104918074))) (node (node (node (lf 1335443) (lf 774698309201002512) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 92367433465896) (lf 11611234469) (lf 11611234469)) (node (lf 2023635) (lf 1062965523287736382) (lf 2023635) (lf 2023635)) (lf 3260741)) (node (node (lf 11476885643) (lf 6715326495137909162008) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 100063880069166) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638241477) (lf 801734195516096524) (lf 15638241477) (lf 15638241477)) (lf 3408255)) (node (node (lf 1253401) (lf 83571339952152) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 918834384642506806) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040935630) (lf 8560118002699601379364) (lf 16040935630) (lf 16040935630)) (lf 927848737165393964)) (node (node (lf 1026913085091496068) (lf 7379535385880762466334) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012041) (lf 116556554731584) (lf 15638012041) (lf 15638012041)) (node (lf 3178761) (lf 8781505966376422457404) (lf 3178761) (lf 3178761)) (lf 13087260736))) (node (node (node (lf 13221666949) (lf 954842291477315600) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 94566321913900) (lf 61026049777679) (lf 61026049777679)) (node (lf 614427) (lf 6125057697579801018376) (lf 614427) (lf 614427)) (lf 3457359)) (node (node (lf 81605370723237347941498886) (lf 774702703086764056) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772813337) (lf 116556688949294) (lf 31339772813337) (lf 31339772813337)) (node (lf 15503777959) (lf 1044938474622779404) (lf 15503777959) (lf 15503777959)) (lf 878304191582781456)) (node (node (lf 3959644171) (lf 954846692342661144) (lf 3959644171) (lf 3959644171)) (node (lf 34638307647519) (lf 927841586313281590) (lf 34638307647519) (lf 34638307647519)) (node (lf 68727329415221) (lf 6936741474914936373286) (lf 68727329415221) (lf 68727329415221)) (lf 13087244334)) (node (node (lf 31338833174565) (lf 900806794409476126) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906480331) (lf 927853681746493516) (lf 15906480331) (lf 15906480331)) (lf 3440927) (lf 113262784905294))) (node (node (node (lf 1122313) (lf 7600896307069098344464) (lf 1122313) (lf 1122313)) (node (lf 837769598262853778) (lf 94566456229932) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 876645) (lf 7010564463514253410312) (lf 876645) (lf 876645)) (lf 3318163)) (node (node (lf 9731956873) (lf 83571205586968) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487979) (lf 102263037575220) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846266603) (lf 7010609502809062080526) (lf 16846266603) (lf 16846266603)) (lf 107212584779800)) (node (node (lf 4228112399) (lf 7600833264370896437278) (lf 4228112399) (lf 4228112399)) (node (lf 1630403) (lf 900822187572265018) (lf 1630403) (lf 1630403)) (node (lf 2007273) (lf 8560118005998136262698) (lf 2007273) (lf 2007273)) (lf 837769597188259894)) (node (node (lf 128104447402121) (lf 774711498374479912) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695945) (lf 116556689277012) (lf 1695945) (lf 1695945)) (lf 3309863) (lf 684626312492679184)))) (node (node (node (node (lf 1106053) (lf 6346436645261274316816) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 819747498674798632) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134154714497220) (lf 950363986388828202) (lf 134154714497220) (lf 134154714497220)) (lf 3522875)) (node (node (lf 7379454313395251101828) (lf 927820695592353808) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325524299813) (lf 4295393326) (lf 64325524299813) (lf 64325524299813)) (node (lf 1876069) (lf 855761998686830604) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 2080579607) (lf 7379535382582227583000) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 116556554731572) (lf 1548349) (lf 1548349)) (node (lf 1067481769849749676) (lf 8781397866791225835556) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 954870333990141982)) (node (node (lf 1400995) (lf 86869740519454) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 109959484866624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14020088509751603462204) (lf 8707709980683172020280) (lf 14020088509751603462204) (lf 14020088509751603462204)) (lf 109962102112320))) (node (node (node (lf 1409359877) (lf 79169132544016) (lf 1409359877) (lf 1409359877)) (node (lf 12684992677) (lf 94562295332908) (lf 12684992677) (lf 12684992677)) (node (lf 2023575) (lf 738665108095467528) (lf 2023575) (lf 2023575)) (lf 3408201)) (node (node (lf 42334217707533) (lf 7526983234382605828120) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617327796375) (lf 102262903357486) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906676901) (lf 1044928579017981964) (lf 15906676901) (lf 15906676901)) (lf 3539327)) (node (node (lf 3825410057) (lf 900803495874592792) (lf 3825410057) (lf 3825410057)) (node (lf 35738356211759) (lf 100063880151094) (lf 35738356211759) (lf 35738356211759)) (node (lf 1657386792662171752) (lf 8560136017098110894116) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 94566322036780)) (node (node (lf 88858040197222780681601030) (lf 837756399626174494) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 8456732736) (lf 15772262603) (lf 15772262603)) (node (lf 3326217) (lf 8781695117560772362300) (lf 3326217) (lf 3326217)) (lf 109962102554696))) (node (node (node (lf 2617319431) (lf 6863008529720864587792) (lf 2617319431) (lf 2617319431)) (node (lf 11544101008) (lf 7527091331768779194412) (lf 11544101008) (lf 11544101008)) (node (lf 2056403) (lf 7231862342004387381256) (lf 2056403) (lf 2056403)) (lf 3391829)) (node (node (lf 113810124955783) (lf 774702706307989528) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953542169) (lf 100059853537332) (lf 35737953542169) (lf 35737953542169)) (node (lf 62129453998121) (lf 1044939574134423564) (lf 62129453998121) (lf 62129453998121)) (lf 89619862257680)) (node (node (lf 1532059) (lf 6346436652957855711262) (lf 1532059) (lf 1532059)) (node (lf 105015911309471) (lf 954863184882860086) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547861) (lf 7010609516003201613862) (lf 16443547861) (lf 16443547861)) (lf 13086752820)) (node (node (lf 57728185999399) (lf 7822338308443889827870) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339946054) (lf 954875279644983372) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3178785) (lf 116561319805012))) (node (node (node (lf 40134926082057) (lf 837748703984304144) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061901273685835922) (lf 900814491796176940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942187) (lf 8560117987306438590472) (lf 942187) (lf 942187)) (lf 3342691)) (node (node (lf 1204243) (lf 83567179104280) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 116553870213172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040943819) (lf 8781496933888400261134) (lf 16040943819) (lf 16040943819)) (lf 107212585173016)) (node (node (lf 104464276209814) (lf 774706005782396958) (lf 104464276209814) (lf 104464276209814)) (node (lf 97926681079912863791333380) (lf 918836586081779770) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135256306679992) (lf 8560136020396645777450) (lf 135256306679992) (lf 135256306679992)) (lf 918841538581725238)) (node (node (lf 101716168319113) (lf 7527046293573482151976) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758963857) (lf 950360685572194312) (lf 13758963857) (lf 13758963857)) (lf 3309867) (lf 684626315713904656)))) (node (node (node (node (lf 1597573) (lf 774698304234946576) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 900812289283194920) (lf 59926403964965) (lf 59926403964965)) (node (lf 974937) (lf 1071972721200316458) (lf 974937) (lf 974937)) (lf 3375425)) (node (node (lf 1138699) (lf 954842294161932304) (lf 1138699) (lf 1138699)) (node (lf 34638441930791) (lf 116553870114862) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852630117) (lf 846766893925957644) (lf 7852630117) (lf 7852630117)) (lf 3391869)) (node (node (lf 10671562903) (lf 837753101896597528) (lf 10671562903) (lf 10671562903)) (node (lf 35738221977645) (lf 8456732724) (lf 35738221977645) (lf 35738221977645)) (node (lf 69826572574827) (lf 7010528450110397169700) (lf 69826572574827) (lf 69826572574827)) (lf 107212987924510)) (node (node (lf 88253503491431971867082756) (lf 7379517371482252951582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460469257547055112) (lf 112157702848576) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 14093884494345342271550) (lf 9002866893062316474424) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 113260637044800))) (node (node (node (lf 2483134469) (lf 79173159075856) (lf 2483134469) (lf 2483134469)) (node (lf 34637770743847) (lf 954857684640055340) (lf 34637770743847) (lf 34637770743847)) (node (lf 5973286937) (lf 882780298318807048) (lf 5973286937) (lf 5973286937)) (lf 3391821)) (node (node (lf 9887797121270128132100) (lf 711652312329994264) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925158) (lf 7516717102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003074085041038983332) (lf 1062947375842476044) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 878285499884830736)) (node (node (lf 101715094446217) (lf 7822338305145354944536) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956079) (lf 900819989354315830) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990771) (lf 8707718976887310499876) (lf 1990771) (lf 1990771)) (lf 13086654510)) (node (node (lf 100616656707719) (lf 918821190502973470) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634004080183119200394) (lf 927851482723237960) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3260685) (lf 8781532989073698357310) (lf 3260685) (lf 3260685)) (lf 112161125695564))) (node (node (node (lf 11208302727) (lf 7600878292670588829712) (lf 11208302727) (lf 11208302727)) (node (lf 11544101008) (lf 837764092986343468) (lf 11544101008) (lf 11544101008)) (node (lf 137453047988378) (lf 6789149491433807593480) (lf 137453047988378) (lf 137453047988378)) (lf 3539285)) (node (node (lf 927828394321764490) (lf 819738698689396760) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101717107875993) (lf 100063880069172) (lf 101717107875993) (lf 101717107875993)) (node (lf 15638241449) (lf 6936714440123032567822) (lf 15638241449) (lf 15638241449)) (lf 107212048416784)) (node (node (lf 12684845205) (lf 7822176178857304195102) (lf 12684845205) (lf 12684845205)) (node (lf 12819316894) (lf 100064014860342) (lf 12819316894) (lf 12819316894)) (node (lf 8523800631) (lf 8781505954281794551846) (lf 8523800631) (lf 8523800631)) (lf 113260637044788)) (node (node (lf 57727112224777) (lf 927828392173748254) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197967) (lf 954876378217087054) (lf 13893197967) (lf 13893197967)) (lf 3195173) (lf 13087260784))) (node (node (node (lf 79791760605869320014209030) (lf 954842291477413904) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64325255864371) (lf 918828890305691692) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990885) (lf 7010609499510527197192) (lf 1990885) (lf 1990885)) (lf 3178861)) (node (node (lf 12013723795) (lf 83570400329752) (lf 12013723795) (lf 12013723795)) (node (lf 138001528627387) (lf 109958679560244) (lf 138001528627387) (lf 138001528627387)) (node (lf 9224444023324234301610) (lf 8781713106670514438158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 83571339976728)) (node (node (lf 4362330137) (lf 86865713938462) (lf 4362330137) (lf 4362330137)) (node (lf 125908377247941) (lf 927843785336537146) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523833459) (lf 7010591508201761865778) (lf 8523833459) (lf 8523833459)) (lf 100066497790006)) (node (node (lf 15637881001) (lf 774711503206318120) (lf 15637881001) (lf 15637881001)) (node (lf 696403) (lf 116010825220108) (lf 696403) (lf 696403)) (lf 3522863) (lf 711647909048991760)))) (node (node (node (node (lf 1597575) (lf 7527046280379342618640) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 92367298756648) (lf 33538124849165) (lf 33538124849165)) (node (lf 581655) (lf 950363987328352312) (lf 581655) (lf 581655)) (lf 3522881)) (node (node (lf 5033271307) (lf 79173293932560) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 100059853537326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 1062939679260966924) (lf 7852564517) (lf 7852564517)) (lf 3506557)) (node (node (lf 10671546503) (lf 927825091357048856) (lf 10671546503) (lf 10671546503)) (node (lf 11658900734477227950124) (lf 837769593765707830) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 69826438094895) (lf 7010564478907416199204) (lf 69826438094895) (lf 69826438094895)) (lf 878301994438541356)) (node (node (lf 88255274414894044026257412) (lf 819742001116659742) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512009) (lf 113257214492736) (lf 13490512009) (lf 13490512009)) (node (lf 3252619) (lf 9003074058645175894072) (lf 3252619) (lf 3252619)) (lf 13087146048))) (node (node (node (lf 10000343173) (lf 79169132593168) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585067) (lf 94562295382060) (lf 61027123585067) (lf 61027123585067)) (node (lf 761883) (lf 7010402333927667777544) (lf 761883) (lf 761883)) (lf 3539277)) (node (node (lf 43432789811215) (lf 7822176175558769311768) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653868811560468630) (lf 112158642372654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927719) (lf 1044936275599491084) (lf 7449927719) (lf 7449927719)) (lf 89619861766160)) (node (node (lf 101165338640520) (lf 927825093638864920) (lf 101165338640520) (lf 101165338640520)) (node (lf 69823216705591) (lf 918834387058524214) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443662515) (lf 8781695104366632828964) (lf 16443662515) (lf 16443662515)) (lf 13086752814)) (node (node (lf 1035920284480454790) (lf 86869740617758) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285601153092) (lf 109959485194312) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3277077) (lf 112163273293900))) (node (node (node (lf 13355835527) (lf 819734305474789392) (lf 13355835527) (lf 13355835527)) (node (lf 92484965266054652776169490) (lf 927836086473326636) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 778319) (lf 6789167505832317108232) (lf 778319) (lf 778319)) (lf 3359067)) (node (node (lf 9346855575561) (lf 918817891967942680) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717040758936) (lf 927843783054671924) (lf 101717040758936) (lf 101717040758936)) (node (lf 7449976939) (lf 6789167509130851991566) (lf 7449976939) (lf 7449976939)) (lf 107212584632344)) (node (node (lf 12617728148) (lf 774706000816341022) (lf 12617728148) (lf 12617728148)) (node (lf 4362575929) (lf 954865381221597242) (lf 4362575929) (lf 4362575929)) (node (lf 16577880247) (lf 8707664936990316838954) (lf 16577880247) (lf 16577880247)) (lf 13087146036)) (node (node (lf 128104447402149) (lf 954849990877544478) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071970524325265550) (lf 113258154295374) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3326245) (lf 684626311284719632))) (node (node (node (lf 110511187370119) (lf 7822320286348798918672) (lf 110511187370119) (lf 110511187370119)) (node (lf 29140480991253) (lf 927836089560449068) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990887) (lf 8781505937789120135176) (lf 1990887) (lf 1990887)) (lf 3375473)) (node (node (lf 10182836929063844724740) (lf 819738699360550936) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015911211163) (lf 954875276826345524) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129722466349) (lf 8707691946493453205524) (lf 62129722466349) (lf 62129722466349)) (lf 819744752982736926)) (node (node (lf 158333969612816) (lf 86869874688030) (lf 158333969612816) (lf 158333969612816)) (node (lf 8412634141899923931268) (lf 954865384040333370) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846250171) (lf 7010609522600271380530) (lf 16846250171) (lf 16846250171)) (lf 107214598553654)) (node (node (lf 90068884532267570048622626) (lf 92367298609192) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728659) (lf 950363984912433172) (lf 1728659) (lf 1728659)) (lf 3424565) (lf 711647910256951312))))) (node (node (node (node (node (lf 155655) (lf 711647913478176784) (lf 155655) (lf 155655)) (node (lf 837764100167843978) (lf 92367432876072) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726248130400632852) (lf 950357389318963242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3277113)) (node (node (lf 110512261243017) (lf 918813497142902800) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638464533) (lf 94566322405420) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990851) (lf 765690004797243404) (lf 1990851) (lf 1990851)) (lf 3506545)) (node (node (lf 14295408773) (lf 819738703387082776) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 113258019799092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307497500845) (lf 6789149506826970382372) (lf 130307497500845) (lf 130307497500845)) (lf 918823944785068062)) (node (node (lf 417827) (lf 918821190502875166) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 927851479636181056) (lf 15503794375) (lf 15503794375)) (node (lf 14020088513050675347516) (lf 9002866889763781591090) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 102265521143866))) (node (node (node (lf 1597587) (lf 79168327237648) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 94561490026540) (lf 12684992683) (lf 12684992683)) (node (lf 1728663) (lf 1071972722542493758) (lf 1728663) (lf 1728663)) (lf 3293509)) (node (node (lf 13624500363) (lf 6862900447727854010392) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669479) (lf 100064014286894) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638241445) (lf 828755793682972684) (lf 15638241445) (lf 15638241445)) (lf 3441023)) (node (node (lf 1677893641) (lf 7527172385566955733016) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244527) (lf 927841584031465526) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040902862) (lf 8707691955289546227748) (lf 16040902862) (lf 16040902862)) (lf 107213927350316)) (node (node (lf 1026915284114751620) (lf 7527109338470707314718) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044945627757707400) (lf 116556688949312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3211529) (lf 9002866895261339729980) (lf 3211529) (lf 3211529)) (lf 927851487487967304))) (node (node (node (lf 13221798021) (lf 79172353818640) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852390) (lf 94566456131628) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1007643) (lf 6789140484234552836104) (lf 1007643) (lf 1007643)) (lf 3490127)) (node (node (lf 87420906365067) (lf 7379472332187444281368) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953558569) (lf 8322416686) (lf 35737953558569) (lf 35737953558569)) (node (lf 1908841) (lf 1062952873400696844) (lf 1908841) (lf 1908841)) (lf 89619861864464)) (node (node (lf 1302683) (lf 83571206127640) (lf 1302683) (lf 1302683)) (node (lf 69823216672815) (lf 927841587118587958) (lf 69823216672815) (lf 69823216672815)) (node (lf 68727329300533) (lf 7010564480006927826982) (lf 68727329300533) (lf 68727329300533)) (lf 13087260718)) (node (node (lf 22542605918217) (lf 900806795214782494) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480325) (lf 927853681880711244) (lf 15906480325) (lf 15906480325)) (lf 3473695) (lf 113262784921678))) (node (node (node (lf 22541129293831) (lf 7822257235954015617040) (lf 22541129293831) (lf 22541129293831)) (node (lf 1089973376620322978) (lf 7527172396562072010796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 942181) (lf 6936804508817045258248) (lf 942181) (lf 942181)) (lf 3514795)) (node (node (lf 9731956873) (lf 83571339804696) (lf 9731956873) (lf 9731956873)) (node (lf 34638576115755) (lf 109955995140148) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906726091) (lf 7231970431693979353102) (lf 15906726091) (lf 15906726091)) (lf 918823944382414872)) (node (node (lf 86441664369572064459407374) (lf 7822194193255813709854) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 900822188377571386) (lf 1663171) (lf 1663171)) (node (lf 2007225) (lf 8707691958588081111082) (lf 2007225) (lf 2007225)) (lf 878304194132918326)) (node (node (lf 12416524453) (lf 6715389554328785485864) (lf 12416524453) (lf 12416524453)) (node (lf 13893181585) (lf 8456732784) (lf 13893181585) (lf 13893181585)) (lf 3162411) (lf 7379382255796850196496)))) (node (node (node (node (lf 1138821) (lf 756683906530738192) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 819747499480105000) (lf 1417261) (lf 1417261)) (node (lf 117112082825364) (lf 950367284923760682) (lf 117112082825364) (lf 117112082825364)) (lf 3178813)) (node (node (lf 7379454317793297612932) (lf 927820696397660176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93091568025198314593337364) (lf 109955995041838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7315726437) (lf 765702099425329164) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 3691192343) (lf 7527109335172172431384) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026805) (lf 116556688949300) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307833036972) (lf 6567806592340562624548) (lf 130307833036972) (lf 130307833036972)) (lf 89620801781790)) (node (node (lf 1466531) (lf 86869874737182) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 109959619084352) (lf 1646665) (lf 1646665)) (node (lf 14093884496544902529118) (lf 8560145035292481929272) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 109964249595968))) (node (node (node (lf 2483101701) (lf 927820693310390288) (lf 2483101701) (lf 2483101701)) (node (lf 15906218149) (lf 900814488306303020) (lf 15906218149) (lf 15906218149)) (node (lf 135254024700054) (lf 828737101985054728) (lf 135254024700054) (lf 135254024700054)) (lf 3424585)) (node (node (lf 9887652990688889487364) (lf 7600770210677578252312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015642742935) (lf 102263037575214) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443547845) (lf 1062942977795899404) (lf 16443547845) (lf 16443547845)) (lf 684626310546522128)) (node (node (lf 84628054252196339615170568) (lf 900803496679899160) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356211743) (lf 100064014368822) (lf 35738356211743) (lf 35738356211743)) (node (lf 202317723713644) (lf 8707709969688055742500) (lf 202317723713644) (lf 202317723713644)) (lf 107213927448620)) (node (node (lf 88859811120685952419553314) (lf 837756400431480862) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758980235) (lf 7822338331533634011208) (lf 13758980235) (lf 13758980235)) (node (lf 3178765) (lf 8781713131959281877052) (lf 3178765) (lf 3178765)) (lf 927853686511222860))) (node (node (node (lf 2617368583) (lf 819734301314039824) (lf 2617368583) (lf 2617368583)) (node (lf 1409192) (lf 7600878308063751618604) (lf 1409192) (lf 1409192)) (node (lf 1728667) (lf 8560027915313891016712) (lf 1728667) (lf 1728667)) (lf 3424597)) (node (node (lf 711647915559436422) (lf 774702707113295896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638497305) (lf 918834384642424884) (lf 31339638497305) (lf 31339638497305)) (node (lf 13282160193960349040680) (lf 1062953972912341004) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 107212048302096)) (node (node (lf 10671579283) (lf 756691602306826270) (lf 10671579283) (lf 10671579283)) (node (lf 105015844192414) (lf 954863185017077814) (lf 105015844192414) (lf 105015844192414)) (node (lf 134706416615636) (lf 7231970444888118886438) (lf 134706416615636) (lf 134706416615636)) (lf 109962102112308)) (node (node (lf 57727112241161) (lf 918821192918990878) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322848423038629232654) (lf 112158508449868) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3211553) (lf 10939760752))) (node (node (node (lf 79790579942186610048679940) (lf 900799095143661584) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538930286643) (lf 900814491930394668) (lf 33538930286643) (lf 33538930286643)) (node (lf 106994141370981130044981282) (lf 8707691939896383438856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211625)) (node (node (lf 3422724115) (lf 900803493190074392) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 7516717108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040943787) (lf 8707718964792682594318) (lf 16040943787) (lf 16040943787)) (lf 107212585271320)) (node (node (lf 104464276209806) (lf 86864908632094) (lf 104464276209806) (lf 104464276209806)) (node (lf 97926681115941660810297348) (lf 918836586887086138) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056315) (lf 8707709972986590625834) (lf 2056315) (lf 2056315)) (lf 927841589735833654)) (node (node (lf 128105521160357) (lf 7600833269868454576168) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679505) (lf 828737104602660872) (lf 1679505) (lf 1679505)) (lf 3326251) (lf 684626316519211024)))) (node (node (node (node (lf 1138823) (lf 6715389541134645952528) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 918826688061112360) (lf 33538124898317) (lf 33538124898317)) (node (lf 974931) (lf 1098994318964588586) (lf 974931) (lf 974931)) (lf 3408193)) (node (node (lf 1006739467) (lf 954842294296150032) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 7516618798) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315693637) (lf 855774093314916364) (lf 7315693637) (lf 7315693637)) (lf 3416479)) (node (node (lf 10268893319) (lf 837753102030815256) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311925) (lf 837769590544482358) (lf 68723839311925) (lf 68723839311925)) (node (lf 69826572574799) (lf 8560054952304818077732) (lf 69826572574799) (lf 69826572574799)) (lf 89620801896478)) (node (node (lf 88255274414894044227608610) (lf 7527091324072197799966) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12101532535098123534344) (lf 112158508154944) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 115457101795695841518534718) (lf 8707746009480191049784) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 113262784528448))) (node (node (node (lf 4630618117) (lf 79173293293584) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 94565516558380) (lf 25841409253391) (lf 25841409253391)) (node (lf 761939) (lf 1062924286097981448) (lf 761939) (lf 761939)) (lf 3440973)) (node (node (lf 9887797121270329483268) (lf 711652312464211992) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9076653869361651925142) (lf 8322023470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 846777889042399244) (lf 1892455) (lf 1892455)) (lf 734173610343907344)) (node (node (lf 84122707067016) (lf 918817894384107544) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823350956063) (lf 900819989488533558) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852679219) (lf 8781505953182282924068) (lf 7852679219) (lf 7852679219)) (lf 102265520603182)) (node (node (lf 127005875314855) (lf 927828389891932190) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 927851482857455688) (lf 1679437) (lf 1679437)) (node (lf 3293453) (lf 8781695118660283990078) (lf 3293453) (lf 3293453)) (lf 112163273179212))) (node (node (node (lf 13355786375) (lf 7822239221555506102288) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 837764097012875308) (lf 1466419) (lf 1466419)) (node (lf 6241820749) (lf 6936723444023752441864) (lf 6241820749) (lf 6241820749)) (lf 3408215)) (node (node (lf 927828394321764486) (lf 837753097467314200) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639145) (lf 100064014286900) (lf 12416639145) (lf 12416639145)) (node (lf 15638012073) (lf 7010501416418004992014) (lf 15638012073) (lf 15638012073)) (lf 734173610880778264)) (node (node (lf 1261716) (lf 756691607138664478) (lf 1261716) (lf 1261716)) (node (lf 12819284126) (lf 900822184887844922) (lf 12819284126) (lf 12819284126)) (node (lf 2023667) (lf 8781695105466144456742) (lf 2023667) (lf 2023667)) (lf 113262784528436)) (node (node (lf 57728185999369) (lf 927828392979054622) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165199) (lf 954876379022393422) (lf 13893165199) (lf 13893165199)) (lf 3227941) (lf 13087260796))) (node (node (node (lf 79791760605869320014209028) (lf 79172353916944) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538661834789) (lf 918828890439909420) (lf 33538661834789) (lf 33538661834789)) (node (lf 1876163) (lf 8707709954294892953608) (lf 1876163) (lf 1876163)) (lf 3309933)) (node (node (lf 12013756563) (lf 83571205636120) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 109959484866612) (lf 103916399648939) (lf 103916399648939)) (node (lf 1941613) (lf 7010501419716539875348) (lf 1941613) (lf 1941613)) (lf 107212585287704)) (node (node (lf 4362330129) (lf 927828389891784734) (lf 4362330129) (lf 4362330129)) (node (lf 117111747289221) (lf 927843786141843514) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523833451) (lf 7231952437086679138354) (lf 8523833451) (lf 8523833451)) (lf 107214598438966)) (node (node (lf 15637749897) (lf 774711503340535848) (lf 15637749897) (lf 15637749897)) (node (lf 1745107) (lf 116011227922444) (lf 1745107) (lf 1745107)) (lf 3162419) (lf 711647909451644944)))) (node (node (node (node (lf 1204363) (lf 7600833256674315042832) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 92367432974376) (lf 59927477723173) (lf 59927477723173)) (node (lf 974871) (lf 950363987596787772) (lf 974871) (lf 974871)) (lf 3547567)) (node (node (lf 2885804043) (lf 6346391613663047041048) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091763) (lf 918834384642424878) (lf 105015777091763) (lf 105015777091763)) (node (lf 6778560549) (lf 1071946878649925644) (lf 6778560549) (lf 6778560549)) (lf 3539325)) (node (node (lf 12282224791) (lf 954846689523925016) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 837769594571014198) (lf 12685107373) (lf 12685107373)) (node (lf 131407344877774) (lf 8707664933691781955620) (lf 131407344877774) (lf 131407344877774)) (lf 900814494413422636)) (node (node (lf 774711505958748292) (lf 819742001921966110) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15638012101) (lf 113258019799104) (lf 15638012101) (lf 15638012101)) (node (lf 3285391) (lf 7231979464182001549372) (lf 3285391) (lf 3285391)) (lf 10939760704))) (node (node (node (lf 11074084997) (lf 900799095143563280) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810447) (lf 918828887084269612) (lf 61026049810447) (lf 61026049810447)) (node (lf 680011) (lf 8781289765007005958152) (lf 680011) (lf 680011)) (lf 3359055)) (node (node (lf 43433863553039) (lf 756688308737998872) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 954876376337989678) (lf 1515577) (lf 1515577)) (node (lf 16040927463) (lf 1062950674377408524) (lf 16040927463) (lf 16040927463)) (lf 107212047810576)) (node (node (lf 101165338624136) (lf 927825094444171288) (lf 101165338624136) (lf 101165338624136)) (node (lf 34638576082975) (lf 918834387863830582) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577880243) (lf 8781713118765142343716) (lf 16577880243) (lf 16577880243)) (lf 116561319460910)) (node (node (lf 8486322021408760414342) (lf 86869874835486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124496039062568972) (lf 109959619412040) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3408153) (lf 954876383787122766))) (node (node (node (lf 11208417415) (lf 837748699823554576) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319406406334308386) (lf 954857684640202796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1040479) (lf 6936741458422261956616) (lf 1040479) (lf 1040479)) (lf 3391835)) (node (node (lf 1140973581) (lf 927825091356901400) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 954865381221548084) (lf 1531963) (lf 1531963)) (node (lf 7315742763) (lf 6936741461720796839950) (lf 7315742763) (lf 7315742763)) (lf 878301993096364056)) (node (node (lf 1540244) (lf 774706001621647390) (lf 1540244) (lf 1540244)) (node (lf 1441187619047702584) (lf 102262098100282) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781943) (lf 6936804527508742930474) (lf 16577781943) (lf 16577781943)) (lf 10939760692)) (node (node (lf 12416524455) (lf 86869741010974) (lf 12416524455) (lf 12416524455)) (node (lf 13893214409) (lf 113258154393678) (lf 13893214409) (lf 13893214409)) (lf 3162407) (lf 684626311687372816))) (node (node (node (lf 84122371432581) (lf 900799098633388048) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412517) (lf 927836089694666796) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892547) (lf 8707908112678497615880) (lf 1892547) (lf 1892547)) (lf 3408241)) (node (node (lf 10268876947) (lf 7379517368183718068248) (lf 10268876947) (lf 10268876947)) (node (lf 138001528610987) (lf 112157702848564) (lf 138001528610987) (lf 138001528610987)) (node (lf 68726792233005) (lf 7010609506107596963860) (lf 68726792233005) (lf 68726792233005)) (lf 878301993499017246)) (node (node (lf 158333969563664) (lf 819741997224329246) (lf 158333969563664) (lf 158333969563664)) (node (lf 8412670170696942895236) (lf 102262903799866) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 138004951548090) (lf 8707709977384637136946) (lf 138004951548090) (lf 138004951548090)) (lf 102265520652346)) (node (node (lf 90068884478223274941366282) (lf 837761893560385576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 950352990869733412) (lf 1744981) (lf 1744981)) (lf 3359031) (lf 7379409277394614468624))))))
set_option maxRecDepth 524288 in
private def p22094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a2133c18f04cd32660c78c989c4f062c7134ded844a37b2089c0291c92044c09b49f7918a177c530825514ca117c1f783f107d2296c52c8a5d086a01b426689f69cfb03e40ab4e7b861a056a73cc387085d39de00c81089ceb047c2174e73820e055a738c42d027127de1c283ab0a2e0e5c4fb83cc8d03145c1f28a5c8c5f1a043174e6f8d3a18ee333863a9cdb194c34e4e459c8a18d2326c549147903263268392818f031c06480289cd718741af4c5b8d1a18ba2fcc68b0bf1314e2bc845f067a15542c849f78c7e18aa202c3f5080927d61c283968be71a142f982488d031a3434046538cce194a4f8cc8118a6072462d463f8d4618fa4f7ce550cf91a0e34286828beb187c2fa429d83560a724f6c6850be50ad6723861685670acc21682b493d70c4c2c449e9820a38e24f3c3d901a927966e48156929b01fc03c80289173051c0b58ddb018e039c72481368c03050c14d82ed0c02182e34b860a901b0fd41b584028d2b15c472745ff8d4617fa30ec61f0c39191e35486458d0a19122efc9e913de177c4f389e90c8e047c45c89eb1b79177e2ef894d13da27a22efc9f713d20cc42ef880d0c8e05e445c464793ea27a43238115027204144f289f1062e152434a4e5f88be0d2c72f4e6989821362733c03d00f227ce6e4815a8b97187c2e546038d1a180a2abc5590aae122a323c9e90c8e27be4a689ed93ee0cdc0bb85df1019191e4f489f71cce22e44f58dbd023e279c198864693d70c8c323c5df02f220322efc9f313ee117c1f483f107de27bc4f589ed0bbe0e141d586469ccf27dc4f489f50ae20afc08a82d91b7a27944f38323062e394c350c6a10d46399a71bce370d41399e30a835e9ccb128426c441187ee1042206c4a10a15024e1fb840c8123024400680929cc715cc18885889cc309646be4e5f8a32164a72ec2c50535396e0a3815a9bb704746ed4e5982a2031c0b546058c3e181272bc3171c39395635186a09ca7117c2aa83310b21394608281589c9f117c2aa83490b2139362aa83311c81392608180ff00511a5672489f513ee1a541918331066e279c4a68e4b823e36f234ac9f71c3a1a7433386530d2a1a5c352845f07ea39042ef841513de100c1f283e113d60dac4f64e4988b227d2723c6970d29193e32785890d1a1a62147c259051d19363268e458d2e18b2721c68d0c9d0d361a6811f1b81390622f85711c3a164471fc6950d2e1a9271ec64d0d2e16fa71dc115027138e608c81388b93199c2e44e378d46185270ec5710b11381e08a8dc0833300ec0cc45df93e627d44fb85170ae2164a277c0710bbe1a3c2d244c589de1482153c18b1c0e0a9c21784c51c39381e0c581bb0903156470340f78902121407b826a8b83199c2e04e358bee174a70dc295097a386a719c0a508a938c625f81f89c17063c705417b86b605940bd4e2f89d20822716c4810a15370e08c8dc29c57063c15484c103c606ea33cc18f0cf138a6270823f013e07fa713c4c103c638022f4c04f046e06042f481b108c611a40cb8e191c3d17a60c085df0bc21a3c34885d30bd2065c2328e1e9c4b033c711c059085d184633d86109c4303cc132c18f04c9387e04f823703fd387603081bc9c3706040e28243035d0dc61b083bb06e138662f385d28c4f19943134e178cda174a70acad90686260a709c09b016938461b0840106dd383e0c7801904d138360c7847b0902070400c826c83fb13840fe4e0b802e007c0e0847d04d938260c0849d051a065a703c4c5085d37360228dcc9c0b138c28545b18d2216c2701c5eb0b3a170a6ddc4810a4116662cc85b1015d1a2625f852084bf060c149825e8cd312b4285416982d2033a312c1891b7517de34785f688df11bc33a868f0cd106960c481a487030d8c1c0459f80c210ba2a5c6250b3e1a242a54e0180b606f26ffc4b1034306240d0467981e6379a2d0c5a10cf119b634785de8bc7062402384b3034916762ce85e28bdf17bc23785a10cd9174633d85d09bfb14246fdc4e509ce11520d3c121057500460c484b10a7a069c00882689bf3178434885e89bdb07640c48df9034611c42398dec9bf3003400781bd08f6082a307c5e70c1d37de0c481a69beb179c2d74df386c6011c259837c9be30d8c02384b306fd37be0c484a70341179e34785e69bdb06f400b820a9bd7140c05a86770b6f19942db4de98b66188e34586229bcf14f41354de58136086c05a419f8312067a335c189008e12cc0d145d78d16175a288c59d0cd611ba287c50f08e614422e1c185009e08dc0d840d78d46170a06ac0d5002e035a6f1c18f029205341354de1809a12ec0d84ddf8296377605384549bb703246e94dd987ee10ba6ebc019001a375608481569ba7051c0b54dd189de148a5fbcbf7085d15f617d826d090208322bdc57d0af6122a6e7c151005137361b1840b095e0e026e5c1890966069a276c0bb1b9513ae27684eb08a90ec61d8845509d60f726e5c8a1017e22ba6e4c149029600a26e3c6970c9937160a880a88c8f145c35583cd0b47168c323452789de0832292c52708f614926e1c2d902790c1e103820b029a13c42798454860b0c1c22983049b83054c0b64dbf84b20c3c1474dbd828e05b26ddc043034d07f60c2823d05c607f264cc0f304d131360c08198986b313401a802f1869313664c802b1899) (ReplayFast.packedGroup 6 0x3abc1e94a598af20d042c84a5586ce115251ec54913d528b61a08eac93d715cc4f544d58c52177220ec41d09aa041475f415182a2032c0b5495f8a2e15c472a862d0b2602e419181709033159c09f4663871a10ba26ac41d0cc6257c08a8a6314be135452d8457028e374c05c815701f228f42a4881908120dac52c83e514c2297453284f91d9d206652f8a6309aa28f42a48a5b08ae194472186390d061a64516881914b20dac73d8a6090330f945308a5d09f2146c297466394c6135452d8a5f1d7e03e422b8a3d0a92198c52e83e514b2298421884f9080e3a6c72184430d321612331c54908ae2954204840706d6104c52c866307e20eec40c8a6114ca02f4767c5710c5a1a4c2c24a5594aa13e45304a559c861a642c6830d062629540ad4e9988063a641e1466387560fc440c8a61017a13e41e786630781196e2b9865a89ab0fac52c8a5f0862298c22c8ebf01f213544af8a3d0a92101c325863f083a04541f58a5907c229741c28a611ba602e47428a2c89ab3afc52f8a6307c229741f78819017a11641f58a5914c210c426a864b0c5a2992766c1110d2a155421086a68c1b0bb4306869e9d8f0ebc1e44ebb822e023275cc11902793ad603d8e97822e04da73dc4f91d6a0ef26f0c3850d45021616d8085027d11be23785029493045472c8ddb1c9127de2aa8e8e918b12cc1c048b9822a374a340c42d0279193608a813c8227045c089462d9caa18fc2b885170b1e106c1e945c1822a22e22dfc4e30a19135607c8de0886f19143548594883b231420e84350d02296220ec68114b23a5c40c88c514c205cc4af814714c629942b8841d086e10e422d8a5b07c229741c28517079a195c3228a490d52047c75c8592883b3a5c40c88c50c9a297c20e85610a86298c5328571147a1a0452c806b14c205cc4af84d514b60fcc27c85850d3a170475f80f90b7e292408f8dd907ae374a2dfc10f058a04ba26ac571028e0f8452e84d50b123b1c34944d5828e39ea20eca631d2e2064462864d14be29942b8868114b201ac530817312be051c4fb8411012603e408383691d9e29741f08a5b09aa13e420e845b1d99107631685bf0d4a0e5420e841b025e164415f8eba9d9b391c7664ecf870a0e543158ec78c7e3954763468194c23a5c40c88c507d6296c53184f908b605cc4af814714ca15c43408ec31d9b39ec2c5464d8c9a2964531845914c2231474b881902e6257c0a38a3d0a923acc3258e430c7e395434c8a650ae23b1c2c28a5d09f20f8452d4ecb88063b2673685849d8f0e1428b83d30b2602e4191816e9d8b371c73e84048caf117c08785550cae1aac2c7464d94c20fac52d8a6309f2116453285710d023b0c32685849d871a6c341852e9d830f34323858e9d7f055c0af814d06413af60668dd29d7715b4191842d02d93ae6191816c9d6f047c6e94eb588861612759c45901f6152420344d589ae13541be4eb180a2022a757c6450b8d3ab628c85929d57110c2c74ea9807a022a2d1c5a30d393a9e1c283ce9d4b01041bd4ea3895215b2750c4a90a153a7e1d6845494ab053452a4e9787de296c1f48a5d07e229645308e9714c53a7632383cc9d370dac20283bd1d3318e43284e9789f2116c1d5838514ca15c428b83cd0c8218d472383bd0b0a0da41b585430126297a74ac3d31d27191c2c940c988ae0dac06484048a5b0f342968e458b461a1a1c9c3931c8a0ef2748c11b00513a3e2b885909d1b05ac0a983509d1713e42974e89895e0df2743c38507a53a1628d83d29c5f124c6264e1f828e055a6f0c64d080d372e252837c834f06d40d34dbf808e372a351c3ab07991a5e022837c8d2314641a385948d1f145c1e6468d8ae2397a345c55b0ad91a1601e8041081d19ee090867380ae10ba1bac3750125199e27c8665877a0f34331c63f0c650c1e0c683068afb063c2be4661858236fa0ccc49f0331197e0c68e2e8c3f060c70f4371892e0dc21b6c231064109860e78de0835b060c0d64187830e0982131c18704c509760c3825c8363060c0d841af830606ba0ffc18503fd08060c2820084070614101436186c20db21b7c36106dd065e0c08196833b06040ce43cf88ba0f3a203c3f5080d100e1fa840288130fd4204459188be16420b3c46102cd164e22f85928b1f117c2c7459788be165a1e9c45d07a50f3622e83cc87a311741e8419b8302066a0cac1810329183630f860c8cbb199c32e46578cce195a318c6670c61002e345800a8c431a4431045d58d22175231cc6850c71108634684208bfb1a342fe46598d2e196231ac6970c6917ee34b85fa8cb71a8c32d46098d4618222f8c6a30be1184e30986728c53184c31445bb8cca16ea2d5c6650b55181e33d86068b7b19ec2de45b98d1e16e2224c6610891197633184488cb7197422446598cbe1122210c6590841195e32d84208b37195c210400b8b36002a741c4bb0367060c0d94e81828e39fe08a816c8b2b117c2ca4e3985b238e2714c1851c5138060c58e009bcf063c6f34527831a149a1bcc36306f10dfe1b1837e834706240d141bf831606fa0e0c18b0381081e0c68206837b062c0de41bb831606ea0dcc18b0371103e1fb840e876b0d9c1da437b86c60dea1bec36306f90e361b2838c841b06341064209831a0822105c18d041509ae0c7826a84db063c1364269831e)) (q (ReplayFast.packedGroup 6 0x16124a6ccaf020a31640a5814906ee00a44a68e969f2f13ec7ac4f958a6239141e94f9388b6162c22183bc9e270d247894f9182ee21727c7c177113539e60bb88468abf157c73c4f8b89560de279ec10506e63cf462c83631f150ad615a835e9f1b0c341af4f8b9b9232ba091c45b0632048a7c4c0bb017a237a1dac4f307693e1e27c84fd1045291e18b8319148d3e1605684fd07813e0e1b4854301253e0607d864e9bbb15c42b98b62860f37741834f7f875601da277c183009a13ba7b7c0c11ea5183630689ea9e6b11c47b74367890e120c1b38f349e630d9c1d98e488abb052c22781191e8a3d3c33d8e4886cb11fc1b2848306ce3cc2159c2bb0566157413548c5808e23127bec0770d493dee02181a484db05241364df7808637da7bcc47308ea15fa7bbc0f304d53dd61c583f29ee73b3c6f980929ee306e40dd805f09013a262088e89081d3d9e1d0868506f90f0e1c48dd8877f0efc21c83c29887310c7b34f379e6e1a6a6e5c39f1b95236e46d83e511bd3dbe23d85089edb02f41e74f6b80a20222621c129025a310a7b4c5730ae22e027b3ccfd024e31ba32dc4610cb537de2568df68893390c2244f6589fe0c6c2c34f63896206927b0c4ff015a0f027afc7750eee00a21c0c4ab07013d760f0805501193d6e0a6831f02b53bf6197832916413b5677e8ed513613d661af82b50b0d3d5e28d8f531c8a14ba7aac51b1ea639147454f538a363b62007c00d001e033a6aec101020e00a2343c63b0d0d0b9e0a5815a85c30b846b88d8305ca368a170c2e71ade0b846ae42e785ce0b8c6bf4f51923a05cc4db4f4f86ca0fe42174f4d82e621da7a5c4fd0a5d3d2662c8e891e753d1e0a583b301513d160c7818b05713d0e21283fb04d60ae276ac3291da93d06352860b05d901de1fa84570cb101d603a800100ed1bfe28b85950c8e3b6232dc1430cb51bf637e86ff00513cfe389871500513cf608b807d026d3cee08284109e7322d40bb87ee913f145c29747db8fb605dc44f440588ae101276ac32506562682286c45b1da9032621880c889d313a42864ef786623bda783c34b1e0d1a462aa869085d712bc1754eb38ae2394a652c03f194906662198eb2830306040cc4371806e0dc2770c5171dc2164a79bc6830a6519961d586648ccf0eac22d86669b3b054c0b54d41822a04f472c894c9a1b0c4476a47d19a1a1f44142828d1a4d1f466c68db1051234ba393c7270e5e1ee427e87d09a1b36746a082831b6127c60aa8ca88c9f152432784068e4f27c427c84ff0e4d27c63db84fb0e45087e10f89f1039e07546864f358afe1152799c36306ce0f22798c52107b9355e0f481a29a7b14743a14c818a36145c3a3421f9902355c0e38d3c83230644654821f19390bf617e84549e5f0fe41b2855b023210ba286c2290a193cb6178826a9d93364c69b82711b0918be4fa862f0a65163622c8ec9080d0bae205837e85d30bac22382e88b0f161c21d858c9e5713ec2974f2982ee263a793c4c103b2129c0d1800d0379098627a848a8307060c1304e359c6a098a792c05501113c8e0ba89a89e4313040dd41f1894e07c401f81a2837f07940df4f1f8bb616ac0374f1d8b56176a78dcdf51c513c66768819c9e2f26e41b589b29e2b0ca44364f1386862c5a0dfc4c100aa06fa788c4df03fd3c3e28b8ac09e1b016c0dc4f0b86962d8a784cab3017a20b2280c4dd0a013c1e19b834915393c1601e808c9e0713040de4f0181ba012c0374eff9c2e3bc277ec33706620cac4c84ed19da202ba77dc5b7015d3be61a18a1e9def0d2419e89a29deb01347764ef3809a06ca778c04f048a3bb2777c12d00dd3bb625e81b09a67013c25d81b0989702842934195806a065214cc29903a6074463c42999a66075c62542978532107c14b4eeb806e0d846f480b09dd300bc6264e99806a31326a5c3a11be5347e28e85929a331ecc3d880289a1f343c14382731a3d343e693827d1af5342e271850887470e8c252804106fd32d62188e98945b15e451644378a2e1a3c2aa8436995f04140ab4c59820a103a627cc591a4a342c0e58c4e98b332bc0e281d118b132be63681c71a9532a66578cb51952085464a4cb5843632d2657ccc71a5e084c6b74c9d993a085c10e8d18993b32bc1088c9c996b08846894ca583d2067a648cca5192208541098cb49923347c10d8c90994b3574687822119493b9e25681a09dcb11cc2914a45948a13ec27c8a3e948b2c0427e8a448b8b171c32285c508c202f41c28421087e0f3a771c14d02b53b8622183cc9d3b1aa4322868e82e30d1c0b84dcf820e057a0b8c51d070a0eac74e8596818f046c063811b02e205bc08e8dce9dbf15cc2c44edd82a605ba08dc14f023605b214dc27b05353b6e0a381588ce316ac3384ed987560f42748c11d1d211a3e1d583850d1d3b5e5ec851b15893b562b984f90b15296e52d81669d33115c1b58e988cbb197434e4ed381b20fa40674ed18bae16ca091c4ff0b1503c607881229cef003473b4ecf808612c46fb401f801e007c0844381808a0e021cdc39b085d10161b584049d7f39b470e4eaf89fe0dac6d94c998a7e326274dc53d193139ee102848a8c0b1814356428f86260a3a1b9c373020e103a532c00f0115298e2188e9a94c3391c2c44a5f8a32165252ec0a1005119a6274866894b7) (q (ReplayFast.packedGroup 6 0x40462b983f50cba28f2807c3511d01403672481569e932cac188857305be1dd43bb817502f2267442c814707e20fbc5998b3d02ae10d422d80f90c9e2d2c7398351018d3cf6089813c929b253479e8f48a0173cec5a5500987b214927d3cfa707913bbe0718eee8c3f038c0574005897a138411c800488d319b42f385c308d2187a61ac0311869401e28d82489d7b045c75e5005803600840695003a00626341888980a0070c3c18b89aea0030fec1354655856a34321e7c64b0caa18fc30e83cf0ca305941af43c19eca02b473783c08c1b0cec306463988b610c41b584030ca2390c0af86390d320c347c94fff82320aec09e813900aa3c127d7c0bf1f5d3ea607c8fa88b8b17140b34ffd889602a27fdc1430c193fe60a18ff78a9218327fac10302ad3fce05180d29e83116c7b04de99bd202d2775c3911dd51bee37c86fb1e813f960a387050e0637227d5c1170ce53e8e04b80df1e33088424c8f189ee311c47d54f41822e2792756c49d1f453a66554897506762a72518c5190a3a29ea409c25107de10744098a309cbf156c2174e17820a057a6f7c1eb1bdd296e1c280bd14b5190e0168491072210041b7864309a50a9e09a82a69b3b00bc7798e171899225e0a682f9060d22560f38fe4912708b465242a7807a07cc0728f6a854b3dc415282a6911712641108e98910b04546ce487d8a2e15c4745867d10eb18fc72a86a310cf106c2c7485782320ada161c4710982153c2b6429d85860a72402c80510e9211612c8f4118a520c62b88eac900b225444b8571108a201441888570d52191434188930a3214bc27c888507d60f8443e888b01823a1a42bce5f112521167f98867108a0d3442b4845912a3fd418b88449feb225c198889513ee1ab430e8fef10893fce44a88971fe6047c4498ff50d4a1aa472386451a1a22146e983eb01720f84418887d111614647434ff5945a20c27f9c857064a225c4fb86a90c8a1a94723860b062215cc4498d0d110a0fac1f0887d1116145c1c283cd088a0bb412c88449fe31a844fb460d8ae60964189860c9fdf0b041af4e379c6e314a7f6c01f1cee034a7f5ce471f893fa63428e889c6b15c42c74e039c06187a0dfc055074a02447828139023206fa236c46508da38d40ce426187f20fec225844d04c13f9e252837e8bf30e7c1bc454b8802152c70844678bd6175c2fc84668abf04642af4fe5845a06827f1c09b1dff137c1004e8d9dfe066a654ce8d06ad327609a815e991f32a464e82230432323a7f0c537030d28de0188a3700e13d9e04f8e29018a16ec2f64efd8926066a75dc1c5033500160d8800503fd3aae3238d1e9c830d2421b44478d52111a151ce550c7e145c15181651f7d35066e38a32829f045409e8d4101ce053c0b54dc182723aec09f47f39e76316425781051ece04fa3edc7db02f205d43f940fd81de03f252fc2651c4203d409b4a3b8a2e0a8a51bcf1d030128d6050820c8be71aa40d585f2946739f42024a2f8286044419d81668cdf04fc09e8103084e045c3374a2b828e2952151c63f1caa0a8a331c40f0a9d05be0a3816e89e31204331420989e2082229dc53b1ef2153a514c3f707f6153a513c33514bd0a8e1e983d108363aaa0edc2a303b5256e015848f07760e441b041db83b606e2133c26504ce006423e81c0918305e420e481394722304409895b146d230651d8179118228a4513495b947213e422d8a3b0ae2256c1f8830d145e0fa4519495b883a28dc51c8a3b02b6051c0a6895b14560d5419b831102ee204c1f78fe3146128a67f0895b062e116c51a834d14523bf47264a359fc2256c08a8dc108b60c5c2b88e8106a20b6471c80f91dfa27a47208a35082a193a7f1c50f09f2368a6e0c323065637045154efd8a86152477e4fe18ae2107418b817710260fbc1f88a31145e0fa451b845b09f228ce519858b0b461a3a7efc4591fbb1524279c64f082a3902105c4f304153bf679d8a348ed31da476ac1191c1b156c16c8f4496f32de41a1832917412de65ad833716f115365b1851716bd0dd62a683749c173bf476a44058862101217dc2a905f6382c706820c9d8b115c76241718aaa05c24f9cdcf13e53b3622f8ecc9a1b116c68645978836165a27ac3ad09e93f6e29e854e9fb3130c2624fd7865e0cdc5a74fd583c6094a7e9c3a300820dfc257856c9fa33c1c597834515713eee18d8fba9f9f0da40494fcd8a923e627e5c027002a04227e4c4a90a9d3f1e2c282850b153f162b8858a9f870ff41fd8268888f164c2ca8447083e106c52d4fc186660cdc54d4fbf8b2a106c7704fbd93f2030450c4fbb89f6162a7dcc33f162d0f0627f83c094ab0fe452a466f9b92115216ac11905aa3e821bbc377081d018e21480628c8718843374441820a04fa210c68f0a2e0eac1c286431d8211042104eb59d6a103c1bb80289f6f10e41e642eb808a0baa0dac1b500c53ed6021819e9dfb0cdc77e4fb380863d8a14ec111068a0a727d8c4ab0952024a7d7c51b1f293e961c280c11f493eb619f8ab89f5711ec2854fa988b2193a7d3c45102b53e9619f851b14b53a161c28e849f330c6c7cc4f8188b23e02711c05d1c45298653086a49f4700bc0cd4fa186aa0ada7cfc49303393e7627f84f914a1119e131846703393e6e24f819c9f3313ec2c34f8380b6033a74bc3bd1f06) (ReplayFast.packedGroup 6 0x1d5a0a9c15314a925ae1b18c5892c3156c467c11f1e9d233607c8e38918f324c6538215197d20965d0851b1571208e1948b80881b37ec206481b85123ab231bc43309f2116c1d5838506d6298c1de863718b6049c1ca472f870a0dac333472d89623f6a0f6c1ed1ec504be218812f08091cae7f681568e530dec0ab45a39a1e33f22bbc579061e2112087c33d0aaa043c62945758d5219146f044c982ee2092087c605021e096472e446f899211bc20e44c981ce0fbc5438a75083a0fa45458a7d1036145c34784370c8219145298dc70d52164c2bc8a57069a05344b58a33150605d465788ce88df208c396872f0e521cac0bc817701ce233c4b5838f15162a1c2d18115103629f41f98dd3070a145c46083b7017228e47d7867d0eb21324265852f0aea15dc237481b90360cac52b48c19caa18fc28b8fbe90372a2c20e8337066225ac1a68a528e9f021c32540e781ce1d3c40ac0db04a11d3e20e83eb07e20f94410881d104a205440f88230e43116c18b871f89f215c47e285170cbb21d434945c58cba1432073c41d1182206c4638a6d0b8a29bc20e8a6b1182206c38f83e114d21c8430a81151d02374c073832301720c5c1af82bf058238ec52580ff069a1d3c40947218c5a02fc409471f883a1714460881b0e3e1c841f985a3118f05dc4b048c194d629b4537857107de0fa45338a6909f22332351c67d0a5d17162e28a6b0b8a231c20e88c10b8a1a8c1f78a668d47171453684f919220fa453488130a3614bc33e863f1caa1a8c20d8e3514dd32462e288c7083a23060bc881a8b8b171446083eb11920f9446588cf10fa2342460c5c507ca0fc41f588c1104620747c3881f104a15c4466c51710ea19f444f45c5883a23341f881791041167e05e85c489e3167c2784b5388b22d4a5d9c0f902bd187e04b861e96a710c42034b51807a04221bdc04506f5046e08d82651a8d04be71e812e96970c9473046018aaa0444197830f0af209643004b4582ea233259ec2751fc12cce06185bb0bc92cae01c8e10963b078c7344ad3807e355a551c321029a37ea338c4d30ce201ca523c38f0115193e327811f0f7703a46e9464f8f761ef40a38b41148e2f3473980c70646056c1868b030c9e24ec16483f107d23a245e88bd3178e0d447ad82f105e62af42928a770a1e3dcc28d84fb19223d6413f8d3e948f193c49d814708662f4c0ad830d148e2dc42b98f811605291e0a3815b061a2f4c5e8864f12760b247ad8abd160629dc1968ad28c9f051c5518bd117a60fc45d98caf179a11642188a4716e20c442b9815701f2193c5814a4797a63d6c5818a77148e0b04569c5491f2d2a8e191832f1d02274a528c177111113560bc888886df127c1b784d5030128361c28758933b3aa40ab42d185a21012482ce91085d0efe05684ff077d171608885550692171242cc58b0ec338fc2c947598a3a3a5237dc3ab1ec1192e16d813c86ef039c58a80e7022a374c05c8e8106461d7c3b08b1106ee2bdc2d18b070a2e0e141e986450d52164c2ca85790aaa2b8c1a68ad48b4704546e981471d7a032c806437787d60f945808b070756145c37f83d10aaa191456a86a9069a164c2bc8ae281cf058407387630df61d6479d856706ed039e08a8dd301723a04191814702c2039c16c8e391b863cbc1a6837701fe014472480cb0146056c18685a315de2c2c5898ae1152e3da458284591a3e147435286a91c8e191473183d30c960e141f58af48b47156c2d18a9b152618b428b887d0cfa2a4429783eb09ee1fce7e983c88b47156c3a78b0f16122b9422c8f550a3615cc58183eb1fa62be41e4838509ee0f4c2d1858a8e9f156c41885190d5227b434182490a6206a426382b91bce15b2073c1151ba61d3c09e80e7028e056c8078775863e09423aec14707f228ac17a83668e9f04542b182db1e9e1d262e082528df704546e980b91d020c8c0a3874b0eb638343a489f70df61ab407c861d0272056415f8f8c8df715544fb86a50d52371c32286fb0eaa1bfc28b875107a60fac1c2874e8df70f841f28751080a1d3a325c54313161d6c3ae8115029e38ec8078dd3027a156c028856d1c920e9406583f286ef04143f981391c760ddc37d42d18c9618fc6f0419396a21dd41688859032628345958179120a04545a98ad305b615c418b8e3b027a03e4082808716962ccc3bbc4590862193a3bac2d110b22cac0bb899c85a32cac16889050eea05d44ce47759e922c740a683ef167a39f459582d1120a1ddc3ba8f49163a2b4c1668f5b14a20fa45a2831907e22ccc0a6845b1f3a0eac5318b4b1ce6031c191835f16a63fac30b42d18eee3d2458e814d0eea32bc5a58193141a2cac0428a4902062674551833307e23d6c1f78b3306f6294428783571d5e2cf20c9d00b10b23d2458e814d05a224146578b4b03860fc47ad83ef1fea2ccc1bd8a510a1e2cf4569819f06d613fc0c98d3a85a3402c42c8b5305a20fa45a242d196563d2458e8aa305a215c419a8d1f0d5a18741af83191eb62942805cb2b1e922c740bc8177120a26747038b5315a60c8c2b883170596402c551835f0c2a185c72a8e471a3e395c5a2845b07c22cf2805c5430a92402a7a4cad320223d24482501196a6117c16f8b2b201e26740a1817710b20fbc1f48b3d168a116c1d590111696404e79d85670fe5)))) (q (q (ReplayFast.packedGroup 6 0x279a0b6cc0d052a109415f842703520aec0e2846b0df6301c0c3825f000e06b4193833f089e109c0b689928df7109415f842703520aec7e146f7838e00bc143812b1e3e3aea377c5b101611bb677885e50b760312374c4330b191b962548a288dc311c423985208dbf0fdc22a4023803a008c06746dd886220321edc42307b6115236dc0a1019d1196232820085ff138411c82fe8db3156c1ab42ff9dea37e40ff42fd85fe0bf2133c2a904cd1b56237882109f2207211fc23f1ecd1b4e7058e988d9f00d478c46cb806a3e8a364c02b1e0119a622d86fa8c030b04300436f80760dba316c3fd0c5908ae11586688d8b074440d46c38462143a35cc0651869126e24d8b2a86cb0d9400a43b587d200520f6c03f03d9029e05383b48417029c105442188be108231bc0bf1ea918b62138f428b2b115c531458988b228f22a5c3371e250e4e2c786471d0d0216587843106d6298c1c980f9099a02145034529825601ca28fc09b1bd1120e022810888ef34940e78d0687f3126c2a5436788aa109c0b6415389323ba206cc335106101de1fc8366804f147419a8594802b00540a980770e02162438c87150e2221f43848f5b090611dc2858f32802b00543d28027002a16243d0879d0a2e036436480bd0c5a19f428f40d981b23cbc1f883ef0ed61e3c720879281b3145c2b8836301b21e64049854307de3d6c3a68793083a21d43498f6481b31b941f883ef0f1e18dc3c94027802a01dc3c04015804e00547978528804f009c00a8f2f02ea1bb2013c0151e5e1ae42c48077002a3cbc19b85170ae2164c35486831e5605d43708f5b0db5005603b8589002a009c011801d01b21d9c7af877d066e145c3bc85710b261a9472381770d863d6c1f7871d02461db235dc5170b291ae60ba86ee8a5305d437b40d981b21d1c29481750db914a63a2836318b21cfc39a847f88b21ae206cc58901820cbc00e847f0046054c06c8589090614a41ab86e919e232043ea46b9862e1efa0a9c6cb02a601dc35d86c50f161b6435c46c58e1a1aec4b085890db21b1436781790ddd1b3e28b81790dbe0cc47ad88c10ee21b6a362c1790dd91aee4b080770b121b1436186d30daa1b3c75986a90d06145c7ad8f2b0d751b2e4b080770b121e043b5879d0f421b2c2b787a50ea6145c35486830a3f3cac7ad841c82a7054c3d283ef0b121e4c4b0870d0d960fc43b5856f0f1e05c439e415380ee16240a9851f076e258438686cb1eb60fc42b787270e1621d433e889f03261d0c0b887aa8e17145c69e451f87de25843c187b70f721dcc35486830a2e0fbc7958f5b0e45054e0a983ef0f79054e1db80770b12120c23f8477003a1e2c38582910faa147c0e087d70a121d1c64084f9065a3d5c6ac8db9046e054c17f8d728ee71ef4759876c8ee319f479547538a2e15542c7471f86623b82382c4cd13e91ba628e834719e11b66011801d01a6221235fc1ef1ef517162b9845d0756171235cc1790ded1ad62078ecf0125172e0a18fa48b2f09646bd448786a236f20c8c191191d01de24382df0b12120c23f847700ee3cbc2cb86c907de1e4c3ce85090f4213e438687a50a3e1c141a983430a2e36e22cbc2df0b2e1e842b98f2f0ed602f4517879d0aee1e9203bc48700ee0b7c2cbc70d0e0901de243858900ee165a2e3c5170e5d01de1d5814308ba1b943d081730d9201dc320879d07e21e3c34787a480ef116c2b983631c8e01dc3cc80930e9a150c4f54597890e165c0b986e48b2f1e4c1f786c88aef172c35685c70c8a145c1a1859707a5121e35c85770dde121c2bb8f2f0ef1121e2bb84870db2050c19486b90b120a4437786b5075611741b18c590f961ebc3eb8f7d0ee11ad63dc83ef02ee1b4a2bbc4870db21ae42c485770d7e1ba40bb83ef0d691afe188845b0dda1c7c37b4577890e1b642c4857706223cbc1b18c590ee6064c3be845902ee1c7c36183ef0ed915de24386d90b121f0c0a1832902ee0d8c62c8577100a1e5c35f457787de1ef42bb87528f8715cc0a1845d0756116c3e183f500ee196c35286931d6634343ea47c386220d8c62c845b0f9a1c7c3e447bf8a9239323d7c5790ae61f5a386c3f9028e0d9a163c2c706bd1b6635c86d9004e005400e80231e5e1bf419282df1e7e0c444b5870d003a008c00a80271e7e116438886fd0b120d8c24183f908fe1c6428f835306ce145c7268db51b4a10040aa8d048f2f11647fb478586561c9235cc5890f2e0c44243878502f205d435c871107de1c243d3c45b0e3d1e160ba8718890f121c16f84830f091e5e16f8483090e05d438a87858afe28aa3b8cc5303261c962bc85170b251c2e4b0877c8dd709641928d748b1316243e346cb829a29522c4c7c50d961bac3cb870b0f2e162418c83110e4a3d6c3c245898b121efc22c8fc50f8613dc27c87a68eaf10cc18b8f808b1315c43cb83630126150c3ab83170ee216242c3845b09ee1e9e79987ae8ee31b2c37587970e171a4c72a8eb30ee2156c46781750e151b2e3e3879714661c2c19b8363090611dc797877118b21efc0bb86cb07e20fbc3d387af0f8610c41b587c50a121a5427c86a51b663b140a68352946704547a78a330ab61dc2519c1151e9e0d8c51987bf0ac2024a519c7c70f2e0cc408a87c51e9e154474786a51c8e28cc2a48756946711643e387971cae) (q (ReplayFast.packedGroup 6 0x117622e8f7e850b138c344413b813604ec445427384e60a1467c427384e209cc67b44d187561652267c39f05d512962d586c8891311e4244854e892311f46dd42899b1234a42488289050e369c33c8cfe8923362469482711af9123605f87588907051c7394137822a04da236c2c10dd511ae70583458da611ac19c8345134511ae7dc899288cf119c2358d150436325a235c221042a32aa233cccf1a6a084c6b84463918e086c1108d10889b0b2c1af4401884a13ac2ab43a381261a5c208437f89f2161a1b0c52b0a010d7624b803706c10c2e1ec83f285a71bbc2d3429f8926075462641ff89c208e40ff4169805613ba02cc05902d10a3e162828e852b12942518092850b0a1c68e428395c20c9c54b42798c121852137c3fd200109ae1608f5884d313e4538426189f23cdc686425d950229e428b8a8483e30cb41988ac8838b12942fc41b387423a920aec3f7073e37c209dce191e2104a624e819c805b11b42338200802310942b64007800e2ffc1fd83fd02522fa4008822d17e6302c01681d903ce092c6018c09027609ac3168c0704de0a4c0718838827704a45f4800717fe00b40ec8c03009a07ac608801103862fcc015822f182608b4227844d07f60fdc1fe830b01c609a41488e830bc2179431085ab12b601c4607838f1be100b60038bff002208b4227844d07f60ff4016813b04d609a414f83088277001c5ff8011045a302c603813b089a113c185822f18262fcc22585e3181e0f241dd8adb15d2112c2f183c906222c0209dc00717fe09e413d8bfb1f66305a016c00717fe00441178c13045a302c604802d182e160409d835d143904ee0038bff002208bc604812917d206240e581d71806304426084a704c22c7412983e70a4900b60038bff002208b42278fb302b900460038bff027637fc0948be9000e2ffc09d8ecf17f600b40e181d903ce07ac6018c091822013425d81c5181e0e4429485a50cda06cc14882930022301a0e2c0071b7e2ffa09dc00717fe109460b813b038a079c0f5856c838b001c7da8bfe8277001c5ff844f027630240e28c11094e22540ae41c597f6001c5ff813b1812079c3358c0f080204a42138137084604a426383a717d2303c1c883f7024e24aa09dc12917d22fec016800717fe0fdc21382bf025604ec0e281c303b207ac6018c11009a12ec2488643181e37c41c78670838b04a45f4812b000e2ffc1fb866b181e100445e81cb03ae300c7938c108253001c5ff8ca5000e2ffc0f481f11f66305c0948c0907ee08b41178c0b18260a142c081c518262fcc2258c0f07920eec58041f1800e2ffc227825d0252001c5ff842515a607c412fc4b10ad904a60038bff194a001c5ff8129089e0976116815c838b0e846f84129807e0fdc1fe81350211001e0038c09038a097c09441c597d2001c604825d038607d40ef8c111806013425d802f038a177430985db0b56124c1fb83fd0506304c14a8391181e2fcc071806f024a049c2418bfa852b1344038852b01c230548048bf885072fcc14180e300e10a0e1fb838f0722303c1e38f8a84bb097412941c5838a083c0038c09189a12742498c170ad2304212ecbf301b62fa40038c0901d20fc41f78bf9012e0a0c01781c5041e0fdc77d85db189a06042468379181d07160038c09038a09745f4828383aa15ac608425d838a070c0758254838b09441418007181215ac608825d038a1274213841d0bbe07cc0ef8be91806204c6ce8291065a30340748ca885072fcc1108c1307de143a12fc3f707fa04d45a8425d8976300c0ef824e838b305c0038567181106b62718522830f03a41294007800e03f20b6c12d0d9104a62278156800f05b40948c130462001c60182bf084a15b40f1824e825304a45f986cb17f205b40038c03057e1094713856c82db2fcc01a8129000e300c3728c1309321b2c1108bf9033a176c3138e271452304423884af1c02303c0f0895b17d104a61fd8283050e0a241388c0b17f6305c60384631eee30343728c1317e6088418f835b0839001e15f81a902da001c1418271035a18b460582f1180d001e0e283f704be176c2d58007093e12742498c0f182e30441d18bf317d200d402680e300e201bc1c7812b05d62fea003cbf3038a05b412f85d30cda17dc14a8c0f00760dfc2ec85bd0c0e001c18680fd889e056a003c1a9057e10942138c0b08c60ae46038293030e11ac0d9800704ba0b7c1698bfb025203f2169c3f707fa00f40848377069d061e14983f707fa061c0778bfb007a042409282d288c70fec1fe8f2c86ff097c14a8c0f0076176c2d581c508c62fa214ac5db0b562fcc14a85dd0c2607141fb86f717d20e8c1d08ea518220dfc1e384bb08e211cc60984cf0a56148460a46f7806a0714231c04d1ddd0a56020804517d22fec02680e30ded097e12f848d093a28a460b416d838a06a415f8425084e0aec0d6816d0bc2175414a849f0932303c6098bf3032a0d9e10783c70a1d0a560b685e10baa109415f842703520aec0d6825f9d7600d45f9416d884a0afc21381a9057606b46068295038a0fdc0b685f70ba6097c74181b31822118c75d803b005e303c1d18be884bf07141fb8001009a3aec77e8be9093e30441d18c0e835b09c47e18c0682db303470d8c15052a0714227844d089605b40d78ef304822fa45fc80e506ce) (ReplayFast.packedGroup 6 0x10ca536c0cb1c8e048a535c179101529a622d80ca94cf05d440444ef985e13bc62e4a65913a05e44a54a6382f23ce252bc80902ea1fba529c92502e626fa525c9b7137e14744ba4215949608541098cd2844335cc65882211a35292e69f821b193d02c61db80b0947b337c1098cd4947328e461847b982ca1ee2097c0f9025d16662cc85a681eb03d41324a3998be084c6244a359ada084c6964017802e2992519c05707b9157e6968cc5042635b2030cf2100bf3c0c030805e816700fc02a80b30abe0232515c833111a147444d4063885a018a513cef10bca05b62d5816c944312fc422467380a619ca4f5c9eb19160384618405f80be397a293cee30a4d285662f8c77043630c2293c2e70a4d27d64828e24847700340dec471037908d64fa823b19b608d466f423b848208ec6a249f599ca353411b8d6893d7037c0718c3a891f025c06e848e801703bc00544c5897e1312311c1731241126e7488dd2816f188c24d40b3807e3c92001c0b3000602da0f7c1ef13d50166050805893d73dec0af49e787aa0bf451a49cd82920422002c5e7000925c60c982c5124125ae1c783f292c312e425e8d5092b70e3c1be492b842624aa4a8c4df0436380a49ac1f504a524ae01a8e12833f083c0cf48cf805e3b4414f48c7873e37ca45ec20f1b7d225e021815e912b3274048448f891e0eec7754885841e143a433cfd1132625d41a389be90af3ed40af484587b23742418c8311e1202ec060887290631ff44db80bf12e920a64148179103520a6400880506d61ffa411c9d313ba0dac4e4481d8286171240dc8ad11620dac4554801900205e4456480d8eae032a3ebc3371e291f3622d8fc480d301a43f247c9936a13e44de47c78f921f1c4118baa8f971f145d647c38f862e641948b708f9326ec4f0832b13591f1e19b834316bd1f161a1833716c11f0e19b834316b113fe27d84ff17a11efe1e380928f7b0f1c207447588ea38b23dccf1713691ede1f088728f5f0eac28b87ae8f6715e422e86a50a411ec627882b88f5f117c32c86410d4a219c1e647ab996e34841098d5e8f4b1e6440247a19f62142a3ccc5710865097e12f86248f2f38fc4fb47938f26251c27f89368f2713ec27e89388f1f34bc1388d7e8f171e2c27d84fd172d1e2e5d484ff17291e0e48d85231239181627e84d0853b155434886050539191e34786470a411e065b78b671c822dda14ac3a3052a15b23bec54909d51de628b8ed880d301a4407806d10dd01a6035806914291dce3b985190a2e2aca3b9cb9d0a3a2ad22a6c54d16b51db61a38aa88ed71dac54b851715251dae28c851d160914a621a85550a511d9e1a087108a53145c1c285288e9f2b3419e8ad88e9b2bbc2a48ba28e8f3aac7a9474589f2246a3a1cfc1131e0cd44b74073805e01cc78e829e894b12942ed473f866a0cac4b943f9944e0cd4350403980720fe239ec1c71b391c8e2bc87228abb04d42ae4361891e0d8209dc21502750a7e017829e86bb0eec1ae41db80b6076a39ac0e913cd0b0e23e82c28aef0ce435043c188b60f020f2c5790aed06fe0f281be8e4f0c7c44b4723867a2112219c4331f011c7630b835e89e30fac1f084f08e332d1c1f28b348da705d44f146b58da62b2c1938b828aeb36fc35a40278a3a15d401345f98a3a17e238ac3d7085d1bde1d58ea68dd71bac37b897c8af7267c160898c8ab315642ab857b1d3d0af61958e9d0e490ade2ad83f7057a0ada369c3350da51c4628e85751a3d1c361fb8fb11bf90af615e82d70549142e6fd850a8e17145c16846eb866a1baa384c70916420c9c5534709865a0c9455747058a3633c2380c3350d221bee16086a08def0ccc19689a08dd70cc478389708dcb156c42b46a38a2e230435146dd9d66036441446d386562ab2343ce37058d19c612b81fb060919ae2508b1c81930e14064465785960b044a846438a863b7a310c4cd0a61181e0a880cd005117e605f8e868bdf3d2c3438f848bbf38fc51645bd8bbe16f45ea8519157d177e76b8be28b7b147428b8ac28727145c1c94279864a0c3c12c835f04f20bb22c2c0c11d09097e253825e8a8f151c2f740cb9726032c5e6443f8686050c2bc843e889b150c731443f86262112065c0cb17950ac60bb88048197032c55d414f82f22012065c14f019624d20a7c17902ea20140a789cc819715c45e48519019627340bb880507e20fa45d78bc3070a15a2065c2b10195053e0a785191791053e3d987b1029e170449a414f87d22f0c1f88baf070a10fc35486450ae210d40a7443f8ae23acc2c98b3b0646392a0a7c3cd07a610fc05c86571ba6047c59d40cb8ae216142c986ad1cd60afc3d987b1029e032c402844d07ca2f0a2c2c3230656381c5b540cb8f661ec42e088b907e6387c06580cd01fe040c68c444d87d605e45e4893502ee273408a895f0c2a0ac46de874f06462bf42268a2085630c5c57e41c983923152157c2af056213c214dc5710aaa04441a48e4f0d4a1a9c72386030b0a162c7e3829a8ad30d2c06087588a533b0421f86568a47145c2b8845b09f20eac43a86330d263a5a290c3430e49140621a806d0e09108e2118bdf0a362b2a211c5191e1d029e053845487b70174211845507b63fca277c21b18dd09f619882c119f6348c13e8d7488c7118c6b388c70426349a275c4570db9))) (q (ReplayFast.packedGroup 6 0x3acc71f8d0c8aa705dc41d45158ae214543fb89890f5225fc1f58555130a0e4c06f80e1186514562a987a702ee14541f588408aa705dc421451582ee20fc41c8805070a0fd42188ecc84b70a0c09b8321061a1f0412d83f107de0fa428a832b0aa61abc1668655065620cc4e546af915e1e9c45645538ae205d42a98d0d0f4e1a4c72a8a2d11bd154e4998927070a15a446e4515899605d4288c9a90f4e269a265c911072f1e9c487425b841e04dc186881907960f941f087c7065608fc4008d0d0d261a7c72a861d145a2284166835e847f0cac2b88175028605dc35786b30fce1fa468686930d3a035c3048e550c620bb41778e8f0b26096c20f84150836154c28a81671c5208fc2f5804b0a22132c1cb4819861a1f1c19587cf10320b340bc880310671a843c248198fb222bc3d3878510021aa41f58645115617e445047cf865615c40ba814302ee1fac3d385170f0a0a8c3f486a50d52185434983eb0c1619143f382ed070a0f3421c8edf04ea0d7a3e3c7c702ea05e43fd47c795161f8a3e0c283026e0c342cd83ef07d21ea40ba87b591e61e9c47847a993121e9c4c3475995ba1e9c56d474991d605e441d47119c8e1f322cdc59b0fee05e4451459b82ea05dc3ef4283826e0a0c6e181930e82403c22eceb30d4a15c4388898b15c2166c585814307de0fa457f845d16091c4623f87108e833cec08288188e232dec21f89da8b3739e44c54283826e15c4186859b076a0fc41f783e90e92051c0ab82830e220c8c1988e4b03251c4607c8ddb0ae21aec3ac871f021e064c08f8e590f6a1d043d487110f8235745ea47a997721ea46ae474195861d046ae47b58f6a3574065475996ca2db45ba871115550a0e57a8aff160a0a0c3888a968e930fc42b887c70e9205d44e289cf13aa1c444bc47498ae21c7e4968937127a1c44471471b91ea05d44c5459b826e0af42bd86050656166a323c1470ae21fb43ab810f100a064c1fb855b023e10bc0b5883307060f5c05c87591119166e0a38571061a166c0bc864706be0b040c9855b023e05ac471815701f21aec4a18dd907060f5c246893c8d7711645414647828e15c430a86171caa391c7598e8f0b2616240c985511286047c0b58dd911c60f5c28e893c8b37051c2b887ed0eae0b34087835f032618542ad811f1caa05ac2cd85928c0b244c0bc88688b3728ac40283d71bb115ee47a8179108d0af615e8abb11650af60ba81770fd904de15e857b0c9a22e42b590091d021d7409b81150c96166c1298a4907d2062c0c4871b0846087a2cdc1150c961f3c3a4457b857a370c18681110af6278c58a8b55065e0b042cd814d06be185c0bb889d07de0fc46578bd3178235045f2459b962a370c5aa89e3065e0d4c52f8b8308da096416d856b1b0205dc512889d099a0fc45e0457b9b860c342cd814d063e11bc35d82bf027e03e4082857b113e0fbc1f883e90c0a0b043234605969a2cfc59a8605168d1aee43f86bb06be0fbc1f883e9195e1c7a43fc331066e267a38fc6170e3e145c5e28bb51a822f5a35dc6bb1012267c198835f0c2a185c72a88c10c6a394c4eb843b08860f847c289d08d770cdc1af86150c2e395441a85550d7605dc44783e107ca221c43f8caf1a8220122cdcdc31c160d4c52f84fd0b36118244fc835058221260bb8848906b05dc42d459b87de0fc41f4859b0f021804323cb071602390457b459b963e2d1c59f8647166913f64d7898d133e1a1c23682db12ad11860bb886b1092180442d411193be2f9c0c9846102221554588860116fe05340bb889907de0fc465783e9179e2ef45f08bdb070a0fd4218859a857b22d415e84fd004e0d3435a831f08de0c340bc86d307e20fa41f78423106a2d545e08acb17a60cb4533835e906b1c7c1af8331066a2a9238fc6150c3618fc72a86831e962f145d88b3f070a1c7a369c34d113a212442d870110691ad616682c915a9009e5f38aa7069a064c2aa83f107d20fbc5de8bdb158e009c5e744fd857a22d427e830d113e0fc41f483ef0d6a1b4c5e08bd314ce0d7c1668b1494cf2f7c30a863f08463782369c89f07e20fa41f786b5061a1b4c30a835f059a04b458383e90a2e149463e80e91d6e0d42369ce550da62ddc5168ac0913f05e444e86ad90d6299c356861d113e0b344244a67945a20d244fc32b1f191b4e31f8e550f0a2d9c3478b6e89fb22d45bf8be7065615e40bc889907e20fa41f78bbd17b62f3c3888ac6857b22d456982bd0da60c7c237817502f220241f883ef07d2271c4e889d709fa227a15ec8b50da622d4569817914ce0fc41f783e902ea26bc4e389d1057a275a569c17513bd22d6186894712961de418f88f7116a0d34483870111c922d64a3846f116a24e43c98f3907e20fa4497893f113f1a3c722889e916b0fbc79c47799296251c48a830d116a2bf4356861d0d5227b43228ad312720cac1af82bf122a0cac47b82c1120e156c08f88e51ba6146405c8779049224fc0d483d70c5a10ba57eca2d11c92b4e2bc832b07de0fac1f087ef125e24fc1c2848d11c92b2648382c111ed22d645a8f3907e20fbc497893907d2191c49f4abf82ea269a55dc17502f2201a2cdcd410b35295e0bc8a56954f05e444c4a8b82ee229a543c34310bd2a0e2b88fdc94fb391c2c44a7587560f02538c17914df2014425886d0ae6) (q (ReplayFast.packedGroup 6 0xc343ab83210e2205d44d889c913b2143434e86310a02092c4ac4757859a04dc1f483ef029a0c7c287817512da276427d83ef13a60eac1f889c902ae03e42ca89dd0cce0da404985650ace1c6e6cc839118dd199e1c286670a3625f2388c17513a51ace09184ff850622dc0bb87f0850705d453541f1824604dc0f887410faa1f4c5f1828313c204542e083cf8c96094a141c28317a20fbc7c742838a92370c0c982c1061a05dc44d83f107d22efc5ee838509d60eac1e741f18d6607c4091813705060fa400a8ddb028e1f4c4a48a89063e055c7b4875717c6120c6ae80c71cb2047c1a841f1824604dc186820f06420a0c359834d07d2064c1f782c109fe2f445ee81f108b60eac1af8f590c2e150c2a4863517c63f3c1de46b38246252428ec17513c10a0e091825b913605e44a44123826e0c3412d831f0eb20fbc1f4828302461c4428e83771b861ea43598eb30d4a1bec723851515f51c4652087a7147d147628e834d0d663acc35286a91c8e1a0c28a8f2b0a322a4228ec7a902ea1bec479412387de15c45218aff02461a4c72a8eb303260d346e1871a850704dc12d831f0eb20fbc1f4830d0506370c3a087110a391c7e419869c8a3b15c40c98eb308fe1a945368a80850704dc3ac83e907de096c18f830d0a3a0a0c388c71110261c0452687a7149d1c462b887490e221e9c0918aa10d26395406c471196722a7c28b80d913de3caa141c51d026e0c34141451d826e096c18f875907de0fa4186834d0a3a1c4438f817511961e9c4644711869a15c418687110d5e1bec49981230d26395406c88de8e230fc42b8830d02ea1c443d381230d26395406c89768e2315c44e589c10a2e0e14795867d0e2219fa38fc9630f4e259228ec75904b60d3409b83ef07d20fc42b8851d11660cdc38f451d826e096c18f875907de1dc41f4857102ea27544e781230d2621d428e89788ee32d144b447598eea096a351c6a310721f7c759833105921a82351c17911d23acc19886a50d46391c3fb851507c223c22bfc34d0ee21df42bf88170e02204a2bfc34d0ae213ec3a4857f10aa1b0428b83eb1e56214433e87590cfd1c4631f8e470e2115fe1a683e110a615fc3e6477d869a05e43a488c309f61e1448186a30bf20c8c33e877d1db91e161a683e112021f343498e5501b223523bec0b914751dc61a682828eb318fc72383850e233edc7dd46fb8a2e0a8c3b845f98a2e3caa28ac4f90f990f4e3a483d187a205dc0bc88a487a31f840ba87f885071d240c9425b84b6051c1e8828307a6047c074816a87a70d44074816e87a33a046e18350850704dc12d814705060c3428a83d107960f941f083d30ab6047c725816b06460f5c6ec85f90dba177c68686930d3a39543298a2d02f2236c3be88e08bbf15c406587570b12177c46e46dd8ae220143ab8459150615243f387c10fd117e62b885f90dba13e43e686931caa03640bc88d68dbb203448745f98fc61d5c40243d387c20c341e9832b0bf21bec3c28d0d0d263954516817911a917e62fc8eb3021e1a943ac87e88bf3214c686857f8d26395436e43d387a615fc27c87cd0d263954759817911f515fe0bc890e87a721344318eb309f21c4435243d1828e0f4c2ad811f1c9605ac19180b90bf20f6c1f9838f0afe0f440bc847a8eb3391c686447b91b611ec499457f87a2220c417847b8bbe34321edc3eb02ae01746ec8fec80bb01741ed838d08f611f42bf45f98ae217e426581790c8721943d388628bf30fac32185f902f224422fcc5170b261aa40bc8645121a17e446b464390ca2184506882a87a7051c03b864306560f4c37dc6fb1d650f4e1e986c10eb220663d3878582f22402360c8550f4e214a1e9c32b028e15c41f5815701f21aec1e986c10eb305e448146c18f0a1aa40bc864511fe17e446a43d38656201442a86c110a2041c28b8785070a1a94354860b0c8a0f341e98445075202e4177849b03f63712321c6430e933acc19886fa8c8723ec0bc884c8a2b051c32183e507c21d243ac85150ab6047c0b5900907ae37642178729103220ec68686931caa28b40bc88d2907705e44784819900a20fc420882706d6146461547599d661a94723850d1031190e0a387490eb214542ad811f02d602e43fb83d18656145c3c2895f0d52185433e86930c8a0d7c29883d1057e131c21c86430ad91d662b88eb30d4a1aa472386450a1a1fdc3ac881991e205e4420475987d61d623fbc8f302f2210a3acc75902f223bc2fc88d28eb31f7c294883e8a2b23a40bc883884b70a0c09b8321061a096c6e1874114be382c1a9851507de0fc41f487590f8e206421f87f69033206468687a70d3a2d0c59888338ca61df240ccb3901961e1471f85888f8f1f1c23f8b730f4e032a3e3cb190f4e2c6a3acce0b0eb21acc75986870d4a391c286824b14051ace56787a715a1145612d81371b860d4c7058a5f0e820a0c18685150caa1acc3fb899b0f8e16242a483e507c21a744ca89970ca613aa3fbc68708fe11b416d89548f8f26644cd88c10d261622359c99108fe26aa32ac30d0d660f941f08655087e05dc402885110a6116454185490f8313e407c86388d67195421f86b302ee2152359c78502ee1a9453e88048cab05dc402847f109914561a98e0b0a2a0f842a9898112fe19544c345538aa605dc41c88410cab) (ReplayFast.packedGroup 6 0xcfc6c8817309f221ec1f78b9883e3021402f89bf16c6050c5d68ba708b207c4597833b1fee2bca0f8c30d1b86054e1978af280bf02140f883f706420db4107822d044e0ba46348d911a4632e46b0802f01c6026c05788cf0d9e16cc2d785b51b1e175c2f385d10aca054c788817d02fe024c0e1806d038e0a741cf8b2300be3522174c44105d20f6c1f783e906fd0f6e13c837302e6268c1eac34112e907c604281f107aa0fa429287731b250f560f88c69061a32e40718879107a217c3fe82f9087e370c42741f1861a07c46e1828f851e38521e7c3f70f410efe3c58d90877b307420e883d100a21e42a484fb1b2a36445518ea0874720f440284330fc907960a181e502cd0dfe1bf89b50a4626da1bfc7c30a462de21b9ca870ff90cbe5d68ba70592249217cc8790fca0b24402428f84f20a3c16482e98f8a26f2164cddd08650a3e4dc834316b907c62a581f084f3242c1a188a883e33bdc4c9413782ea14444d84123823e064a063c32b01b21c9441740ad82ee22dc357851507ca1a74414863b077d02160f883f1015a048c09b830d076a2c4c3b18af907de0fa45818b0908b613e41d58385010a23e40ba898f028e376c0ab80f90b2a2c3c2418d5d018e3964191811f15ae0b247ac835f0a86185c0498369065d02163a0808483e302b4091884b03e20ddc0bc88f883e302b409181459e52212a056c0ad028a0fa400a83f103e2048c09b830d07de193c27c8279051e0be42438351022a0ba40b742f9828e370c08f816b05d302e43198bd91eaa2b12147c14709061c343dd811f01ea0d4438480c71b061e2412c877a84f307c409b8123015a05141f7864f07d200541f8830d063e387c13c828f0a920dfc34e865309d617143d68a48851f2eec5428bd90b7a3d2c7228de084f3048c0f880ad028a0fa409b83ef063e143c70f8525069a051c18683f7020a029c13c82cd0582242213cc57509060fbc32784f907d200541f882790ace024c1d1836908f20cbc063861706460d7a13cc4631b3629fc28d8812833331bc0718cbe828b02b40a28115079d05160568137028e07c4091830d04a2083c18f819907c20fac0ab80f904d638840a28179051e29ba0a2c6f10dea24244988941122e0b041c2857304b20c9413c835f087a11140a286150c2e17fc304863f0bf6391c14b82e9079a19842c584bd03fe137c2a28546851f0fac1f082cd02f22174448888110da15cc12c828f012615942b38d771af20e44631428f841e0da41928259086a0e14166827906be11140a286150c3217fc304863f18b60a5c17483cd0a020bfc1ca426b87c2051c08f855b07b605aa0ccc251063e02b40f88123026e0c340cc828f07ca29c449d8941128a245c27c82af12121524192826a855f051c08f816b01720be2147c199026e094418f81f102460c34538863512750666128831f015a04dc0a381f102460c34386819907ca06a415785430ace0a3c484893b122e0b0427c83251eb10a3e16684d509f20dfc637869902f2049c2fe885d051e21b2157c09306d20abc484893b122e0b0427c832f064a1c72157c4d508b613e40bc889110da0eac2868e6f077906a61b983e507ee051c03b811f1c96156c0b5842f0786401419180b90732279404985430ace19e415c81a9055e0b3449d894105f33d5447342af9eb20d7c27c8615178e2af42f890068333051c09b870d00ee0c341f9815701f2041c080819907461a5c2a185650ace15841d982af09f20dfc34c85fd05f224c45b4828f166d0be617c82c10e36365a1d9c11f1e8a181c0b54199828e11e47bc86df07660f5424d414f829e3f3434e863b0ca606643f88669128118d60a786338a921714736837e8b8b15240cc84eb1261053e0a78944865f18d47238f9285f321740bc8908855f135449d40ad83e2048c09b830d055e370c3a080ad07e20fbc1f482f9063e297c7058353065e274c4ec89c91046199a197c32f07ea11642a485c506fe1a7432984eb176e20745b445c596823fec5b8432f96fa032c5a78bd90286116c12c8c190b890be61f782f912da274c4ee89c90e3e3f3217cc3ef1b860be4197881314ee14ce53f80c11ea90cbe2a48fcd0d261a7431f8653065e0b045a084eb166d0cbe27d8f59065e05945a08b370dee2d2217cc0cb169e3f5c5ec82c106be185431f8f6f158902b615781370e82370c0f88123061a02b41f582f9063e297c7058353083226c44d089dd08da09642a485671b0d1066158845908310be617c896d13ba272427d8fcd0a921a7434d86530d062d4c29980f9099a04fc16d895885f3370c15885490c66132427d82f8815b370c18680ad063e382c31e89d31342277427c82c10ca315247ac463d94a2116c15884198a9205dc42e8ffb10d902b620c896d1016274c4ee84fb015a15241e08cb5075627241f289d88833370c1868a51083218ce1608f90883313e4158854905f33d640bb832f10b90abe35983f103e2048c09b830d07de0fa438888b7127624c44a0845b055e245c0a185c50832172c47342af83e2048c18f88d1026e143c0a6893b12820eac27c845b12620c340ab80f90b2a25141fb8575014e0be415f82c105960d6c48488bf08ce156c15782950aca07e217cc3ab08c6159c0498369077a18cc31e863f0c3a194437b40a785f2029a388c13707d20fbc1f881f10246))))) (q (q (q (ReplayFast.packedGroup 6 0x188a1edc3db124910f64398571070a15a4416442d8ae213ec08e8f2b0cfa19fc31f8e551c8e163c7e2841b087211641e68b9a884f2bac1628b2687b72bcc1628b2e87ab249449188a90df624721dfc5710bf219f472a8a3b0ea602f44c942e9924a09e43f28925121615e4174437f90f20d0e0b989bc86771e642918804867304b464142dd825a30da0b8c90b18a623f208dc3e11239017e19c808500be046c16e83e9173a0fc45c58bab069a2ea40c98ab507de15c40b88b948673021402f8b5f05ba0fa45ce83f117162eac1f78b95156a0bfe2bc876685bb1dd408d808500be2d7c5d58ba905ba07945778921021e10f40c942dd828e055c2bc88770f361e74186864d06fe2484577810f0f32064c5d18e4b023e156c0838101156a0c8c110cdd90c0e0e0c2468b9c842b2bbc5d1874d08b21e6470e89210d26370c72a86950325046e042805f175626ec5d4857102360fc45c583e9173a0e140b7c5691569046e3ba805f010a2d7c4dd887717522eac577843f0326370c31140698f322bba02fc06902360fbc1f4805f010a03a43618dd31172109c08f82dd03ce092c20e83210846149439382150441047628b833a82371dd41908231010a017c03481e50642158c1868227087a083c0a3807702ae0b7471081c303be0d446de816f084e10ac804811d020e046c1a183be82370d443d18b6315e62cbc55c89f504b20ce404a8c650236356c17f8d8486870d440b79009051e0cf417c84f906861dcc28c83e115610d0e63e80e319a104761a88dbd023a05bc147814702ae0e8c0a9801f067a034c17c83e109f20e6c19fcae90592032a147caf1175a0cfc491421f96b2043c59241e585b6094a0bfc34307a905f65d68af3174e2e645c785490c7103c63fe887b10f2213c402869508b205f2034c3db00be15ac042830d01e20c7c0bf82d905ae0db4116806907d214940f2828f07ee0a9410f84238ee62092147c35502a60a3c3b9846683cb254c7de81e480d31ff443d887910be0e8c3f2880f084621cc1f083e510e221bc03484f9099a31fa211c5230a4221c435383eb18b6140443741e592a6284450f842d1176286408681e482ff03c418f83db010a04241f786c3010a0f6c078831f02120fbc1f4834506a6083c02f856b04960b741de8125044e08b4074852502fe17342f384830846119e61382a5043d108e211877308cd120e6778d711c5236e2233c4f917310e361c68c530d2a1e021c6cb27164a2c5c3d98b2882131ff443d887910be213c21f883c81e3017c07882d7049d03c604283db083a121c02f856701e2143c24183ef100a1ff443d8879109e07c441e40f1810a0f6c20e848700be0c840a6856309aa03c443381090ffa21ec43c884f107a0a6c22d88710df61eda084c14d07d20fbc1ab846681e3055c1868575008618946eb810908e203c41fe842f071a0e8e43d83a310f10e361f883e90719135602f82db049d066628b8aeb172226dc5938199173d119e2338c25014d121e3c584fb07de21e21edc81504620f6a241c4110f7e055438643db902a0c7c06d805f0ad602141ed843d85ae094a216c9531df228421edc0db06a60d1417c83db077a0b6c20680d507c21f240b9839a881b103461980df1879103607180e119190f6e11683db186631e406f852b187a1cd463e43db81c633340ea8c96879f2bb456c8acd15ce2bac21881430b3d0ef64a98a1d14122844500843f143d0be663d80e3199d0bce4c187991371066622d829a80bf06641de805f010a0c34179831f0c9a0d4408f8dd320120f3c3dd8147107a09ac38682f8879f047c3dd887b10f220b4135851910e213e46cd43bf8fca217c427810f10790bce0a38323061a0bcc27b850f079e0fbc1f0887b10f22014439857108b2145c42c42f3828e055c20e875d06420bcc231825f04a20624021842d1cb203a424d4199902a0c7c1b6805f077a193406d835104d6047c2ad819887371d144914199877a374c8048085102a036c0cc8227030e08b40e1839b01c62fb46238c5d18e210bc09d852b07060f5c28c8faf17410e6e5fa8cc1085e14ac1eb8cbd07360fca1bfc3bf06fd0ef61de8085063e107402f82f505e6053418683db081a1b6412fc15704be118a206ca550a1e0f3c1f783c510f621e4363866f074715c41d143db877a0c7c40a43bf81c6038464443bd86aa017a174c8a91232247417480bd083e0e4a174c90b1152050c174437f985e0dce06f8c3885d322a448c891d0a2e296a0bece3f1f89017e042805f028e36f4213842d02fa0c7c1748dbd028e39fc18f841d084e0dcc2ba872708c50dce0a38157063e10742138fcb003e1c9c0a3815708c606240218e9082fb017c6de8e4b010a05f45b18b2f01ea2bcc12c8ab9067235d20bec1471c9639fc0b08321067a31a465c820f01c605f401585cf0b6202bc04d82271ac10cf619e874f06e61db458b43738682043c54e433f96c2043c596433d92160cf447e433b923a2e6c5758799173d0cbe1b9887a80bf021402f814d063e107419783cf0eea0c7c2ba83f7029a0fbc1f480a708c50cbe042805f063e10741978c691972038c1de83ef0d860efa197c05f010a0c7c20e814d0eea02141f880e907de1ca4361878b1b2e1ee467142e9881a3a8c28541f188b20a6a02fc08500be2eb45b189bf03e21104492836d1572) (q (ReplayFast.packedGroup 6 0xf841f588af012222ac392851711820b5c1c286a90cfa1a4c3228531079a131c21c844d0ad9031e01380a9015a0af402f830d02ea05e43fd859b019a043c1fb868507a2156c33d808b07d60f9440087a7100502b652b87788153009c02f830d001a0fac1f283a1073a02a405680c709961ed406b87e90f4e1faa06bc3e507d60e3c3a4847b10321e9c2ad811f1bb2177a063c39d07420fac48988f5126e0cac22d80c71286024c2a185611c9a048c6ec40c7828e39f435d40ad82f202b432180c70d4a391c28a8841019a043c1fb80930d82158473a40ad8c0a211c19586468153009c3bc81790d5a2262013c31f004e1f6c05680a9004e053402f830d01ae0af42cd817702ea0f4c2ad86fb002e1fac1f2899c81af02b40548027029a017c18682bd0b360f4c2ad8017133a0fac1f288010d5e1e9c0bc8802815b009c18f87db0152009c18680ad066e0af42cd817702ea1bec3f583e107ca1b72056c0a9004e0c3415e859b019a1f644588fcd0d361a0c2fc88af07c202b445640cd82f21e92054c02714ae3ce4013c31f00be0c3400683eb004e0d342bf857b148a1a8a013c05f001a0d34186802701521ad456440a987ca02a41af86d30c2a23040bc893e804f009c4a340a98662216c0bc890680af0cdc39f401780a6015c6ec400d828e003400e899c801b051c4ce8017001a006c028849a810b050c3d9405f819a0fc404280a900be0afc1868bab17520fbc2b883e9172a2e7422d8aef01ae1d0449082c50326156c14a85431c3a1a4c3b9887481af2bbc5d182150f3226ec3268920815303341f8805f057e0214186833d07d202a406b817d04ea2bc41678a1d049610743c580e084eb0cf406683f1010a0fa402f82bf01520c3406b817d04ea13e422d80e1063e37742c5869304d60b0c0a3870d0a4a108c19c42c388b613e46ee858b0d26395431f82c30a4628b455942c387e226fc5d08b8f0b0a2ae2070c3f7083a0c8428782dd0aea053405380e084eb0cf406683f1010a0fa402f82bf01520c3406b817d17322ba42338b91059e156c50b82950a8609d427d824b083909d628b8ec30b0d05f60be8af1174a03ec13a417d822608c427c82c301f203ec0be8ae715d604743974231974e15c411842c384422b9c3cc8b8e82272e645748799019502a61f483f1061a370c220864d027e02a407c831f04ea10743c5811308b60a64110816713650a665d3829915d9088622d84050b2a390c22186990b15059e57382c3171d044e5cc832f15d1035e492892312362474291822081530fa41da83f1061a370c220813f027a0d1407c8155020609d46ee8231015226d44db89b30f921342054cddd046211641fa810b0906162c34980d70c12395413581430cb6059c177838d075202e40fd87a30152044a19ec3ef019909d65d68ba5171a2e7c3858b9684d72d8c5ac854d10ea2d6a118cba7019609d45cd4221924a248c48d8919123e171c48e40e1825a31841098c50819b017c15f80e10c9a051c042830d04a20c7c03b80cd0f3621dc4908bab17522bbc7b482c50592064c5d181571c96156c08f8101020e0c8c55a82211ba5033612880e1028e0c7c03b805f057e19341358085061a0d2c066887b10e221e41d1883d09f20cec38682c510e6310c4278101020e156c1d940cd810a09ac070805f057e094418f814700ee0cf4725855b023e0c8c7a28dd3017240241188bad16c22e5c55b8579145a1d1c3528b9f02ae371c1f28151019a03e45c68d5d080a2e92118c33d023e374c72583230ab60c3415f864d063e0d2c6ee823109f22e64558833f1bb20e0c1eb848d172108c618f833d023e374c2ad830d057e19341a5814709aa0f5c2178231025a2fc226ac42306721c34395433d861a0afc326831f06960a3c1ed833d1bba119c28a86931caa27dc2c985191539119e57482c516490d2e48589251246246c28686931caa0be651688d885bb10743c5850f05b90386042830d01c22ea443b89bb08ce2eaa070c251063e09ac042830d01c221e43fe887b10e2217c28682798d263954346882c81c3017c15f808509aa0ef4042805f057e1354529808500be0afc26a831f1bba038413c81730f9109e60428231063e09e41aa82f884f305fc554834b1345038618f830d121622a447682791236050c286869301ae182472a82ed1d1e09c420f816701c2037c1168c2c89ab0c7c1868eb9068a0d4c11882f90f92120c5d68af116c22cb4243c1430e45120e27c8b9916b22ba4222c43f16490ef61a18922865f15c414c84590eee26cc161c29b16450a660658b2908b60a6c4dc42758a2e197428a426b80be0afc04283eb07c20054128831f04ea21dc57782990c9a09ac4b8429993760a643114275863e0f841f582bf061a09d4326826b051e0f6c6ee82c3084e0cbc1628b23070a0cf4427848d15390cbe573852915990b0e485891911da247447e83850a2e155439184451d8109d618f830d058620f443c87fd10be21ec437832f10e637740a18521070a145c35286a90c16391c32282ed079a09d421c8e1c85870c7c00a829905d2294c1a182e91ea237740b989a313660e140bf848d12e90a6618f82bf088204fc340813d1d72040c08b822d04620a647f383c9075e3cf43d187690e061dfc3a5843f0f3d0a661a98345057e0a641de81f905860702233c2150e82) (ReplayFast.packedGroup 6 0x10747a08f2b01230f941d4851301163ac4519408980ba017c34283ff003a04940038147001a0f94386838f07420e7404985670ac2005c6ec8089023e070c04880a70642083c05684f91b2e0dbc1168d26815b2ba410f8b98814f0fdc003831f014e10742ba8462812304941ed84670a46109a034c05d00720074092800700be0c345d589bb15de2e542b8800d08b60f941d0839d173a024c1d585430ac20f0470e8dd9083a1a4c08f831f1caa09ac62981928073017400e80a3024a001c02f830d0122044c00683e500d213e41188039083a0c7c1648ddd02a62bac2c5811d0cb900e6092842d15e600e45d04069975601a45d140a388b229a200ec125000e017c02980a307ee1a141ba83eb01163ac400d801d002e0f842b0855b08220554200855902120d141a9883119e205cc52540a380be0494029805d000e0c341d1817301230bcc4df405d804e001c02e8b971752049443c80a3174a0d0c0038bad00be003404883e507420e7421d8b9f0126145c2b088751bb219f408f8f4b051e0c7c20e40a3800e049402e8879172e2ea422b83430123001c5d6887900be00341f28b9f0122107418f8b61051e15e408f8e4b1ba62adc19180b90e8d02461d585170bdd01761f7805f024a014c003837e80a70fac0064007804e024405180ad0eea0174003830d017e014c405886d0fae222444e81430ae63434349869f0c121874176835f04ae0964165885d1022156c16a4053817e02443ba80a3015a0174003805f061a044402a8e0b00a604540bb89b11342343416082b4822b29444e94111861a0fcc043807d07420e941ce8c5900a6020c705841913a6277432b84f90ca1020e08c8082817f1dd405180ad000e0f841aa852501aa02fc40587d7112220dc0608704817f0f8406a852506aa05dc4d889d912fa0c9c05f8704812302b404840a3815a001c05140ad815a017c02e88b900a2051c3ba80770222033674080cd1daa0d42088c087074a0e74070c8b900a20454740835101070b6404140cd822a0fcc70f81511c9102b602f805d1172014474081470eea0fac65783e11c3e04d41b6835101a6156c1d787f2815303e4040807b13c9028e44d817713c10246003814480bb001c27f805d000e017c186800d07d60f941d08091014602a448b88f91276250468682af0d3e242430e83251fdd02a61f5814702f229c4425886d11121c34207809303520b3427c8e210ace165c42e40a3800e096a048c05f001a0f941f5805d000e096c04887f11276250431b88e68123001c02e805f001a0fac1c7831f01ce096c28783a107ca051c0bc884b11120b340a783f70126029c2b3856104bd01760038a6480a705dc4f140398a9229d2003c007004f03ac02f400780be0c34013805d00720f841f2877500aa382c1a9832100a603e401e81350262055408280ff06f6388403b80ad04a6070c03d836d1126089c0f081f7012215b429d80071e8e1224724400786163b4c05183d708aa2fdc6128c01180a001c61382390275024603b8e0b07c2109421485510ac212d404883b11e8e155c0548e8f0d4a391c28a80cb0d761d42054cf3f02ee1b42048c551084a382c05c8ed3014611542b785910d4a1aac72385c90122145406586bb0aa6261a048ce0b09fa20d40bb8a2f10d5014e013805d0072017c1f283e11fd206cc0ab84510296024409c8e710856014c05481f7019e15b41ee86e10922198a054c02700ba00e43ba805f11260db418683e500aa0f847f480ad01220d4c0ab814904ca382c05480cd04e6195413e85a309f2265a066ce0b0aa626044bf8687129d02b606681108123079401340558ab6046476a8e3905b2015479881551f4209bc056403980ba009c02f830d01220fcc043807d07420e941ce8c5901c200e407c81350262020c70583531c4202a406681230d761f1c32a846d1335048e2a987a88107156c2b6842f145206f4316403981c2009c02f809107e60e8462c839d074a01f4041838f002a017471c8e0b06a600e4738856d0912279201cc1330ac6159c2178c2904de2ff46118c1b0a6e0a0401c40e1804e017c04883f3010e0c7c12a409180ba009c02f830d0eea0d54292805701aa024407c81350262041407f80c71c4202a4066836d1126035c2de85170a321aec54940cd88ba064a063c55b0dca0acc13784f081230174013877501aa015c292835507d6005402f830d1c72055c0a5814904ca02a40638f3b0d0a1ef42b38dc11d6a062404880cd0a2e035e6788cd11a6e36e476486ca819b1c3c0bb86cc818f009c3ba815708a20fac02f836d04a607cc1e48e711fa5015602a862d1f5502b622a85411eed02a6705846109f9004602f8131026a0534657831f07d6156c7e980a905e20bd415c87b1037e112c00883c881533b542ad814d07d61b947ff82bb034e0bdc2788ffd1c9102463aa87490edd004623a83c51f92004422a405d804e3a0445c805f00a21d7408a877500ba02440a883511c3e3b54724409187e6021c129405d917201447408115028e0f841f58157026a3c141a8805d0ab610bc0f0862c804f017c186802701520af405680c70642166c107809102ee1f8c3e783cb07c20f9411f40918ae20194453832b0e920f442ad8091115a1abc68683e50d261a744558e550c62164420a841b072a0da440d840f002e3aa2048c55b0656))) (q (ReplayFast.packedGroup 6 0x4d43b2878702170b04085413b85be0c3c1a98d7d1a520a2413f85671b4d04ce0038485031a062423c817702661ac209cc0e10df2001c242818d031211e40bb86bd02670fbc284811480bf04cc070877b0f461d8c003818f026a1e241a9805e826b001c771413381c21c5c3d181751daa1bca098c007031a063c191830502621d8c3d1878900be0ca43bd8e4b0e2d04c60c6818f000e0c8c18281310efe0d0439d4131831a063c0038323060a0cd4195873681e303c4070898a81e3008c58980070eb62bbc09888f502ee211c1f880ff07d22bd45858b11160a10c41fa83851d9a064c0788e38826305d4577412388e23b9208fc023031a297208ec21d1a2d046e011875f15e20ddc4c68b11000e0fbc1f883e901fe2c0458a8af7160e2c3419b8517086e0b444668ad48207008c003811902be040c6e44023876a03840114119800e056a08ac2330322039a089c11312e62abc19b8aa88227044c1998f0a822726c419a89a282130ca4193897c81ff373c4a640e7883a045407f846f02120fbc07383e910260cdc2b88a310b261aa43228683022629cc6f08a7a82271614134852e8213045407f846f01ce044c41088130a32036435486450d061614084411382ee03fa084c81f0a5e0f8436a40ff822a03fc07080e712d21f6c1f783e912c604244b240ff822603fc409411388de0c5c08940ff822a039c08280ff086211bc22c8571000e04644ae89690a92298406c41199db63ea41bb4115800e0454264811911a22a2440987310e6611bc1f785c107d229dc299896c8233001c0ba81159cb625b2089c37712b904460a1860c82170c5c7f8410988de148c28b872f01fd04160038e1681ff107407089670562107423780e112ce039c54283370ae20fbc1f480cb14f209747498de081e3399c6e140e1800e396a066c18d1cf5031e6318277188d02fe0a68308817b2ecc20240ad8a9203ec3744091868e146404840a98ae60c4c21940a7837606e423e8e0e8047008c1b240918be61a42045c51b1611022606d8a62810f077403040838056187a040c121036901f6195868680ef086c28f4069839e05a202fc30f169501761a3879680ab0cac0bf405382e621ba013c1790ffd00760bc88aa80230dac22b8010801b116c006401582ee22b2008c3850cc900361b584310a923afc201400780be03ac008800d20260034008800700be0c343ba801d07e6014c02a8345004e005402e80a31bba01a401c84f90a2a0a640b382210d2603e472a86390d2a15245664069930626cc4dc89bb0a921f043bb405d96c22bc459684871379014e1f981471d7a01dc066401d8eea0034008800700be0c34043807d07ca0e941ce80e101060d1400e8027975a2e9c5798b2f137e2d8c0518ff8803b00541a2801d1bba009c01c84f90a2a06643b0403996be2bbc21f8192804f26dc43e89ba803b2d845d48ba5173e02144de4015972e2e6457489b5088a2d62006c011001a001c02f830d1236249449089230a2a1a4c34e869b1caa18ec34180150f06116c342801d063e05c42ad801707ca022a00ec011001a001c48d87e500be10747c280911e9500561868007001a2494008891b1246248428a86931caa005418f82f91215005600680070022246c48f830d0a2a1a7432988ed0a9213ac48c841d07ca10b2008c3ef000e017c00e80110d0a0fac00a8f3b18b2041465783e10ace0d8c0a5814d0292370409c8eb502161e6c3bf878d0f2a172c39d401587d600740b0800d000e248401383e105d1004600e8161000e017c186803907d60f8402e801100d203e407f8081002a2eb45c78ba700a62bca00ac161021200542b883cf01121ddc5ae843f16510226591843f16ad0206098813506aa031a034c011061a001c00e803907d60f8402e81611c720d141a988310a4a03542118cf0802b21e45b08b8d173e1f2c2bc8143017a145c1c9841f14b500461868007003a00e41f583e100ba005402f8065063e10740088069175a1e8c5c78ba715e62e8427d843108b215247e6862f0d3a13343298a1f0152101a034c3e1010201a2008c3e1002a00740b08e3901aa0042040c4fb02c203c41df8b9b15d607c4593406987c200541f5806510f21e7c5d28b8d173e10c405e8517070a3e5451d84cd0c5619f450e83950a5e020403d836909ee27947638e4880bb2ea45d58b8b15de2e8c5ce857108621ddc1fa838501f23b3471c8192807300740068007061a2484491892511da247c22c85491c3a1a4c72a80271216148408d4027801a001c490801d02c20c7c1f083d508390076006800700be007401383f71e761a1465785611f563f92013c05f000e003400e83e107d60c340138775007226f44df89a3136e260c4dc85890d2620c451d40539bba1dda01cce8106a20fac70f80ff00be04d401e88b900a20f8400a855b1daa3f4c01483af06da0f22013cba917562e2c5778ba3137615c43bb80f91c3d007602988a8801b009c006801d00ba001c186803900d221c443d82790a2901a60b9800c807300340038f4c801b007402e8125000e017c186803910ee21c441e87fd001a0f94439833b10f500e601c801d00ba001c1868069011226d43e489bf0f9a1a4c72a80a7134628b44ba40a7861a001c01c8069011226fc02e801d136a1f243e6869b0d061a7431d8523136e017c3428125063e) (q (ReplayFast.packedGroup 6 0x3b84310871880fb0b6402e8091022e001c5658aa500fa06da048c05d000e0c3c0b18091036f3b8c5564163800e3b8c5c14091800e0174187811705b200e415f833501223b8c58f40918a321a440d58091053a1a9c35480b90c0627b445c8297048e0d5c3388234822f0b6c16c85670072017415f8117141e289450289fd0e020c54187805f1425045e08b8023140e009418c831100be27fa08bcf3b062e04142a48a0b13f61c045114105800e04d4070846b06a6369a02ec0390ace3cec16c82db020a287c5008a1d1436282408b805d13f1045e2a485891f32017c5084105827600e42b582d905b6045c05183e901c21494211810506ae017c235820b1b6e31f40e78d548277001c64e411785b6043e06d8252820b04140db82db02b10416010800700f203fa05ec13b022e01ec32540a390f6001c07087fd042e21c4087810510ee213c43c8805014615541a485710d2a0fd435280bd10de0f9443987af02c61bfa087c23b100a0384087423b81c21ff410b810483e3001c0af410f90f2043c09a885e821f1ff443b887b042e21c4087808507ca21ca087c86f10ee21c427c887b0ae20414402810f1c7208c4056883c821f10c443d857101f216342a4883c820b21ec00386c7020a20f411881f1109e043c771885e83e307c40a2421787d621bc43d83e1087a21e20f8c55b02420f0c7ba8dd883af146c6d28cf10182400a0e6cc2f042e31720dac1b50f5505fe0e681d7188905a623181f1049605a4277889302fe329c10c8cb682ff086c1118d5e82d3092c0bf8463049a08ec10d8d4303b205a42388e01091e337211dcca1033f07640b4823b033d0936125824d194e0864127c007196d0936125817f009a073c1c8803106ba18a42d68071045f036c07f417f88c608bc10d82231ac605fc6af422f88c632ec653817f043208ba125cd67197e085c0038d8c847f0c5c1878914846b400c4d1423382ea08c63f287ef04620c4409a87e284631fbc3f880070fca07943ee80d90d5219143528e470a2a1fa40ad83eb07c2051c3f387eb0b0a1f62114c44f0ce604e20bfc8bd02fd05761fb815d0bc6011c259844f07f60ff4212854f0ada0b6c6ea41b5836a085c11441b5836a32da117cd8d043632da112c15b1dc608920eec1dd1cc908b66c681cd1aa508866d58c7703ae363210fca3d044104762af811d042e087a114cd11194e08746af4227800e3b8c08a815b044b113c0a94221990e32141088c8a843f084464d41b383660bf40a941b5994e08446494153836606d47198152836f008409ec13d022e040a08ec11d195903c60d3815e80ff2c1c1888adc804706dc469802100fe209c0038023152a0fbc1f880f115220fa454d8a8f15322a4c3b5872e836f2a34070817512dd01fe54680e102ee25ba01dc03b1f3501e603f8079031f04e40ad4133831e14f409940b3836e02ca10ac4ed1f122282072c1f701ca094a107c5b10105082e61382a484130b6c2b6408f871e023a053c2a1014d081e29f8f76840b26f445489a3015226e20f8cd651b32086c65e416b829205aa0f2c92101c207944594155862e05520f2c1770221039e1078e04819b033407341dd841e3dc20dfc20f10ad06f610785be8377083c7da41b9841e37ba0dac20f041106ce107820a8353083c18341a7841e37da0d1c20f0cbd06861078ee68333083c7674193841e18920c8c50501cd062e11780e682ff08b4073417d844a039a0b8c22901cd05be10280e682d3083c0d04167841e068a0b0c20f04990566107824e82a7083c10341518a0e039a0a1c24b01cd0446088803907e20fa40a18bab17162ea45ce80e1070a15c40b789ba828704441f483f102a225244a3892d127a15c40a183850ad2238a0a8c15101c214720a8c11102ea050e1f483f107de001c0708ee3138a27544e789ad05fe25e2088c11100721fb2088c87702ea038440340ff841e094201cc0f1004203fc003810502222eac5d48ba30a9211640a1819300720d244fb829b029a1a9435481591b8e191407c8409080e2d4c2098b8b07e20fac1f28877172a2e741dc8f6c8287001c2ad8dc31c7215740ad4111820a001c08881931b8638e407c814302a605440bb88051136055622c8549066e15c42794153800e050c18b815182ee2262088c11117ce180409a8b7e8223001c0a88be30a9211640888ee317010546300847f1dc62dea07fc0e1137603fc07089e081ff03844bc833501fe03c44ef82d91c7215c418b89e901f23f7c4ed40ff81c2064c4bc80f101fe05344ef800708fe39444ed40ff832603c41608555135a29641878576800b19b40024023804603fa066c0230199053e01189048297008c2ab414980463a420a2c02313e5050e0118e668277008c724413980463722099c023091500a60118028817b371c05e4131843a30ba085c38f09b1015602a8fad137d033e26181ac80d30e4403440bb83c6018202fcf5b01cd009619a86a101b10086012813100be03843a581350efe001c39d835500420fbc1f887910f1a0bfc1f4879480431cec381818d031200840c5818f00361b1c06780bb046a335c13b8ce0804b04c402f80e1004a004c010801b027204cc09d86d71daa1c4c08586fc82771c4c38782cd062e0d7c30b8e470a2a1c1c1f781790d6d04ce0ba81390262017c07080070312063c0998ed50276) (ReplayFast.packedGroup 6 0x363407f8253038607d40f981df03ce36ac63b8d531a5e12ec026802f1c5e124c2e9873d0cda0cb40d8400f806a38ba002c007001e33ac00290091b5d003e00380df198d002e01c81e4800b0014005804902f9002e0038d6f00ca001c002800f18ee002c02181e703d607646c689611aa604b40268239036217942d5803f046201bc03a844100620e3c6f88da8807f001c0718cc6801f001c00281e9198e010c0b0803f0312003c675805102063daa007c00701360104002400b800e001402181c3001633ac0078161198e05f404b8d6f008338a42f685b701be02bc0018037076e352c6d4400f800e0014007804102fa35ba020c007001633ac0078c7701ee331a007c1c300860582005c007000a003c63b800b094e389c6a981cb1b1a1afc0f8400b800e003c63b8005198e00ac0e180431b5608840e78d531bda38040ed80a71ade11c46d18d7f060a0b840c284e101363dec11e882b04061ce46818067001617aa007c007198e001c0e18005008630840b0817d1ade026c0078e0101663c32007c007000a070c021816102fa35bc028803f011a0e846d483a51b560e3c6a9822d03fe07b415385eb1b6202dc6814005800a070c03240058082003c0028049808603fa007c007097a12e40414005800e331c0208d2f0086003c6d58e27126a354c6c680050bc217540ca81810fa20a1c6d484cf1a0500160038d8d008204540508cc7000a31dc69780431de6386c14882931b4635fc2be80f301c604b409f8230801f001c0028c771a5e124c14f85dd0c26134c003800518ee34bc14f85d30cda010408a80a10086308402c83e101c2003c36d8f83027a01246a984731dda090c4f38da280b3038406a4005800e010400280e51b55001602180ff000e34bc2498041010e36340308043032e174c33685f704a607846a980051c3635bc6d180590162054c68140b1800e02840288043184200f408f80ed01e635fc1498b3d1b62158408d4087808607cc12940839b56389c6a94061800e0144697878f050e340c01e80f3023e0452020c00719d6331c020806118ee001c02180ff04a63f540e18d531de2083c2f040618082010c0fb82528083010c02081c304a5010600380411b5236ac6978cc70086018463b80dd00960e4407f8a3680c301840f080658086094a030c0071a5e36ac66380350086354c77885e10baa03fc7174041800e36ac021804100c231dc1d081f3112901860038d2f0086075403085a50b4e19b42ea8ef1053e354c0ef816080c3001c69781d5198e0374025803500e20e3c021809700ca354c77880610bc20f2c2d880b107e5019602181df04a501060038d2f1b56124c66380351b1a074c0208c7701ba012c0418d03010e01c41c7806505d636c2043c0071a5e36340e98cc7006a045461085a70baa3bf414f87d10f1e19e4181814d0351020e0e98035050e04ac2528efc80cb001c6d58d8d03a61b140b685da809f0e3c1754041800e3634697804300820e847ae8d531d1a0a1c3e882eb1a05010e00380eb18ee03a4675804f1b56331c0218d2f012e036c4678159000e03a40758c7700ca013c6d58cc7008634bc01a811519d6036c0418d5303be363409686c90b4e16a42ea85d11dfa1e3c17d817b1b45020e00380e901d631dc0278dab19d6331c04b80db0106368c0038c210286010c0d981148107012c12081651666060a032c007009e36ac0218d2f03aa0192027c0070086045461080bb1aa6013c0e181f703ea31dc6c68083098a36ba041c00701d233ac5138cc6809f001c032800701d233ac61080bb1aa6013c0218d2f198e025c06d81c7010636bc1228ef10bca16ac2dd86c9018605d44fc4083800e010c262811480c3013c12286ec8087001c6108043094e021c0418d528087001c0ab8123198e03ac63b802b01d233ac02581531a06010c03080db1b56056c0418d5303b2059c0af807107c604f20afc0970b31056e3708157800e36bc0758c77198e03a467580db02ae354c04182450966129c6d480691b55055e0038daf01d631dc66380e919d607646f68d6f02b203da091c00702a6340c02181230106354c0ec81a48107001c0758c7700c2331c0748ceb02ae05f40418d6e82af001c0a981931a05054e0038bb280c3001c030806581d631da030c00700ca36ac0e180611aa6072c6c68007094e07ba030c00718420182032c00700ca070c26381cf0442354c0038c21054904f6003838f07220df46d4413b889e05340a94139800e225a07ac0f5189e04e40e48c468273075423b40a598de31ac1dd8c2e810711a42d7808281230294048411b8e2a034a08bc15f139a056a082c007044903de78d808281eb313c0e9817e812303dc106407f8272055a03ec2ab01e901ee01b8497077637aa03cc3e10a49017602e8d3904f6347202ec28d04ee361a01cc007004200e403c805d00f6094a02ec021020500e6010813d05b60b642b585671e7604ec02e811700fa00e418b81050a9203841ab807f1fae1baa03fc007183e368463a82a5039e353201cc05d06ee1d0c16c8357004601f401c82db057e001c0ac8253030e0fa402f852503ae2c2403f802480fb017403e8377131a046c424407d822e0b6401c805d057e024403e81b716aa06ac19682c70c2a17fc14b825902c506de3808519066a0fe41af841b0c2a186c31f8e550d06)))) (q (q (ReplayFast.packedGroup 6 0xe63881fb0172015c61c80a3185e027c2f685b7015e000c01a8037076e311c635818b118e31bc2958c6c804b041461c8c47097e00fc5f68c5d0422040c05384a109c602ec62a80f10bd2070c087810b004903c6623803f051a03c2081c4bf0205041625f83d91442040e0d680a681ff0b9463140f198e604cc05840a3987231747148c70805f00bc051408381060e4408140ed807a08a2075c8ed062223da074c03d01a5039e48e851b11b103960228006819f06b40678e3081c7388c06340db801608fc189892281ab0f1c4ad40a385c6002a047c673011d002e070800b014603945b040a381aa038400580a301c62d8a051c0db014602fc070800b01d2039c7918b5a81d3028c06180e100162afc5ac40e780ae148c3908b5c81b7028c0618057017e2b7c56d8add15c6148c57240d58146030c02b80bf001603a407080d501d6036c05180e701a903ae05180c300ae02fc56d8add15c6171c57240e980ba028e00581790016038405140e780160384072c175135d038e0ba89b081bb1164765400b8072002c48a88eb01ba038445340dd92160c5c0bb8917017e2444061839681b70c5c09b40d5817e2d6c02b854d16c2030c02e872f16b1015e070805681a7036c52340d181b625aa063c0db01a1031606d80d280df036c06a402580de0092061c3ef004902fe1f48024817303a401240b781d60092059c143004902c6063803e80e7075403940a1839a00aa048c3010121023610d8fe2810f0e3c1bc401d87be007203ac39f003901c61d0801c80df0f9c00e406987320072033c389003901961c3801c80af00e408880db00ad018e2f585d70075018626b801c80bb00741f8802480b30fac00e4057804a079415e817313750156031856c80a30f9400e404b80ba047c058827f010d01262b6868b1931010e02180550225010e02b8109022501060c4813902d900ae015804300a203c4033804100b2037405f8097009601840ac81c3009207d40f1817b02a604b411b86c90b4a19b42dc85c31de2031425b80c3079606b2024c02b0086014407880670082016406e8025027602cc024811c8087045c030404180c2045c0288213005603c402181d503a205842b580408087018402183b71109010e02880f100ce00ac0bf80dd042604ec35c804b02ca019402086ef0b4e01c42b5804280cb037409682d30d910146032805100cf03a407f4065817203c409d811b005602dc03086b9004a01940c281c30096127c00e8391027e128433581f502ae093c096806f0b4a169c33685d51de21b140cd80e5025609c427184bf02660232032c13b023601840788065071e0e440ee813e80cb0094030818500390186113802b81fe041401580f10276046c030813f00930e441f8801c80570414078819f00560124030c1eb0341012609d804901c603a409e4049895a007407f80db01d20fb408a806100ce13a40de8069009208e406f402b81e2037409d81b902d2012c0158105095a067c0c9801d0086019411b80a1030201d409681cb00de16943368ef101ce03b2050c04b0722073c69985e50b5601bc09381a70141064e07880dd004a04140c2c3ed110906060f381a082d308ac082c10503720014078813b02d20afc0f8815b025a06643c98681041206ea0b4c1690309059604b809b009103c6082816501e2060205cc0b902bd04ee1b381f1023222f409d89f081c7038c01240f7874e0072021c043072203da0b4c0a703ce05a209ec06107220452079c39b03c9019603280f3072204f2094c28d0251028e0b989a2804b028c070819300720444118859b050605d418b82cd004a1fd20c9c0e110f2064c40440c989f603220c9c0390465063e1f780e107c20352064c3190009014e26882d10a560322013c3ab070a1334296401d803a014c01c893102ea03844e4401d826a0654070801d031e065c0298193004d065e02983e9032d063e01c805300162434455892706221e9c0bb818f07d21f9a00ec03900a60fbc1f0801d034605dc11841a380a6065e0ba801c832b00e4029892f02ea03844e3419382ea014e07089b300a62e140c9818f171e2e345c585231712021409a8b56832703844d98039123205cc1f4886e80a703844d9803912320fbc029401d83261ffc01c801c8327063c1f789c9138227143d383110632017c4d2418f831e03844e1418f970e00e40ba8928829b0534136418788a6046208bc1350345001e0038116830b001c0df4183800e373a0c0c007142905fe003821e82f7001c0da416d800e063a08ec0070239059e003852682cb001c51c40f1800e03c20b1c00705cd05860038a3482bf001c4f540fd800e03f20adc0071f4d0516003814482af001c6514153800e342209fc007198904f60038d508257001c6654123800e368208fc0071b4d046e0038cc2822b001c6734103800e367a07bc0071ad503ce0038d4e81db001c6d640e5800e332206fc00719d9030e0038d30817f001c68940b7800e3252059c0071a5502c60038d28814f001c08a40a1800e3402046c0071965021e0038d7c8107001c63a4075800e362a033c00719b501960038c5680c3001c6744059800e3352028c007191501260038cde8087001c6b64041800e357a01fc00718cd00be00380be800b001c0218005007e368c01780a2807f0384018c13506a900be003804306b6) (q (ReplayFast.packedGroup 6 0x240a5811901da07c2004c03901c20f840118003018600840ad813502c603f40a881910016052c071815f003205cc004402d8072003a011c22f01850076041812280330b7c8018983062626f200ac67301a5000e00c816300ba014403a806900e2000c00a8e1f028e0114010816b0292031402d80fd085e158c0fc810e802b007400a80190072017402880590a4a01bc02b800f004605cc7c480f301ce33d2012c1211cbd008e4ba89b50c6e26da00ec01900b2014409a805d00d201c408780e103e201bc0128380802b006402e805100b201a40388015026a002c08780e103e201bc1c0815f00420c3c0a2802301020c9c00e40158032017401c805700a2016403a80710006038400a802d005e05e410a402f80de05e40bb88af11423d4c28d864919e630fc66c80df0bea01cc1ac804d049100b60b380a6802b05e400a4025804205140408024805312ac06a4019803212ac1e3895b0306021a00cc0290032013c0f840298006030c0538163026a07c4106804508e6256a00cc039003203940f840198006006405380e107c2015c02f811902ce063c087809100860d54025840d004607cc06b851901150066208804507ee000c4ad80a7026a11cc7bc8ddf0419003e04483bc8007178c0598003008e12cc0c485e3118a256c007801902c600a200cc019020201fa014c0e10052019c028806f010204d4012c34f08d61032007cd4b000707c402084b30006178c0ae8e7708160f1c0c380e1031207a40be81e703d607640078054803b0d3c206400f8e6a388c27a814a8013002c06d80ea8007178c0c48163017a07c2000c03f00060024639800f003a062c0be8c6f18ba30bc24a858109be026c03d8c6b005a318c0128001006602ac62085030cea178c33685e7038607ac0ec808d18da315416f8e8305223882016c58104f60b9418e860f01190096007801d185e062c637817d18ba137c0048c73007e160404d807b18d612cc0238495004a140c1db88c512b6104403a8048804b0024639803f001e00740c58c6f0b0205f462e8c2f09be026c03d8c6b008e12cc5f686750cee179c2db808d016a0b7c17183b718d223144ad841100d201f4103842e803b00fc0048c73188e0a3424e800f00ae00746378581004a31c426e852b18da30bc01a819d0bba168428183b7014a07146e58045082100960048c73007e00746378581188e0a340078003005e31a408781c31c121764308831d05be00b462e82e518c6009413381f8805b000c016810e805f0024639803f003a31bc2c08c47051a003c001810f038638242ec8611063a0b8c62e802d898a3f640fc401d985e00741b98002803b000c087801d18e20f64067401d801e05c462e8c2f013600fc0048c73188e0a3424e8035033a174c2f381fd03fe13846348c5504020b7c172826718c5003e01f800f0262311a007c0a1007e08ac00e8c6e801300fc0078c6f001200761118c2e801307c401b85db0b6e174c2fb802d18ba05f46238c2f006a06340018bed007612bc022840b009e37347ed83b718c602c405a80950012025c61c802f05be05bc1318535019a052c0328e23029e0074063402f805a3174617817d188e00d401b85db0b6e00ec6e683b7016a025c61c85dd0b42003c0178c6e807703e401b85dd0b42176c31385b70bb218442e985f7005a31740be8c47185e00d40078c6f0a8600fc5f58bef18d602941ae8371016a0ffc004809d0132025c61c803b1fb6318c058806105be00be6258c7106c200ba030c263063a14e42c1844916a500ee0168c5d185e05f46238035006e176c2db800f014a02d404b8c390bba16846378471094631b41b0884518e100de0168c5d02fa311c617800f18de000c051888a805b003c0fd802d014d00be2b28c6c805b003c0178c6b014a00b2017c02f001e31bc61784b1008e256c7b180610386076402b8c6d18aa12ec295895118e2402461c402f801e31bc1db802d18d6011c7b181eb00ae31b4295807918e100b60078c6f007e0864617809b006e01dc6f283710b5e0ffc2f3872d01fe3bfa007c00f031608ac050400f807e311c0078c5d026205c2007cc47095200fc1088c2f006a026c0078c6301620b9401680ef188200bc49583b70a12373426d8c6b00c60802017c5b30b5e175c2f384650339003e01f8c47042230bc04d800f18da027c0c884e309ca139c638802f1c5631540ff8e19007500be0fd803f005e31a201dc53d013600fc10884bd047207fc2f5859d015e3a6c0a68c410dbe0a2c0e2803a815f000c14881af0147070c087409f807e311c1088c2f013612a434481330a1231c426083b718aa24ac6fa81fe801f14f4623803f042230bc01a84a917da131c249809f001e067407a828b1bc6310474d8dfb055a1204099409f807e311c1088c2f013607ec2e985db0bce16dc49583b71e6a342c63880a303fa07fc6348c5500b60aa40e04003985e027c0018c5d02fa05c46238c6f006a126405785b30bae06740588091023102be617800318ba027c0be8c47006a02bc04b80b9187100ee01d8c6a813f30bc0018c5d007e08741118c47045631ba001c1fb0142000c63784df016607ec01f80b9187230bc053809f03e23ecc639858100f6178c6354003800600fc271818b185e311c04d8035015e16cc2eb812918e612a41428c6d1c5e3e7c07a84c301e1) (ReplayFast.packedGroup 5 0x1ac04e80011372001e056898280031c0c4de83f71306001c0008145058a0e2c0128992801b003402480e1001a00d40ba800d0072010a006c01b00be005c00580a901c200a4006401b802e00340bc800d0066000c04980e100ba002c05b83110aca006c00f4017801a00cc01c8055008a000c0708041066e07c4015805f028a024c02c85650ac20c5c00b802f00620072015c00d00720114070804101f2055402c400d801a00e4023400d8016003401580e100b6043405f8063010e00da015c05d001b003401c8173008d00a60ba803a80430e2c012401f80260072008c43100de0dac06e85730015001e2b380390ac6018400380e1017e03f402e801f00de00444928ba1000a2e9c07d8052800b024c2088107000600a400240118072007c0378021123a01cc0088027812a247a010c5710072007c22d806f015a008416b8027164e0a6c4db40278ae2026c04a8b28804301bc0108b9b143601cc0134021812610440838003011e00aa00fc067008e016c03185710136013c16b8065013201fc31540078072001c0238173001b038402d400780c2158c01c800701fa014400f802b0006003200fc67301d207c2006c5670126001c028806101c200e40058313004205cc492800d123d001e2b38061000e024c004800300e200aa003c1f10072007c03080e11cee031c003803d02be0c4c005406180c203844c1406180da2b3401c88ed15e601840b9809f017e0234575406d807223b40868061057e0b5c500807b15da027c0f8806d025d027e0b9805c80f700e44768af300c20254575806982e602fa002c31b0009015e03a807b13de022200dc32b003601a2004c00901a1009e013805680a7014c02b409d80121f2402b401b8012006a042c08500ad026e29480568133140402b40978b0a015a04ac52300ad02462908056811b390402b408b84c2015a044c0d900ad021e2e5805681071cbc02b408190fa015a03fc2a300ad01f6210805680f73a2c02b40798d1e015a03bca2d00ad01d628c805680e7145c02b406f89f2015a034c00913a5019e0048b9880cb002450b406380122e42030c00915d1017e00480ca80b700244da4059801223c202ac0090dcd013e0048b24809b14bc02b404b899a015a024c009172d011e004891a808b002449d4043801224e2020c009115900fe28d8056807700244c3403780122ac201ac00913a100ce0048057110a0322015c31b005500be03380f680470b7c021402185be081200dc2df0f85002e09a800a80330b7c33c401385be0d52004c0230006030c02c80390012004c00d801903220eb41e4401b8046000c0a8815a8027006c00980d28033))) (q (ReplayFast.packedGroup 4 0x160168003801201740068001000a01bc001808900ea1aa4341804c800700340008033001202cc001808b0015000e000800501c2131c02589590666000a004c00d000200e4002805701c205dc0bc88b6800f05d4000400581c20014003800b0046000e000803300160c4402e80e10026000c05b801c800f000401c80e102f205dc4504005898e002c000808b0019000601c8001000a03844df4005800224940b9800b0002038401c80bf00ba26fc4928ba1021a021c55c4001801a00e40008007123e248c00280110a9223b2003c00100721b8c00383f7001e001400480210289003e000803911da23f40708039000e002c00088a9087e003a003c00d01c2002c0008007007222a405f891d010a009a003c0010072248a002c0011246014400a891c80030384000800500ba001c00a809f136d0056040800c800f04940074005801a000400289bd173e01e432286a90122002a002c00d086a01bc22d8571000e07c408680f9002a005c5cd879515d6001414d814500162c9c090801300320ada00bc00d08be0eac03c807d0c82105c32c814102310056006857100de02b40298aea800f00344db8073010602544dc4001824a01a44de809d00a202fc000800713720fdc0c18015130615840024007937a15c404e8006800326f42b88051017e) (q (ReplayFast.packedGroup 2 0x3a000c0e1000a000400180bf0021000e00280010012005a000c039002e001c00080bf002a025c01f80c10c8a111c0014009801a0e1401f83cd0c8a1aa400480770015005e02e80e1000900361d5800c8007000c4a54015800624fa009c00311c9000619980008023000c4eb400f800625ea004c00313c5) (ReplayFast.packedGroup 0 0x7200040708013000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22094 : (runProg 6 (evenMask 217) (s22094,get4 s22094 0) p22094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  intro h16 h70 h78 h87 h88 h90 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u128 (R u104 (R u88 Z2886 88) 104) 128)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have u40 := (R u104 Z2049 104)
  have good : Claims4 f s22094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1067,(R (R Z5342 u90 90) u96 96),Z1067,Z1067⟩,⟨Z2175,Z6318,Z2175,Z2175⟩,Z3574⟩,⟨⟨Z181,(R Z4875 u127 127),Z181,Z181⟩,⟨Z1317,(R Z5495 u120 120),Z1317,Z1317⟩,⟨(R u113 Z2515 113),Z6875,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3828⟩,⟨⟨(R u78 Z492 78),Z4994,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1509,(R (R Z5630 u90 90) u126 126),Z1509,Z1509⟩,⟨Z2757,Z7258,Z2757,Z2757⟩,Z4212⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5236 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R Z5749 u120 120) u127 127),Z1782,Z1782⟩,⟨Z3176,Z7707,Z3176,Z3176⟩,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4809 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5391,Z1114,Z1114⟩,⟨(R u43 Z2225 43),Z6586,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3633⟩,⟨⟨(R u65 Z232 65),(R Z4923 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,(R Z5525 u87 87),Z1388,Z1388⟩,⟨(R u113 Z2549 113),(R Z6949 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3880⟩,⟨⟨(R u107 Z558 107),(R (R Z5017 u96 96) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5662 u127 127),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7444,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,Z4336⟩,⟨⟨(R Z931 u90 90),(R Z5257 u127 127),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u104 Z1876 104),(R (R Z5773 u96 96) u127 127),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z3328,Z7771,Z3328,Z3328⟩,(R (R Z4584 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4830 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,(R Z5436 u90 90),Z1165,Z1165⟩,⟨(R u45 Z2307 45),Z6754,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3682⟩,⟨⟨Z320,(R Z4952 u87 87),Z320,Z320⟩,⟨Z1414,(R (R Z5570 u87 87) u126 126),Z1414,Z1414⟩,⟨(R u113 Z2605 113),(R Z6998 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4002⟩,⟨⟨Z618,(R Z5041 u127 127),Z618,Z618⟩,⟨Z1587,(R Z5686 u127 127),Z1587,Z1587⟩,⟨(R u113 Z2937 113),Z7484,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4406 u87 87) u120 120)⟩,⟨⟨(R Z988 u87 87),Z5277,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1967 u40 40),(R (R Z5816 u126 126) u127 127),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z3437,(R Z4658 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4850,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1278,(R (R Z5469 u96 96) u120 120),Z1278,Z1278⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6814,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3737⟩,⟨⟨(R u16 Z358 16),(R Z4973 u87 87),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1467,(R (R Z5604 u90 90) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2694 49),Z7120,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4080⟩,⟨⟨Z724,Z5213,Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5715 u96 96) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7589,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩,(R (R Z4464 u90 90) u126 126)⟩,⟨⟨(R u88 Z1021 88),(R (R Z5309 u120 120) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u112 (R u104 Z2077 104) 112),(R (R Z5858 u120 120) u126 126),(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,Z3500,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4782 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1090 u87 87),(R Z5353 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2180,Z6410,Z2180,Z2180⟩,Z3589⟩,⟨⟨Z188,(R Z4882 u127 127),Z188,Z188⟩,⟨Z1322,(R (R Z5505 u120 120) u127 127),Z1322,Z1322⟩,⟨(R u113 Z2519 113),(R Z6891 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3847⟩,⟨⟨(R Z509 u90 90),(R Z5001 u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1516,(R (R Z5637 u90 90) u127 127),Z1516,Z1516⟩,⟨(R (R Z2781 u120 120) u126 126),Z7402,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4224⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5240 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5755 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z3181 u64 64),Z7733,(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4814 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1125 88),(R Z5419 u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u107 Z2238 107),Z6622,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3641⟩,⟨⟨(R Z244 u70 70),(R Z4927 u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1397,(R (R Z5532 u87 87) u96 96),Z1397,Z1397⟩,⟨(R u113 Z2553 113),(R Z6962 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3884⟩,⟨⟨(R u16 Z577 16),Z5022,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1575,(R Z5666 u96 96),Z1575,Z1575⟩,⟨(R (R Z2839 u87 87) u127 127),Z7453,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R Z4361 u126 126)⟩,⟨⟨Z936,Z5261,Z936,Z936⟩,⟨Z1890,(R (R (R Z5784 u96 96) u120 120) u126 126),Z1890,Z1890⟩,⟨Z3355,Z7778,Z3355,Z3355⟩,(R Z4606 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4836 u90 90) u126 126),Z88,Z88⟩,⟨(R Z1173 u24 24),(R Z5444 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2312 45),Z6784,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3688⟩,⟨⟨Z331,Z4958,Z331,Z331⟩,⟨Z1419,(R (R (R Z5583 u87 87) u120 120) u127 127),Z1419,Z1419⟩,⟨Z2634,(R Z7006 u70 70),Z2634,Z2634⟩,(R Z4012 u96 96)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5053 u120 120) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,(R Z5692 u127 127),Z1591,Z1591⟩,⟨Z2965,Z7523,Z2965,Z2965⟩,(R Z4422 u90 90)⟩,⟨⟨Z993,(R Z5284 u127 127),Z993,Z993⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5824 u120 120),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,Z3465,(R Z4680 u120 120)⟩⟩,⟨⟨⟨Z158,(R Z4855 u120 120),Z158,Z158⟩,⟨(R Z1304 u90 90),Z5474,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u49 Z2495 49),Z6840,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3765⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4979 u90 90),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1487,(R (R Z5609 u90 90) u96 96),Z1487,Z1487⟩,⟨(R u113 Z2714 113),Z7140,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4092⟩,⟨⟨Z767,(R Z5218 u120 120),Z767,Z767⟩,⟨Z1731,(R Z5724 u127 127),Z1731,Z1731⟩,⟨(R u124 Z3093 124),Z7597,(R u124 Z3093 124),(R u124 Z3093 124)⟩,(R Z4474 u96 96)⟩,⟨⟨(R u88 Z1027 88),(R Z5317 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u112 (R u104 Z2084 104) 112),Z5978,(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,Z3519,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4798 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R Z5363 u96 96),Z1100,Z1100⟩,⟨(R (R Z2204 u108 108) u110 110),Z6430,(R (R Z2204 u108 108) u110 110),(R (R Z2204 u108 108) u110 110)⟩,Z3602⟩,⟨⟨Z192,(R Z4888 u127 127),Z192,Z192⟩,⟨Z1360,(R (R Z5513 u87 87) u90 90),Z1360,Z1360⟩,⟨(R u49 Z2524 49),(R Z6935 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3868⟩,⟨⟨(R u43 Z531 43),Z5005,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1523,(R (R (R Z5648 u90 90) u120 120) u126 126),Z1523,Z1523⟩,⟨(R (R Z2786 u120 120) u126 126),Z7413,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(R Z4240 u120 120)⟩,⟨⟨Z883,Z5247,Z883,Z883⟩,⟨Z1853,(R Z5761 u96 96),Z1853,Z1853⟩,⟨(R Z3234 u64 64),Z7744,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4820 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1136 88),(R Z5423 u87 87),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u43 Z2244 43),(R Z6722 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3658⟩,⟨⟨(R Z269 u14 14),Z4931,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1404,(R (R Z5543 u87 87) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2557 113),(R Z6968 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3974⟩,⟨⟨Z593,(R Z5028 u127 127),Z593,Z593⟩,⟨Z1579,Z5673,Z1579,Z1579⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z7458,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,(R Z4366 u127 127)⟩,⟨⟨Z959,(R Z5267 u127 127),Z959,Z959⟩,⟨(R u109 Z1930 109),(R Z5794 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z3373,Z7792,Z3373,Z3373⟩,Z4626⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4840,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R Z5450 u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,⟨(R u109 Z2326 109),Z6789,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3712⟩,⟨⟨Z348,(R Z4965 u127 127),Z348,Z348⟩,⟨Z1430,(R Z5591 u90 90),Z1430,Z1430⟩,⟨Z2651,(R Z7013 u70 70),Z2651,Z2651⟩,(R Z4042 u126 126)⟩,⟨⟨(R u109 Z659 109),Z5196,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R Z5703 u120 120) u126 126),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨Z2999,Z7534,Z2999,Z2999⟩,(R Z4438 u90 90)⟩,⟨⟨Z1003,(R Z5290 u126 126),Z1003,Z1003⟩,⟨(R Z2020 u40 40),(R (R Z5834 u120 120) u127 127),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z3472,(R (R Z4716 u120 120) u126 126)⟩⟩,⟨⟨⟨Z164,(R Z4860 u96 96),Z164,Z164⟩,⟨Z1309,Z5481,Z1309,Z1309⟩,⟨(R u113 Z2506 113),Z6845,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3799⟩,⟨⟨(R u65 Z434 65),(R Z4983 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1493,Z1493⟩,⟨(R u113 Z2725 113),Z7149,(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4117 u127 127)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5223 u87 87),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1756,(R Z5731 u127 127),Z1756,Z1756⟩,⟨(R u45 Z3108 45),Z7608,(R u45 Z3108 45),(R u45 Z3108 45)⟩,Z4488⟩,⟨⟨Z1031,Z5321,Z1031,Z1031⟩,⟨(R u112 (R u104 Z2093 104) 112),Z6014,(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,Z3536,(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4803 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,(R Z5375 u96 96),Z1104,Z1104⟩,⟨(R u43 Z2218 43),Z6501,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3616⟩,⟨⟨(R u1 Z199 1),(R (R Z4899 u120 120) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1382,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1382,Z1382⟩,⟨(R u49 Z2529 49),(R Z6939 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3876⟩,⟨⟨(R u107 Z548 107),(R Z5012 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1534,Z5655,Z1534,Z1534⟩,⟨Z2796,Z7419,Z2796,Z2796⟩,(R Z4252 u127 127)⟩,⟨⟨Z906,Z5251,Z906,Z906⟩,⟨(R u104 Z1864 104),(R (R Z5767 u96 96) u127 127),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z3320,Z7759,Z3320,Z3320⟩,(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4826 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,(R (R Z5429 u87 87) u126 126),Z1161,Z1161⟩,⟨(R u45 Z2299 45),Z6738,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3675⟩,⟨⟨Z300,Z4937,Z300,Z300⟩,⟨Z1410,(R (R (R Z5550 u87 87) u96 96) u127 127),Z1410,Z1410⟩,⟨(R u49 Z2576 49),(R Z6993 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3984⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5034 u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1583,Z5680,Z1583,Z1583⟩,⟨(R u49 Z2911 49),Z7466,(R u49 Z2911 49),(R u49 Z2911 49)⟩,(R Z4379 u87 87)⟩,⟨⟨(R Z983 u87 87),(R Z5271 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1949,(R Z5803 u120 120),Z1949,Z1949⟩,⟨Z3382,Z7812,Z3382,Z3382⟩,(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4845 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1255,(R Z5464 u96 96),Z1255,Z1255⟩,⟨(R u45 Z2335 45),Z6801,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3719⟩,⟨⟨(R Z352 u87 87),(R (R Z4969 u87 87) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u124 Z1449 124),(R (R Z5598 u90 90) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2677 u120 120),Z7079,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4056⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z5207 u127 127),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u16 Z1628 16),(R Z5709 u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7561,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩,(R Z4446 u90 90)⟩,⟨⟨(R u88 Z1016 88),(R Z5297 u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 Z2032 104),(R Z5842 u127 127),(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z3493,Z4734⟩⟩,⟨⟨⟨Z172,(R (R Z4866 u96 96) u126 126),Z172,Z172⟩,⟨Z1313,Z5488,Z1313,Z1313⟩,⟨(R u113 Z2510 113),Z6858,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3817⟩,⟨⟨Z459,(R (R Z4990 u90 90) u127 127),Z459,Z459⟩,⟨Z1501,(R (R Z5624 u90 90) u127 127),Z1501,Z1501⟩,⟨Z2748,Z7240,Z2748,Z2748⟩,(R Z4202 u90 90)⟩,⟨⟨(R u16 Z794 16),(R (R Z5231 u87 87) u120 120),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1778,(R Z5737 u127 127),Z1778,Z1778⟩,⟨(R u45 Z3121 45),Z7692,(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R Z4508 u126 126)⟩,⟨⟨Z1039,(R (R Z5330 u87 87) u96 96),Z1039,Z1039⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6118,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3557,Z4772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4777,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1068,(R Z5344 u90 90),Z1068,Z1068⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,Z3575⟩,⟨⟨Z182,Z4876,Z182,Z182⟩,⟨Z1318,(R Z5497 u126 126),Z1318,Z1318⟩,⟨(R u113 Z2516 113),Z6878,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3829⟩,⟨⟨(R u78 Z496 78),Z4995,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1510,(R (R Z5631 u90 90) u127 127),Z1510,Z1510⟩,⟨Z2759,Z7261,Z2759,Z2759⟩,(R Z4214 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5237 u90 90) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R (R Z5752 u126 126) u127 127),Z1784,Z1784⟩,⟨Z3178,Z7708,Z3178,Z3178⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4811 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R Z5407 u127 127),Z1115,Z1115⟩,⟨(R u107 Z2232 107),Z6602,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3635⟩,⟨⟨(R u65 Z233 65),(R Z4924 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1391,(R (R Z5528 u87 87) u120 120),Z1391,Z1391⟩,⟨(R u113 Z2550 113),(R Z6950 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩,⟨⟨Z559,(R (R Z5019 u96 96) u126 126),Z559,Z559⟩,⟨Z1572,(R Z5663 u96 96),Z1572,Z1572⟩,⟨(R (R Z2836 u87 87) u120 120),Z7445,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z4340⟩,⟨⟨Z932,(R Z5258 u96 96),Z932,Z932⟩,⟨Z1879,(R (R Z5775 u96 96) u120 120),Z1879,Z1879⟩,⟨Z3337,Z7772,Z3337,Z3337⟩,(R (R Z4586 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4831 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1166,(R (R Z5439 u90 90) u120 120),Z1166,Z1166⟩,⟨(R u45 Z2309 45),Z6760,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3683⟩,⟨⟨Z321,Z4954,Z321,Z321⟩,⟨Z1415,(R (R Z5573 u87 87) u120 120),Z1415,Z1415⟩,⟨(R u113 Z2614 113),(R Z7002 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4004⟩,⟨⟨(R u45 Z634 45),(R Z5043 u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,Z5687,Z1588,Z1588⟩,⟨Z2946,Z7491,Z2946,Z2946⟩,(R (R Z4408 u87 87) u120 120)⟩,⟨⟨Z989,Z5278,Z989,Z989⟩,⟨(R Z1969 u40 40),Z5817,(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z3460,(R Z4660 u120 120)⟩⟩,⟨⟨⟨Z139,Z4851,Z139,Z139⟩,⟨Z1279,(R (R Z5471 u96 96) u126 126),Z1279,Z1279⟩,⟨(R u49 Z2490 49),Z6829,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3739⟩,⟨⟨(R u16 Z364 16),(R (R Z4975 u87 87) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1468,(R (R Z5606 u90 90) u126 126),Z1468,Z1468⟩,⟨(R u113 Z2708 113),Z7133,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4082 u96 96)⟩,⟨⟨(R u16 Z726 16),Z5214,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5716 u96 96) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7590,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩,(R (R Z4466 u90 90) u127 127)⟩,⟨⟨(R u88 Z1022 88),(R (R Z5312 u126 126) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u104 Z2079 104),(R (R Z5859 u120 120) u127 127),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3501,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4783 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),Z5357,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2201,Z6414,Z2201,Z2201⟩,Z3591⟩,⟨⟨Z189,Z4883,Z189,Z189⟩,⟨Z1324,(R (R Z5508 u126 126) u127 127),Z1324,Z1324⟩,⟨(R u113 Z2521 113),(R Z6892 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩,⟨⟨Z512,(R Z5002 u96 96),Z512,Z512⟩,⟨Z1517,(R (R Z5639 u90 90) u120 120),Z1517,Z1517⟩,⟨(R (R Z2782 u120 120) u126 126),Z7406,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z4228⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5243 u90 90) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5757 u96 96) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z3182 u64 64),Z7736,(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4815 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z5420 u87 87),Z1128,Z1128⟩,⟨(R u107 Z2239 107),Z6642,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3652⟩,⟨⟨Z260,Z4928,Z260,Z260⟩,⟨Z1398,(R (R Z5538 u87 87) u120 120),Z1398,Z1398⟩,⟨(R u113 Z2554 113),(R Z6963 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3885⟩,⟨⟨Z579,Z5023,Z579,Z579⟩,⟨Z1576,(R (R Z5668 u96 96) u120 120),Z1576,Z1576⟩,⟨Z2841,Z7454,Z2841,Z2841⟩,(R Z4362 u126 126)⟩,⟨⟨Z941,Z5262,Z941,Z941⟩,⟨(R u45 Z1892 45),(R (R (R Z5785 u96 96) u120 120) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z3357,Z7787,Z3357,Z3357⟩,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4837 u90 90) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1239 88),Z5445,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2322 109),Z6785,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3707⟩,⟨⟨Z341,Z4959,Z341,Z341⟩,⟨Z1424,(R (R (R Z5586 u87 87) u126 126) u127 127),Z1424,Z1424⟩,⟨Z2640,(R Z7007 u70 70),Z2640,Z2640⟩,Z4024⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5056 u126 126) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1592,(R Z5694 u120 120),Z1592,Z1592⟩,⟨(R Z2970 u60 60),Z7526,(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4430 u90 90) u96 96)⟩,⟨⟨Z997,Z5285,Z997,Z997⟩,⟨Z1996,(R Z5826 u126 126),Z1996,Z1996⟩,Z3467,(R Z4688 u126 126)⟩⟩,⟨⟨⟨Z159,(R Z4857 u126 126),Z159,Z159⟩,⟨(R Z1305 u90 90),(R Z5477 u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u49 Z2496 49),Z6841,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3769⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4980 u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1488,(R (R Z5610 u90 90) u96 96),Z1488,Z1488⟩,⟨(R u113 Z2718 113),Z7141,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4096⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5220 u126 126),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1742,Z5726,Z1742,Z1742⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7598,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩,(R Z4476 u96 96)⟩,⟨⟨(R u88 Z1028 88),Z5318,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u112 (R u104 Z2086 104) 112),Z5989,(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,Z3521,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4799 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R Z5371 u126 126),Z1101,Z1101⟩,⟨(R u43 Z2212 43),Z6434,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3613⟩,⟨⟨Z193,(R Z4890 u120 120),Z193,Z193⟩,⟨Z1362,(R (R Z5514 u87 87) u90 90),Z1362,Z1362⟩,⟨(R u49 Z2526 49),(R Z6936 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3873⟩,⟨⟨(R u107 Z542 107),(R Z5008 u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1526,(R (R (R Z5649 u90 90) u120 120) u127 127),Z1526,Z1526⟩,⟨Z2787,Z7414,Z2787,Z2787⟩,(R Z4246 u126 126)⟩,⟨⟨Z894,(R Z5248 u96 96),Z894,Z894⟩,⟨(R Z1858 u40 40),(R Z5762 u96 96),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z3235 u64 64),Z7745,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4822 u87 87) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1146 u70 70),(R Z5424 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u43 Z2246 43),(R Z6723 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3671⟩,⟨⟨(R Z271 u14 14),(R Z4933 u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1407,(R (R Z5544 u87 87) u96 96),Z1407,Z1407⟩,⟨(R u113 Z2558 113),(R Z6983 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3975⟩,⟨⟨Z599,Z5029,Z599,Z599⟩,⟨Z1580,(R Z5676 u120 120),Z1580,Z1580⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7463,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,(R Z4368 u127 127)⟩,⟨⟨Z960,(R Z5268 u96 96),Z960,Z960⟩,⟨(R u109 Z1931 109),(R Z5795 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z3375,Z7799,Z3375,Z3375⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R Z5452 u126 126),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,⟨(R u109 Z2327 109),Z6790,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3713⟩,⟨⟨(R Z349 u87 87),(R (R Z4966 u87 87) u90 90),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1437 u60 60),(R (R Z5594 u90 90) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2652 u60 60),(R Z7031 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R Z4044 u126 126)⟩,⟨⟨(R u109 Z660 109),(R Z5198 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R Z5704 u120 120) u127 127),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u43 Z3016 43),Z7535,(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4440 u90 90)⟩,⟨⟨Z1004,(R Z5291 u127 127),Z1004,Z1004⟩,⟨(R Z2021 u40 40),(R (R Z5837 u126 126) u127 127),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z3488,(R (R Z4718 u120 120) u127 127)⟩⟩,⟨⟨⟨Z165,(R Z4861 u96 96),Z165,Z165⟩,⟨Z1310,(R Z5484 u120 120),Z1310,Z1310⟩,⟨(R u113 Z2507 113),Z6846,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3800⟩,⟨⟨(R u65 Z440 65),(R Z4984 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1494,Z1494⟩,⟨(R u113 Z2726 113),Z7164,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4118 u127 127)⟩,⟨⟨(R u16 Z782 16),(R Z5224 u87 87),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1772,Z5732,Z1772,Z1772⟩,⟨(R u45 Z3115 45),Z7627,(R u45 Z3115 45),(R u45 Z3115 45)⟩,Z4492⟩,⟨⟨(R u88 Z1032 88),(R Z5323 u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R u104 Z2098 104) u120 120),(R Z6050 u70 70),(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,Z3540,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5376 u96 96),Z1105,Z1105⟩,⟨(R u43 Z2222 43),Z6502,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3617⟩,⟨⟨(R u1 Z200 1),(R (R Z4900 u120 120) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1383,(R (R (R Z5520 u87 87) u90 90) u127 127),Z1383,Z1383⟩,⟨(R u49 Z2530 49),(R Z6941 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3877⟩,⟨⟨(R u107 Z551 107),(R Z5013 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1537,Z5656,Z1537,Z1537⟩,⟨Z2797,Z7420,Z2797,Z2797⟩,(R Z4306 u126 126)⟩,⟨⟨Z907,Z5252,Z907,Z907⟩,⟨(R u104 Z1869 104),(R Z5768 u96 96),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z3321,Z7763,Z3321,Z3321⟩,(R (R Z4574 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4827 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1162,(R (R Z5430 u87 87) u127 127),Z1162,Z1162⟩,⟨(R u45 Z2300 45),Z6739,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3677⟩,⟨⟨Z308,(R Z4942 u96 96),Z308,Z308⟩,⟨Z1411,(R Z5560 u87 87),Z1411,Z1411⟩,⟨(R u49 Z2579 49),(R Z6994 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3992⟩,⟨⟨(R Z615 u108 108),(R Z5035 u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1584,Z5681,Z1584,Z1584⟩,⟨(R u113 Z2924 113),Z7470,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z4382 u87 87) u96 96)⟩,⟨⟨(R Z984 u87 87),(R (R Z5273 u96 96) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1962,(R Z5806 u127 127),Z1962,Z1962⟩,Z3388,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4847 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1261,(R Z5465 u96 96),Z1261,Z1261⟩,⟨(R u45 Z2337 45),Z6803,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3722⟩,⟨⟨Z353,(R Z4970 u87 87),Z353,Z353⟩,⟨(R u124 Z1459 124),(R Z5600 u90 90),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2681,Z7086,Z2681,Z2681⟩,Z4064⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R Z5208 u87 87),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u16 Z1631 16),(R Z5710 u96 96),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7580,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩,(R (R Z4454 u90 90) u120 120)⟩,⟨⟨Z1017,(R Z5299 u120 120),Z1017,Z1017⟩,⟨Z2035,(R (R Z5848 u120 120) u126 126),Z2035,Z2035⟩,Z3495,Z4736⟩⟩,⟨⟨⟨Z175,(R (R Z4867 u96 96) u127 127),Z175,Z175⟩,⟨Z1314,(R Z5490 u120 120),Z1314,Z1314⟩,⟨(R u113 Z2511 113),Z6859,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3823⟩,⟨⟨Z475,Z4991,Z475,Z475⟩,⟨Z1503,(R Z5625 u90 90),Z1503,Z1503⟩,⟨Z2749,Z7249,Z2749,Z2749⟩,(R Z4204 u90 90)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z5233 u87 87) u126 126),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1779,(R Z5739 u120 120),Z1779,Z1779⟩,⟨(R u109 Z3150 109),Z7693,(R u109 Z3150 109),(R u109 Z3150 109)⟩,(R Z4510 u127 127)⟩,⟨⟨Z1042,(R Z5334 u87 87),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6182,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3564,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4778,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1077,(R (R Z5350 u90 90) u126 126),Z1077,Z1077⟩,⟨Z2177,Z6370,Z2177,Z2177⟩,Z3579⟩,⟨⟨Z184,Z4877,Z184,Z184⟩,⟨Z1320,(R Z5498 u127 127),Z1320,Z1320⟩,⟨(R u113 Z2517 113),(R Z6886 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3830⟩,⟨⟨(R u78 Z498 78),(R Z4998 u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1513,(R (R Z5634 u90 90) u120 120),Z1513,Z1513⟩,⟨Z2770,Z7269,Z2770,Z2770⟩,(R Z4216 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5238 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5753 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z3179 u64 64),Z7709,(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4812 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1122 88),(R (R Z5417 u126 126) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u107 Z2233 107),Z6614,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3637⟩,⟨⟨(R u65 Z237 65),Z4925,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,(R (R Z5530 u87 87) u126 126),Z1394,Z1394⟩,⟨(R u113 Z2551 113),(R Z6960 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3882⟩,⟨⟨Z565,(R (R Z5020 u96 96) u127 127),Z565,Z565⟩,⟨Z1573,(R Z5664 u96 96),Z1573,Z1573⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7448,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,Z4344⟩,⟨⟨(R Z933 u90 90),Z5259,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u104 Z1882 104),(R (R Z5777 u96 96) u126 126),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z3351,Z7773,Z3351,Z3351⟩,(R (R Z4588 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4832 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z5441 u90 90) u126 126),Z1167,Z1167⟩,⟨(R u45 Z2310 45),Z6779,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3684⟩,⟨⟨Z323,(R Z4956 u96 96),Z323,Z323⟩,⟨Z1416,(R (R Z5576 u87 87) u127 127),Z1416,Z1416⟩,⟨(R u113 Z2617 113),(R Z7004 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4008⟩,⟨⟨(R u45 Z638 45),(R Z5046 u127 127),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1589,(R Z5689 u120 120),Z1589,Z1589⟩,⟨Z2953,Z7492,Z2953,Z2953⟩,(R (R Z4416 u87 87) u126 126)⟩,⟨⟨Z991,(R Z5281 u120 120),Z991,Z991⟩,⟨(R u104 Z1972 104),(R Z5821 u126 126),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z3463,(R Z4668 u126 126)⟩⟩,⟨⟨⟨Z141,Z4852,Z141,Z141⟩,⟨(R Z1301 u90 90),(R (R Z5472 u96 96) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u49 Z2491 49),Z6831,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3756⟩,⟨⟨(R u88 Z385 88),(R (R Z4977 u87 87) u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1471,(R (R Z5607 u90 90) u127 127),Z1471,Z1471⟩,⟨(R u113 Z2712 113),Z7137,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4084 u96 96)⟩,⟨⟨(R u16 Z732 16),Z5215,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5721 u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7592,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩,Z4470⟩,⟨⟨Z1025,(R Z5314 u90 90),Z1025,Z1025⟩,⟨(R u112 (R u104 Z2080 104) 112),(R (R Z5862 u126 126) u127 127),(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,Z3505,(R Z4741 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4784,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1094 u87 87),(R Z5359 u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z2202 u108 108) u110 110),Z6418,(R (R Z2202 u108 108) u110 110),(R (R Z2202 u108 108) u110 110)⟩,Z3596⟩,⟨⟨Z190,(R Z4885 u120 120),Z190,Z190⟩,⟨Z1325,(R (R (R Z5511 u87 87) u90 90) u96 96),Z1325,Z1325⟩,⟨Z2522,(R Z6893 u70 70),Z2522,Z2522⟩,Z3861⟩,⟨⟨(R u43 Z519 43),Z5003,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1519,(R (R Z5641 u90 90) u126 126),Z1519,Z1519⟩,⟨(R Z2783 u120 120),Z7408,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4232⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5245 u90 90) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R (R Z5759 u96 96) u126 126),Z1833,Z1833⟩,⟨(R Z3184 u64 64),Z7737,(R Z3184 u64 64),(R Z3184 u64 64)⟩,(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4816 u87 87) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1132 88),(R (R Z5421 u87 87) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u107 Z2240 107),(R Z6716 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3653⟩,⟨⟨Z263,Z4929,Z263,Z263⟩,⟨Z1400,(R (R Z5540 u87 87) u126 126),Z1400,Z1400⟩,⟨(R u113 Z2555 113),(R Z6966 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3886⟩,⟨⟨(R u16 Z582 16),(R Z5025 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1577,(R (R Z5670 u96 96) u126 126),Z1577,Z1577⟩,⟨(R (R Z2861 u40 40) u64 64),Z7456,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,(R Z4363 u126 126)⟩,⟨⟨Z957,(R Z5264 u120 120),Z957,Z957⟩,⟨(R u109 Z1924 109),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z3359,Z7788,Z3359,Z3359⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4838,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),Z5446,(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨(R u109 Z2323 109),Z6786,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3708⟩,⟨⟨Z344,(R Z4962 u120 120),Z344,Z344⟩,⟨Z1425,(R (R Z5588 u90 90) u96 96),Z1425,Z1425⟩,⟨Z2647,(R Z7011 u70 70),Z2647,Z2647⟩,(R Z4034 u120 120)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5193,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1610,(R Z5696 u126 126),Z1610,Z1610⟩,⟨(R u124 Z2986 124),Z7531,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R (R Z4432 u90 90) u96 96)⟩,⟨⟨Z998,Z5286,Z998,Z998⟩,⟨(R Z2017 u40 40),(R Z5827 u127 127),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z3469,(R Z4692 u127 127)⟩⟩,⟨⟨⟨Z161,(R Z4858 u127 127),Z161,Z161⟩,⟨Z1306,(R Z5479 u126 126),Z1306,Z1306⟩,⟨(R u49 Z2499 49),Z6843,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3774⟩,⟨⟨Z406,(R (R Z4981 u90 90) u96 96),Z406,Z406⟩,⟨Z1489,(R (R Z5611 u90 90) u96 96),Z1489,Z1489⟩,⟨(R u113 Z2719 113),Z7142,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4108 u120 120)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5221 u127 127),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1754,(R Z5728 u120 120),Z1754,Z1754⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7600,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩,Z4484⟩,⟨⟨Z1029,Z5319,Z1029,Z1029⟩,⟨(R u104 Z2088 104),Z5990,(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z3524,(R Z4747 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4800 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R Z5373 u96 96),Z1102,Z1102⟩,⟨(R u43 Z2213 43),Z6438,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3614⟩,⟨⟨Z194,(R Z4892 u126 126),Z194,Z194⟩,⟨Z1365,(R (R Z5515 u87 87) u90 90),Z1365,Z1365⟩,⟨(R u49 Z2527 49),(R Z6937 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3874⟩,⟨⟨(R u107 Z545 107),(R Z5010 u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1530,(R (R (R Z5652 u90 90) u126 126) u127 127),Z1530,Z1530⟩,⟨Z2789,Z7415,Z2789,Z2789⟩,(R Z4248 u126 126)⟩,⟨⟨Z904,Z5249,Z904,Z904⟩,⟨(R Z1859 u40 40),(R (R Z5764 u96 96) u120 120),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R Z3236 u64 64),Z7746,(R Z3236 u64 64),(R Z3236 u64 64)⟩,(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4824 u87 87) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1159,(R Z5425 u87 87),Z1159,Z1159⟩,⟨(R u43 Z2251 43),(R Z6724 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3672⟩,⟨⟨(R Z272 u14 14),(R Z4935 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1408,(R (R (R Z5547 u87 87) u96 96) u120 120),Z1408,Z1408⟩,⟨Z2574,(R Z6988 u70 70),Z2574,Z2574⟩,Z3976⟩,⟨⟨Z605,Z5030,Z605,Z605⟩,⟨Z1581,(R Z5678 u126 126),Z1581,Z1581⟩,⟨Z2893,Z7464,Z2893,Z2893⟩,(R (R Z4372 u87 87) u90 90)⟩,⟨⟨Z970,(R Z5269 u96 96),Z970,Z970⟩,⟨Z1939,(R Z5800 u126 126),Z1939,Z1939⟩,⟨Z3376,Z7800,Z3376,Z3376⟩,(R Z4634 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z5454 u96 96),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6796,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3715⟩,⟨⟨(R Z350 u87 87),(R Z4967 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1447,(R (R Z5596 u90 90) u126 126),Z1447,Z1447⟩,⟨(R u124 Z2669 124),Z7073,(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R Z4048 u127 127)⟩,⟨⟨(R u78 Z703 78),Z5202,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R Z5707 u126 126) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u43 Z3018 43),Z7543,(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4442 u90 90)⟩,⟨⟨Z1005,(R Z5294 u120 120),Z1005,Z1005⟩,⟨(R u104 Z2026 104),(R Z5839 u120 120),(R u104 Z2026 104),(R u104 Z2026 104)⟩,Z3489,(R (R Z4720 u120 120) u127 127)⟩⟩,⟨⟨⟨Z166,(R Z4862 u96 96),Z166,Z166⟩,⟨Z1311,(R Z5486 u126 126),Z1311,Z1311⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3810⟩,⟨⟨(R u65 Z446 65),(R (R Z4987 u90 90) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R (R Z5621 u90 90) u120 120),Z1496,Z1496⟩,⟨Z2731,Z7167,Z2731,Z2731⟩,(R Z4119 u127 127)⟩,⟨⟨(R u16 Z783 16),(R (R Z5225 u87 87) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1774,(R Z5734 u120 120),Z1774,Z1774⟩,⟨(R u45 Z3117 45),Z7689,(R u45 Z3117 45),(R u45 Z3117 45)⟩,(R Z4498 u120 120)⟩,⟨⟨(R u88 Z1033 88),(R Z5325 u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6062 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3543,(R Z4770 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R (R Z5380 u96 96) u126 126),Z1112,Z1112⟩,⟨(R u43 Z2223 43),Z6538,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3619⟩,⟨⟨(R u1 Z201 1),(R (R Z4903 u126 126) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1385,(R (R Z5522 u87 87) u96 96),Z1385,Z1385⟩,⟨(R u49 Z2531 49),(R Z6942 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3878⟩,⟨⟨(R u107 Z556 107),(R Z5014 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1544 u14 14),(R Z5659 u120 120),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨Z2807,Z7436,Z2807,Z2807⟩,Z4324⟩,⟨⟨Z908,(R Z5254 u120 120),Z908,Z908⟩,⟨(R u104 Z1870 104),(R (R Z5770 u96 96) u120 120),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z3322,Z7764,Z3322,Z3322⟩,(R (R Z4576 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4828 u90 90) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1163,(R (R Z5433 u90 90) u96 96),Z1163,Z1163⟩,⟨(R u45 Z2301 45),Z6740,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3679⟩,⟨⟨Z309,Z4946,Z309,Z309⟩,⟨Z1412,(R (R Z5565 u87 87) u127 127),Z1412,Z1412⟩,⟨(R u49 Z2588 49),(R Z6996 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3998 u90 90)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5038 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1585,(R Z5683 u120 120),Z1585,Z1585⟩,⟨(R u113 Z2928 113),Z7480,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨(R Z985 u87 87),(R (R Z5275 u96 96) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1964 u40 40),(R (R Z5812 u120 120) u126 126),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z3417,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4848 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1275,(R Z5466 u96 96),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6808,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3733⟩,⟨⟨Z354,(R Z4971 u87 87),Z354,Z354⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5601 u90 90),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u49 Z2682 49),Z7097,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4068 u87 87)⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z5209 u90 90),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u16 Z1637 16),(R Z5711 u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u107 Z3041 107),Z7584,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R (R Z4456 u90 90) u120 120)⟩,⟨⟨Z1019,(R Z5302 u127 127),Z1019,Z1019⟩,⟨(R Z2048 u111 111),(R (R Z5849 u120 120) u127 127),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3496,(R Z4737 u87 87)⟩⟩,⟨⟨⟨Z176,Z4870,Z176,Z176⟩,⟨Z1315,(R Z5492 u126 126),Z1315,Z1315⟩,⟨(R u113 Z2512 113),Z6860,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3826⟩,⟨⟨(R Z480 u14 14),(R Z4992 u96 96),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1506,(R Z5626 u90 90),Z1506,Z1506⟩,⟨Z2750,Z7253,Z2750,Z2750⟩,Z4206⟩,⟨⟨(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R Z5234 u87 87) u127 127),(R (R u16 (R Z801 u14 14) 16) u48 48),(R (R u16 (R Z801 u14 14) 16) u48 48)⟩,⟨Z1780,(R Z5742 u127 127),Z1780,Z1780⟩,⟨(R u109 Z3151 109),Z7697,(R u109 Z3151 109),(R u109 Z3151 109)⟩,(R Z4512 u127 127)⟩,⟨⟨Z1064,(R (R Z5338 u87 87) u126 126),Z1064,Z1064⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6202,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3566,(R Z4774 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4780 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1089 u87 87),(R (R Z5351 u90 90) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2178,Z6406,Z2178,Z2178⟩,Z3585⟩,⟨⟨Z187,(R Z4881 u126 126),Z187,Z187⟩,⟨Z1321,(R (R Z5504 u120 120) u126 126),Z1321,Z1321⟩,⟨(R u113 Z2518 113),(R Z6888 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3831⟩,⟨⟨(R u78 Z503 78),(R Z5000 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1514,(R (R Z5636 u90 90) u126 126),Z1514,Z1514⟩,⟨Z2779,Z7401,Z2779,Z2779⟩,Z4222⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5239 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5754 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z3180 u64 64),Z7710,(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4813 u87 87) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1123 88),(R (R Z5418 u87 87) u90 90),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u107 Z2234 107),Z6618,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3639⟩,⟨⟨(R u65 Z239 65),Z4926,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1395,(R (R Z5531 u87 87) u127 127),Z1395,Z1395⟩,⟨(R u113 Z2552 113),(R Z6961 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3883⟩,⟨⟨(R u16 Z576 16),Z5021,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1574,(R Z5665 u96 96),Z1574,Z1574⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7449,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,(R Z4356 u120 120)⟩,⟨⟨(R Z934 u90 90),Z5260,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1887 u108 108),(R (R Z5778 u96 96) u127 127),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z3352,Z7774,Z3352,Z3352⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4834 u90 90) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u24 24),(R (R Z5442 u90 90) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2311 45),Z6783,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3686⟩,⟨⟨Z328,Z4957,Z328,Z328⟩,⟨Z1418,(R (R (R Z5582 u87 87) u120 120) u126 126),Z1418,Z1418⟩,⟨Z2628,(R Z7005 u70 70),Z2628,Z2628⟩,(R Z4010 u96 96)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5052 u120 120) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1590,(R Z5691 u126 126),Z1590,Z1590⟩,⟨Z2964,Z7514,Z2964,Z2964⟩,(R (R Z4420 u87 87) u127 127)⟩,⟨⟨Z992,(R Z5283 u126 126),Z992,Z992⟩,⟨(R u104 Z1981 104),(R Z5822 u127 127),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z3464,(R Z4672 u127 127)⟩⟩,⟨⟨⟨Z147,Z4853,Z147,Z147⟩,⟨(R Z1302 u90 90),Z5473,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u49 Z2492 49),Z6839,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3763⟩,⟨⟨(R u104 Z386 104),(R (R Z4978 u87 87) u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1477,(R (R Z5608 u90 90) u96 96),Z1477,Z1477⟩,⟨(R u113 Z2713 113),Z7138,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4090⟩,⟨⟨Z750,Z5216,Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5723 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7593,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩,Z4472⟩,⟨⟨(R u88 Z1026 88),Z5315,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u104 Z2082 104),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3517,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4789 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5361 u126 126),Z1095,Z1095⟩,⟨(R (R Z2203 u108 108) u110 110),Z6422,(R (R Z2203 u108 108) u110 110),(R (R Z2203 u108 108) u110 110)⟩,Z3598⟩,⟨⟨Z191,(R Z4887 u126 126),Z191,Z191⟩,⟨Z1330,(R (R Z5512 u87 87) u90 90),Z1330,Z1330⟩,⟨(R u49 Z2523 49),(R Z6933 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3866⟩,⟨⟨(R u43 Z522 43),Z5004,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1520,(R (R Z5642 u90 90) u127 127),Z1520,Z1520⟩,⟨(R (R Z2784 u120 120) u126 126),Z7412,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(R Z4238 u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5246 u90 90) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R Z5760 u96 96) u127 127),Z1837,Z1837⟩,⟨(R Z3232 u64 64),Z7743,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4819 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1134 88),(R Z5422 u87 87),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z6721 u70 70),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3654⟩,⟨⟨(R Z268 u14 14),Z4930,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1403,(R (R Z5541 u87 87) u127 127),Z1403,Z1403⟩,⟨(R u113 Z2556 113),(R Z6967 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3973⟩,⟨⟨Z589,(R Z5027 u126 126),Z589,Z589⟩,⟨Z1578,(R (R Z5671 u96 96) u127 127),Z1578,Z1578⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7457,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,(R Z4364 u126 126)⟩,⟨⟨Z958,(R Z5266 u126 126),Z958,Z958⟩,⟨(R u109 Z1925 109),Z5790,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z3372,Z7791,Z3372,Z3372⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4839 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),Z5447,(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,⟨(R u109 Z2324 109),Z6788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3710⟩,⟨⟨(R Z347 u87 87),(R Z4964 u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1427,(R Z5590 u90 90),Z1427,Z1427⟩,⟨(R Z2650 u60 60),(R Z7012 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(R Z4036 u120 120)⟩,⟨⟨(R u109 Z657 109),(R Z5195 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5697 u127 127),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7532,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4434 u90 90)⟩,⟨⟨Z999,(R Z5288 u120 120),Z999,Z999⟩,⟨(R Z2018 u40 40),(R (R Z5833 u120 120) u126 126),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z3470,(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨Z162,(R Z4859 u96 96),Z162,Z162⟩,⟨Z1308,(R Z5480 u127 127),Z1308,Z1308⟩,⟨(R u49 Z2505 49),Z6844,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3794⟩,⟨⟨(R u1 Z414 1),(R Z4982 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R (R (R Z5613 u90 90) u96 96) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2720 113),Z7148,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4116 u126 126)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5222 u87 87) u90 90),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1755,(R Z5730 u126 126),Z1755,Z1755⟩,⟨Z3105,Z7601,Z3105,Z3105⟩,Z4486⟩,⟨⟨Z1030,Z5320,Z1030,Z1030⟩,⟨(R u112 (R u104 Z2090 104) 112),Z5991,(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,Z3525,(R Z4749 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5374 u96 96),Z1103,Z1103⟩,⟨(R u43 Z2217 43),Z6442,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3615⟩,⟨⟨(R u1 Z195 1),(R Z4893 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,(R (R (R Z5517 u87 87) u90 90) u120 120),Z1381,Z1381⟩,⟨(R u49 Z2528 49),(R Z6938 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3875⟩,⟨⟨(R u107 Z547 107),(R Z5011 u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1532,(R Z5653 u96 96),Z1532,Z1532⟩,⟨Z2795,Z7418,Z2795,Z2795⟩,(R Z4250 u127 127)⟩,⟨⟨Z905,Z5250,Z905,Z905⟩,⟨(R Z1862 u40 40),(R (R Z5766 u96 96) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z3237,Z7750,Z3237,Z3237⟩,(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4825 u87 87) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1160,(R (R Z5427 u87 87) u120 120),Z1160,Z1160⟩,⟨(R u45 Z2298 45),(R Z6727 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3674⟩,⟨⟨(R Z273 u14 14),(R Z4936 u127 127),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1409,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1409,Z1409⟩,⟨Z2575,(R Z6992 u70 70),Z2575,Z2575⟩,Z3982⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5032 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1582,(R Z5679 u127 127),Z1582,Z1582⟩,⟨(R u49 Z2902 49),Z7465,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4378 u87 87)⟩,⟨⟨Z971,(R Z5270 u96 96),Z971,Z971⟩,⟨Z1943,(R Z5801 u127 127),Z1943,Z1943⟩,⟨Z3378,Z7809,Z3378,Z3378⟩,(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R Z5462 u126 126),Z1254,Z1254⟩,⟨(R u45 Z2334 45),Z6797,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3718⟩,⟨⟨(R Z351 u87 87),(R Z4968 u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u124 Z1448 124),(R (R Z5597 u90 90) u127 127),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2674 124),Z7074,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4054⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z5206 u126 126),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z5708 u96 96),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7558,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩,(R Z4444 u90 90)⟩,⟨⟨Z1009,(R Z5296 u126 126),Z1009,Z1009⟩,⟨(R u104 Z2029 104),(R Z5841 u126 126),(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z3491,(R (R Z4732 u126 126) u127 127)⟩⟩,⟨⟨⟨Z167,(R (R Z4864 u96 96) u120 120),Z167,Z167⟩,⟨Z1312,(R Z5487 u127 127),Z1312,Z1312⟩,⟨(R u113 Z2509 113),Z6852,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3816⟩,⟨⟨(R u65 Z449 65),(R (R Z4989 u90 90) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R (R Z5623 u90 90) u126 126),Z1497,Z1497⟩,⟨Z2734,Z7194,Z2734,Z2734⟩,(R Z4120 u127 127)⟩,⟨⟨(R u16 Z785 16),(R Z5228 u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1775,(R Z5736 u126 126),Z1775,Z1775⟩,⟨(R u45 Z3119 45),Z7690,(R u45 Z3119 45),(R u45 Z3119 45)⟩,(R Z4500 u120 120)⟩,⟨⟨(R u88 Z1034 88),(R Z5326 u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6070 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3553,(R Z4771 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R Z5381 u96 96) u127 127),Z1113,Z1113⟩,⟨(R u43 Z2224 43),Z6570,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3620⟩,⟨⟨(R u1 Z206 1),Z4922,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1387,(R Z5524 u87 87),Z1387,Z1387⟩,⟨(R u49 Z2532 49),(R Z6943 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3879⟩,⟨⟨(R u107 Z557 107),(R Z5015 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u78 Z1553 78),(R Z5661 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2834 u120 120) u127 127),Z7440,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩,Z4334⟩,⟨⟨(R Z930 u90 90),(R Z5256 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u104 Z1875 104),(R (R Z5772 u96 96) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z3324,Z7769,Z3324,Z3324⟩,(R (R Z4582 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4829 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1164,(R Z5435 u90 90),Z1164,Z1164⟩,⟨(R u45 Z2306 45),Z6745,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3680⟩,⟨⟨Z310,(R Z4951 u127 127),Z310,Z310⟩,⟨Z1413,(R Z5566 u87 87),Z1413,Z1413⟩,⟨(R u113 Z2602 113),(R Z6997 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4000 u90 90)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5040 u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1586,(R Z5685 u126 126),Z1586,Z1586⟩,⟨(R u113 Z2934 113),Z7483,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4400 u87 87)⟩,⟨⟨Z986,(R (R Z5276 u96 96) u127 127),Z986,Z986⟩,⟨(R Z1966 u40 40),(R (R Z5813 u120 120) u127 127),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z3433,Z4652⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4849 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1276,(R Z5467 u96 96),Z1276,Z1276⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6809,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3735⟩,⟨⟨(R u16 Z355 16),(R Z4972 u87 87),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1466,(R Z5602 u90 90),Z1466,Z1466⟩,⟨(R u49 Z2688 49),Z7098,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4076⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R Z5212 u96 96),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5713 u96 96) u120 120),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u107 Z3045 107),Z7588,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R (R Z4462 u90 90) u126 126)⟩,⟨⟨(R u88 Z1020 88),(R (R Z5308 u120 120) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u104 Z2076 104),(R (R Z5852 u126 126) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3498,(R Z4738 u90 90)⟩⟩,⟨⟨⟨Z178,(R Z4874 u126 126),Z178,Z178⟩,⟨Z1316,(R Z5493 u127 127),Z1316,Z1316⟩,⟨(R u113 Z2513 113),Z6874,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3827⟩,⟨⟨(R u78 Z486 78),Z4993,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1507,(R (R Z5628 u90 90) u120 120),Z1507,Z1507⟩,⟨Z2754,Z7257,Z2754,Z2754⟩,Z4208⟩,⟨⟨(R (R u16 (R Z803 u14 14) 16) u48 48),(R Z5235 u90 90),(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R u16 (R Z803 u14 14) 16) u48 48)⟩,⟨Z1781,(R (R Z5748 u120 120) u126 126),Z1781,Z1781⟩,⟨(R (R Z3153 u126 126) u127 127),Z7701,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩,(R Z4514 u96 96)⟩,⟨⟨Z1065,(R Z5341 u90 90),Z1065,Z1065⟩,⟨Z2155,Z6298,Z2155,Z2155⟩,Z3572,Z4775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22094 ok22094)
