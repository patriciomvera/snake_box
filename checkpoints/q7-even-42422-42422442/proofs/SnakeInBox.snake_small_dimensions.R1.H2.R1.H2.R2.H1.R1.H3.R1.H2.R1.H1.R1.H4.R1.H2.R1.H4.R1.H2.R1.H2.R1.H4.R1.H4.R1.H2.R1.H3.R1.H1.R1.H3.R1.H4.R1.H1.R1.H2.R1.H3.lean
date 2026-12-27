import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s30848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 57349) (lf 57349)) (node (lf 10773348927599102173218) (lf 9371954874934276915216) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128106595131529) (lf 1044957720237375526) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 747687701855387684) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3359063) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400975) (lf 100067638165556) (lf 1400975) (lf 1400975)) (node (lf 62127843434573) (lf 7674485120582419595272) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 1153035865762168882) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851340) (lf 1135014318145765392) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 99517749035156) (lf 8855301933377975222302) (lf 99517749035156) (lf 99517749035156)) (node (lf 778263) (lf 8707908112678497615880) (lf 778263) (lf 778263)) (lf 16443662515)) (node (node (lf 10330573028832560988180) (lf 112163273670732) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592313) (lf 122606285062156) (lf 4362592313) (lf 4362592313)) (node (lf 8389402717) (lf 1153019371074240532) (lf 8389402717) (lf 8389402717)) (lf 8389566573))) (node (node (node (lf 1597579) (lf 3522847) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 6715371531134182948888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 1098994318964588586) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 140748494667812) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3211625) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176328683662) (lf 131953610063926) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843385361) (lf 1062937482117349384) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 1153029269497610302) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 1144021517937393688) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220161190) (lf 918844286689706056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023623) (lf 7674593209172499939340) (lf 2023623) (lf 2023623)) (lf 16980549845)) (node (node (lf 972865490711117960) (lf 1080971125838446656) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681115943859833552900) (lf 1004407180038225934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 1044925284241702948) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550))) (node (node (node (lf 11074084997) (lf 3195187) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 100066161770526) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 134155384815672) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 1153052357497307172) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787525) (lf 3539313) (lf 112709673787525) (lf 112709673787525)) (node (lf 1080969475229286544) (lf 138551887888456) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 123709085556881) (lf 8560036922513145774088) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718443) (lf 1153051260938453072) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182836929063844724740) (lf 13423108168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516139) (lf 9371954895824997842998) (lf 516139) (lf 516139)) (node (lf 15101272217) (lf 747675607227482126) (lf 15101272217) (lf 15101272217)) (lf 2023655)) (node (node (lf 105014166282391) (lf 1144052856904466556) (lf 105014166282391) (lf 105014166282391)) (node (lf 5302198343) (lf 122606687879206) (lf 5302198343) (lf 5302198343)) (node (lf 8302034753247350751392) (lf 855781796473192498) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 141304358904033))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465414) (lf 1044951125986181200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1153019372550635562) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3473791) (lf 13892722831) (lf 13892722831)) (node (lf 3557187605) (lf 131956428636256) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 1062924286098341896) (lf 1744981) (lf 1744981)) (lf 132507192107241)) (node (node (lf 3691192343) (lf 107213927727134) (lf 3691192343) (lf 3691192343)) (node (lf 4228309023) (lf 116007603994632) (lf 4228309023) (lf 4228309023)) (node (lf 2056413) (lf 87970862792724) (lf 2056413) (lf 2056413)) (lf 140753999134936)) (node (node (lf 864779649745617040) (lf 139647641436176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527527676485877828) (lf 134154579869812) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 1098982773421408318) (lf 1892547) (lf 1892547)) (lf 3227907)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 11543969816) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 950357389318963242) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 8781397866791225835556) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 1958055) (lf 113261777895476) (lf 1958055) (lf 1958055)) (node (lf 44535523123217) (lf 7674512142180183867400) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091597) (lf 1044939574134423608) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 88520417992845) (lf 878288798956634136) (lf 88520417992845) (lf 88520417992845)) (node (lf 1499191) (lf 8855446048566051340318) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1153051256106614792) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2007157)) (node (node (lf 88520954929301) (lf 1144021519816441908) (lf 88520954929301) (lf 88520954929301)) (node (lf 17248559265) (lf 122604942196748) (lf 17248559265) (lf 17248559265)) (node (lf 15101305045) (lf 1153025968144105492) (lf 15101305045) (lf 15101305045)) (lf 139105067245805))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 819749700382408728) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 950363986925699122) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1153029267752779812) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 1974445) (lf 112163071557696) (lf 1974445) (lf 1974445)) (node (lf 132505178595533) (lf 6125057697579801018376) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324303) (lf 1153035866567475262) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674566190327676371080) (lf 13087604776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 1008922876307046484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1062926485121597452) (lf 6510288981) (lf 6510288981)) (lf 16443416757)) (node (node (lf 10671579275) (lf 927851487487967304) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 950349691261059092) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 91270202982438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099734106334))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 113260301500446) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 950373883335802942) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 936839987327336486) (lf 15638241449) (lf 15638241449))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617462112403) (lf 123158993305676) (lf 100617462112403) (lf 100617462112403)) (node (lf 132506252353681) (lf 765686707202113544) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 1153052362329145452) (lf 16040911055) (lf 16040911055))) (node (node (lf 117110136283283) (lf 13825761358) (lf 117110136283283) (lf 117110136283283)) (node (lf 532533) (lf 8855355999663247949896) (lf 532533) (lf 532533)) (node (lf 761931) (lf 855761998687174670) (lf 761931) (lf 761931)) (lf 17114783975)) (node (node (lf 8191210140627843104910) (lf 92368640737296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 14966587448) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 140749435043890) (lf 843877) (lf 843877)) (lf 17249050849))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 139649252048936) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 140753059438696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 8707800044979138199594) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 878285499884830736) (lf 10671480967) (lf 10671480967)) (node (lf 3825639445) (lf 139654083887216) (lf 3825639445) (lf 3825639445)) (node (lf 102762974726248130400632852) (lf 7231979435594699227144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 12953575607) (lf 1004407179635572744) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 1062937482922655764) (lf 2056415) (lf 2056415)) (lf 2056315)) (node (node (lf 8265006124671624741008) (lf 1144008873016803344) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 99135754527527676485861384) (lf 1004393987374891044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 140750643003460) (lf 1990851) (lf 1990851)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 109961363914776) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769480) (lf 950367284923760682) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 801730897383931940) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819194023) (lf 138550545711156) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395977) (lf 747685508200841224) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 936856480001851448) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 878301993096364056) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772698647) (lf 7084369471799921393704) (lf 31339772698647) (lf 31339772698647)) (node (lf 2023641) (lf 6272532573176966791180) (lf 2023641) (lf 2023641)) (lf 112434676543674628493180980)) (node (node (lf 119307817394325) (lf 954870335600754742) (lf 119307817394325) (lf 119307817394325)) (node (lf 1614019) (lf 1062965519932293132) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 1153051256911921172) (lf 16980353237) (lf 16980353237)) (lf 1153060609606975708))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 7084369463003828371480) (lf 11342766215) (lf 11342766215)) (node (lf 44535388872717) (lf 122608297689144) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 9002947946860493013028) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 1581201) (lf 131954281152576) (lf 1581201) (lf 1581201)) (node (lf 114912858284177) (lf 7674584199774221926408) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194347) (lf 8560226106682844512324) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 1597612) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 8265006135112823734324) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 801728704132038670) (lf 6510288921) (lf 6510288921)) (lf 134705544077493)) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 950363984912433172) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474257) (lf 140748629737510) (lf 141302345474257) (lf 141302345474257)) (lf 9408965512754617893054))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 139648580960286) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 1099000917376532542) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 7674728331454972461094) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 819754100241744018) (lf 123159127523406) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8855446076609906966672) (lf 801715504221143048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856946281)) (node (node (lf 117110136283269) (lf 15033720928) (lf 117110136283269) (lf 117110136283269)) (node (lf 173731159212084) (lf 9371954909019137376334) (lf 173731159212084) (lf 173731159212084)) (node (lf 679963) (lf 1098956382189060110) (lf 679963) (lf 679963)) (lf 16577896681)) (node (node (lf 106113677910169) (lf 105562780467216) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 116012436684880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 127554087092280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224555201))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234445) (lf 13423181896) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125297862) (lf 140753864646772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930661) (lf 1153052357899960362) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7600770206283894702214) (lf 878294295977984016) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175177937)) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 936823495659749384) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 738671706507608084) (lf 1728667) (lf 1728667)) (lf 17114833147)) (node (node (lf 352291) (lf 9371810759746200797200) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 1004407181514620964) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 1098992669026058320) (lf 7315726437) (lf 7315726437)) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 123155503644696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302214667) (lf 1044957720505810986) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 936838887815708708) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819161231) (lf 112162400469046) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 855771899257929736) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 1098992666072973368) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731940489) (lf 954870333587488792) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 819754099771097140) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 87970325921804) (lf 1728663) (lf 1728663)) (lf 16443662517)) (node (node (lf 7969714099905612644488) (lf 900827140743299136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 1004392886386851854) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 801730904363253796) (lf 1040479) (lf 1040479)) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 9371900836136794882072) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468941) (lf 127558314950712) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129453998121) (lf 9003056033251550101540) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1207006482449645572) (lf 3441009) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11611218065) (lf 113263120072776) (lf 11611218065) (lf 11611218065)) (node (lf 123709085556937) (lf 6272640657369000624136) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 1153052359644790852) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 7527136373262611120182) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777877) (lf 1044923084010487822) (lf 1777877) (lf 1777877)) (lf 8523800679)) (node (node (lf 88521357615255) (lf 1144030866671910996) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412634141899923931268) (lf 140751649538068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 936842191719497770) (lf 123709622460577) (lf 123709622460577)) (lf 141304359002305))) (node (node (node (lf 2617368583) (lf 3227973) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 105564391079976) (lf 11342766217) (lf 11342766217)) (node (lf 8707854107422429315212) (lf 1062965523690389572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 1153035864956862502) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 1089971177395601554) (lf 123159530176596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 855758700152291336) (lf 1745107) (lf 1745107)) (lf 13577312605488510992464)) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 1004392885984198664) (lf 8523358271) (lf 8523358271)) (node (lf 104576584825608356753915930) (lf 1153051256509267982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16443580633)) (node (node (lf 123708011454623) (lf 116557896908816) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 129756533358700) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 17181179960) (lf 1876163) (lf 1876163)) (lf 141303419248833))) (node (node (node (lf 84122371432583) (lf 3539279) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 15033794656) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 1152998479547695112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429734148749317144652) (lf 1071954575231483954) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 44531361898505) (lf 878307490117713936) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 8264961087021922041886) (lf 99517816152213) (lf 99517816152213)) (node (lf 974937) (lf 8707800026287440527368) (lf 974937) (lf 974937)) (lf 1990771)) (node (node (lf 1253401) (lf 878307491728326696) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 140751649439752) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 1153011674492731412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816747)) (node (node (lf 1400995) (lf 8855337954478412857360) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 140752454975524) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 140753327358060) (lf 7315693637) (lf 7315693637)) (lf 3244301))))) (node (node (node (node (node (lf 90117) (lf 3440913) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 9298239956233342550032) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668971721) (lf 1071979318001647654) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 7010510435711887654948) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 1958059) (lf 105565196386356) (lf 1958059) (lf 1958059)) (node (lf 44535523155985) (lf 1152999579059339272) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307900154029) (lf 1153055656971763762) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250851336) (lf 1144021517400522768) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134152566751396) (lf 9371810767442782191646) (lf 134152566751396) (lf 134152566751396)) (node (lf 974919) (lf 8781695088973470040072) (lf 974919) (lf 974919)) (lf 16577880243)) (node (node (lf 84628054252196339615170568) (lf 123158389948512) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 175926223028280) (lf 950352989259120652) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 936830091722686484) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347548))) (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7084306412609045069848) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 140751649718314) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 8560145024297365651492) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 1417385) (lf 138550679928886) (lf 1417385) (lf 1417385)) (node (lf 62128917192721) (lf 1071944681372106760) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 8560226103384309628990) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114909770817673) (lf 10940039198) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161174) (lf 1144024268058640456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1630359) (lf 7674611223571009454092) (lf 1630359) (lf 1630359)) (lf 16980549813)) (node (node (lf 1269787) (lf 1135014321366990912) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 950367283044712462) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 1062939682751217700) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 105563719991326) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 17181597752) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 1153055656032239652) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552868493) (lf 3178869) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 8707610875103090622472) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943823) (lf 1153052360450097232) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981059645083369476) (lf 13423370312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 9371873836529263165504) (lf 417835) (lf 417835)) (node (lf 1777865) (lf 7674593210272011567118) (lf 1777865) (lf 1777865)) (lf 2023607)) (node (node (lf 105014166282383) (lf 83572547584016) (lf 105014166282383) (lf 105014166282383)) (node (lf 4899528711) (lf 116009886548010) (lf 4899528711) (lf 4899528711)) (node (lf 9445746397716005191840) (lf 936846589766008882) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141304358904001))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 15637749897) (lf 123156577386536) (lf 15637749897) (lf 15637749897)) (node (lf 100948774286038799349235726) (lf 1062965524495695952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1153025969620500522) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480971) (lf 3506559) (lf 10671480971) (lf 10671480971)) (node (lf 7852171315) (lf 138553498501216) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 1071931485487300616) (lf 64327135043605) (lf 64327135043605)) (lf 16175194345)) (node (node (lf 3691241495) (lf 878300893987373086) (lf 3691241495) (lf 3691241495)) (node (lf 8523341879) (lf 74773166489608) (lf 8523341879) (lf 8523341879)) (node (lf 1810587) (lf 855771900063236116) (lf 1810587) (lf 1810587)) (lf 135256306680024)) (node (node (lf 1008894837821472912) (lf 6715371526736136437776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135164195684672269221896) (lf 134155385176180) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990891) (lf 140750240350270) (lf 1990891) (lf 1990891)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 98966247473176) (lf 95119098552453) (lf 95119098552453)) (node (lf 7969930299079227113608) (lf 116009885696042) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 1153012775078117412) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 3473755) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564815) (lf 116560312827956) (lf 1564815) (lf 1564815)) (node (lf 62128917192783) (lf 8559955857719852957704) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 1062953972912341048) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9731956877) (lf 878294296514854936) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930803) (lf 9371954882630858309662) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 1153052355618258952) (lf 1777875) (lf 1777875)) (lf 68727329169461)) (node (node (lf 84122774184073) (lf 878307492667850806) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922720) (lf 1004407179904008204) (lf 140750441922720) (lf 140750441922720)) (node (lf 15101305037) (lf 1153035863748902932) (lf 15101305037) (lf 15101305037)) (lf 141304224719085))) (node (node (node (lf 872488965) (lf 3326245) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 954857689203769368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 950367285460631602) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 8560226089090658467876) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3195245) (lf 10403045515) (lf 10403045515)) (node (lf 1581225) (lf 113262583201856) (lf 1581225) (lf 1581225)) (node (lf 114912858316945) (lf 6272631650169745866760) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584176538450182222) (lf 1153051259730493502) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3422724115) (lf 1409059) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 1135023665873649748) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 7674701295563557027852) (lf 5973385289) (lf 5973385289)) (lf 139104664461525)) (node (node (lf 86871821664394) (lf 954873085252239432) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 950352989795991572) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 936839992696242214) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099733975230))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 123155906297886) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629957) (lf 1004417078864248894) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 1044926379994841126) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133602945179827) (lf 131955086458956) (lf 133602945179827) (lf 133602945179827)) (node (lf 8855446076609906966728) (lf 7231889363602151653384) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114718415)) (node (node (lf 99516071190661) (lf 13826023502) (lf 99516071190661) (lf 99516071190661)) (node (lf 1024065) (lf 8855446071655795523656) (lf 1024065) (lf 1024065)) (node (lf 1007709) (lf 882783596854050830) (lf 1007709) (lf 1007709)) (lf 17114783927)) (node (node (lf 8191210140627843072142) (lf 11543904272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 122608298491966) (lf 15503843527) (lf 15503843527)) (node (lf 876645) (lf 104464342564920) (lf 876645) (lf 876645)) (lf 17249050817))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 12081004596) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967755) (lf 1099008065611399276) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 8781587021274110623786) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124955783) (lf 10939924496) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204085) (lf 139654889193596) (lf 7852204085) (lf 7852204085)) (node (lf 134704470204565) (lf 7674701293364533772296) (lf 134704470204565) (lf 134704470204565)) (lf 16175177961)) (node (node (lf 12282175639) (lf 900827138461597726) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372703) (lf 950367282642059272) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826971) (lf 1098966279941685268) (lf 1826971) (lf 1826971)) (lf 8523849851)) (node (node (lf 1008911880453030032) (lf 6715425569931664982032) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912455614661) (lf 950352990869733412) (lf 114912455614661) (lf 114912455614661)) (node (lf 1597603) (lf 1044949473497514064) (lf 1597603) (lf 1597603)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 112160387203096) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443753096) (lf 950373881993625642) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 8781451909986754379812) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454313395251101828) (lf 3440993) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819193999) (lf 139650057355316) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 765699906710355976) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 1062957271447273528) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10805715087) (lf 878307490654584856) (lf 10805715087) (lf 10805715087)) (node (lf 65424767508519) (lf 7600878305864728363048) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777815) (lf 7010402336126691033100) (lf 1777815) (lf 1777815)) (lf 13724936101521842143284)) (node (node (lf 119307280490633) (lf 1008913531129298998) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 1098994316951322636) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 1153052356423565332) (lf 16980353229) (lf 16980353229)) (lf 1153060609606910172))) (node (node (node (lf 2483134469) (lf 3424553) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 7822320290746845429784) (lf 15503532199) (lf 15503532199)) (node (lf 59928820162573) (lf 116011630624824) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 1153035864822644772) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42332338626565) (lf 3162479) (lf 42332338626565) (lf 42332338626565)) (node (lf 1974465) (lf 138551351017536) (lf 1974465) (lf 1974465)) (node (lf 132506252353743) (lf 8560027915313891016712) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735783) (lf 8707800059272789360708) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 9298023803242437673012) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 855771899660582926) (lf 5973286937) (lf 5973286937)) (lf 9298262528114529304756)) (node (node (lf 10551960982613777399822) (lf 927853686511222860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840311429) (lf 950367283447365652) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 801734202898137130) (lf 123709890896033) (lf 123709890896033)) (lf 17249067261))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 10920940888539839889416) (lf 11544100904) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8117504253868195217548) (lf 140752455188542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 8560226090190170095654) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 3391869) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089971177462849698) (lf 131955220676686) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8855446076609906933904) (lf 7674647250169005228040) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129856946257)) (node (node (lf 810731505810817156) (lf 15033983072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 1004380791356112904) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 7674701296663068655630) (lf 1007691) (lf 1007691)) (lf 17249001705)) (node (node (lf 123705863954585) (lf 109960827043856) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 122609506451536) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 129753110380600) (lf 1892581) (lf 1892581)) (lf 17248952545))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218155) (lf 13691617356) (lf 15906218155) (lf 15906218155)) (node (lf 8191291231262545068174) (lf 630578718380752904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 855781789896474674) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 107213927612432) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 7527082316872943042590) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 8707745983091911983112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248952553)) (node (node (lf 12282224791) (lf 1080971123556745246) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117023) (lf 1044957718224109576) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 7674584206371291693076) (lf 2056395) (lf 2056395)) (lf 16980599027)) (node (node (lf 417827) (lf 7527172381168909221904) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 1044957720103157796) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 140751448309840) (lf 7852597349) (lf 7852597349)) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 131951596797976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99740291179273090748661770) (lf 1062965521945559082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944167) (lf 1044925280483213348) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 16040583335) (lf 113261912113206) (lf 16040583335) (lf 16040583335)) (node (lf 62127843418129) (lf 882793497022201864) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 140751447654456) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805715085) (lf 1008913529116033048) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 918833291573428276) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827015) (lf 855771899526365196) (lf 1827015) (lf 1827015)) (lf 139104664576213)) (node (node (lf 972865490711134356) (lf 918841539252813888) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 55531042054213) (lf 950352989393338382) (lf 55531042054213) (lf 55531042054213)) (node (lf 778271) (lf 90170691354660) (lf 778271) (lf 778271)) (lf 14093884496544902529118))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 92369580261406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 129756532932664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040680) (lf 1153049058962374692) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112709673787531) (lf 3457393) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174653609) (lf 116561655005256) (lf 16174653609) (lf 16174653609)) (node (lf 132505178579145) (lf 747672308692598792) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 8707908152260916215888) (lf 17114734831) (lf 17114734831))) (node (node (lf 46730922074131) (lf 13087719478) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638497305) (lf 9371810780636921724982) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 140748226936846) (lf 14564368537) (lf 14564368537)) (lf 8523800631)) (node (node (lf 88521357615247) (lf 1080987068958376032) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670170696942895236) (lf 116009483894820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345441441) (lf 1044928582776586282) (lf 141302345441441) (lf 141302345441441)) (lf 17249067249))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 15637749927) (lf 109962437656616) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 1071972722945146948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 8707908129171172032550) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431687) (lf 3383707) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 882780298319167496) (lf 1728707) (lf 1728707)) (lf 1657386792662171728)) (node (node (lf 954862087250813060) (lf 16913031292) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35738356211743) (lf 950352988990685192) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 738678309751390228) (lf 1827037) (lf 1827037)) (lf 17248887001)) (node (node (lf 123705863905425) (lf 123154966773776) (lf 123705863905425) (lf 123705863905425)) (node (lf 57730333745221) (lf 129757338665068) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 936853186835775550) (lf 1876131) (lf 1876131)) (lf 9482770506746634698944))) (node (node (node (lf 110510650499207) (lf 3375445) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 16107536496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 720654014831771656) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590604) (lf 1098976173398360114) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44531361882121) (lf 900827137522073616) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 8855256897381701435422) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 8781587002582412951560) (lf 729111) (lf 729111)) (lf 8255348851)) (node (node (lf 31337759285257) (lf 900827139132686376) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 140752454746120) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 1153012774004375572) (lf 1810525) (lf 1810525)) (lf 1144052860663513322)) (node (node (lf 1466531) (lf 8265060158517142978576) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 950352991003951142) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 140753461575790) (lf 7315693605) (lf 7315693605)) (lf 3260685))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 86871619387416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035209) (lf 140751649685542) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 7674593222366639472676) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001325701) (lf 3490135) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564839) (lf 109963242962996) (lf 1564839) (lf 1564839)) (node (lf 53331750412361) (lf 720657313366704136) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 882809985133166648) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225023080250834952) (lf 10939990040) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134152566751380) (lf 8265069173412979130398) (lf 134152566751380) (lf 134152566751380)) (node (lf 581655) (lf 9003056017858387312648) (lf 581655) (lf 581655)) (lf 16846315699)) (node (node (lf 10330573028832560988168) (lf 878301994975412276) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575585) (lf 950357387305697292) (lf 12953575585) (lf 12953575585)) (node (lf 8389369941) (lf 1098959680723943444) (lf 8389369941) (lf 8389369941)) (lf 141304224768245))) (node (node (node (lf 1597587) (lf 3227941) (lf 1597587) (lf 1597587)) (node (lf 10846928731713944436742) (lf 7822176175558769311768) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 140752455024682) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 1153025969217847332) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 1581229) (lf 139650191573046) (lf 1581229) (lf 1581229)) (node (lf 114912858317001) (lf 1098966279136378888) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574823) (lf 8707800055974254477374) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940553) (lf 13087522846) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 1144026467081896012) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023575) (lf 882782497342423052) (lf 2023575) (lf 2023575)) (lf 16443547861)) (node (node (lf 253979) (lf 1144021520621748288) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 140752454795278) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1098968479770247204) (lf 1843297) (lf 1843297)) (lf 141304358953199))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 109961766567966) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 17181696056) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 8560054953404329705510) (lf 16175145189) (lf 16175145189))) (node (node (lf 112711552835717) (lf 3195253) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 113263388508236) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 8781397851398063046664) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452495) (lf 1153055658985029712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516071190675) (lf 13691543628) (lf 99516071190675) (lf 99516071190675)) (node (lf 352283) (lf 7600977402648716738632) (lf 352283) (lf 352283)) (node (lf 14564270233) (lf 7674611224670521081870) (lf 14564270233) (lf 14564270233)) (lf 17114783987)) (node (node (lf 8191075032088930599054) (lf 7822104113566684741648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 122606956314666) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005126304) (lf 1071954578587369522) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358772929))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 140751650029648) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1153029268155433002) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412517) (lf 139653010145376) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 1098953083654176776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363537)) (node (node (lf 10268893331) (lf 819744752982736926) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 122604673761288) (lf 8523341855) (lf 8523341855)) (node (lf 1827027) (lf 882793497827508244) (lf 1827027) (lf 1827027)) (lf 140753999036632)) (node (node (lf 1008911880453079192) (lf 7822176171160722800656) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754491495030974873608) (lf 17181597856) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925315) (lf 936856485370658884) (lf 1925315) (lf 1925315)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 100065759117336) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560226109437932765320) (lf 122606955462698) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 8560054952304818077732) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 1958079) (lf 123157382692916) (lf 1958079) (lf 1958079)) (node (lf 53331750412305) (lf 1153002877594271752) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057627309) (lf 1071961172301299768) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 88520417992841) (lf 107213927677976) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339772796967) (lf 864785697729937448) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 1153055654153191432) (lf 1827033) (lf 1827033)) (lf 13724936101522781798452)) (node (node (lf 88520954929289) (lf 900827140072210486) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 950367282910494732) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 9003056024455457079316) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345131228))) (node (node (node (lf 1409359877) (lf 3162407) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1008900884732313624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710733) (lf 1062965522482430002) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 8707800041680603316260) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3244397) (lf 13624270987) (lf 13624270987)) (node (lf 1384593) (lf 116561118134336) (lf 1384593) (lf 1384593)) (node (lf 123709085573321) (lf 738665109437841416) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 1153052359242137662) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 1409187) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 7527136372163099492404) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 1153025967607234572) (lf 5973385241) (lf 5973385241)) (lf 139104664461493)) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 950357387842568212) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457348688) (lf 1044926383753330726) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881521099197104318))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 131951999451166) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 1044951124778221630) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145129) (lf 140748628885542) (lf 16175145129) (lf 16175145129))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 133602810945683) (lf 138552156323916) (lf 133602810945683) (lf 133602810945683)) (node (lf 8265082710607389065360) (lf 7674611221371986198536) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9372026984762366017742)) (node (node (lf 117108257235077) (lf 14228414548) (lf 117108257235077) (lf 117108257235077)) (node (lf 1024053) (lf 8855446073854818779212) (lf 1024053) (lf 1024053)) (node (lf 761883) (lf 936826793187803150) (lf 761883) (lf 761883)) (lf 16577781943)) (node (node (lf 8191210140077751713934) (lf 98965710602256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 116011631378500) (lf 13893165191) (lf 13893165191)) (node (lf 876647) (lf 107762877497400) (lf 876647) (lf 876647)) (lf 141304224686305))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 12215222326) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967751) (lf 140753327775852) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1153035865225297962) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 13087408144) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 6715371534432717832222) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 8560145008904202862600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419347153)) (node (node (lf 10671546515) (lf 918841536971112478) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117047) (lf 936823494854443016) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 140748226986004) (lf 1728715) (lf 1728715)) (lf 1024123)) (node (node (lf 303139) (lf 7084360451406527102992) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 950357388916310052) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 1062963872007028816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 113259898847256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1004417077522071594) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 9002812838871671652388) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3473761) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583339) (lf 105565330604086) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 801728703729385480) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 1044949469739221048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114909770817679) (lf 900827138058944536) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638307680295) (lf 9371765736944066543656) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 8781289767206029213708) (lf 1728711) (lf 1728711)) (lf 16980549875)) (node (node (lf 119307817394313) (lf 1135014320695902262) (lf 119307817394313) (lf 119307817394313)) (node (lf 1663171) (lf 140751649472524) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 1153055654958497812) (lf 794719) (lf 794719)) (lf 1139548161054703836))) (node (node (node (lf 4630618117) (lf 3162411) (lf 4630618117) (lf 4630618117)) (node (lf 127005875314855) (lf 7822347312344609701912) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625468997) (lf 116012436029496) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908841) (lf 8707908128071660404772) (lf 1908841) (lf 1908841))) (node (node (lf 1206973497100812292) (lf 3285391) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1974417) (lf 139650862661696) (lf 1974417) (lf 1974417)) (node (lf 123709085573265) (lf 8781388844198808289288) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192058063) (lf 1153035866970128452) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 9371810779537410097204) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 882793497424855054) (lf 15101272277) (lf 15101272277)) (lf 2023543)) (node (node (lf 10551960982613777367054) (lf 1144026468625399884) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 1062965520469164052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474209) (lf 93469226237994) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002353))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 98967321215016) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8707800064226900869260) (lf 950373883738456132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 8707800042780114944038) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 3416479) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 138552290541646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8855446076609772716176) (lf 8560090965708674318344) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129856913489)) (node (node (lf 954846693886673028) (lf 16107462768) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592311) (lf 116009215262728) (lf 4362592311) (lf 4362592311)) (node (lf 614427) (lf 1153025967741452302) (lf 614427) (lf 614427)) (lf 17248985321)) (node (node (lf 106113677910161) (lf 112159850332176) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259987013) (lf 127557510103144) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 130852622024760) (lf 1925349) (lf 1925349)) (lf 17248952513))) (node (node (node (lf 79791760605864921497911300) (lf 3440975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185293) (lf 13825835086) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 7010393326728413020168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630988) (lf 936846584397103154) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9346855575561) (lf 878300893047848976) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852171301) (lf 7084369466302363254814) (lf 7852171301) (lf 7852171301)) (node (lf 9003002017000365523092) (lf 1153029265873731592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175145169)) (node (node (lf 12282159239) (lf 1135014319085289502) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 1071972718918615048) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 8560027921910960783380) (lf 1663131) (lf 1663131)) (lf 16980599019)) (node (node (lf 1351843) (lf 7822320286348798918672) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 1071972720797663268) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 140753058922600) (lf 7047258149) (lf 7047258149)) (lf 3178765)))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 138548666662936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 1071972721200316458) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 1071946878650089508) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 116560447045686) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192777) (lf 936836692550746120) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 140753058463800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114909770817677) (lf 1080971123154092056) (lf 114909770817677) (lf 114909770817677)) (node (lf 135801968418983) (lf 1135006073687605300) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023647) (lf 936836692819181580) (lf 2023647) (lf 2023647)) (lf 139104664576181)) (node (node (lf 972861642219094152) (lf 954870336271843392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 1004396184921784334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 855774099891798052) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014))) (node (node (node (lf 9463472261) (lf 3326251) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 11544018974) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 130856849883192) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282128667113555558440) (lf 8781713118765142343716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174817449) (lf 123158724870216) (lf 16174817449) (lf 16174817449)) (node (lf 114912724066449) (lf 7010510420318724866056) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194319) (lf 9003056057440805912656) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074117) (lf 12886237248) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953443865) (lf 9298077847537477845046) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 7674584203072756809742) (lf 15101272265) (lf 15101272265)) (lf 2023667)) (node (node (lf 105014166282395) (lf 1144037463741677664) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172895966150788) (lf 122606553661476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345375905) (lf 140748898172970) (lf 141302345375905) (lf 141302345375905)) (lf 17249067233))) (node (node (node (lf 10134560903) (lf 3342661) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 112161460944936) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 1098994320709419076) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 8781695105466144456742) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671497359) (lf 3408255) (lf 10671497359) (lf 10671497359)) (node (lf 3825639475) (lf 138552693194836) (lf 3825639475) (lf 3825639475)) (node (lf 1990867) (lf 936823494652919816) (lf 1990867) (lf 1990867)) (lf 1657386792662138960)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1004396184519131144) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 765699907515662356) (lf 1810643) (lf 1810643)) (lf 1153056760913527000)) (node (node (lf 123708011454617) (lf 131951059927056) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259970569) (lf 130856044986478) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 1062953976402378814) (lf 1925351) (lf 1925351)) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 3391829) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400999) (lf 16912842876) (lf 1400999) (lf 1400999)) (node (lf 44535523156041) (lf 639585917635510280) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091627) (lf 140749434191922) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035389073414974177288) (lf 918841536031588368) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 9371765731446508404766) (lf 134702322573461) (lf 134702322573461)) (node (lf 680007) (lf 9002947931467330224136) (lf 680007) (lf 680007)) (lf 7852679219)) (node (node (lf 10330428896601853558792) (lf 1080971124227833896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1144019871287656606) (lf 950340894631034892) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321749) (lf 1153014973027663892) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 1351717) (lf 8855355968876922372112) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1004396186532397094) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 140753864228980) (lf 7852564549) (lf 7852564549)) (lf 3293453))))) (node (node (node (node (node (lf 155655) (lf 3490065) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 92369177608216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906121) (lf 140752454991910) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 8560036937906308562980) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 1368207) (lf 112162266251316) (lf 1368207) (lf 1368207)) (node (lf 62127843434569) (lf 666607515399782408) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 936853181466918968) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 79724190736521) (lf 13087473688) (lf 79724190736521) (lf 79724190736521)) (node (lf 134152566636692) (lf 9371873817837565493278) (lf 134152566636692) (lf 134152566636692)) (node (lf 974871) (lf 1153049057083326472) (lf 974871) (lf 974871)) (lf 9224480056519836713138)) (node (node (lf 10330573028832560971784) (lf 878307492533633076) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17248559295) (lf 116007872430092) (lf 17248559295) (lf 17248559295)) (node (lf 8389369933) (lf 140747420925972) (lf 8389369933) (lf 8389369933)) (lf 141304224768237))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 9297915701458217795608) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8634004080183119200394) (lf 116010422566962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 7674728330355460833316) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 1417361) (lf 109964048269376) (lf 1417361) (lf 1417361)) (node (lf 123709085573325) (lf 140748226887688) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 8781587032269226901566) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14027071633) (lf 11275624488) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220062870) (lf 1144027566593523790) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002143725928598) (lf 936825693676175372) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443547829)) (node (node (lf 10671579283) (lf 918844288233209928) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 116009215361044) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 140748495519780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358887615))) (node (node (node (lf 11074117765) (lf 3195197) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 112160789856286) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301325) (lf 950367286265937982) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 855775192826708006) (lf 15638241481) (lf 15638241481))) (node (node (lf 774698310208405636) (lf 3277173) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 116561923440716) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178546321) (lf 1153012773199069192) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 1153052362060709992) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235091) (lf 13691805772) (lf 117108257235091) (lf 117108257235091)) (node (lf 1007659) (lf 8265060189303468556360) (lf 1007659) (lf 1007659)) (node (lf 1777817) (lf 801718802756026382) (lf 1777817) (lf 1777817)) (lf 16577880247)) (node (node (lf 8191210140627843104918) (lf 86871082516496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 14161281080) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397715736690848) (lf 1098976176351641650) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249050865))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (node (lf 1342130965958639626) (lf 138549740404776) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929432590) (lf 1071984269629177960) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 8560226092389193351210) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 107212584542232) (lf 13892706443) (lf 13892706443)) (node (lf 3825639461) (lf 138554572243056) (lf 3825639461) (lf 3825639461)) (node (lf 102762089264516544363790356) (lf 140746615619592) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248952559)) (node (node (lf 10671562903) (lf 878301993499017246) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672799) (lf 950363984107126792) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 936836693356052500) (lf 1827019) (lf 1827019)) (lf 140753864818904)) (node (node (lf 1008911880453079184) (lf 810742500590780432) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485877768) (lf 17181696160) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 1062957274937262148) (lf 1925283) (lf 1925283)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 105563317338136) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262138234951729288) (lf 950363986388828202) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1153014974101405732) (lf 15906676901) (lf 15906676901))) (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1958031) (lf 131953475846196) (lf 1958031) (lf 1958031)) (node (lf 62127843434513) (lf 738678308946083848) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590605) (lf 1098982770468175928) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956873) (lf 878300893584719896) (lf 9731956873) (lf 9731956873)) (node (lf 34638441930791) (lf 918828893258481704) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777863) (lf 720654015100207116) (lf 1777863) (lf 1777863)) (lf 13724904574675183108148)) (node (node (lf 88520954912905) (lf 918841538581725238) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 950373879980359692) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1153049057888632852) (lf 14832804045) (lf 14832804045)) (lf 1153060609606975724))) (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 12282306727) (lf 7084360455804573614104) (lf 12282306727) (lf 12282306727)) (node (lf 59928820162629) (lf 1098994319501459506) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 8781587017975575740452) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974441) (lf 123158187999296) (lf 1974441) (lf 1974441)) (node (lf 132505178595529) (lf 7010501413119470108680) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 1153055657777070142) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 1409091) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 7822284277342989189172) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 8781587004781436207116) (lf 6510288969) (lf 6510288969)) (lf 139104664330421)) (node (node (lf 10551960965571011592206) (lf 1135017070347386952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 116008409301012) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 1071947981517602854) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445881518900173848766))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 138549069316126) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 1044957721847988286) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 8560145025396877279270) (lf 15638012073) (lf 15638012073))) (node (node (lf 17043571204107) (lf 3219847) (lf 17043571204107) (lf 17043571204107)) (node (lf 133602945163411) (lf 139651667968076) (lf 133602945163411) (lf 133602945163411)) (node (lf 8855378520966094717072) (lf 8560054936911655288840) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1974385)) (node (node (lf 117110136316053) (lf 14228676692) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140533) (lf 9371954907919625748556) (lf 8389140533) (lf 8389140533)) (node (lf 1007699) (lf 1044913185855307790) (lf 1007699) (lf 1007699)) (lf 17249001717)) (node (node (lf 88521357598865) (lf 100065222246416) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503777927) (lf 122608701145156) (lf 15503777927) (lf 15503777927)) (node (lf 942187) (lf 114359947362360) (lf 942187) (lf 942187)) (lf 141304224686273))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234469) (lf 12886310976) (lf 11611234469) (lf 11611234469)) (node (lf 131405666967695) (lf 140753461993582) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930667) (lf 1153051258388316202) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892837519) (lf 878288798419763216) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864357) (lf 7084306415907579953182) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 1153025967338799112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17248952557)) (node (node (lf 12282159251) (lf 954870333990141982) (lf 12282159251) (lf 12282159251)) (node (lf 12953575583) (lf 950373879711924232) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 6567779561946705330196) (lf 2056403) (lf 2056403)) (lf 1040507)) (node (node (lf 319523) (lf 9371765723749927010320) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 122606552809508) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 1071971071261786192) (lf 1876069) (lf 1876069)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 116558433779736) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302231115) (lf 1044951123436044330) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 1153019372147982372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399558) (lf 3490145) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040419471) (lf 109963377180726) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 87970057486344) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 1062963868517138488) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14026940559) (lf 918841536568459288) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 7822320299542938452008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023635) (lf 801728703997820940) (lf 2023635) (lf 2023635)) (lf 16443662549)) (node (node (lf 720660063086346376) (lf 1144021519950659638) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 122606285078542) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 747687708834709540) (lf 778319) (lf 778319)) (lf 1153060609204256988))) (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 8855392002071987912728) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 127557509644344) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454227497) (lf 8781695104366632828964) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953428137) (lf 112163608428616) (lf 12953428137) (lf 12953428137)) (node (lf 132505178595473) (lf 1153011673687425032) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 1153051260133146692) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 9298077846437966217268) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 936836692953399310) (lf 14564368585) (lf 14564368585)) (lf 8523800691)) (node (node (lf 86441664369572064459407374) (lf 1080980471888609364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7822338331541218279556) (lf 1098994317488193556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345441489) (lf 855777398426681386) (lf 141302345441489) (lf 141302345441489)) (lf 141304359002337))) (node (node (node (lf 2617319431) (lf 3195205) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 100066832859176) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 1044951125180874820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742763) (lf 8781587019075087368230) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431691) (lf 3506557) (lf 113809185431691) (lf 113809185431691)) (node (lf 1089970077883973778) (lf 139651802185806) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 1153019370268934152) (lf 696403) (lf 696403)) (lf 62129722695761)) (node (node (lf 954862087250813074) (lf 16107724912) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362592287) (lf 122606285029384) (lf 4362592287) (lf 4362592287)) (node (lf 1007643) (lf 8781587005880947834894) (lf 1007643) (lf 1007643)) (lf 17248985305)) (node (node (lf 123705863954577) (lf 113259361976336) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874309) (lf 127558315409512) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 134151156957240) (lf 1990885) (lf 1990885)) (lf 17248821441))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906218149) (lf 14228488276) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 7674476113383164837896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 1044932977064607794) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 44531361898509) (lf 878301992559493136) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852171285) (lf 7600878300367170224158) (lf 7852171285) (lf 7852171285)) (node (lf 729159) (lf 8560226073697495678984) (lf 729159) (lf 729159)) (lf 17248952529)) (node (node (lf 6715326495144419672198) (lf 1144021518340046878) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325175) (lf 1071979315988381704) (lf 17114325175) (lf 17114325175)) (node (lf 2056347) (lf 9002749779680795328532) (lf 2056347) (lf 2056347)) (lf 17114816755)) (node (node (lf 1368227) (lf 8265042144118633463824) (lf 1368227) (lf 1368227)) (node (lf 119311039013061) (lf 1071979317867429924) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852630117) (lf 1099008062188847212) (lf 7852630117) (lf 7852630117)) (lf 3195149)))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 139648178307096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 1071979318270083114) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1098968476816965668) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 16040583311) (lf 123157516910646) (lf 16040583311) (lf 16040583311)) (node (lf 53331750363153) (lf 1044923083607834632) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007367613317292) (lf 140753326932024) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14026940557) (lf 1135014318682636312) (lf 14026940557) (lf 14026940557)) (node (lf 855784546461073558) (lf 918834391085056054) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826967) (lf 7674584201973245181964) (lf 1826967) (lf 1826967)) (lf 16980549861)) (node (node (lf 972865490711134344) (lf 1008913531800387648) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 97926681115941660810297348) (lf 122605076414478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 936838893184614436) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102))) (node (node (node (lf 10000343173) (lf 3162419) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 98966650126366) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 134154579509304) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145191) (lf 1153051257985663012) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743109) (lf 3506545) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174620817) (lf 131954818023496) (lf 16174620817) (lf 16174620817)) (node (lf 132506252353741) (lf 7674593206973476683784) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 1153049061915164752) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 9371873831031705026614) (lf 516147) (lf 516147)) (node (lf 1843417) (lf 1153011674090078222) (lf 1843417) (lf 1843417)) (lf 2089207)) (node (node (lf 88521357582479) (lf 1135039060579942512) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 116009618112550) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191888) (lf 97867272749106) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 17249067201))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 15637749925) (lf 113260972589096) (lf 15637749925) (lf 15637749925)) (node (lf 61028331806735) (lf 140751649931332) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 1153049059096592422) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187621) (lf 139652204838996) (lf 3557187621) (lf 3557187621)) (node (lf 1728659) (lf 1044909887320424456) (lf 1728659) (lf 1728659)) (lf 1657386792527921232)) (node (node (lf 2080579607) (lf 878294296917508126) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 74772361183240) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 801728704534691860) (lf 1810635) (lf 1810635)) (lf 140753999134952)) (node (node (lf 123708011454609) (lf 138548129792016) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874249) (lf 130856850292846) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 1071961175657136190) (lf 1990887) (lf 1990887)) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 1564843) (lf 17047060606) (lf 1564843) (lf 1564843)) (node (lf 53331750412365) (lf 7010402333927667777544) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 1153025970157371442) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035389073414974177288) (lf 1008913528579162128) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 7600923336363444011038) (lf 134702322458773) (lf 134702322458773)) (node (lf 974931) (lf 1153035862943596552) (lf 974931) (lf 974931)) (lf 16846332147)) (node (node (lf 10330573011789929414664) (lf 112161730093132) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 116009215295500) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 801722101290909716) (lf 6510321741) (lf 6510321741)) (lf 8389615733)) (node (node (lf 10773132748219717271556) (lf 8855446040869469945872) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 119310502109321) (lf 122606687027238) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 6272640672762163413028) (lf 7852564517) (lf 7852564517)) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p30848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c3048f21043a00a40238c7701961bac67f8387058203cc13f828d199a33ec32c809d016a099c108c26d0fe9001e2168cdd061e33ac0f7861d048e001c3be878119f233fc30786ef0d32194c3308ccd0516320404f8f13105e1f7c41b8266800f3374123861d0be6029c64480070c7a0f4c108871311861f744168cdd0be6029c64482470c3a001c31e83d304221c4c46387e510b618ec1898311061e1c2410c83d5058e33c21eac391009e18541dc42c7814e32241e98211085a337412385f30e122dc45b68b6f071e0e5c01c83db07aa0e84284888111061fb43f4888f10ea237c163841319f210d42d38b2b19fe1f24594441391662274367861d0be607bc5b8860f0d36194c32d86610ba233ec66686fb1e261e74355841708c50d461458c808433029c6448429043233c41c78039074108660538b6f0722013c30a84130775084627084e319e2050e1c8804f0c2a0eea003c5f3014e322444f88a10fba1f7c416880b108e22ac46287130e1a138427185cf19e20e440278615077a10a4003867b19f1001e2278c7706a200c466e82470c3a07bc1998141000e08a2054ccbf03de029c64480a9047a097c67b85f30c3a050c27084e319e20e44027861507760f4c31e8211113d050e65f80a904be33dc30e85f3047a1c240538c8916de08646788391009e18540a1863d07a60eec1dc84138b1e14e4278414383de227c45087dd0fbe20b440584130002050a10cc0a904be33dc30e85f3047a07bc0538c8900720864367863b113e22843ee87df105a202c2098143800e050a10cc0a7191200e4054825f19ee1874216823d03de084410c42c78a7213ca10cc38f0be6215444f88c3074218ec38984290ce61df422d40a9814e32242168cdd1e4233c41c785fd0072138c0548cf70c3a091c10c87130efa0b1c41687dd10aa227c1d0863b08521b3c339845b8d3a33e2163ccdd048e18740f782268433091c30e81ef118608463ee882d044d02a62168f2119e217f40548cd303ea182410e821b001a011c63b8211019608641638ccd0efa027434f84291e51032e63b80cb19e10b1e2168f2119e2029c64484e30c1202a466981f5043608740238c77042200342fe81ef0432333404e8f2908521a6c329871304ce230c136c8cd10690866330826c842331dc67886eb019733e422a843714e502a60f780a7191210b466e812b0dfa0c34163883f0fba230c0548f2119e217f4271870e8153337418681ef0dfa029c644812b058e21043ef882f047a097c67b861d044d029e21681f50096029c67c860f043a088412f82db05f20bfc67b8cd319fa17cc065877d19fe1bbc34c866106863332053c04b085a07d41088c7701520b6c17c82ff19a633f43c085f7019608742ea8343199a029c13641f3850a33aa065c6fd03e62c3c66e40a9842231dc025842d03ea088410c86150cda0ab406380cb003a02a40ac858f08a1084622d8b1d199a012c2168cdd05b60be417f8cd319fa1e040f986fd0bee08447908b0f847a095c12f8cbf19ee0c3438688c30fba20b441f8413000e0b1a108ccd3016219b42168cdd03ea33c422a84370422087412b825f197e0c3458f8743064a144c3b14211885a3374304821119ee2c3c123827d197d2c76797845b8162012c2168cdd03ea088430a861319e233f421b8b1c88ab116c2af8454963b19b43c082eb163a2c6c2c9845a885b07d413b827504de33e463b8ccd1e4a3c5c6788615085a0a8c10f442d9e2e33c430a827719f209d463b826f199a3c94797834319a60bec67e85f719fa1e046448031013a195c5b88b6d16de0d1c1a2842d115f19ec05c87fd915e10e644687fc885b0e442148439085a0ee41de85590a6e221c27887ed0b22162444785ad15c53cbe17c8f2a9e2f09d463b826f199a027413b8cf90bf210dc78b8f2d9e523cae1a18cd29e5300d41c782f905f6322467e84e301720e84793c7f91192216278bc27518ee00d413b8cf9086e17e41c7826f199a3c9432b81f50546087c2eb861319fa1e0433d88ad0fc621641d0834309c6334c78b8c889e4b02740fa800f0052013c109804b19e232241c785f9086e02e43fc87e310b20e841a184e319a633f4791c70105ad3c860fa804f0c2a087278fc8ad1e3b23244124f1b8bf600dc1034f198e020b5c00782209e2f04c416b4f158b1214d42e0469d8d3a175434f4f1383e201641144f1191b6205a787c5091036232c4414f0d9d360e047544d7585ea0bdc6ba40ad815602b42bc4865917a2192785c59d0a7a13142e04f098b3a136429a85269e0f167429f87d30b853c162ce84a7083a11ca781c0c90b16079a774c59f1dd13c061fe83ed0a4d3bfe33286cc9dfb3b6c0e68efb8352009a209c61d04551036209850f08193be61c884eb0c220ef2332c6650cc615e277bc54503393bd62a2819e9de72244778c8d510f93bbe21284789ddb077452145018a0e14043ce4eeb8b3e0f1420e84a508e53ba61e284769dcf0f142ce84ad08e53b962ce84b90b1616fa771c41d08a13b8638282d69dbf151c0cf4edd8f3a068640f889911c5065e0d08513032d19de32b86769db705b40d381cc8cff19fc34785ec9db31a0434885ec9daf1654294857d0b553b560b181b09da7165425185310b5d3b4629885a6814b029405485789d9f04c416a4ecd83da080a765c0450191) (ReplayFast.packedGroup 6 0x3cca7bec84b07053d2e26c85911e95034e0b385a3039e07140cf819b01a63df27c2c041060d3e0e342867d1e513e063e388aa9eff164c3c94f7d828a3da27bdc85107053de626c8f4a9eef1dbc7bac3651dbb166476e4f7382a205240134f718b221e527b7c41d0af13d462ba8458864316542c0876b1ea10c7e18f8525064120c60af88309dbb3b740d847b98e961ee27acc53b03351ee62d087b91eb11e3e0d8878f07053db60448ef49ed71b443c14f69810601e40134f6789ae0e642724f658d823d8e3a287490bd9231e46383829ec3155c44f44f18a7613c27afc59d098614f42df4f5d85be366a428c85310a13d6e4708877917a21da7acc7710f553d5e03781849eab1cbc7a9c5910f213c962cd83671e493d463ce88b30b553d363e88f4c9e9f1edc7a6c58d0b853d2e0a784f085e30bc40bf45a78a5e12742d34f4981be3baa7a3c6270ca13d1624f8f4380de089a052c0a5004d3d063b987909e7f12dc23b4f3d8e861d8279dc58b097e16fa79cc50502fd3cde037817e9e4b1dac7928ed49e6b14bc24f85a89e6716442784f3181c23baa5b7c8db11b2228a44bc0dd03d5205e425884f11b6226440b889716de06c2797c5630aee1e523fbc4d90fed2206440815f113606c4410c85310413cb617a8e169087232c4214f2b9126204e46588129e531d0439e85ec9e4b068444f4f199096213c46d8899102e225c0d8854d0b551bf637e88d89e2f16841b981c70aee1eaa587cb0f102d3c563bc87770bd93be606f847299fb13642c784f099f713642784cf9874613b2678c163108d333626c84ec997f226444b42d182620b42640c15f108d31de2d0837b0d761eba04cc1710792149a04bc097001602625b8c5a106f61eaa416c58d0f211916322882c96df13ec2d54b6d8d821b1c2f64b2b8e321c9c2f64b1f8d761ea258ec54703352c6e1978316905f16644174b0f91b6223a417c5ab111e236c40b88d9105d2c362a388249083167442048d38352034c0e248318a5a135c418484590a62112463c8971132213a462c5430c961d92461c76b1dae227c459c88f1163236c46c48ab8b261a243c948a38b321cec1ae879c913f166439d83670f39220629885aa908314e42c488408fd716743f5487d878a104242dc8d511a5211e2cd8357034a06c2420c7d70b8520fe1f4883790fa2354430483589ae14a42748ef31dad20c62748181102321f446a8810905f06c4283879c8fd714fc3f5482d8e7e168431f85ed0ef21ab43d4482582d6066a332c4d90e4a19942f6481f8e2a1c7c2f648159132207a3f5c58d0f92170a3c7c8170dfb236c42546318b3a3c521dec72906a314e43b042038076080a176c58f074613ba14dc6310c5e149a14cc74b0f550a560fb86310df9089e113829199d602a419f8cd2844f1e3c0548cd3000e32c40f68227197e0a4414d8299199a33ec64085c91072232441282ec844f02a4669800719620b7c1138ccd000e0d4465842278152334c14a8cfb0c3e089c41688cd104602a4669800719620bb616f83bc815302a413f8ccd05da1fac0038cb1050a0a2c65f820119011fae054878f99ba001c658823f050a32fa149c5430a4d08960fd8703063a1e3c11d40a9815232741c48cfe815333ac1768341199a02a411e83bd104623344168224815333741498381000e32c4586823f068202a465f42ef8a8e1cfc3b14225844a3372176ccdd000e32c417682ef19121d9c67e429399ba001c65881ed05ce0a4c666827304e233e43f58c768ecf07ec40a429399ba001c65882e70ece32fc11f829306a308041a84767850a0a4a2e4c65910150ef60038cb103da0ef2100c05903da1d9c11485c90b9a08043f4880a8ecf07b4416882f119a233c41188370402172c40543bd84021d9c0ff85fb19fa0ef467c481582620bf4791480b813e099a3fbc58909e11fb62a1864f0ec51fae2fd8033040e208c466882d044b001c658827d04fe32fc675823f04490e861c7843707411fa613688228fcf0c4441147e5808a054a3f1c61d0c791f7e32b867a8fbb0f240134797813a02e23c7c01705b10ef63058007196200a401d8037006633c46448c77072213ac1de476783da17fc17a82008ebf1b3c34b47138a6e149a387c6050ca11c3678086508dfb019c11d46fb809a3be2355c75f0a221d9a34fc8c911451a6646787f6862b164c3c842979072086c7894293868233aa113c1ef044e08a418a805919d60a4c640422583de0c3c11382250c3e016467d82971901198646488ac8cbb0e441dec44f0779194e29b84f08c7706143f588148bfb15cc22b45cf8f1e15843cb445b87220ef2216c0670a4d104e310865087b722d446343138fce22c2188c8cd10590b1e0fa804f0c2a087a10dc7e31061086634b81f38cba197c2bc40a7803a0b5a003ccdd014e32241748006819720bc4678836800f001c0f98007068202a613e8ccc800f02a4675800719fa184c21681f5067e334c17d8f18815310b40548cf904fe33340658047009e31dc6788455013a17e421b8f2d1635032e0038cfd04fe3334309842d03ea088417d8f2a815332fc0038cfd19fe184c0f7842d19ba07d4377878b0d32194c32d866119f6333430f828b1902027c02c8267106e1f7c4178f13045a08f4186821b05f6334a003ccbf03de10b466e81f501520c3c675800719ee)) (q (ReplayFast.packedGroup 6 0x414600e8152906f0fa441b84e490eb206c43a88a6a07b0d9c81e889ea09f19b436d463f8c7e3f243c8504d82c20cbc0c2504b8842114a824c3c108c5411e02183b6a08b03bc239504386f60732820c53f0fa6171a81fc58d207523260ba88c8a07b238c40a81b4a07714fc3e485bea073038423a4ef39de6139281bc8b30b5540d62738ef1112216aa819c4e71de222442d4503182da009a817c76b0f3940b62ba8478a05719cc36d502986f63e1a813c53104cd35961cc8d64a04b18d43b150238c220ee2810c6a1203f1074238501d8782119a80dc76f06c23b7280cc55508c5405e2fa8ecca02b16a477984e8a02705b409b5011819a118a807c0a9000e0c0a806c74b0f55402e30383b8a01320440bf5007845e0c9a802c6730db1400e788888f04cd400620b84609fd7333467d815107713f9602683b89fb3150c327840f0a421d8a7e9c6a708c13cd6327840c8787026c1e18f349e7f181c1da4f3580121fe278dc7430ec53c661e284089dfb0cd47f24eed8e121e0a46dc03f008613ba46ac175119f018429348cd875e3332465c5890b7d23260b78026917b120433988b5887611840c3886c8ccb1c5c33248a78b2e3faa44ec53b1fb113b626c84ec9133151c7e9488d8b2a3c6240bc595102d222e2d18efc8c8b1eec32248358afa20d2444c59f1e7d221e2ca8f348407180410140998b460262405c1ef10150e862fc83a0814f007c053488583da3c6a2d7c1d31dd906ce2cd81b284cf16542d7422983de08a2116c1ef045907c60f88266873b0e3c1ce439f871e0e7a103c1ed040d118e2cb846289d3135c27444e589ae13922d6c5950b591e762cc879c836f166c0db41af8b3606ba0dac59b03691e7e2cc879e8f3716643cd47a38b321e8a234c59708d1119e2cb846688c3165c23044658b2e1192102c1ed040907fe0f681fe8fc322643f048079132201a433c89910cd002646480088fe323243f84857919e215a402c8bd1009142646585089067232c419486b91aa21aa437c8d510dd220e46d888290932124453485d909221723f9c88d0fe5203645a880c8ba323342e8441b919a106a2e8c89d0ba1156644585589107221c2ac486b91121562284c8830a111f864428508883721ac20d40098fc200227bac76f034a3dd2115c61d03de08aa2d3c5950b4d3ffe0b181b18b3606c27fec5310b5316542d44cf98a6e163c67c4ffb82ce071a3d0c5990f413e262c88f889f6b151c7da42d183f60b427a7c5a11e9d3d362ce8f4c844b18bc11245c983e21722791c1fb1e453bbe2cf8eee9dc307ec770422183ea088210fc1f5043d0ed61c883b487770e441dd470789ba1c1a09bc4df026d08760fa821c847707dc11d45c58b3a17122e1c59d0b8517062ce85c08b7f16742df44f589b213d2277c4d909dd13ce26c84f2884f0e5421343b787220eda1dcc391077111ce2cf84728b8f16742e343d187260f4223ac59f08e911c62cf847088ef167c23b44798b3e11e23d8c5a10f611ea62d087a88f5b16843d64cb1800e32c2669c0a919a50b5e0fd82d685b307ec16c42d583f60b52169c1fb05a53b3e0fd8ece9ff305ac76f41cb8b46072a0e2c5a30389071e2d181c68393168c0e447ab8b421eaa3d7c5a10f5d3e8e29e8fa29f0f1dc47c347b986da1ee2772c53d1dc93b6e2d18eda9fef010c0474ff58ef21ddc359864516561aaa7f9c17306ea07362d181cc9fe30f1c2934fef87320f8a7f6c4970ce63b027f5c1af0aaa118a7f4c3c5096210427f3c41708753f960b08ed18a6216540c28f2b1da13f8e20e84569fc318ec44d4fdf8a861f1c325875c9fbb00f404741238246025a7c4c4d90e563e2233ec67d1ec53f6e2cf83c50a4d3f660cd819f028e3da2469c5a311a53f5e1fa85269f4716742c584b90b8121662ce85430fa6130c2e346618cc22162431c6dd1f46218a79dc59d1e753f560b5819c9fa71cfc3b087650e3219122d5c5950b553f4620e858b094e11427e7c59b02be06c27e6c4851f493d4e3908f529f971bf41c14fc98eea1dcc2f64fc79196218a7e2cf2b02f93f0e2f6881f0e7a1d727e0c53303093e0e3918f829f7f1ed43b888aa9f2316347c84b1f8f6a1dc458f48d991b6166446c879c963f168458f4fbd8f8e1dc42d0873f163d3eee3a187230ec13ee63b7859906c61cec3ce482f905e3ede27d84f91db93ed63a187649f671c8c3554fb189be149a7d7c5a10d721ea429080e11e7d3be62d183c509623be27a5c53b1e950a662d1837905313eb60c3885e89cf135c2734fab8b4616342a081d30b8513b62768cf907521a6a7d4c59d0b8616fc26481e08f1f166c3c74fa78d423ba27d2c3c107cd3e8e46588b89f4304e4799c5391e653e7e19883829f3b151c3b04f9b83ea0c0a7ccc7650c4a149a7cbc7b31f2b1cfc3b043e187320f827c1c7c71f0532d61818cb5060922062cd88809e971cbc7a54f9382be0602278c4d90b2213c276ac59b06ce3b52662c251196d32d6025821c90ff03847734853913221fa404c853101121c66818cb5048633120c3c8db10e105f60c384fb02f93e463e68f5e9f1f22c445b4f8d90262132799c4d91e6533e626c8cf885db136417648bb917a22ea7c5c5130a4a1d8231fc7410c7e1d727c4c3a909d93e1e2d087b30e7e1eaa329c4d90b221cbc3294f838b9e3e0c3b04f338e42) (ReplayFast.packedGroup 6 0xe41298a2b14ee29c42be849d0b52223c44988331f8e204c5388a7714561b3c3e58743078603cc03781e306d605cc1938223045e08e452980970c7209546838f3906761944686872d14d50f0e3dc90a084a728ac50487cb14ee29c4536857d1dae12740b0888f112644247e3881300de19bc0bf904d14a604e453587230d560c1c31a82611e72343209dc13b14f104f63b5815f0b0a42340d283651032206c40a8edd10b63f1c40988e30a0605fc3cf83e307ce138c7b5413b807204f42898511145629bc504892d14ee29f45388931125624bc2be8ed7093a223c4488893113622547888ef110663f1c409880911761c2c535841b221629fc8468a2d147a01bc1b58327044608bc529863904a60fa479c810500660e64274813b0785442e3df836d0f561ebc19387790d4218b459586ab0c6a1b7220dced71136202444788b1093a2824536910901e6078c885841aa22303bc53a510b80de1efc1b987ab0aee07340668102a13f107422c506786e21b2c3d7413d94fa29dc5158a091dae2244778870b14d6226c404889310263f1c4478f11007229c424e857d125e24ac498892d14de442c3a1910f14fe42345168a3d00de0dac0b99067064e13a4272813d02760e641e1909ea21f1d0c3df859506da1d943d587af0e4e44363108f14a217282476b88911de21c2c535888f116212742be8931125a29bc536910901e619bc0f18a5308361efc39f859506e61d943d587270c863c52884ca6d1e22429c51651058f561ebc2ca8b298eca1de43bb86210c0a17b21e1c06f0c722ca41f3810307860412833c709204a3ce27cac1a5111e3c447ff40398a8629e453780391f2a28ac5048a771dae223c85084a31dae225445d88911de215f488284e9027e419c3918a6aa20b225445d870920cd42867888a7f14124234516509f845e294a84dc1a506ca1dbc41750678f961aac85085ce9f2b28ac53c8a091f2a29dc2be8ed711223bc4274813f14d61c8c2ca4f958e123e5a338c65b0bd900e601c8a768b2b1efc7ca403994fa282401c8a7881431074147847080731654050858514563b5c25188911136225477888091176419c84f84e509d200e41e987430eca193c84d8a530ce619c45948f270739427e3848f3ca0cf0e245374b2980da040c082809b0171230e068909f08c916562ca8a7890ab193c3b245958b2a02842c28a2b1dae128c4478891112622544588ef1102622ec536816110aa13947dc839714fe230c39f83350eca193c52948c3830a19bc0358a530c9e419a42ac7090d561e0484d45958b2a29e2337c06d1dfa29b22caca6f14da3b5c44788b10f7e106e7dc8a7e871f03440d740a19456282453c8b2914de28b40af8ed7112a22ec448885b1de2223c78885950b0a135c1e988c314da1d0c88287610eca1c2431a84e509d20e3c01c908d14fe0db43d587af0ed21a843c186730ce219bc0d2839d110606bc42a80a10dba122c20d510786da3c543d5510594de28b43df8a7f211b069484648c3945a0cd44618a530c9e29fc39f87bf0ec92ca653c8a6f0d9e0e24594869d1d3e440e3398a729653272c25e81131d363bac2458a74945b272c0ea8a3c945728b45158531165128b62968529145940260369008a20301b477e485d840e217441550ff80da160477e46c58d8a1afc2f650fd8c1a0ee287dc1a901ca071284cc6a70ed622c484c879f019a0d4c0e550f987a2149a87bc163203543d6068904881c706a407181c4a1e71cec28488dea15742ac0d750f18c220ed2877c7bd1f2943b60b5819ea1d70f1423850e99f921e32873ccbf0b591a1603e8169216d19f6342867ca1cb14940cd50e38aea115a326c64d1f65438602486110775437e06881b2a1bb0f0480050db97762efc1218bd4a1b3151c86bc64d0ec943562be852909220e6481950d381b6009a868c64d0d55433e1dd860d08ad43360e680e981c603a401348a78782229a865d07f0f29432685b85250ec93b8e2548ee2a18f1eec39f8764a18b08c403450c38f661dc4860c73f0f5142fe2878523033942f639d902ea17719242f650b9883a11e285bc547033942d630a845aa16737ac6d582431b3d42c6292819ea15f21dc44a50ad82ce067a855c50508c542a623f9000a14f0d84852c1a51ffd428e39e82d2a14319b484d509f8aaa06ba84ec3c509a1426e31a86dea13322c40c3876b0d4e1e6c28184668d831b1c360881ea12f180c32d869aa12b0de40e350938ae61e52848c87711c21e8241fc3990b0620fc273508f8d421e6a846c3651f9d422e02483b88fc316640b0873b0fc2238c3cd50898d7a11c243ac81310e9421e29281c6a10b05cc1ba81c6a1070f04068908310e9402680484e8a1073f1c1f34f3987d20f9c2718f388e17161409f870b09d142063908ccca0ff15cc22c4235846a1d34319507d8e960de43d84b718ee22dc283dc64f0c920ee280dc1a5203541e622185cea0ef016c04848a781a2229a83ac01702a541ce2708399208e3ada838c7ab0f520d4c35081b508ca41be43b881ca0db1dac81e506b9f9215e2834c76b0f35419e20790658a421d92831c043007a11527c2c03f1f09418620f85eca0bf0dd4803505da0b2416e33f8794a0b31d1c1658706a0af154c3cd4f618aae1e7276acf1111623d8476a50558f6e1dc4829c74b06ee1eaa465c5351195))) (q (q (ReplayFast.packedGroup 6 0x2f7c2e482a7054a0aa48e691b704f246d413b859d0b421f6c39182db10723c745c08be3177a17fc1c351d5a3aa0a9415391d8a3ab0a9415482a70a3a16842ce851f23aa0c9c19182cb047207dc8e691b70fb63b648da91db23dd47c61c08c44a39b2f9c15291cc8223167c2ce84050222134a8e9d1d3040d47be2d085a3134a0d944b451eb81a22e5a8eac5a10b4647548f5836323db0d8458151eba3aa16842d18af506ca2cea8f4c21b04591fa62e487e9040d479e32b81f0870f00cc1034385870a0e1c5f351e58a3a147c1934b7398a60e245e54b5996b209441258bf296b32dcc1268b58a3c700fc04951e196f6092c5fc51df85f61d8a87bc73b21ed078e07981e2a3bb0f4c26547e78fce2cfa8edc381179147668da8bcaa3af160484d51d586b216842d1835506ae2bf28e9d12f016947462d0859d0f161f6a8e7c57d213547362ce85a3054e079a8e0c0572381472e1be8285064947262ce85a30242079a8e3c09f03e146de2b485a10b3a156c8db87daa38b19640f851c381e6032259fc05923812c1e2cf85a10b462cfc583836315ed2cfe2cf85a106ca0d8459f51c18c3e08a28dfc6830bd946f605180f0a37706740f251b98afe426a725c7291c95094e2948252a36f1c8c3ca51b58b3a168c0f34b1381a22c4a0ffc03303fd46ce2a085c2a363151c3b251afa35e09341258ceca35f388c1288cae9d9b00cc76651ad87f60f528d5c09d03e146a68d48d7f05e638428d4c2e105be35c28b5c03d020e45aa5a2c497091612745a251a78cb61a5a8c4c05d03164622840c5390b2242028d2c6b5079611c2343c58f083a12a434383af08a141ae2c9906aa347100430380430775392e2a3814f19fa392c27951a18a5e12142d4519f825e02ac013519d8a5e459a8cdc52f04cd2c3e27b85050b522c3c0d8519989161a9c8cb879b09f2140c2d490af08c1465e47088e310ee32fc23084f70b5142463538fd30e7642428cac52f093a44728c9c6490ec5392e3a1816b1c0f1d8c0ce8cc18086181c20083b89967330470d8e07048a32ca660ce4b047e092c6604e4b99be09047255191917622528c7c5910b26116a8c6c60d0c22173a8c5cc9f1b5a09046d05189807e02528c3c30702620b628c2c18f011d460e1a18e62a02b14a480a51819012226a8bfc1d1038d442e294910aa2fb129c2df517b83ba3d328bcc01d02b145de0228158a2eb162429a85c2a2e711948b8c5490b5145be2bf85a8a2db15fc24b85a881cb03ac0728026a2d7028c06451698096013c27751678b0216a28b2c55308c1458629a8589199a458467d51639db21e4a8b0c04d02a508ce1198632a2bf3b6c8ae81cd111615d41e68472a2bb148c0b88473084a009a8adc47708ea148c2ba81cc85db14dc1765159808a01242774efba29a072c0e481711df5455e7b187ae81ab035406c80269ecb1eac7b287aca2ab14c42d551538ede44728a8c57308a13ffe09d8ffe81b70f3406d8472a29f2c3c7fe43218e760c828a6c1a702da071a809c1a720250c5e1718316a297164c8a4c6950f2522963f988a4a28f00f4064514588fe450e20b8464a2831a2c3c9513f8d4e1e82818c17120613f4e249841707823f4a843c7c5210d44f60b0815f148144ee06e81caa10f421c2e185110a263c5a843c5630ac20dcc84383730f5544e629e84c50b8d44de2f1869aa26b28b40db513386e21eba898c7790f6144be78e87f8a25b012c3098220906315f4418512b86c22c2a894c04d08b5449e2a585aaa24b1e8445985a889d3160c274512388060fc429351218c4a188c293506d8afa13a2796c60520d93a0e74182e31e593a0e7418e42a23f1cec88ed1130b5106060b0818089cf0e642734e8385be3a0a422c84511c9446e29e85c2a2330f746f45117894616b288ac81b08113b8e3448ee2a2272364447510b961e094a0adc5930d1211420abc15b001e055a884c0ef1dd542862a1864b081128a68538a289feb1cfc3d58ff50f5d420e29f8f3c9eef1cec7bb506d8c06173a81dc6030d55406e1b98f86a01310747b5c0ef08f13ce61588a6e945b41bc2334a2b8abe16fa3e7c7cf0e4620ce41985ce925f3b5c76a888e925712a423a48a780be3f72419c6eb0d55206e021845a8e170e542bc4039807229bc1598a7a8cdf1aec3d7441b80e2040a1e1c89b1012040a12ac7d51189094e2be85a8827b1ae4238413b961e3b5a01cca6f0072282453b813b0fa2163429681d9147a057c498892d03be272c29f903b08f604f453f825314da1d0c7dd87610eca29ac3848635027e0954538806f107e05fc539880f094e3c440c388a714e909562968ee50c9e29cc52985832011094e0af873b203504f63b8873f0f523e5c3b287930e3e1c543108670827729bc01c8a0914ee076451e81df139604ec5368a7d0b0a1f5c29f87430ec21d94384863504a604f453842538a5a057c250806f106e0e64539858b0b7e129c8418a74827b29f4367864f1dca294c34e8a7300da126c3398ec1080a342209dca6f14fa1614504852d147a057c4e5813b14e212840378253027a29fa129c53f0fae1cfc87787650e1218d4853883710360e647e38a7307ce162c1e085bf094e29d209dc7d714fa28f44e586cf1dca1a74539849b0ce63b042568a7501a204ec8368a7e82770dc41b08eaa807329e45048a6f0276) (ReplayFast.packedGroup 6 0x181c22d4c4f9cda0d0c7404c4b89ae160c435494d929a253c0134c41927624dc0134c3d8d7a43aa61cc3770e9605ac8034c31860e0c0438082d892cf039c777496592ca259c0134c258a7a12b42e04c1f86b20d545524c1982e60dd40e54c15896a1704287851308e615d40e244e78b06139a57ec35506b22bf2606c163207920fe295883e91331eec44c4c07807e4612601c57d202919363e3864c979f16845e747f38c221fca157c76b1145096612c82ae9803162c8be4bff82ce45fa5fec53f21dd080e0b9909483db07b410143a1806a0e825fcc5290afa40ca453c535114d2fde2a0917a97e707648434bf185fe44b25f7c5371f112fa635391650f3d2f8e3b5835f105d2f7e2d3849d112a22ec36f4bdb83ba45d2389c4d90e252f5e03083ef07a122d620b88b4917b105c2c388bc91a7073c0b3819f11a63da25e7c4db0726151c5e5c73f0a4d2f263b79198978b0dc47c34bc18f962ef639185ce974b237442d8782974314d42c48ccc97130e541c984b501c211ca438cb8910e209241278e08973f1cfc3df91b0973b1dec2bc4b998a8e16525cbc18b0a4d2e2e12e821c9713340c72e82411c6d2dee1b28b778f3a2dce28381b096bb01b47684b598b42136c1c98b078e962c1a4d9c36521bd26a6254815a934f11ec5a0815b134e11fc24889a8934f26cc24289a682b70e441ca815a96a30e441c980890a8a102a5a0c39107264282594c5471f752c8612f8cb4962b097c5ac4b138a7213ba585c54709b60e4c584c743160f05ac2934b05827e253a57dd10b03612be639185471f2d2bde57b82dd05be387257bce1305ce39e2576c9b513620e644dc4a018f7643024f7c49b2055278e2578f18914f162427747f389d60eea35bc6432175198e31086630bd91ac629f87bd0e7e43bc3d78b290f5519764598fb88a1b0afc3b143878a96155c4404385904223943cf430f8092183432e42018d6e1ac42f6411182220e142864111870e01545378b7300aa0e1c537834102220d941a9830f23ca0acc15583870b3e168c100828314022bb457b8afb0d4e300c4f18c3c82231fcc1a08111061f09f4100cbc507123092088c2ab05620d4c2d091e5114e2c1c4f7848d15f204441c4820082230acc15585a1050230546068bfd061e2c54122824716ba044460c49ef86c227ba57cd1eb05022f12453c35323ca16842d18a0115f908061c388a70401278e122823f048e2ddc5fb82bf18cd08062cf8ba5180e31141008b1313c50806122823f048e0802500c8a707122f241878bc0914f31141878c068fe70d0415883530b3e16842ce85a30fe62c2c500912b16a22d0406891e5050e09f45ce47f385660d4c2cf859d0b460d945848b0506c61a9c57c91e5051209f460f450d870e0154537431984fa18ca160c66b0bd90abe08c88a6855b22341c1420197f22dec15f8c6880ab168c2d0837f16420df416d859d00aa08f4117850d05160ab415782c117ce46dc3ed831904be2e5c5e08bc504022ef2286c27f164101561c3805514a50c6628e850d0f161d8a02ac37f1642147428687f3050a01548ef8b8a80ab2c841bf8b890fe60d4c02a838716b20c625c5cb8b17322fcc11f8c009733091c1268be897172ffc61c824317dd2c865908b8980aa0dfc2ce85a30236079a5acc60916a7011c10e43198b42168c5e58bbd17920df411f83191781015602a8b8916a62e5c1458bca96a70dfc8da8b8900aa0e1c089812117422e7c5a98b5917b62e625c4c05506fe476c8da811307022e7a5b4c03323a50b061bf91b480ab0b0402a837f16d20e1c5eb91b496b346d40908b5905f21fca5b4c37f070e08f48da812116b22da40fa82ff05f232d43048c4516f609446344b69a3c231125b2c1a51f9d0afe30482be80ab01541604b598b3a147c2d1850d23750afe13080410439015602a80cd06fe0afc3f991b5024e04842ce85a303ca07ec2b4851b0a3a147c2ad850d033a0bf4098814b0f2a1bbc3b1828500d2180c2b585670a36143413f82ad015e009c2f083910816194215fc37f0b42167415f87da8fe714742d0851f0b46472a15fc37f056a46d202ac05517160e045c4405586fe46d402a91f118a50156093812101e60b6c15f81fd00662f3c5b28c4b18622da46278b5900aa0f7c0ff80750fe620a25b2c38707022d9461c824f17ad2f3e04d8755179d2f6e1258bd7855a294a5e7c03301e60b6c5e785ff23a52f3e628838118810afe093812106fe0e1c2b3851b0a3a156c28682bf0dde47443b18603179e097c790840b08a619442ee869a979f2fc41c08bee857f04841c391b717020afc3798a53179e2d645f74bcf8b3a147c2d1850d05fe46ea5c0c5690ab61e545c042c185820e1c5e483811796167c2d082b5051a2f7c53f8a750d4e29ea5c0c51d0b42167428687db0de61d8a5abc5a10b3a1bdc3ed42c185822f7c1468b21a3b62f2a160cb8106fe0e1c5f18b571e420b045f38bcf1702159c28d855b0a1a1bcc37786f717ae10245ed845917a60f5c21b8b2096af09745ab80f513952f8e1c382db177a2f8c5e291cd047a07fc4118311167e09f45e051cd86fe294c160827d1782090c5f386f317ad2f8e5de803306fe0e1c16d85c910723c740ff8207047a17d42fd8bd717b61bac1604387854e0a948da91d505162e5c15382a5236a4754146827f178a)) (q (ReplayFast.packedGroup 6 0x4a6e2c085aca5331234837d019111e41ba801c6b70ec9233639285391199340e8018b64810302046814c1583ae3052836c52920d9497e294925e8cbf10fc32f44e78a56139a839c3d320e52f8e2c08be2a2bb05b48ae4ff58f763fd241bc52b106d441e3a59106a52f199467c47c38e7e1f0a5aec33b16b926ce1b281a501a212344d951718c821d724d9c9b3161e45c294ac5030f454a4e20f866aa5231c8467c52718a7249c2947c2fb0e021cca946c63902060f9c066908f877e140c8478478a4e31f2c3908f3ca0cb143c8324b7b834a22c4788876f16f53a961af86a70f413a8e7538ea50da23a8a827c1010162413a8bec16324e141be068848d250a099c2a6854909ee06cc837917ca51713ec43c50718a9a16b243cc0d110f211923d4c7ab06a6034424687a909f613dc838855522694a260d981b50aae1402943c49f23354a1624685ad2032223a941c641078e1022940c6c908f149fe09f8c0296e71aec50048d991b2212a3d0cf1111621e7c3d0855716e522361af884b109e22344588cbf224e140293ec7410ec92c5e03886391a0d27964f2806f162d49ee175878285e30bc40c252798f42140c5f44bdf87ba2f7a7ecc06b1fb149de775828f24ad49d620e90eea4df01b49375273894644028aaccbf102a45542a68fcea4e31cec76e4cfd8a7233f2873d0e711c53bf60398efca4df0cd40c25019830e3c4406881b50366141480c526d8a624842677c0f519dd45160669144a4d71084057470b89b61c2a934c4a304cd40560fd9014a4cf03842559265883a11d2931c6950f29498622a845709d6424a92fc57d09c9382626f84dd05b108c61188e08925710744954f6f8b3e3dba92ec3b109dd30f620e8c3ca4b71e0476050df81ce437a450c52100d1215e42b88a091870344461504f883a129492b84570d42413a461c8c30a0a119a92cc07107cd495e20e84a521d545ce0378102a2e320747888877111e45c423147a98f521eac350835322e606cc2a685550b5242bc23252558e960db43d75253882e42ae06890aa835f03440d79173903a3c4443b888f22e504f620e84a9027922261e58888906304fc4184cf799ee38ac1208e52a4a31dc47b4524f846e3822052c51902d20292926c3cb0a4d42c628890b0a4971a9c55552498022008c0a94fa789623e9a27accfb09ea14dc1ea4faf8c1a116a3dac7b50ee23eba923c04b02b11fce02687f2a48b0d245475243909e32fc8cd5241893a099a91fc50f08e548f60b5837ca04713bc8118cfaa44b164c0618695244948ee6538da7048236c291cc16306b606d291bc545029a014291ac3491509036639787f680f701ec0ba80d89ee31cbc7b8486590ca2252919c5610f5548c6306860b199921e643c8821035d48be1b08880a45b12f41d1845291031604440522ba1ee2a8a914cadd15820e6456650cfa19e114a3c7c35b02c61e3a913c5d9004d489620e84ab08ad488e2fa8206a44306944d9521f9412082450351f98c02081a8acc43b23f21e0a028c3ab11b645648b48050a1bb11f486e521d96da3da290dc22f0e960ddc1935219874614dc3ee807b0815485e25385c0a42b15042e05213833e066c193823723c548462c085aa88db11b4293520f8d963da2241c3c1090548363a68ff08907034420b8482a4171374904c7470a4d481e30683b4a40b023477b52038e5a1c742f6520189260f828ffc53d095a16fa241c1b520de120c23150f5892a105c87a47f78a6a1fda8a0c53d078a12b420547dd87261f7288ac7cd228121f640081028fdf12b41e2853d222a21f234cc6990fdd47f642683829ed31d2c1bb87b08cdf1d2c1bb866e8f831f0433744fd8b36105c06884831ed206bc27e91fb90d620628fcc3970e122e828fbc39708752c7e20b8c4a8cfb1dc43da867d163d47d639586910f2947ce2588ee8a3e3011c88551ef85e6387a8f2c56d08f1478614d823aa2ff174c8bf4b9d8bd217941ca8b9c8dcb11e43728472a3bf05ac19351db864e0c7c3a382d6938b289403889c4a16b013c85a51d980de329a8ead18d0769474e025821ea3a3083c18351cd84120c1a8c3d1870605472e09882d6a3771d343a38ed8a36f2fc41ea8ba0a3330fec46d83b8a26f175c89b500b87f2402a8c2c1310645197e306865f0d2d45fe2ee8696a2fb0344231500d80b6023a3e2c7c506da40326b4cd691ba52d4e309827516a535a66b4817b194145ee18f832702de0b5a8b2c6110092116a898c5d70bc61a5a896c49b1bd944ae23f916ea1a7035c869510b8c26087a877c3cd08f143960c283df1b9d437e0768026a18b15d423950bb8afe16aa3e1c7c306e219ba33ec67d0f2530f62578c3ca13b103c84e840ca14306bc84ac0cd08f1421e30691289de712441cc8ef30b5140f623a8479078a1352819c60b2057469c8988696a02b07d418049f9892227e2276c53709d9401e1b291529f13057c7ba487d8a7a12b443e4dcb9b9616f47434f69882e03440d7906f08c53c660d283570f1d3a7e6e98e9f0b7a3a5a768cdcb068236d273cc39309b6149a633c289050a1ec206cc0d9046e319a72ec27f04fa0c9a71bc50b0a32066209bc165026d387628585190335384e28890e49c1305a40344d038792431265ac1fb03ee0c92634c51709ba0b5c1924c67879201a257ec35715f9314e208840b18a3) (ReplayFast.packedGroup 6 0x1d74370858d0a7e1e3484b875c964f110c87e43ab83b613220f9c4d921021c8479983ab0b9e230c0f984ec964b4cf45354b2382c249ba31fd0810e4216448c6863e8e17008401281ab0e1520de24c91009023160c41b41839022060a4f4c1d50405120e4f48b23164a120c593533d827e29da99dc1f30f194ce6222900a845b01641164f478a76333212dc25b1e8d422e1e984452115379e2718de6971701045c55337808643f2452c5210eb901de31e88a500ed4cd61e98090a66703a444553319e4213ca3d0c35f0f41155641088e5103a21dc06886a70aa94cbe46e88190ede1404423532d8a861d0c42a532b86be1e847be53298a0e13e40c2531da63a139a83ec2030aee41f2993c0dd18314c9681885268e1f1d0c2a38fb50e1e1d82991c76f0f3d490e9218382a6431dcc82c531f8e462ff298ec87b030e437298dc1df261d496e92d8ec48b2b14e439485949f1b3e340be53198d42456a028c15100a14c5e29c8ccca62b1ca467e509d8c9e4272989c58b094e114a988c53f03b21f5c2e347ed8e7e1fb2987c7d70a7e170a874c5410b1a16fc39090811e6605347ce86ab0e82402c303844321d14c360ed87eaa61704e485b40d38a8e034a41fc6ab1f3a18d441f53098e821cf476c4085810a067273dc7291cf54c1e8908650820304042d6522d86e2151c88246c18d82430a8fec81323f922060d28880a433150c7ed4f7382ca2c7205dd2330aea158c25e82ed245a412c09788c3017648647b952338aea158c25e83a70182114a865c5930d2a432a8e9c5430821071e0b381c69e27184c8e94cf785f20b4230fc73f24664a9218fc1fb03ee0c7a002c61f0cb200122e6c31104da3c4c2e6880a83fb07f4702824919ed07f60fe824f19ed4c162c783a308a14c0e29f85c6a6030dec07787b10ae615dc23c852303994bfe0b2814516394bf65e789a4907f384c858813900d620fa7e2cfc50b554bee39785910fa203644658ba10b9e1e440a8860d08861dd41dc8f5f0d354be689780b8a5ef137416b521382d6484a97ac16703893c9e79380b8960f168458352f382d2233a052c16501494bc631191211e024bbe29c83ba852719443a18292a5db14e42c892d6a3df06a40e2485d807621741ce48d391a60bdc8f74e1185ea3842975c2e31c2920de24a8399106d1abe35790eaa26b0f0424480d12269215e8d8860517310e7e01685f307ba138c1cf88570c793ace7598e2d0bf2389a759c6010bf63aca4f7c6a7091e1dac4f788b725d3061c45890010a061e6a973c74306454b960b58322a42f162c90b52e3892e16b2288c17306d207445ff81cb233e0a1c2888326a5674acc0e551058f7e4412970c09719193e0e2a38f82a5bf1a2c96ec7c7177935c62539264838f074c2a081c71ae14b6e39f8b708c8b19143bb8a00838f467c0e3488d86ee3e1a40bc84b111a205c4588f6189f23d8296cc52f093a1b7c45f8cbf24814b5e3c886ab0ec2188c7e452d582d201fc77a52d38dfa3ee27dbcfb725a32dec44752cf8a32142c0ce502391b6408a6b5c727207528ce05e80c5004d225e0b981c7112e073214bc297101527d639f87ae8583136c26e856d0ade0b024f2c9e51ac20bac6b549e585d20bdc6eb49c5938a2794039806d13e927164e28a32a38f195c8e352cd87f20ed2965c5410b8d4b2619f83431b6d4b1e3138065852a08ec03285268fcf3c7c10342058fce0812962c479099d005600a800d01253ab611f8204800b08a400281f09d4f3a9c6ef85bd1d594b0e0b98557258315dc0e641818666060295fc4c5257b14f42df4f578a663d5a3eec5450fba009c03f840a8fb31f642e352bb8ede0d643cf41a7834e071291bc0ef03d630628ccc1dd2365154625a8550a09702242a2858f07460bb425e92370816051c3ee80bb2095385e0cb91990c61050609581409b0336046bc82e11c2d360617982df1b013b3e17e8ecea573150c29f84d4a56f108c23c52b58d4e45ca8c0c57d0afe2b1a080d18102013c5e0e881670f7e1cfc78b52b38a8e467e0cf819b00b600fc8cf522783ea489c10f52b180824abe304821ea55b137c26c8158a5571c0416951d385fe474a7bcc4fb0a0a0f9a73dc53b1ef1014629b80509c3f077401c4e159c3e38541738e7a9c3f0b7416f8e1ea55303446ab52a797a22f4c2bc528b8a0e23628b9c1871162155287cc36d0e961efc29c9104a0e31ae43b88a00a0af00c405a504f853643e27adc7710b1a1edc3c84f0f830e3c448554eeb9dd603348274d858afe12642d64461916e22fc0c38cbf0b5a099c2a484f708c130562c887710f19230e0978152902b127c8b945578e961ec22aac46708ca140c82b455181be30540eb855f0ac611cc29181c48a9f1af493345098a9e1e7446f88e30a1220542a881b68a9f155c2a78f0f036d11a624688c3111e41c494541b5836a06cc28285070aaa155c2348f5b0f4535c60b381d30395234e6c282f51ae11326264904081a7034c0d388d2a54b14fc3de85c2a54706941ab81b2a5130d7c94452a18ee21ecc36590c0a143057429190a0a4eb03b493a525782d61d0c65a429f9dd6495c14e829f064d419e3df873f20cd487678a921ca53f191c3208f149f6f06943b78fb704cd4a264588f1125112d0e1b2835716854a763e388c49187061c78888c2a51716b413385492515)))) (q (q (q (ReplayFast.packedGroup 6 0x4c744cb89910ede0d648898ed6a63b0e448408013004a008400d894d1dae223c4588fb912b92d060b38bce934f252c242847b134e2d044d750e9872226dc84089be9eb31cfc8748f58a357130c5a045c5a35617144a54f3b8a7e1f4c79d5119a23237d2879c16121e63ee2916c76f0d4e1e7a8dbc9bd13723ffc4cb50f581a20df46aa45c58b8a320441088e506ae25743b78f890f3e1cd4353895706960d2449a895b25f61c8c3e391b70a7e1d822e2c013004a008400d834b124a256c97d895d06b24c74471922d0a7e1fac74181d7188223b419985c51efa24d487a8956a63b004c0bc8025072242040aa876f0042006c3cf8fb90d4e31044ab83750f8e3a846c48b0509c624d43918eaea56326f44cb81731f5146ae8d5892506920d2c95891b725f70e4400980250042006c4a6908112b546de6408f11111e46da958c73f0b4205e429f87bd221a256c7dd8934a51f06947ff526f89a6089a91cc3791f0d48b665f91b79dae254a63bc73f18ed46ae1a591aa98ef1eec63b51aba052256a87ad2df126143a67c381c10fd53f361c88013004a229c5d0872902a53ea63a18f58992b14fc64a44bf8a721d0c73c415b897e056a7c8c7291f2113be29d84ee9f2314ec9374f598b3a14fc73c4f4f86d605cc973426184c24ac279cc7bf06e60e2a33ec0250bd20b642f587231782461c13b867c83ab07549934ef980e6321a741c743192b168c0b98e78982b15bc2b48526964f14bc7e64b218b22333258cc58b0b7d279e55388bd87820e6445e49818c264a3a4bfc26f1715231632b91aa830714ac0c184e690eb324c1a18c94908b053c7ac463f8c7e0e4484047d1a42213e4817463f8a7218fa33ec7cb0e462f043558d6b1641194e2c98f6e8aa729fc79c865306ba154a329c67d03e629f453c932714da3ee446f88e3102632fc3e88a090a62171476b8181248229ac53b81390ca629c23e8c92d12620d240698a6a8f9b1a9c97446e186c6171233ec2b514f5171639d88451f71154e9938a6c890707142ba8ef883e729f40f9848309cb075c3f5448394fa07cc27284828a3b058499e44e58fd61f2481f81d903a629bc2728f91095a282419989cb14f629d47be92db14fd13963f581d3141205843f581d914de272c538933d06a60d747c38a7e8907147453641f38a3a29f497d8a3d09062fdc0ef88c509ca07cc58c44e597ee077c46284e513ce07ce33e81f289cb2fdc2c681df0fa2171446284e50aa519f63e88bf706fe00e429a8f3b1f22077c4628f4f0e420b448db8e828aa7282453d8a6b065e3e442598a7110ea29d2272c6cf03e7077c5fb88c50b1a1f442e2837f007216747a790810e4201340f98b270b9d120e51e92fb0a3a29f453786e101e6078453684830f9215042c685bf08f60d6c498892d21d229dc2a98a75095a30045388a7309ca3b549508a7e89cb160c1cc852b125a24c4425887b0706139c272832b02721c2453583070b9e183c96b455386b6155480c8a7f10962be41c1832b14d5120e3e4854109063cec53d44838a8216342df8a6f14f63e442598a7508f6117407984cf14e2034491c882111ca207443b845d06b6058c07983c121ea118c4bf89810aa6228c33e84828dc34bec3708a0903b6272a370ca7d0a3a4bec51e8a6f02f207843e68a6d182a29dc3e4835b0b1a4afc538903f098212d45398a75212229fc3b890c30e7e1a84370931d0e4648b260acc1521ee29fa60ac53514de1edc60a933e8f9b29ec0bc8a7d0b1a1f347d4533d80de14cc19991fda3fa06127bec35d1e163df27d4c53f1f514bee3f58a7c8a3b29f49a092fb14de147419c8a6b1b0f1f2429f8fba964b235446d808e8a3b1f249a0933d0a7e3eec28e8b2502ae361a97dc7eb06fe4cf49388038918b078497d88c4a6834cf450445c58b8a232c46253218e3a4c8299fc34914d54cf65fb8a6f06921f245948a6aa6771f247d552798aea114258dc36d0e961efc88087aa908b21140b082c5163549be0a784f2a25b053c98a466f8f7619ba86bc53f0fa6435a2aac48f0aa9446e39487f69e1722c40c386a7091e49e2612c34b14f921fe3de8df88aab0d7c0dac6a70aaa03440da48598fae49ba2d8ca7110b23e8c2d8911b184a3c2c3f58a7314ea272c53e89ef0f7a29fa2d8c8590d9e3e8c2c6869d0abe29f453986731bf216c489689cb1bda120443f8a7490b3216453d5311a6224c3c2c584ce8fb312cc3ec529f8d4e19cc764504f83ae13227afc1730e86417a7abc339027e3e4a7a7c7eb1e6623160f0837f0071206e29f8f5f0986192c46285890d56148440d4f378a663cda43ac0d109120f040af88751ead30562c685bf1e9e1cbc60a8f4b01b2054466681e10886131487e481b8812474c308881a885b10b4827526f83ba0dc430f524991961fdc5d08607009a402c1fc84bf0ca12046038863510213b8e2c98ee29d9f1c0476751378ac219aa6d6cdad049a365a84ac4232129230e19c8d608a3b164426c90810e423ccc35583510722181c02692490a3a1d0439e88c30bda3f2499d4b2196420c0a18ac773062a44da7aecf5d1b7d3b2e0518ecaa45b138459250978c0a425a60ac72f1829443600d802502ee39e2880c73f0a864a7c3b250978e7e27d488687aa8c8b1cfc32291b09f831cfc9164a2980e63f023c6cc8114511b862c6853f0f1a) (ReplayFast.packedGroup 6 0x56c1c683ab127e0e44840870b004a17a416b8935091a14c44d98013004a008400d8b0524fe2494178815d02c231041b792e685e31c247fe8893102614c41c88b5d1e6e0bc44948fd912851c2e00980250042006c4a6467589b60e4c2f085d91f160a4c35545c5871a24fa234c38d08d224fa27ec88f225511a615888ec87370e6c2e28469054a23ca234c5c508d2056c27e894b12a63c5c33a895c88d3056c1d584fd0736252c23487a309fa11a4385815b07360eac4a588ed214e20844728fb9250a26f23d1c97111de25dc24685d088d31714152839b02b6252c3d186a1130623cc23489608f47171439f87bf22651ce670a8e1105d63852385c36106c625da2e2c38d1296056c27e839b11f217144b4816725fa267c33ac48d075617468738fb88b8b267c246836120dd13f61cd854702b60e344a58021003613f447c898b16163a0c4b480f103ce47aa27ec2b30736151c0ad894b09b60e4c27e89bb11fe264c2478b071d0617144de897106a606d227ec39b0a8e252c00980250042006c27e85c5154223dc24785d112ca3c5c0e88167215a072c4cb806b019a1a9c8b9887c8ba341bc23483650d42265c3df89f48b8b17a4012816b16161d0c191811105ad13f61a9894b00260094010801b06d22a8447b848f20de0dbc4b243ab92a616042e8439b871a0ac449f41df851a1eaa0adc38d127e056c3eb91990ac6162c0ef839b12da1f5c8cc858b0b3a2c2c4c7885921ee26d21cdc15b0fae2fdc1cd8859075613f21cdc94b02b607743eb92cb2332158c0ef839b08f62fdc2ce8b0b124a256c0d284170b2e1db4625887310320694853925311ed0e6e3eb8bdb12de1f5c5ed859d1616264442c90f71371077e1b78bfe82b7004c012802100363f344a6815b071a24fc0ef815b124a0e3449f87d70a7e3d341cd8907002600941c8802100362fcc7418c4112ba0d8c27e904f235623b40488943073201bc1b78ce889fb25744ad8429129617942f085d90d9a1a5c94f895689931a9c1b1873b0f450e6e0ad838d127e251c2c5930f03bf0764492415b871a252c0ad84c9127e1fac2c6839121021df40d6859d03be1c2c3b4877109fa4bec20b81a50b2e160c625839b1032423448144fd882e06942cb891911d2248462588192441132627e89070992105c2ce85c502be1f5c0d281ad0a7e167439f8675221a158492a85bf0d4211ec43c88ec8b8b008401281ad0356069426d8739173a15ec1cd88ec89933f343eb81ad03be4c6c26491390ac219d43e087390b8a247a3e0c76d0b8a246448e891512421a9c45e45c58b8a257233ac53f0b3a1cfc3e2910c8b8b105c0d28597211a206440e8c4b10ee26dc7e989aa89fb268c2cb81a5082e244c3b68587073623e427e8819211a3f3c4d283530e7e1ef43d587af0f82158435089a11f9a4afc4f3899c89fb1db46258fcd13390e6e0af84fc82b706940d6838d1296004c010801b02b60e6c07980d101e2251c79d85c5122626844d1815f091e1db41c78467134a1ef4772809111cd171679d858b0a7e167426d8025004217842ec87d71dca06ac5ce873f0eca0aac328439b928e06b429f859d09b60094010858b073619d447c439b8b164c3c0ef88ec82b70e343f5903f02b60e6c26088ec8737266c0ef88fc82b7252c4a3815b0736255c81f847b0b1a16742e248e7933201bc64145c5834a057c1c780d1035a1c2c3b4877112ba119e41088e5103a21dc3538365252a119a1cdc7c91dca056c068903f08f616340d6859d123a24541e0870b0ee224843538a2d24410e362e2838d0a7e0d2c473839b123e24443e48fbb0692243a1cdc8e706960e342ce839b124a0d5c1bf894b0042006c58589950b1a1f24986870b01e223dc3b890f491cf0d2c1c6839b124a256c0b1859d034a16343858f770ee2257233ac4c1035619d42df46a98422479a1c6c38d12a50e6e1c685c512961aa41cd890712a6168c5858b4102ce004c01280210036074c3f5895d12ae256c6208f3b23563c1c82082af128e250c2b1847b11c2105c1e081c510ee404239cc76f0eda2702354c35906aa4ac439f8b4112363254488439b8b8a0e6c48346758f7a2e721cdc6cf071a252c2f285e116821b344a981d30fd6168c585839b069626521cdc1d30fd62d041cd834b13810e6e0e980250bd2168c58582d90d4e377c6e28dd5061a0a146d7438d92960e341cd834b072219d44ba908112de3b5c44788b10d5225cc39b897715f20d244b1473786b248b2354c013004a008400d87c71f7a25dc3b783590f3a3ee439a896521b22c2c594895f188a0cdc4b1467587360d2c3548675179e05744238f11111e3b5c97d46a986ae252c1a58fb72136122c4d3857d21d119d60d283570b4a0e444e09081236e2c2c02a834913110e6e1a585c5071a24240d283570722247c98e90811f6e24644908afb1f0e058c1bb8910871b17141c68b41069640a448f438d8696168c2e2838d1382247c58589951f72238c65f839b0ba315f497d439b929646844d785ad08f6123424589a716a2280a1c6c5c512960e441c690812226239c49089190ede0d64294857d263a094c88f911d111e244439c873711623a0c916879f0a86247435489150f8e0dd475083990736245c2e88689115219d4755531d9296122c4d3891ca227151c2d181671cf21cd458583912102)) (q (ReplayFast.packedGroup 6 0x142c0048f130a1a07fc5f5825d00123c4c6108c0b008207d42b8856f0ada136c26c84df0aba09d413b80af0f2a306c01382eb0f02017c4cb8bfb18362e0c60581ff17d615b428b85190aba304422c8437166e0be41928c09061a2cf2004cb9b181607fc5f5804104ba07d42b8856d09b6136426f85170a322eac4cd827504ee2e0c0578c1b013600c4013805300be2fec0f7898722160bec1928c09061a04ac52b89390012091c3fc8c170172468c21b8c10930f306c2b784d90aba30843ca878114ce2b7412384e3130d266e0ff8beb0a2e142c15fcb8b057e26663098762932f42d40a183fb08ad26560218fae9327026c82b499187a6025a4c7c6eb0dc60b024c6c28d08f1261630186e90ca1117e310845e8ce30d2c0f941ff83fe302a22fc4dd09b6180c33841ff83fe26145e141ff83fe2fec1428c0f070215c42b78519050e07345cd85150ada0a2423c8c1d0a2e319c26e84df04460b64117845f15de2bfc581824d0d4e305c61186f31601117e5a183651786117c0688c13024e27c2111c989181d07fe173823f03fe208c188822285fb136426f803f05fa05624c1c56d09b215744c1498b81ea0a2c5cd4983a19e0eda0ffc983047e136430085fb1822306c18781ff1705260e7568029005e00dc5ad8bab13062f0a4c3cc1723463042111c22309ba137c28b8519130e0c9c60782d913130cfc604498785160a345cd8b3f183926161c48c229307136426f818f02a925f637b84d492f710dc62a4979886631624bbc49f09462d224bac52b1ecd25ce09c84e692e34a24447496992d2126c24b89f692d327cc2518b4692cb3a6c1758ec48dfb0e0c37e879e92c7349c694842f1a491ce6975873891a7234c17482e705d635da4b0c3130cf5257e25381e6819719648e080cb03e1253e01580fb00e9252e3ed87550f2924860988154923f01bc67a491d8b1e333240bc35f102d246e1ab8fb6858708f4161463f8f8e18fa41bc57f106d206e3e9881a846301f411848578e7e215a48cc5fb0fbd1f062bf87c091ef137c47b461f8f7a187a442c2f311091abe21186ae922f2e24054491584ea2c52466c58f1199244e4d480a89223164c82e490f8a664392486c59124c1242e21490729213136c5ce48f78a3231a2479c52f248123c62c6911491d31d0431391b08f1f1e3c1c1854d109e32fc88b48e79db246ec43ec239064d21e604e8f26800722a4456826d1e3a479c001820690b3386c1248e0090ab37ec6fc86d11be920762c7925c8fab339c1208e208f8b05cc8ed43d187a60f423e1cdfb1be61b4c6fc47af8d964c023d4c6cb02ce0dec0779301039a1484816467d9d7e3b043688ec285870b0c03988fa835f06bc47841b5891e06d233ac3331ef91716409818089fb14bc86e818709f913362bf8417232e4ba43cd888f09f216a2234c543081d119e31c8fa48737163c58941b386ca06ca1c6d07d053a072a1bcccd705c23232185c1cf02ce0c2a1b9c355251d0c2e1bd913a857b0e444658eb50732253a15bc37b1bc506be161890a82ef01c4113415b86f24b0a054c38d127e252c2348467091a02a4079839b02b6004c00d817701220adc48a82ab035d0ade15b846901e60e6c009801b02ee024405487bf1296119c246815b0bd200941b987c306e2486c15e84d305b201bc4c68ea91d360c2c740437381e6004c00d80911296123416182bc856f05dc05487bf0e7e17842ec85130eca0aac15b42c380de01b44bd42b78f8619420d7c90b00e20af20bbc0a90f7e1cfc2d0839b0a8639e40d78025003649543d7837302ed06be054873f0b42150c73c87bf08d203cc12a839307220e6c00d80130586023c20786351296119c24682b70d4206bc178891c835f057424684cd035e0bc44b941af8a6212340d281ae899b123474182f1137e25f487f8aa085e3118436e42c38a86215215ec7c324dd0ade054873f0b4211a41cd815b071a252c7c390c306a61a8415b899f12361ee480d899312e244340b081a50a8644d44d642b7815211a41c6894b21861a843d987710e7e2f143d492db12d102a605482f10b8a0af41cd82b7123e245c5e0869512190ade05482f10b8a0af44a5846908ce12344ae853104ce223c5bd82c312b61c8c3e587cf0cfa168c33a82b712610b0e4ba896d12c21a545e040a988ce25742c0909b124a0e6c48384670b02252c234895d091a004c0128021003617446208467129611a4246815b07361714079801300363a0c1b581730a864b9c048894300de02a415984d2857b119c4a58469091a15fc1cd838d057a244c7fe888f1162056c4ae8531136625a421480f30026006c7dc898b0e863a0c0b9837506463d7c2a182c3011e25e4266806d19a50af6233894b12ba15fc20b8bc912ae10a44a5846908ce12340ad839b01e6004c00d87d5057a4344355808f0c96133440e890b122a01c467f42bd873611a407982f11296119c3ea842902b6004c00d87090e520af404884cd0f8a20762468cff00de250a3e2c57f123224543e0c5291de50af61cd846901e60e4400983930036150c325840f057a023a3d1c72919f11c2e9648dc088cf056c4a9436f81a21dbc23342f192960e340ad846912ba0dbc1784467891e119a1b7c3ab12a6123401285e905ae426c2e8834d130e258c7a7898485e3056c4a9895d12b60e6c483894b08d2) (ReplayFast.packedGroup 6 0x2bfe1c9839508e202a225bc393072a02a425b9088914b143c45249758b0625d238dc5910ee61c6c3c842018d7a02a410045978b2e2c7a57dc573234a3f220c9c193255a2e5a577c0170016056251cc0e91df528de09a81aa946b1d0c1934a2d801a45e2512c5471e79280e5018dad1b51280e5018dd1047e3682501c243048e366a4f8cc8f048632424f5c19b02ca30c21e1c4a307863b4a4f4c58b24290e363a58173071a0c9a4f3c4a30dbd26d617189b513761d9c4de49b5936a0b8e17182dd13ce0b9c1758d991e26371a171cdbf1eba0b841718d611e26375a4f3cdbf05d2357a4f2c5770ac645224dfc8b70db526f64de8d9b05e635824dec2e705d2356a4ddc9bb05ea0bac6cd49bb9bae0b9c6d249b98b26498a4dac9b513ca26de791800f016d26d602591cb0bae087a385c70b25920d046d947ab8e7e0b143d549b38b1e4c5a4a7c53f0b8119260e8816725663fea186ca3b14ae0c3453181a5129e19245038361034a2e641a68a550e523ffc530494f9e4a29a23f8c5451fd103062ba8563018212ac06f8453008604a234cc497200919863b887b30f250f7e1ae911e856b06740cb816703cd08768348f8f0db107fe29f87d71801045e2fc80750cc219ea089c15712420c0a087c68f08b104360b983752199042e25990408197074c0b38b1c816f0bec88540758bf200d41ce40578c1e09dc5c5844300e900a629389b3056a044c293810f0052015c026819f0219015e26c8117021e042c2b6855d08ae015c03ac27702863c8412f841080af0a1c089810f16aa0874089855d0216045c2b684570502002404e842901e601d4065898307a62efc02b8113022e03cc5e88bbb048202da065c21d0502002404e84290022117c5df805717a22eec5ea824107be02de05b8699129d01d6214821d013a02dc3fa826d238a2f72014c2b50226149c08b810b021e136485a8075002200a45aa8bd1177610cc5ec828103fe0024143845f013a2efc0658bdc8053149c15a8281005101d626c8c53130500a6079810f0226045c085800909b242d4014827b14e500a604e84d9216a3ebc90381ff002200a41e9828708be02dc3fc87f50fe209b45df91c516ea2fd402b824100e90ad608981170a4e0ad45e843d9813a032e12080ca856b149c15a89b30216045c2b6855d08a6043c20581130b822d545e683d908622d245a380e1168926ce085811316fd26b638a87069357164c22b49a98a72149a4d3c60904be1942398c73119f5269625a903893471ddc3bc8b6d22ad268646991cb0e71267600590749327030c22b497ba4621a5a443c00d20a1215e0fa8615028648342f648318a72267c392875c8d63127477e42c5858a264c54182a514d5199674586d11d190b161a682c48cc704fc5564649834a48ba117c22f14a90b16162874b10ae1dc43318a1d12b2256c4c98ab3133a1ddc3df89f521f22c6c358917b02ae2b745608ae30c5a04fc883866525ce3b8400b800f10621c24355864914ce025419d8ef8906315f409f87710aee41b477888911062293c4f4888713bd20c6418833b2436299a332c51312f63e2a162c8570ee2198c50e8993156626743bb82d315460cbc162866502ae2b7409f8d7e8ccb1efc4fa873f0ee225644ad85a10cc9215e3b8899306e22aca331c77113262acc1b8877113262acc4ac895b13421ddc4fa8b9f10ae198a4d0c77113261efc559499f8c0e181466646658aee158429c83510eca1884332499d93261dc4599877113370a9453e4997801e024a4c9c771131f0d244c5c34b152126260e991b2930f1cfc29f8bfd12f718143b246458b42495c585864492f317b411c917a927304fc50c48f79476074c531483580964aba322c7770ef215bc2d0816b0a8e3ed488086450d6e4484387480d82e603740e647fb89be4bda0e3c375038d1f9e17582e9106907be0f7897b18c517ce2fd87e70cf1143630392cc873f299c186c34b14b10b065da8c6b09c6316215fca6d14fe0d9c51e42238ada13642ae90b502860fe422b421d806600c45d441ff89b214542858faf240e010c20841ef886225e20a0c343184d04ae1a18c2c821b136426f815480ef05ec90f4053821a4032016c34b15cd00260ff8beb09ba137c0048b5b005a09d45c1805304ae0ae41048bfb18160b5c47b8c0904460b74186898b13d5014e03b81ff17d600b413b8c1b00a630843c0855d0ade1e54533407783fe2fac0168277181600245ad81f5048a09445fd8c170c4e182414482c080a7302c0048b5b03fe2fac0168275170600ac28c850b1e262eac0ce82e902f6282c90f82fb048a30245fd8141050e20345cd87fb01ea264a016c00916b607fc5f585190a1600b45f88bab181606740bd8a08805b07fc5f585170a163084016805304be1d8a029c1ff17d6012c28b850b043a18243b1402d981600245ad8bab005a07fc5f584d90a32142c0bd819d00a608f412b825f17f6305c02b861d0be60e7c608814307a601da029c00916b605ec0ff8beb03ea15bc2b684d90a2a145c7908c1109c62894122825117f6305c30482870c4e0a24633898f183a11e451c8a370d4e28d2004c1ff17d6145c28582bf001207fc5f5804104ba0a2c607805322160bec4c44053801207fc5f5828b181e302c1c08277183615bc2ae8c210f2a1e041528ab2801307fc5f5825d0a2e))) (q (q (ReplayFast.packedGroup 6 0x11d4287855f0b81348e69e80f51a3d34566918d1501f6355a691c0f901ea34ba688cd451a4603e46884d4581ea03ec6a24707a02a2caa0d3cfc90e0e3b620b6c16d034d334e1c9839519a53ff640f875c9307100402186511306462474643158e2a0c527f5c60b20753fa620281228d0b2bbc34248a18a4a22827ecc77122953f2e1e984d4919f01744674fc58082442a7dbc56324f13ea67d287928bfb15842fe41df8e7e077c8604fa58ac241fa7cdc56321c53e3e0b381cc87170db41c54b3f8bd20e545b68b3e92d312844b44f778c2a013c10f82bb044126a626c89a89eeb10dc1ce4195832a063429343518e2e0d427b5c5a326493d9e81881cc8c5318a42934f6591920c927aec30d14cd011e023804f08b13d5e0e181e8800b09b40024f4f87a6133a59fc393167d3d361e983b89d9b3c9c8978ecc9e4f00cc3cb4229800208a25c5ca7308fe29d24fcc3f907a927ce37a840513f925de4f9860f893225da2e6c60f04ee2e2a0f6c5cd104607b21cec0351e4e0e724f9c9f3092e27e24fec12509a927ce4fe849d13e53d0e4e9839913b13cf64e48a0700de296a79ac09b01ea02d2790c52d1ead00f601e900c9e2f492c55a4c1f983e2ad41b18a9493f7124c4fd44e9827e14b42744e17a1ee2a821b4c36907152cce1ab83651569229e53d910303e521ae0d291fa842308448e245978ede165c46e8b329033166c435881910e642aa43ec8a70a6a162470b474d8e9a21f2359c13122ed0bb635982ec9e0f467c0e54b25964a0cec783436786ce45f2434c6a710d13c1e0368ce6966f120459b4efd894e4082324c36b063e168c3244ef9828a0b248094ef3829647425a4cb4924053bae0c78a029dc3158c46d4ec586ba44fa5e7c415179d371e7e48dc6810302049994da9883a1f7483544cd88fe1332556c7272325043e2c9810e84030e4c1004075886e01d24d6c73d135920361ba880c930f1ef44c346b996b22ab2359c53b1b511abe0249338895f12bc35746ad8d661ab435c80a90bd93ab686186ad0d6641c4054881e9d1b174c9784e8b8e424bb228fc73f220914262cc8508814b147c0524315862a173a0fec06b03f93a061b2932e9c370dec4d14e1592c220aa40ec151103938460fe8226834306845994e078e961eba700c37502ce05340a39333046e476a176c4bb05da4c123eec59f0e9a4932176c42105da0e8c25d81470fb936b620b8dac840317642f482009bab0e4c1ca8b3e9347268c7b24dc79db23dc26e2c7c9207e1c8479990810d56053483c900a8117022c79a4db380da325a3c7c35b0f1d356e2a38729029e44b47c881971c26356a25fc0a90b3e12fa6d7c52f0b5536b623e90489abf1ca46af44c78c96131a6d4c14d103936961bb8f69063e2db26afcf8b1abd36660fd8f9a913f0d7444f41c782ce3ea492b81c6964b13645924d7f8e7e1eba6bbc4a11e85306e92b81670e860dd460d83269ad70a1c76d4d6180da0cf40c24d5f8e52053c7c8912d216e33043554d298a721ca40a78d291f21356e66087629a5344b47034d258b1e4a5a674c7291fd6267c78d421989b248c410c4cd78f661dc47a94cd388e602a264ac695177931ae3a183bc98d312f49414c598a2607125e1cbc30b81035605480d49017202c14b8839066247a2263c089098e474a408c709102131560a5821306010f8624883e0979f033423a420184020e547b580a881d7059c2d190fb01d62f3c0134c538ae2073240dcf3b1035311628985250eb930b634492dc93c7192c2a189e2984f1d0c9724c238c563bfa5b7c76916dd30860b38c1d86ea0c8c19382c9183708dc9994c178296084c1834bcf979e4bca609cbf708aa115c1d29060937f123c3538f0b137d3046253901e981f409436f4c0b8b1609ec22c84570972050a604c0ef24c92ffe32e8ed6912f0dd444b4bfb8c720fa25fbc693237d02160a5808497eb0dec5fa914d015228e25fac37b0f5e03bc29281ca96e70b145b94bf3a24610b25f8c6c117f92db636580a916d9191632290c097d73c548604bdb9e3e24625e7c57103892f0e2b181c4978316847da925716160ddc84b8a2484070a642bb8202871b0dec1c64bbf8c721b72594c48716512eae2608b1881d743ec0758026973f0d7428e407b82e6203406e807b2466222a434c481228518ee59480730c7621a25cec70920491d1e3a38322973705a40cf4649961619225ccc495044d2e2681e84d09647204c59147cf86d61f3a5c1c0ef18312dd6355873d0e652d761b7922095f712a4771918d15f52d6e310876496b30a9453b4b5196f6223c93484fb09f23dd25a4c26b25252d1e2b0857308a52d0e2a3925716b22d0a5a2c57b1dd52d0e1b685470f7e443c3d549998c12266259fc47901511f3e3e587231f161f3a59ec73f0f611f3e3e587431f761f3c3918bc10d560c9c2a18d6b04b525964b28e9b05ce0ba47198f131b151fc632580890fe1227e45183331f95210e1218cba862f1dac39d816306ce227c46e88df10b6210c3c1927b062d2cde353876b0b0e19cc20b92e910da23448ac4b3386ca48b2594c53300e6119a58fc54103a6059c0cc4b1b92b20d2c49e4b15914e1114465488993162a0a35ac6b51111198e3318a0e962712448cd4b11903e173a510cb1106720cac5104b1196220cbc5114b038866258a580c5311f89) (ReplayFast.packedGroup 6 0x303453682ab18d61d0c5298b2514d52f1653c8d0114de272c498892d1cb629ec72f8a7f178a3f045044bc5978a29f42c0806714da49cc7834e5f939629d453c848d1a0229bc0338a6d1f72238c65f8d6a9cb70acc5374d0194ea272c53c848d1a0229fc6b5888f11623ee44e58a7914ea12346b5889b10a2340453f899b147a24c44968a6d1cb629ec1ac8f5f14a60e0c19b833d069629ac5048f8314f9396e4e58a79091a35ac4478e3591621cda6b5c25325364a1c6c28d5d94ee29f4538929114e5340653a89cb14f2266c5a1ca3d205230924cfc35514d9266e1ab9298932f29d4496848d090a2e2c4e5904b14e125f65ac8a6e8f9f0fbc1ff85268f7f1644395899f075e185a3dcc59123e9192668382411cbd165636a86d31c6a396c1208d008a23491455844278da21b4c75f438b94aa0d2452c4389824e16f44be436b8bba1f7421343159b6a35740bd8c9280cf019c159838902e60dac15287cb0e861f3c9738315064e35ac16b4389854a28f403387b914fe426c2be927114ed0db636192b680cf266c1588067054a0dfc1b682b314f60e2453f90411e710e2603382a506da272c498892d02e60dac5ac837f0946094c44785110072072c84c911086db019c152837f071600e41c4836c87170a9451e91d7168629fa1c4c7bf07150db6152858121ea28f20eac28305023752033c2b300cd0546298852f1421019e1528a7b06da05441528a6b0c920a94504836b0e8605cc19385a30a7213642938067063e3a0c0ea8f5f1396294c036833b2042033460c888b039a3b841c4436d82a20db41528a3d212e054615285950a723a0c0b987291b321d0c7af8c1d02a2265a2cac2a5147a16042ca82a521eb426c53f47178186163c38b50738a62459a7b2c07307cd27fe24087cd0d4e22dc36c408b874612f404541078746041a4fdc729136527de007802502623d9206ac0e101a925de2f590728c1f183c4bb89f713f627fa7a0d2ab1e820b4a6b7d1a905ce0ba416e8d6e96b71d045ad4f478bf23dd2726ccd105be32b212dcf2d04b52d362b7856922423f225a5cfc922c525a629d82c722d2442c7a3460f8c1e25a45a58495169925e618f8978998f3934663824b1c152d967248e9504923372435ce331d3608fc72c459b8b3621ac5b242d18e720b444694c718c8649f25bacb750ec92ee66388c5f09c62ee25cdc3930722102203ec07d173543ce1838131060543a682c8ae8a1cf439c29183cd1115439e77784790aea3d9a872c49b1599438e39483bd0d561d049244ff18a863fc286cc23f196d0e261c48ce69d3b38ec74e824b1a0d43462c085d0a19f128420d4fd79fae4c1a580c13f160142ae3408ed91e5245c2757ceab0f023aba7f0c53100da3f8476950a796da1ec284bc5812136425a73fd1831cfd2c8e5918fb8a12f0d345494b239646237a844c49909462b2a0cccaef033141fe24584a313ad41e62c38782932f0c1c4cb8304a0eb32943c08ca0a0e702a40708b3e932f0be499847478ece3c8c4cb819c86db0db43a3506f8e9a4872609c65b0d991c5e1d18cf9020e12f438b8c12932f005c4cb506d9f3a4c242e750618ede1e7282fc0712519416e60a87b09e0f0aac5294f018b26416a59fc5d9167d3aa60a58f85032d08c6076823098431c8c6cc446780e2119a118c3cd04612fee0388bfa9693266418347a58b462c2c7838ef902ce0dd461080e92666148403f924e8e933aa41a08e6c8e8b1d243a28ed90ee2452c4dc87a5169139e626c872121023c043b140998b4639e40749333039a15c404c4fd78ea63f5a60dc5a31616306a241c0df090540ee01283912102056281bc52916ed3fc63a08ff0a0473b6c16b502180da0f0a3a3c7bf0f550b2e16587469e7300e479c4f3581e6408a3e6c4810f99380629d9020922714ac90048ab922622aa65accd322b9160e669915e88fb11f42c1496981e625a2634c02b1e69041e2a18c68800717ec001403d820e00f21a8c73d06a108062f58200935b1dcc4d648578722215a473c31f11cd2bee0a78e0093d732d460e463b8a6618ea4afc82513d5244e4898afa80f70dd403d4193807e064a08ec11d12bd3e663a08f988a3f0dc428f4ce98a7233a202bc0572169045e21b8116936b0b6c4da40e981de02a40744f518a5214c450b4f078a8a40ea040c167240a05140a580e90101152e1af854a96ef40dc7dc481782ce3c1c7fd454d8ac63d422a5c84b102e3c44458854d0a962dda82ec0ef13ad416684d8a4ca0af13745b650518e5214e478d50498e324162820c1d1071940f61b08ffe916b29148538a968b070e642c188b4a07705ac0a58087033940e68118f3d00e22842812d02514160cac5064c6d8d3a229c6fc4b9598be31b421b8b94a05b090c663502586660ce4540502382f201b479e48b5878222d2810c18f20453fbe299806f092a3fba80fc74302d60c9257acafd15e9406e0b9905ea02718e46454f179e2e2ac2808c74317393c26364823297af01740308f08826f051409b4b3997ae065243ec5891cf51cc62a08589029e1cc443e4597834a165a596cb2d065e2ce2284c73b0a112cee2cc90f290c718e44318b2895eb2bd48f68b3a95eb0d9457a500d80e2327a51cd14d147106860d0908c95eb0d8c57a50058d4e28526d9cf5f14c9355e19e8db29a8b123c80c4d2f88ee)) (q (ReplayFast.packedGroup 6 0x485c78280e903c1060e06488ed020224fc09c811d160a24d4391817d8696256a08ec0c9127e0e44270853909e64bec394834f1269040606480c701520e4400980250bc2176400d8101011e24fc4ab8929067a01b40be88131126042c7e6914102aa250c32890128217254c1d58531094616a2080c0c70152167c00984db0726006c080806b0122150c3278b9b08f612b44a983ab0a6216a4449881302fe05740b085270e8624ea080c0c9018e02a41c88013004a008400d893f12ae04040f581e11f9a14fc8a08e8302aa25344a1893b00de128419981611912060c25389468203031c054839100260094010801b02023f3429f9217228205544a689471aca250a080c0c9127e255c06380a907220e4c4a983ab0a62445c4498813030224ec08589430a860404205410b802600940378f37190a057425f81548203129484e40c781920474063893f069e256a063c93f023a031c2a380a90b3e2c2c1c880130bca17a401280210bb2006c4768c4112b624d47c8894d0b0a040490b810b128e255c34b849b0ce621fc4ae835d217a1dac46e88e110b622ec3c186df00721c240ff86352162384c3f791e30412461a080c0250036004c01083911f222534054859f161631044a9810106e6249208ec0c70fd604744a9877d0152167c5858013004a008400d8c41127e249497d835b125e257457c811b1269047606387eb12a60eac3be80a90b3e2c2c00980250042006c5a08c41023a2572063c0a90b3e2c2c00980250042006c0638b4103a607441d58953188224fc4ae8101023b40dc97d41018026008400d80a90b3e2c2c0128c41168225741ae839106420d3c29489351f222532063c0c701930a9401c40c783ce04042de811d0bb202a40638101096603242f286970d3616f425680130bc2006c15180930ca23ecc81d81ab8a8e432208ec0a9018e040425684b30a8e004c01280210bc2006c0ea81dd134e04740d592270eca1aac29282ff033906ae00985d905461aac8d8822105fe149485b411d8026006c12e80928203334c1478afe819302a41c883952625031e2a380a90b3e004c0128021018e03241528101055606ac78181e7023a300481f87bd12110aae054859f1616004c01285eb0042006c5a080e903a6334c1d5895308f625742e88c408203004c01080c9018e0a942a380a90b3e2c2c26d80250bd60e4c90b83ab12a604040b38b4101d24024884852719a61a844ae8943183e1cd423d82aa8203004c01080c7054a151c06480a9242e0eac12a80b10b3e2c2c2f485eb0bb20acc15f8b6d167e2bfc066847b02010afe1be87db15ea378a159c9530722004c01280210036420434a85930cc22574620894d125e2492158d1810b590aae297912484f723f44ec88ff21aa23ea080c8ed0202254a12ac0a909521af457f41dd84f600e20ecc7271691046e294857d0b56226c42887e70705019e3a188d48073019c08d8a6f00720d5c51e4039823629bc033899f007207640eb8a79023629bc033835914fe381c06e880d14ea056c2b186a10d7629ec0ee84610db619b43308c2483b34c9c01c406780ce046e158803880cf019c0ec8a7880cf29bc01c806702360aac1598a3d0236309449682550f8e18fc53f88ab2302426a159c11b007224c449681dd01be29ec35a82b3069629f412a87c70c7e29fc4558a73230212445bb8a7114da150c32584af0e863ff208dca751716122c53d82bf14120da451e834b08f600e453e82551f021a242a9811b0bf90da6440834914fa30b453542bf94ea122c53d848514e2192c23d8039132e02242638a77081a148476b839711223bc492f87091fbe3092159c0390a6214bc50487f114e10aae53d8497093a29cc7988a7084ab00e43da8fbf1715077601c848b092e127453a8a731e9229c2033ca6f03ba14c4133888f1e22019c53f825514da320451e9239184909560bc8a6f06121e345a141dd80ce29fc53781dd267d07fe3848781181d07765048af91849019e5378039126224b403381dd147a07fc0698a0883ff14c4133888f113622c44288fb914da3d7c52981f3867a0e0a0eec91b14dd019e99f8a6e8073077453c8039139607cc51e81ff14fe019c3a18a6d1daa223c6c292871ad629cc53884a3187a29ea033c1ff14fe272c0ee8a7903e628f41558a6f00ce29b476a888f250e35ac53884a304aa29ea155c1ff14fe07cc51e81dd14f2272c0d2909b12362f8c2bf857d093e35720ffc03920ce1b2c53790c3184907ce01c81f31afe29fa0f9c1dd14f207cc537806703fd07ce0f981ff94da19740ee8a790072272c6c2928714e6442453841f383ba29e41bf803901de272c498892d1ebe1d0c91b817306ea294c2a381cd0ede0d642b885751fb629c4297849f250e490c447889311360cdc1a588b11f8e20245358a7d20be3e0c53d41dd8ce229bc0f9877d0072272c3eb81ff057e07741598a090b12232c8ff84b314e21a74453806f1a120aac04b42bf807219c453781ff0fae14fc0f9877d0fb231b2159ce1f14dd00e65e2803903b319c45374039978a00e40ec85b107a60acc9884039978a29d44e58a3d00720afc1b8861e857f16c41e08a3d01a229fc2d88a3d06fe1f5c420836912fa29b415f852b02c6142201cca75139603441bf8bc503e61674498892d03ba282401c85890a6a1f5c28f8a7f0ed6) (q (ReplayFast.packedGroup 6 0xe2135c26b007109a61348038817b02f401c4209841200e215dc2bb00710aa615480388d1b1a3401c46938d2600e2348c691007108361068038842f085c01c4215842a00e215cc2b9007102fe05f8038905b3d7c5264789937200e234ac69500711d160648ae10e8a2b9c558924512aa1cae3e4872a8e8b03241a58ab08e571c8c010471b8ee61e2442044ed9196162429a8f330e42420438d872b105a173c0268775088643f43a284ec8f6b1ed401c472ba31a1cac5d0488b8ede166a43fcae1102a2ba44ee802d09ca29341a48a8f1b0e385a061c0c3007121063488744903f2b844ee8ae925a21fc240ac0c9156120364068955149a20544ee80d32489205640a802c810b059c042819b00fa05140748817a3de009a40ac9550f92151c57087f1111e22c47dc8aa106ea1ab2406c79906fe29340e987db007229340e98ae106fe073c4ee87f1111e22c47dc8aa10a221c8c77c8c1718351fc676b8d85250e2b6c56587efa5222afa3f3c4b70fb317143b147d78b1a1e523eac9391519001618880048f771d0c25f83268027004c5a647b580262d2a28fc0130a3d1c5e00987168f1b004c4bc4745802642aa383c01321bd1bc600990e68ddb004c51946e580263c02072c01301c91b16009906e8d83004c90e46bd8026349235dc01320d91ade00987448d6b004c60e408180260202356c013102d1a760098a38834f004c0d3469b80261c1a345c0131f851a260098f6a8cff004c7b3467180262faa176c01305d919760098e1a8c9b004c6e3461f802636a22f6c01315f503ae00980ea8bd7004c99945e980262fda2f2c01313d517860098bf080f7004c03d45d980262c422e2c0131e510436009810c8b63004c86645ad8026268a2d4c01311cd154e00991008a13004c86940bb802602ea279c0132061034e00980d2814b004c05244db80263a2a263c013122112fe00988c8896f004c35b44b3802641aa257c0131df512560098ff488c3004c36043ab80261b121cac01311310e4e009889c8723004c7e4438780262caa1c2c013103d0dc60098f6286d3004c78a432d8026222a161c0130cfd0afe0098ed8857b004c2f640278026009a159c50b0a32067a155c24f1b3509ee74e827b049a093c673427b998a38820a9c2db11a61ce4098827b02a50a9e17382eb1c610a96510832d066e0cec518427b84f6234a151c3d30ca109ee0c489ba84ab0a6c19242218a8e1d8a100ccc70faa091486c41e980263fc440f417d82fa04f20d7c68b0071007e0118011003e006448292571881060e76b8f2b1e4105f61a48932827b032449e411d93ca00e2085c6f103b903f6151803881ab171446f40c7909a204c42588b11e223f3c7b08f928153004c80140918ac24542012c76723961c143ca40218026173c7f5858d0a7e4b5a00dc2a70071004e064801b0152008425585eb0026009407e4021815202444a980c7127e251c950802112ae125c3be92fb04a6223c458801b12ba02a40098395004a17ac1c980d508f21a8495d40fd81aa334a063c09112a60eac010801b01520e442f285d90d2e031c3ed8957128e256c3398fed1d6e12c4092894317be3422063c9770035024648b801a804312dc00dc01b12a623b4010818301523cec25987d31286251c24a82bc8037008408580c902fa006c47c811d040223ba00dc0c9127e05f406485a5018e004c00d802103060244085811d01fa08040f491d912d503f60858531027a05f4908811d1136202401081830192031c10080a9072a0e4c37280cd0b4a004c00d8091072207a44b5806f093e09547a280fd193625b43768437194105f609e817d0042060c08580a9072a0e4c4d88903093e467444d8809035e1b940668814835f03240be89030042060c4d8810b0b4a031c009801b012208848ec417d827a16940638013003600840c18091021603242f485eb0bb21eec3568dd513ea3d5c0be91d9128505f61a588f8827b0084054817d027a240c8388900827b05f42d28021027a031c009801b0306024408580a9072206bc84090710f8e2bb448f89b0835f031c009801b0042060c048810b019217a42f585d9138226bc3dd86ad23b237547ab89f4827b02a41c883931dc604f44e0417d804202a41c8817d1dc6256a0bec17d09c24bea0bec5a5018e004c00d802103060244085839102fa23ec48088fd13b209ec1cc87c7027e33d447a82c30c9a06ba0bec17d128d074696f803882fb05f401081d1040225ba0e8c10b0b4a031c009801b0042060c04880c90722074403783991936088610081e883a300844a1818381520e444f1417d8216032449f811d8a620d7c8aa838711c61e7c3508aff1baa11ec066897104cd042e06389068043031c010890682031dac1c240218192031c1c88013004a008400d88ed020204e408e894d021614fc2a181eb0122250c03791d919361d5c2718ca48217032447681010272255c08e8b05126a009400d801300422534296893f0072031c0c1817d12a607ac085889310260744492815f1ac2473449441d1802617ac741893b17fe2fd44ae417d83060324476810102720474012801b002600844a6893f018e074411081e11d0624ec0be858d0f923d643c8895d0ed2227a110c94712ae0e442f285d90fd6256c34b86731bce37da0eac76b113d074606480c70152004c01285eb0726) (ReplayFast.packedGroup 6 0x3ee41178a92835f06bc060904f151d08be7568832835f27341178a93131e0304547807b150206bc1338a8d10361f4c5428fab101e282a133c07b15023ee44718cbf0ede0304547817d113e36149438ed714162a1c54282ed151503061978a8d0182282c03d8a810a621194133888f1162120c117c37b045d139639d8ec489073ee45494465892e128c24e848b150e11944e6432f865e11ec0608a0b00f62a0428e853f08f64c0c58c81d7150e126c4e6432f89062a242a889cd018201ec5058a81065e139454284ad0a3b1ef481f8a9303aa2a42197ca0b15020cbc2568a85173e147454983530f550cbe1bf832f1d3513965cf87bd1525120e0608a0b00f62a0424189cd0cea2a4c4c782c502fa16343db8f5b0f26182c32e448389ca263a232ca851e922a2214cc7b321863e5c5ad86bf0709030603d8a8105322a4c7dc88e111c6201445d8cbf08ca2a2406089cd09062a340e9834b0fd62a42241c4a31b0a4a1c88b8a87168a2a12060c167039e15442418a8d01822a12232c29915261a9c03d8a811f72238c65f876f08ca2a344c784cd11e63b5c5438a8525222a2a232c1d30fd6263a14cc37b1f0e263a03dc29900f508be7c3898a80f70dfc23282a9151e01ec4e6837502e6168c5498359045e2a340f587430a8e309c3fd83270a922a242168f0b1112223c73c882c8a9311941bf82a9151e01ec4e6822f151a128c0b9874306ea07ac61387fb1ebe29542a385a3064e0a6c90c80ef150a1d1c38781cd1db601c40a485630aee23d41138985129508be23281d314162a4c3b7835905522a3c03d89cd06ea05cc2a481cd1db615c411786fd07061a9c425884d151222c440987431ebe48643ce8f35265108be1ba833d045e1f122a4ca9306b20aa4547807b139a0dd40778a89091e1a9c1478ea688cb01ec4e682a9151e0dd40b981cb019a03bc544848f071a2a4c1ac922d0d4e4ad4470888f10ee119480e91430a922a1454391171f462a3203dd32705322a4c3b7835905522a3c1ba817303ae073c5468a0b0a6203740e6857100f6223c44988b11f8e1cdc3cf879d15121a8439a85032432456c7af8a85101a11ec7b28a5480f705f4479916d00f50a6614c837f0f66222203dca8700f62a12255c7c71111036e2bf92e2818343ec0be92871626273454380df095610740e2816d01b60304013473d9f1a0e0a0c2c33d0706212c458884d102606142839060830b01ac19e873d0309250e56c8f3315c51cf627c9060859f43cc16743e18a5e0f822eac5d50e791eee18f87ba8fb324ec3ec40218f9200821b5c56d06d524fe00e89f6927b0b6c4d047bf89422fea233c48708cd1a3e34787be82130424765403b807647e2031c1f700c524ee6cc817c927340540be493583f61c0415e461f8b3e187a431c48710c5069e34881a68c77121c31d45e582e61792499c76f113d21061a589de901f01bc2998161066606144078b6f1081031e06383829263090c65e492fa0c6014a496c0f3207124a60348026924b34343c08d08923f1c245458a8512ea2a1a168c07117310b3e4d082d1059e1ce248bc34b14cd244623b84750a1e28aa484c69508a9018e0518063004d241e391830692071d0c11049018c0e260a47fcf231add02561e9809491fb0da43d84299858a0a62236c59f08d90b966cf8dc305ca37c247dc49709162b1247ac7fb0a8e3c8c16b88f51f3923e63d98bc091eb08842eb8fd6919b051c01348818a62340a416ced715150cbe8128a0f15060cbc54a481f95c60d2c557481d8b02169c9368a1124221c5c7a847df8bf21f7a406ca850c7229523f8cac30d4e2ae23f7c7ef15a2121c55e47ef893a122c55c47d18dbe4644133415182a2099a3a2c3cf0e351cf62ee841f09651c6e2e289a88dc32a5455a8a0f0dc22a0a2bdc1a924d5144631982bc8a1309a405743218e7a1d040f9c391057e1e520a4c54704423c6c85140d5819201565588ae912aa0c844ee887f0a2215ec50d8531029201545bb85ab1542226c4288a1b06b207cc6d940558a6201542be85810afe2b6c5738acb1e6604e42638aa101aa3ee2263c8cd0e5214e426c817320a2004c89084c6829315ec50d876f06b2293482c891b22aa22042be857f08f6238c5738adb15961e7c29c8f33103a4a443508149157e1214569850924c915ee0698a4d213615ec2be8e7b15b50c8607987450b4a1c6c1908a8f06560cdc5508a65069e2b9c40f882c86432ba41ac871b0e8a2ba44aa87d115420ccc50d87ef1abe2b6c294832115ce1c8c35d47ef8e360ccc50d874515d2169440687db1daa223c3f847d195d21d1438d89550fa21d0c0d6817320360dd43a68a65067a286c40687a50e1d1f4652690e9123615f42c0849f21122b6c3f78ae68e371d1457483590706212c42788b1197e1fc43e88ae689db1f2427640398e3600e23dcc7b9007123c64c980388e2f1c5c01c46ed8dda00e235dc6bb00711ade35b8038834f069c01c48ef9fb200e2476cc5500711936326803891cf302c01c45e98bd200e246acc170071232664a80389157452c01c48a7a44a00e244ed1cd007116a62d480389133432c01c484191e200e215fc2bf00711a0e34180388d031a0401c427784ee00e2105c20b0071084e109803884eb09d401c427984f200e2062c0c5007109be137803884e709cc01c427184e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc109807683df15bc0a084d900ae050c03a82770256182412f8413045e269c2b6855d08b22b1c05781f509be145428c84b508f20a2c07787070e9a01040258af5259e27145b3414189b2015c0a1807504ee04ac2b6855d08b22b1c05785650a2a145c28c850b09aa132c0148479028218844d341418a32142c28a85170aca015c26c814304ee01d42b6855d08b22b1c057812b09aa00a409389fd0566132c23c81f509ba05044cc876307561f6c3918a1702ae35a45e6843716fd050602b84d902862e52095c4d90ada157422c8ac7015e1bdc5ca40af83de2e345c8842f171d01d613b80748133136426f82b302a901de2b8856d015d01d626c84df00ea026403b40af815e12aa03bc12b00ea136402b81430ade15b42ae814105f61e5413a845904de002403b878124522e3456681ef17720e245e64077972601dc62e41418ff601d2095c07509b2015c0a18c3b02560b044c082fb176a15bc2ae879305d21f2c23f412b89b2137c04cc04b05f2056203ac07502561eaa03ac27500ea09f4004856d0aba136402b814308b2026426c80570286138c03bc0c90cae17e401a84370f2e2aa43ff834b12c101d603a827504de00240a080770131050607e8f1280ef09bc00484d900ae050c2718035086e1e5c3ff831300ee1f7a03ac56d0aba136402b814304ea1164111825d00ea184c4bf800909c6032404c84370a2e1464192814114ba2aa41988a98844709d41378009013209d42b6855d09b2015c0a1845904de002496785170a320c9417f822317662dac0bd8c32844709bc00480c909b2015c0a184370e2e0f74104825f0446409459643dd94ba2aa454c807306622d8217fc55d259e15b426c80570286116427184371425088e6198b61186e0f7438740758aba136402b81430ade15b422c879504de002403a812b00ef1e041a18c2e80eb136402b81432452138a02bc4d900ea42d430a81f50ada137428c855d0a16088c02b91a307f2032403b87330eaa0bfc32090b7163217a447887b680ef01d426c90b50ade1d54455405780ea015c11184d900ea42d425c84bd07f614643a382ff1dee03240f58bc716aa2f545d3825100ed1d1e08b807480af136485a856d0a2a1574285805704ea115a111c5170a161d8c26c8075216a07d426e874700ea245411147b783d62f923a3c6410bd117be11b86ec822f03f416340758bde01d417c83d304ea09bc08b470f970e1c5c61940758bde082403a8b5304de17bc03a82fb07a6045e00482770132045c271c3431855045e38b812a81330d0c5c2407584ea01d426c855d0ade09dc3ca870e80eb0f4c03a84e307a6142c28a8099081601d42ae856f04ee1e54160826f0f0200243a38657024e045c5b589df01ea2e8c1458341188d01d613b8075058102662e6856f0aba1e5426c80990e1f2b741a586b881330f4c160807509c615bc2ae85ef0f2a1c3c16083d300ea1e045668215019201040fa81ef086e101404c86f71771026662b8ab309ba137c28b85190a162b9c3688c5b051a2db478d809915fa311a03acc5d172600d403a843710f21eae137800889c72df42718b8c8a9313643d5807b0a922cba3d5c7ab176e0ba461f47ab85d60bdc5d745ef89b2137c92382750a2a142c2f7840f08161824137827700121d1c96780c9024e15bc26e84d90a2e157428581eb0b7a1e4c39987608e8f0f4c5bf8bd9179a1c5e04e8f468bdf09d41e985150a16010413085cd04ba1024064826f043e049400485ef0e2e1d1c5bf8bd9179a02747ba47478a2e142c0f585bd0ec91c5e020825d0ae209bc2b6827503ea137c03f8027015e0a1c147856f0aba17347e287950192137428b8519051603a43d882d706522bd45d88c2905c22222387c56d0aba09d413b84588dfb01ec51746bf892e128c4ea46bd8d7a2adc24f89d48d7b126424889d28bc3401450f451d8a3a41fc2a8c48f15a115265e68ba709c62f82076c3cd01da11ca28ed07f13b5081611f82048957146428a84df1251120e6cb8245191d11fe03d8a8288cb11fc7f3432f819a3fca176c35d0706212c42788b1197e449c451426786be3b544258f9e835f0cf451441638666231a05dc53f180101ee0d7817d00f62a342f0898e80f702ec4e681af00f628fc1ab9299131e4a8454440bb835e02ec5b98a8e817706bc05d8a8d06962a447ad817d08c102ee05d8a8706fe06bc44481078f6623ba05dc107151615f40d785a102c601ec05d888f030e3c443508a3f02fa125c1ab81a519020d2c5878a0b152242a42a382991511041e0d78cd7131502ee0be8ed711e6036c5458a85150e02ec08386bc82c706bc162807b147e05f47b48a8102c6211c788888f04ce2a341b988f301b62a2c5428717150d099e0d782c5045f1ef486041af80f628fc54982a9151e06bc1178a85093a246a117c07b035e0aa45478a93147e08bc5a889cc845f06bc117888f105a0aa454781af045e223c06d8a8702fa4a44825881d152108be03d82a9151e2a4c51f92891d4a1e840668fa7151106be4c58a8d05522a3c549807b147e05f40d78a890aaa273429f87c909da2eac5458597150d06be54682a900f628fc5498e811de216340be853f0f9213b401091ff1802247a060c4a7207d01ee1bf807b018212ac547407b931606bc54680c1151e01ec540817d0c7e2a2c76b888f1162) (ReplayFast.packedGroup 6 0x554064811d018a02f406184290efa0a2c146828524ee49d415b90b902e2024c28782b503d5055634a81470b9e164c3c987750ad215bc08e800303ba031405e80c3019210a43be8155055203f4145828509a60adc0b881c103d22ef40be4171838a4bd40b884f31fba48ec49342b783ce09566de8d6d1b4e04346fc41759c1e35f47328e6f110a17e432a8e1482ab1a540a388ef00060774061842902aa147415480d482ab1df47368e331d8204346c541478006241c15480030d2a077406181470d2a03242c987c90cc2079c06a89bd00f627b45788b3516a22cc20a3c003019211fc6b788d306ea4aaa097c8710b2a3842086cbdb1109008e17982e91c31000e34a81dd0006008c0be86ed018a056439082550f11008e39180228183300c35c40238046000c34a81dd018a1e247978773127604348c3402380061a540ee80c50186032401181e701821bb40a387890bbe15bc2b4877504aa0adc0aa812f075e19341e7871b02ea461a15bc1690a8e3b7c033918684ab1dd42b481590fca14ec34781690e8a0e420a3c69503ba000c06287230e420562097c0c507360552060cc2102f9008e3f580230ece2332011c0030d2a077406180c903c237148bb87230605000e00180c1025e032434a8131025a07740618147004609540c881e084ab0dd47f982870e860ca2011c147025e008c26f80030b3a175434a82c11e76077406180c90b2603f412a81d3207e16f479d84ed1192055a12ac59d025a04bc26f801703c246f41be85410dea0a843668c230c51051e3f58003820e04c4011869503ba030c06484290efa03f40a381e700061d0c12a8285127d09563a18131025a0c8a0c8cc27050a407a001c37d15ea36dc6ce8ddd000637020a3c131135a04b409784df0046005c2d182b70baa301c0f58191028a051c23f893d0e3e0e142e2829b224209540578c1f14c6298408d8a588007246416f8002856f05b4145914c8453468c98a8cc08407187478e821b0452405a09dc3d30fe504ae09589df0ee2276c4e1834900f63d544ec8203138e04ec640420386fe07ac10189cf06aa0dfc0f582b691130d2423f45118a2e144242cc889131e228a421c169119e0672057c0af196621644218cac90b3093c42c42ab9ba20aac64b492d99c2336c21b8c729253126c24c8ae0923f42bc58948f5803607aa478c1e51379239e6c88d930da2363a466c7c9115f1a542e748a3869a2aca2efc5df0bae21361c887889067412415e482da3fa4a2c1c144cb8f920e2479684ca903b1c048bd92aa901f14fc5ba480d98e20e123ffc541033d1f2e30986090d551f1620f804687370e6c4d987290fc91ef685a8fa3028501f60a6853b00f912ae8c588710da212ac6d1443192c610c45818e928a23145426e8510815f32cc12680ae8ccb199474446d58f7a1b5c36a8e3c8f7b38b43688e2e872b0e545b9420f841e30c23dbc1a5148505360a688cc8e1b181c38647ab825e45da3bdc16724791d1e01a85f9086e22ba399c28316791c9e2a392128e1f1dac33989fe8b6313cc2d846f5802e137c09691e08073173c01c87908dc71c8c0be85471f6a1c7c0b5801311551a1e45586951f49132e2c6853f18e2008438a87b48827132c209467195622aa42408aaa890f2b542438ac08c8b29242478a4c89671c1c877802689531364254841d0d0e4694259463b8e0e3bba2d6c1d30a8202122b2c2a902fa13b44444553925a270c4e980731e7915263c2877a8a3f0dec2d843898e860e22285c167038a0a2c7fd4249849237fa271c4e31c8a090466744e3849e090c65c44cb8996393c1208cec8997093c49844ab849e090c66144138826388a003c071000d10be1248d968827380c1248cae87bb42dc292822085ff157c89b42e18932041440288951b09088e64782511b4107be2be8b0083bf38ec7058249196d02be1238251195102a629f81ef0a3e088c5fe81ef0f7a14fc0ef85610ade15cc3bb82c501524a942df87290e4e16b45b6865d051609fc17f8b5304ee239c057422f845e2eb41798bec845f0b8416f8ba881531cfc3bb8779015102be1178573044607bc05787bd0e7e14fc4c387650aa619c431292c485ff1de42d082c5070e0bfc7cc43898a7e1d9217fc2c503c219140b2818918610b062c6866084471ef429f82c1044616fa160c7bd024e4a94111c56103bd07be0be931f0283032458d412b8696049606489d0815f1ef429f80af140215842df86f5218d02be371853f218d01de2e2822080eb0cec31d402989b201d45ac827504ee01d426c8057028615b42ae8459158e02bc095814100522b6c03b92cf142e04942de8d690ce61f2456e412589b215b42ae8459172a2b1a03bc55d0052136402b814300ea09dc2b68459158e02bc12e8125012e38741c48b94805300a426c8057028601d413b856d0aba116456380af0a2e01dc12e8125012e0266789822080ef012c26c8057028601d413b812b0ada157422c8ac7015e07d426f8099024e133c383856d04ee157426c80570286116403a8ac7015e04ac26781f50a2a11e4144828300ed00a626c8057028601d413b812b0ada157422c8ac7015e07bc2678125024e00a402580988053136402b814300ea09dc095850b0aba05042b68459158e02bc0f784cf024e170c3aa81250a2a145c28c85650052269c31381f50a92)) (q (ReplayFast.packedGroup 6 0x35b22a9c6ff0e0a0c121c3c3871e35103620680d2836706940d9454b8abe15cc3c9451d870a1e42267ce8705163532266c08d01a512be7d180d2892b16f4683448d89420f9e20e83cfa1d6034a1cfc58b129d0b0605480c920520b0423f839f07830d341d7439f81922224160c0c920522c6c160837b09290b060f582c08617219459342c1a052034c40a8d7f058203241d7881f061618e41cf430b819214bc8b388931f8e35fc1c583c107ce0c2c1cfc0fd14b10c2e0648d7f071601cc2338a0f061627421c7cced0682333a1c5c0c9155507ae1a581eb015240a457141eb81a614bc39f8c7720521ebc5738ad511e6224c7e381eb058703f401c41eb9652119c50e830b13bd034e1e780d3071d058e0b1902683a30d5c4404151987200e2069c0d315861cfc3d9815116e229120a8c0d3158602a455e8cd715761ecc3b881ad1dae223c78890531169034e0f584af01a61fac55e40d3819212341e780d302f216940758ab902a2223c4588b7b1f72291454b81d1246d05461e780d3091a03ac55c84af02f2054476982c3114e274a075c48b0e6e22cc81340d3891a0f3c1cf8a11148a48d41e785a50a8e0d643b789410d9e12bc0f58f4b25fe1c8c0698abb215a3aa44e9857d0a52128c5bb911d152e1cd4075838a873f0f3c1cf82db24690e7e06484af08fe28448e7839e895f0e3c1e7413f827e0ce439e40218e4624ec01041eb83d60f3c1a584af158107ae26681ea891b0aa455f41eb819228440f281eb03a30f3c246876f06962b0426781d1113e2a5a0e8c3cf03a22afc55e83590716229c55b88c701b5133e1e7833d057200e2266c3cf246a28441e7876f113e2a5c6c3838e895f0f3c25781d3148a43dc54b8d87246912be4a08abd091a3d2c55d857d0a52473c5bb8a45152e0c363a1830c891b032423f8349079d05d628a856d02ea3122230c37b16790406846836502010f3e0648aa6873f3d2c55d438b95722afc1c5888f1c6a2b0c1a5923915810e2e55e82c107160e3e1a58ac087172afc1298abb1282168c55c923915861fc43b784cd156e131c91a42ed9ebe00e2165c0c903d5060631c84a124b1048e19982ec80c74a1c47988eb0c7e277201cc39f019200e4091806314d20d640c08a570596223c5bd8a3b11621dbc3ce8735124e0e2c186c16b0d6a1c8c46a403982460e7c165803914c63b5c1a48a611e9601ea165c0c90072048c503818114ae018c534834b14ce0c344478b7b14760dd444b817307161c8c16585a91e5d0c3601c8a630a623b5c81385ab14c215fc52e830d2522296a186c03914c64a1c24e8485139229942a78a5e8303048c0318a690072298c7dc88df11c6204c65f830d140e14c476b8181073e3e84530430d824600e4531806314d23ee44718cbf06923b5c03d8a611e96245a031c46106ee0e3c01c83cf1476048c5318a07061a299449383570692220403d8497073e018c52e4461879e28ec091838f140e00e41868a6514c6249c52b835b1eba22043b8846125421e2447d43cfa0520e7a1c7c39f01922be41c5430d9f7a299c01c866f18ee0c32091c0c914b104760af848d229e0e3a05dc729174100e6064803914ba3cec532839f14b21694054853f0f9240fc3f580bb14d22eac7728a5f13921a9c2aa8a3b11ee281c09185530cea342c52b828f023a3fca01cc39f0f9200e40548a6880730aa4064839f00723ecc1c54039819229641cf858d007247fc214892714b613b48ea8a610732317c3f5853f0b3a3cb4328912101921e641ac838b1d423eec0e0837c807303243cc839f0b1a29642d28a5f00720aa44e4887f257e1a9c52d90dd10ee238439b403981920e7c21480f3124e0e2c2c6853f207e1c8c0e88039099d0e7e064839e875f0324559432981922aac2478ab086470ca4191439b819221621bfcf231b010ca617a82f31b290c8e72182f71af10b7e1af854b07050b560b5816505a90b260b2814503390b0e24b849d156d0b063f78abf15a6121457042b786b24b4c7cf425b8192222212ad1cf15b907a61c88790838b3a4474b843712c505d6145847282e3389c7588243050a39420aac6ab0eca1d041c34077896e01da0a3c39105863dfa086c3cb1e11018e3b887890e3a1cb435b90a6800b45340fb8063095d000e00180c9000a0c1c469847e800b1c8c0024055864e0b242f7400581921a5402a8785000a000c38f874f0e2a04346b7847e821b4aac40e878d05124a4a02ac11d0d2a23bc002800303ba031405e80c3085204343be80c902e2015415b80c91f1e307c14387ba821b1df421486950006001402a85cf023a23bc0ee80c501862c5477290e1028e05540e281cd20ee0a3c0ba80fd0aa63234684810d196d07160648173183d055606481e11b4e07141798d6c828f0324477877d08521a54001800500aa164c2e789890dc62bd202acd891c4a398c0868eaa800b1a540648593028e23bc2e78155000a2624371837c800b1a540a388ef02aa3cec0ee85cf1dca000c58a90e1019201540618429051a1df40ba81e9058209543be8d9111ce246412d88a91af60014120823d25c10b063be8e291c7e1f7c454826d0b920a2c69f425585e6043475b803b104609b42e4828b1ab107a67208ec9021a364a0bac1751ce107166f48dbd1bf200ec78f87de82e307ac12a415581fa051c34a81dd0006) (ReplayFast.packedGroup 6 0x2bac0918333067a0ce4551803908fe1d2c2a187ed0c9e2ab482887090e322b7460183ab027205ec11a869b212a0f0a091c0db1136214425183af0706048c551835b1afe293a091ca1d0b4a03cc1d786e303a2293a064ca1d0a6216941d780f30f32048c2fc8aa301920b7c3718a4e81930cf4996803880b32b9c56680db113621442d283af0102032457585f9019e0e046f1828d050a0a2c13f8dfb1b6234ec6de86a50d46016440540cf875e0d641c140c9913621444478f11075e1ea452780c906ae0e0a064c3c50d96259c04083af12b24b54064808d010e00e401383371ee6051423f40c98f52293c04083af1dea0574423408185520202045c1db00c50206040808b15462bac06483af24560d247dc8a4f08fe238c0e98cbf15c617e476b8d5f15b9022e06480cf00c6076c571808b01a605d456a8185093a1244573854f1599061606480cf00c6076c571808115d60ebc0e7891b149d05d606480cf00c6076c571808115d60ebc0e78a4f0116034c242891a819f1d0c06485470116034c0b580f30e6e033c56a848902ea2b8c0f39287113620241ba8f5f064e00e4216841b0ae20cba0bac08b01a6033c56a84890e8603240408aeb075e074c527835f01a2155480c8ae71002435c20d8038819f0b0c04580d302ea0aa457380c903a6293c31c807109420ebc0408aeb06be1dbc0d28b7b10be200445b8f790836041436f86dd1dba033c32a84f90e8e0fa20bac08b01a6020457580c9075e2b8c2979287093e223c449889b11623f1c40481750072106c03880cd0ede0d64991879d0d42140c4c7818107c6392c573892b245105d60798f5f03cd022e064808b149e0204575817500c6076c57181851c9609520c2c25b075d05d63a180c9075e0204575808b149e0d7c0b580f303ce206c573855515aa12b490c829f21ca05d2045c3af04b603244ac87a4810303241d7895901022a8c0458a4f03d61e944c7408b835a02a400d81e6810303244ac839501522b8c06483af12b22b9c0458a4f06f6059c0f583550102213c39f8cbf1dae2b74694825a81033e7c1c180390656020423f408b81522b8c1d781ad06b6079c0458f1119e1022e1d7884b111e3e7c76b80db11e600e456e8acd0116034a064c0c9015228740c28aa3075e24cc5754185819202a41d78aeb06b21dbc2cc82a915ce28740c28a4f03c2069464081a11d020d244108ad508fe2394070879f0d4226948f992670abe10546748acd18962b720c2c35903ae0dd40318f5f00720cf4036818519b115162a280d28bc7446465345dd8936123c56242bf8bc6179c2ee82bf07351e8e2a3814b1fa91cbe3aa90f28dcb1c8c622446988d2034a2bec57d2069103e20780d2890323ec564848115a112ee25d80d28d7b00fc58645a9967a17e22d3c73f0bf1140628984bf258d131e0b3816d82da205a254c6310f790f8669980f51a35083e1078026801300241a08c4887bf098441a819c87bb09dc22a42ad918e409a092c15f0a620cf4156407b878a034a031c125069201ec1a589df11d61cac03185a8825748640694063824a096c1ee83e101a604ac09289db09522764294857d00c627843b7835911d61c8c616802d093a169c8ca83df111e140c4e7818711622fa40b9932120ba0dd47f9874d0aee1b921f0c12b024a276c25489d90a5215f403189e1185a00b41f089c301d62ddc4eb86e3139d0f8609589db09522764294857d00c627844758b770f4a273a1eec12b024a27544ed84a913b214a42be806313c21dbc1ac8ed716ee223c4488893139e22c47788fc710261c8c280879d0a06131c06986bd1e86139c1f083e3027218d403586ab07ba3c6c3e389c305964ae40bd890e898f1d0c09589e111d64a7401687cd13ae1e9437144a980c6044409589e113b63d2c2c889c30a6212a44ea857f16ee273c0b9874320a233a484083ed135112a60958f4b13861cbc031811113c223ac67c878901a615dc254888f11623ee426389ce8953276c475902711e6121401684a913ad018e09589e113b6271c84d8b7b239e15fc44789d913aa1e8c03180d2825704ac2d4812515f2096a095c5a9024a1ecc095453d8a7a034a3d7d2bd01a50f3e23d8493079d1e460fd81f90e1500b601680d51f0e0d4c3c88ae101aa00b43b8837b06ee293455081a51ffe2b6c3d98f52805b00b440a405180a2034a3c8c0a901a916ae74a823f1ca510c62d585870c51071621881c4823304640ee478d83a64852064c0c911e90ad606482b48ef703243db477381921dea3a2c0c911e119c606486708acb03242b2447f819211fa370c0c90dc11cf6064881e8e6f03248da471d81923c5a38dc0c915e91c160648c1e8dfb032459946638192198a152c0c905491bd6064894a8dc7032491b46cd8192225a35bc0c923911a3e0648b568cdf03245c041e78192079a0f2c0c903c9078606481e08cc30324511465181922aba326c0c9152918a60648aa88c3b032450745f981921f6a2f7c0c914850df6064837c8b571dac5d29068885f462c127842e8b53032442089d08b2b22ac00182710bf9050e2a192ee80af136402b814285d3032455a42dd8112034a025c0c91bb2012c6d382e708fd012e064804b05d21bf40bd825d194d012e064817d1ada2674443804b004e04c46e482dd08fd0bae6ec82e705d60ba46d38dfd1e26))) (q (q (ReplayFast.packedGroup 6 0x104637f8548881715fc23244098bce1752203c695121906f602481bc87830d241e044058c7e13b21e9c6951355024e1e9809288070f4c26943b587a60ed21ddc3d307750ede1e983b681a7104406944018812034a1ffc40b01a50ff625280d287f30fe406943fb87f6034a1d1c3a301a50e9e1d380d287ef12f406943f58962034a1f9c3fd01a50fc61f980d287df0fbc06943ed87da034a1f5c3eb01a50f8e32580d287530ea406943a5874a034a1d6c3ad01a50f8632080d287ab0fd406943c9880e034a1e3c64701a50f1620180d287870fc406943b98802034a1d7c40501a50e561fb80d287270ffc069407f80fe034a043c08701a50e3629b80d286cb0f24069435b878e034a199c54301a50cae0f5861e864f015c42b431f86ca222a18cc31f0d890b960b986b485bf24ec35d42c187964a0215ac70f00b1077e0ef8649049e40b214ec7eb207e12d40f040858b12021467442358a2a47920e1c573084620ca042c1730e8614fc2568fdb0aba15b44a790eb1dce0a7404241ab8efa19ea0d3c64f01a5061606984c500c505662658d8702f9053626180d281f312e406940f786960162046cd2d19de3552044c08918ea03dc63f408981f203ec689407d8a4a144c079807d011a02242c687c9231a1d7437281198e2a05f43da408981e601f404440d59aa634ac07a8cea8113023404482ca812f0a0c3784089855214942918513003600540c481ab12721d8c0448f330f920e1487881dd082219a43338b88811b144c00a8607011a1434894903f056a0b2a046cf33009a0624805903f059501f62e9807d0c823cfc7f28f3280fb006c03e81dd0113149428987630f161d9203ec5250a4608d2011c023009e01f483d82c680fb42d40278615231e13d401183d503ea0be403e8795064219040d3407d87aa008c30a81f50581008e85a83d50a6e013c30a918f03ea1c841908762803742d41ea8537009e18548c781f504ee0aa426d872119ae13b419082df0ec50056021801b002a185485a83d5231e3d2c0468968803b008c00e82e71ae5005602180150df61844799845a803b008c6c14015803600547a58995003a15742b78794803b006c00a801d03160c1a00ec01b008600547a583b7011a0ffc03f811119821f3c01c81110e8647847758306802b006c66080150d021a444ca853b064d00560be801b1982010c797801d002a01f4044807f011a018c8a380270072077426f8165012e1e543eb855b0f9e463c04485d7055209fc14081850e863e3c23f82d303ce0b9204bc77105520a0c13e81c301aa177423f83391c560bd475e407d803a00540be801b1982411c2c884f10a7638042e0818b029a01f4154839300be00e430790b2803b010c1fd83b90bae24f423f40158232007407e8014803b010c00e85cf02fa006c1f7832b02b2062c2c88bef0cde0c84389401b80860c6404b801b08b618440ab832b91a611fa08cc2690231006e00d80fd012e3fdc4ce8f32812f0cac07e801b012d0cae18c804306560ccc22d43398daa090c72a86d11cad0cce396830312420c1a197c5ab1c550cae1ff832b19822fbc7b88775064d0cae99b8995198214dc348832a8633330430a90b507aa14dc18c832b8d020c9e39087d886330f540218615231e42d466087210a6e1e543ba87d883771e1c2fe41b9837206ea16fc6f5058319041c842b987c232620dec44508b506ee0dd81bd06590a7e28c8c52852f0a5c70282451c310a5e12582411c91095631c8038846b0a0c18c41eb83ea07e400141db8716122c32841c385020a0c77441b78c521264328418580c624a456486bf159505d678888b10f3e1e74350850709fe06dc5e78882810b070c0df8a3481033b94069405985520204042806303b62a8c02c9327149d01660ed8aa3010a018c02c8ad515ce05d457586a701020ebc75288b7030a00e4995833d143a05ac7b680d3090e2efa0edc17515ce2bac1d7835d00b22b5427288e510a23e7c01c8185810a05ee15c8062810b05d4575805915aa2b9c04083af12b21554527817b154619d47be8a1d06620cac01c847f0a8e02120bdc05915aa2b9c1d7817515d6155452786a701020d641ba8c19051e377a0bac175149e016456a8ae70036018c2478081071a2a8c0548ae3075e07ac040895917ea0d540b18a1d02ce021c76f417580b22b5400d8063075e02a44cd8ae280b30164091c01b00c5033e1468dda80b32b9c040805915c6033c57581231706293c0bd8a1d0a8205d490b80cd159a126c0408b7b1002040c03590ec82f702045c18a4f075e057c78c833d058505d60678aeb0102016457181231706293c0408541242e2b340b58599075e1dbc0d28b7b1d0221ec4c78845104a2b7409c8c4b09ce105477380d282472bac1d78959154648ac527876f056e0d2444f803908fe16b450e40cf80b202a457140c9895a034a02cc05901a64a1c4478f1101920b0452783af019e33c455140cf875e016406992870192223c78882c1149e03cc040874b06ee320407e87271439032657380590192034c94388931f8e14bc25185a5075e03cc0408aeb0bf237cc1c084d51bc60a34145828504fe37ec69d90b91b6236f435286a3077e060414b40c981a64a1c44d8851075e0e0c06480cf15d503261d782c106ae293a02cd277078a2b9c25183af12b22b3402c8a1d0192) (ReplayFast.packedGroup 6 0x1c040be8567087a107c15e835b0e021d3c3aa8527081e0b54020805d04ba023a208c2550b261a54023832b81fa442a16bc5930d2a15b402b8458826b095416b81351e450b5e16b82550df21a540be832b0ade1dd43b8841125563c8c09986530836030c15484030fba0e12329c2551e46003c2f1c6110e420eea195c7fb1f021be432982f685af095437c82d685ef100c09142d78d2a1d643ab87210e3e151c7918017001e0eec20d80c301e607842f142558b261a540be85df004a0b5c007847f05ee0ccc12a8143113209d449e42f782fa177c16b81330d2a1e242b482d30ff60bdc3a1852707860fac1ad8899109a09d430b42f78b261a540128cfb02fa177c16b8133001e0b4c3fd8f2f0b9e1be412a832b0776226406186f70805095623f800f002e095430482ce84ab11fc12a820d0c2a00e444c80c3012601c43888d0505ee322a388c63909a1095623f870f055203f412a802c8df31a5437c86f28e1f35d46c682f31c711be60be840501f21be430883bb001e3c8a37cc5930d2a1be43e48f41083605648f846f980061a543e4827108351bce3e485ce8c9f021c32746e98a46063406946e3a3c20a5403f80d28dab3bcc38088ec8d8b077481f865e8d7f01ec06485e7051e304235dc27104ea000a35ac02100b11a9615480c9005a126c01746a38fd60162348c1d70b82157c06f84730a462f0a346c03f01e519d607285e68cdf1f24464466982ce074c0658edf0296193e03f80268c970a040ee463d81de179a30fc5c1005e128429e450989be15b42b88509004d186e37486270545144e0b3904280271c8c2ef8789230e1dd410a80130fb1134e2af909281ab05a4269408981120352242c62b07a1113e1ad80d287b7110c7a643d98a26148c20043c18c420a8a102d303005e048c102873d024600bc15dc4a309a10816154802d0946123c24d8ad1159210741e98275090902862f3807b0141033e30186050c9500be6e7802f104609b41618205048a367c6dc823f1b560a246f782870b9234da017c2451b3e00bc6f286690075027e1cf85f8805f0814122802f0006033c04f82791bda01643c08df30eaa37c204fc09f107610e40178429048a367c1028db91e4e347204fc02f040a36e404f844f1a3a02740f886590ce9027e04f8dec805f033c1228d9f19820aec64e802f078237b42fd8207104609b404fc2051b72479c04f83411a6e0a2c6ed43c1819e330464e8205048a367c6dc82791a3a19bc69b82871b560f641478dee819f09146f582051b720aa40168261019e077468e860d07820aec1a08ddb07b6265464e866f051634da1edc205048a077468e8d9f1bd617d40198207104e193c0fd83db0c3637cc1c684e1048a367c6f585f50efa1a043c5861f1be20d6c38886f90579186e31882051b72091404e8d9f0bea00cc103882304da20ac424802d234e01641cd873d1bde0d2c6ad861b0b922da430e90210c790f060678d1d048a08146f58d9f0bea10a400182451b3e00cc1028db9013a0f0497c82068ccf0d9446780d2819f0aa413c8ded005a37ac3688def019e08141a08db8857709146cf82f505e637c437d8d6684c318e41614245840a36e45e88bd304ea09dc68e8ded048a097402082bb1bd6182413086670d9e08a46f287170546188431187c30eb6233c0498122845324041144667857637ac01686f31be50aee122825d007209dc6f68dcf048e36ac14486671bdd091613b8ded04ea34741028db9193a19bc69b8dcf048a37ac1288039057600b436886759bde0d04067424584be0a1c6d582450071081613782711a3a367c019828104e603f4141827d1a6e37b46f78dab0bf6373c4da82048cdf033407a80628cd30b9c6e746678da21342327cdb90686370a0cdc14502ca066a04ac8cf0129192e6fc87811bf919261a08c9304e609bc13e82830955191e03d83f507fd190635390a88c7f04e4384889c8c3f100400a80d2875703e43d741af875611c2039c07311e6127431c88931f8e204c7bc81ae8c1f1d0c29345e7883a127a2ebc4ad01de43122eac39f083a01ec82281288b5b0614318459581ba30622bec35b0a4d156e02f80928a9f3cec016449580e2128424a82268a93233c293809307dd150e78890a08a6f1cfc17783d50329146e03d83f508ed13e601384bf230913d6395805889e3151c7ea44ed811612244f444e581860f4a26dc68d0059135630883ba89a70d9429344d1855200b21c1c82d070613e446c44cb80f61002262c35b0801130e19981a71e35130603d8476897b1ca41cd44b9824600b425ac4a306aa058a258c33300f6034a256c0ef1fe512960698c5107fd127e03d847281e703cc99a409381e6024a24cc0f31e9d12460798fca880703cc201408f81e6023a245c0f309a103c607980f0859703cc4c841e781e6079a0f0c0f3059504a607981e080c704a403143f787ee018a1fac3f500c50b7616e80628187030c03144898982018a243c4b500c5045608a8062824f049c031411f823e018a090c12100c50386070806281bb037403141d783ae018a06fc0df00c502fe05f806280f301e403141cf839e018a041c08300c5035e06b8062890b1a542ca446584fe1cca217c51b184510b6035842e80ef24ec03b431986ee0c62172c74305c9080e294857c83d7090c101414783d6051a20dc5931f51)) (q (ReplayFast.packedGroup 6 0x16432b801b085206ac3fe87968047008c02c40ff855206f46728cad05ea17fc091802d03d633843c081ed19c6195436886d319be337407f8cc904e231cc019820710560c4c33d8429125a143480583f9009a1fdc24840ff805a07ac67081ed19c61b4c66e86d119be06f46728cad05ea048c5af8b6304ca077405886af19b600ec41182d504da10d421585c901fe0d1c1a288050ab107b62088283043d07ae0de8ce5195a0bd42ff827304f233246398033040e208c13681eb05ae08320f5c273199232b40de8ce505ea17fc13c8c730066081c411826d013a0a3c0f8865919c506f60de8cc904e209540f58ce118e607b417b8058842311942fc41ed837a33241378cad03da20a421c827118e600cc10842f799ce10cc3398cdd057f1bdc01642118172026c1408c7c83db06f4664826f195a09c4639803303d633842fd8885040e321c3b38e4c837b07ac67082650cae084465681dd0bf607b430882bf107220f478e8313110a321c27586fb037a10a466e86790dae0bda15fc1eb19c2471c63e834107ad0976016867300b107b61958cdb03d6084467083d303da1bdc67341ed99be32b401686d119c60a241478cbb015e07b463e421183d609d412e8cdb125a084212ec04f04ba03f405b421183d6338413a8c7304aa00d443c83a109c2260412e41eb84ee07ac1398cc883d70974656860b04aa07ac49a8211057e1bbc67342bf995a337c2fa827918e6099434b84291e4e3b343fa80af04da18b419f41eb84f231cc132865b03d632ec1958cdf057e208c136833f850e083215fc03324460b6c15f41eb8cb6338c13c8c73013a471441c81eb05ef0cac66f42118dd632b413c8c73013a0994305825505ee1a5c671842904223c9a12ac2550efa33841c2827504de31cc664809d0cae1d1c66d801b067e00921c2cce10656337c65683851992000c67384070da20b5c6714411851a3362203c32b19be17c43be802d0cee1bdc45683d31e3a1bec4428c86870b33846738cad04e231cc019832b070a1b3c37b86e719ba0f4c67184330caa17cc16d82f3004a1bec64343858656337c01686d107090f5e1458cd887a7337466f8cdb07ae10321c2c28319c50cfe17d825c86571d5467342f799920b5e146834119b10b56414882b08720c4c7938c7304f233843c0891884bb0d0c66842558f16339a10fc3411991083663e8cc90b92338a105c05f011d078e0c481e283f70a4404481db868234420abc93b0eaa02ba0a4c1491cfd051e0fd81f9028e05261a0833f1cc1051e0fd81f91cfd04ee1d18400826b14f429a83ba820f00941cd40a78c72128475f407786661002012c2a90049012e19486b904a61942023ccdd01ea3532012c047207e00b43be8025009601dc0bd847f03c200bc2518651128628643ea88c2812307840174077805a009402580770e3e3ccc23f8047207e041c2c9869502fa1a142a380910ae6107c2a586f5070a029c09a801d094205ea09ac20b077609d448440a7899a113a048cf330b261a541e98451018a1bb41dd8165099a42da03bc47f008e40fc34a817d0bbe1e24269877509ca12dc048814900ed02460f0802f094604d203bc077041a1ce2025c6bb014e011c34a817d080e24241e98a2d02ae2bbc026856d0ace107c2698547004e0e143a7813b02ca15f2012c47f008e041c2c9869502fa012c012840712123f8c5168aef058e0134013800302620972012c04b08fe011c2c98695028e1e240128091058e1ce20a3c04b018a4ab4053847f020e164c390878523e21acc3d580031ede0972053c0470d2a05f445585cf0eea17f404887210e3e0e1406291770276055c0a185c502ca0b4a025c47f008e40fc01685930d2a012c4848fe3058e00741a481da8097011c34a804b23e20b1c0488788809709c40014047808e0aa4137804a811b1f24343404b8246095423f804b008e029c34a81070e4226b438f821f1156152c0a3856f0ad20b540ab854715de28b44748f99203e059c096877303161c14078917701190b5614082c0843f041c3e4825d07fa09c410f425d84ba0a0c57b425d86921c7212ac0a71ade11fa10fc5930d2a100c09d909e826b0d24328410f8a8a14ec1dd404b808e029c23f826f0e71011e2c9817d0006043c02585df0f121dd4023820d02f62334154817d03e6100c19084b70219011e2c986950006012c26980468097043c00185930d2a012c8f882c708b21a1c37b841d0f920bda025c04b0006184c09a810f04160eec0bd85930d2a087c3e487c70806107413a8458843f05f445587751019012e0bd853f0eae151c0f0804a826b14e40018721022e2c82087c33300061a540be81350bbe1e242698775021e08343f3410f8b261a540018047808e087c1638275021d04d609a80030b261a540be8255070a1f1419542558eaa000c1ad8255009e010420742558656000a09ac0030b261a540be88ab0b9e152c3ba8047101a442a053c255014e3c8c09988ab0eea164c7a081350d2a05f412e87430bb20b4e1ad8c1484bb04d419940a7826a0ccc12e800304e2095405381331e45029e34a8593014e116420f85670ada095409a817d05a60d6c1c242d38e02149c3a182d2814f1be412e8255026a0e9c1f583fb0e9e1fec38080a702fa1a242c98695004a4aac278874508fd0976208827505ae0954309813507ee) (q (ReplayFast.packedGroup 6 0x8e13b8e9f0f023a642de8dd6802709bc15040078046004c003802b013219bc054805906963cec30e85ef05d202cc061402b8046001c07c903f005502ce080807b1df9025638385e6805701640098023000e12bc094820900720e8c02781f501520d2c30e86b905d214b459182e50c99001e0118f3b005a18540278135002608240888057077602cc15186250c42188c33780a921c61ca46088095007201640a1800700e200aa0a1cf3b01320d2c061c61d0bde1c7408082e88167185402783bb0e52185402783bb00463cec016801304121fdc17c80390c7202cc165807119aa0d0c1378cce8167008c30a804f026a162c061848904ee115c20f87d8813312240eb84a880630d2c30e40238246004c0f0826f04ee082400982750222008c02786150286015c0fa82cb011e0fec46785fd040a1d042e2873f25261d3c42686e7013d008e011870b1da20bec17c80991bba358c6db8d1b1bc200c43c081aa81330e041a083150c39008e01c80230516026443a807104a202cc1a18dbb07f23442059cd3101ea345a04cc04f0c2a050c088805703ea0bec17c8cfd0776026405981330e7e1d0c1be41338ec60fb429340b3809e18540a181f50a4a0c6c099876305b20f8c1fc85df005a067c1224099813215ec279409982da0d9403482250a4d008e68c8dd3004636d2009c2090222013c30a805703ea043c0598013043e0fec16e807f0132063c0a2818b03361bb42a4842108ae1a0c2e2409984ea07d402780b30026087c03f82dd07f6185408782090222015c04c81670a922c742e281b90d06107c2fe85788133004c10f82dd0132079c009821f01660fec0cd842104ee115a056c3e509ee0fa204cc615009e07b400980b30c2a044402b81f507f612bc1f7878d032a063c3a080990aa617a41064099822207d404c83050e0617a415e841f0af2115c05e8a3681331d3c1d5401381661854027810f0412004c0d480ad043e12bc07c86e901a6148404c90b6815b013c30a81ed0c2a013c08781bb09da015c0fa80f9163e3f5408880a9216e1c141be82c902d2029404480ad004d06ee79d8111009e185402b814f07761ef40dd83aa835309d40d441bb83123a343a9870c800f128400341a98026185402781ed01f209dc2fe416581520ba2009c1a9043e1854027810f041207d40098f130dfe0b240cb819d02d2059c37681e707ee17f437483e10bd1004e0d48577043e0e8c15481f5002614940b4816702d6059437681bb115e016439e834b0d7219342f7877b207906ee30a81f5040606ec1fc8220840717e411083e106d1004e1d1839704061854027810f0222015c0fa85df08120c9c0094203a616080a0d4c275043e0e8c0598615009e043c1048057072e06a40b4819d02723c4c3c4820380b21cf41a582030d7106a6104811103ea0b2401384210af206a411581e7032e04e478982770f2a115c02c873d08f60d2c5fc86b884570fdc13b8f9a843f185402781ec841b09d42fe413782ce079a059c2a90b261854027858f0776162c225844d0882158c2b080b3024604dc137926b05160a3c2d44137805a016409b84a3091e2b4407385e6826f496c17d826f189d02ce10480b30c2a013c2c783bb05ba164c02c844b0882043c088805703ea066c16481cf004e05a406a8365033a034c789873f0ea61d0c382837d1d5d02ce0168615009e163c1dd85930b16110408782090222015c0fa819b026e079c78981450cea009c05985a701a9067e251873c826f1854027858f0776162c2b1810f03ea066c0f38167033a193c4bf81370c2a013c087858b0336079c0b3819d0222015c2a4844b0ac207d40cf828f0379067e2c5819b03ce158c02781f5041a19fa0cdc615009e043c0cd819e841b112c30a804f0b1e0eec2b0810f0222015c0fa828d050a4a4c10682cd02660b2415e87410a910836013864f1142210a0f6d12d0775067e30a804f021e07d40138169033e193c42283ba83d7171446741bda526171207fc129095d03ee2e28526816b00b42f0871d067a47f41c1852d15bd02ce02c827724b6027625185508057110c2de90748047008c33682650162077400080b505f600ac0bd89b6805700ac07d80f5016602741a084ce813b19b413280b103ba0274462883910761a7c21c80b9085210dc1a082fb0c263a1402782c713f23d3411e82571d1203fc72340b38cda099405881dd013a479c07a80fb06a6133c17d802b107220ec34f8439017210a421b80b31b9a006c7bb825c81670bec309828b0166013c16389f91e9a08f412b8d4f1a8203fe2f887e2816b008c000834301fe02d4154802d03d606f473a41eb824e36fa0dec6d71cfa1d5473b40b581ea02d207fc3411ce502d61458d4680470274000802b00460d043c08e8f01fe02d404e86a88047195c04e87470cda099405881dd000200ac1a088c5107620f421c831318d202d405c80fb0852133c0de828b0046352a0dec657013a1d1c3368265016207747428e8f1a9227e42fb8677051e199207fc0f505163542059c127051603d46a54001824606f467280ff04ee09bc13a8ce1199231cc2fb87810cae02743a38cdb068633440f58001006202cc643867b05f222a41638311047a097c12b8cdf197608ac1848cf683d703fc13a8c7304ee33841378cc90cae06f46728781013a1d1c66d81ab8bee) (ReplayFast.packedGroup 6 0xe9c2508176826f001c002812301fa04dc01c8043009205140a6c297044d0516154802d094217741f684c108e20a0432f81dc826f0aa401680fd0246001400381370071050e30686110fad04de0218e110942126c25183a70bba01ec069853d159104d634a8014825b163c73d8106822f1d5406b4097889a162422d407da1e60b3c23f40658c4e113a006c37111f90016161800d07f20fec003800505120a3401bc41305060d0404b4005801a00dc0a6802d022e16f403283f907f6001c2558037022e0a14003800d07f20fec23d8005235e372a002c037022e16f43f58037022e16f4142800700ca09f40ee8049000a01f438d800700ca0774006803701f20fe41ca8f1b097a459203ec0a9006d019601b8065015204b2032c06509b2003401b80f9210e0fe41ca800709be145c3e4875d0e4611fc791822e80cb03f401b80a900ca00340c280f907f20fec1ca8007007204b43f587c90252077c3e487eb0d0218342ce81f7080a1a2c187829b037e01f2096c00d006e05340168185019203e4093c0590696047e314838b13de0ba2088c34b0e39019601b80fd001a03e41fc83fb072a001c08f82b30072167405790ed0ffe065c85880650ba6044208fc0370b7a045e07e8039001a0fe41fd800704f5044602681890df644a439881530ac9030e32d92b6806f00dc161409789c632ac1248e0c806f001c00683f907f602bc11e8123001a0fac1ca800703ee0aa4143828904fa0a140618037012e0784085c5a31f1e059c2ba85770a4e11e4112848b0292000c2d4409787d6072434e8575074e11e42454037800e00341fd83f902460aa4016827d05120a1c04b81e7021600dc64f824b055500de31b80368217079c11182aa806f093c6428c7b1946324c01b82f30fd1030e00683fb0246025c0618e3703ce03661438285053d030e091800d07f20fec00381e117aa2d541278bba812f0134091800d07f20fac1fd8395000e025c0f081e70312168c057827b03ee1bdc144828704fa0a14378829f039a122c293857708860e940de40978246003400383fb07f2013402783eb072a0aa4144828704fa0a14385809712420ea41d184eb09164adc3ec4097a1623fe47678762809f462c21689f0801b0034093800d009e001c0f3810b01b2030c1db83bb088a176c04b81dc81b30364006804f03c2001c024804d0222110c0ee82a905020a0c20190bf2171044602780c68217013c08583b1018d042e02780c70186003402781e7000e11140ee81f9012f0aa4140809681b3003402781e1000e010c0c780c301ae184484581dd0502010c003804f001a07840c780d70c22030c84581dd1272079c1548097812e100a06bc8d3060e11fa04bc27f012d0036006800701ae0444024810b01b1044606181dd023e11148e140d981ae013c003804903ba110c06c40d781ae0aa4016800f0186137c00b804f000e09f41408283024603f424884030072024c21e90b90b3e0b0425585230a421c3206bc2a901ae010c024804f005a048c2488403087a0ecc07e827f050200e416082b900e20a8c32440d781ae001c08b847f025a044413082be825b0dfc191400d801a048a088c11708fe0444303900b0eaa33f41dd411780ce0c1a088c2db11fe1c3a006c2a9001a030c0278007022e124206bc0d7000e01340618111022f111413481dc8223013c15480d98922048a06bc04d0186013c0038123018e111421e81dd03f203f413e828105060aa401c802d080618e42cf84b324ea0b0411a90b9025a024c290870d2315031e1548490818718341ed40b38c721252042c6fd0bdd013e02780850c1a1a547a683b5009a3cca042c04f010a178c37940858246013c042866f00490216003804903ba0134021800f009e0aa4016827d04fe03f401c8071010a0ed406c87f708fe3c8c3e48378810b010c0038607231a104c2de8648809f134402c847b072e1b3c0278489094e03f401c863900e202b47e3834b11721b74054871c80cf1ca426a405780e20b0a027c12300b211ec1cb80fd007218e403880ad1f8e22e436f8673069618a2011c2e90c522cdc1c54007800e045a00dc6ab05de17e2003c007216a008c6af806704de09dc00390b50046053c30a804f1e9a0e3400d811100ae356c73d8729010a17e429b90b7026e048a042c3e30dce0bfc3ec4067800e42d443e8023800e42d410487290072008c03382770246187400d805903c206dc0368245235a41d2033c007003603da011c0070036082402c80390c2a013c7a690b503ea02a488d813921c61f4c01680230b5a075c03380850c52284c5678a4706be031a042c0070046006c02c834b000e42d430a804f1e9a16b40eb81850412438c3e9802d0152006c02c81f505d217bc3b58b37071600ac326877b06cd00ae03d81110055019e0c280a9022202640428b37069618741c5833500f61934015c74320a226a41f084bf0386035c2394023800e42d410490e30fa600b4054801b00b200e4394802b004602640338b37010b18a419e8a1280cf42d487187d3005a00e401587290c2a013c7a6838d0222015c042861d071601b419a80c9201e1934033808e810b18540278f4d216a0cf41988a15141a0324042812909510266174833d143d008e00d802300b100ae054801b00b242d423d849b0bba12a43148a13159e04a40ea80851531))))) (q (q (q (ReplayFast.packedGroup 6 0x3cec07e80f9007615042c5800508b2107c2b6859d0d0e46cc0c7818d09de24e40788155101d00ee07c812301fa0b2a019c09b006602e43fc87f51e3a09b401d82070b9617ec0f88cf304e6332a07fc2a5000201bc0388661069e289a078d1210545039e391889881570e2c328830b2339028e96c873c80bf1d6c7eb405da4d619fa02dc00707b9014e2ae856d08a5012608980d68017233c07940038156048c07e82a900ba0a0400180e70d7e002c194800700bd002e07e80390156048c154800b00920174140800301ce0e94257853d000e167402d81dd0d06028c1dc8053031e063449c85c50a221522051c00701fa00e402480050299016e00180ab024603f4154804900ba039c35f84af000e001413c80a3029a016c49781d301e103d602d809281cf00b4066839700721284867880300e218e47e380ac8157000c02e82810016001400380ab1e9a0edc30686110c62077408487f68157000c02e82810092002c15480fd0246001400380e70a7a167401680390bba03d4708805b011e00548b581dd1f5e18c42c4821903a602ac07840f5805a177401c83b90299039e001805d0502002c1548123000a001c073807b08e2470c3624003855200b409180050006128424d848f09462b241f38ad080070174140828b0016048c002800701ea000c2d0813501fe00240878b3d0eaa1de449d800d1d1a06fc0f180d6821f001402e82810516048c0018135001203fc024800b01fa001c2d0803903ce078470881bf021e1cfc2a440ff80ba0a0414582a9005a0014306860700c9000e15480f50bf2017414080fd000e01240028003002a03fa07ac05d05020a2c002874880bb048c002804d00ba03d40964135800a00ba044ce331cb2090c75f405d809a0aa40168123000a022409180fd001604dc02e82a9028601340248005000e00bc0b6808f031e24e401c832d06f604d20b6c007000a048c07e800b0092013409b82a9028600bc0b6802c826b00b41978339026a17e4435416d8072078403f81458c720cba02ec05d02ce023a0a1c5a30c0e0ee48d182a3059613640b38e8c826f001407a804901fa001c07f412d83ce00ba07fc227052e00e207ac04d055200b409180050113128424784a309822b42026c04900160aa401680fd02460014003859d009a08d423b83cb122234bc23a84c124ca143c29185210b6a15cc21183b71e9a1c342a4814312f604bc01c404d809a0124154802d01fa048c0028007011200e407a8279067204b471580ff029904b6003800501fa01240268039029a022402480f501fa001401c82a9005a013400382790672048c2d580ff877233048d1812d059503d607e800500720134024813701fe03d46a1823f1a9903fe690823f1a4d03d609b80fd000a0134024812301ea089c01781d305960ee407f8038826f03f40028039009a012409180071a7a347c07a8227005e074c16583b9026d0226026859d00920aa401680fd024600140038089054209cc13882c302a60514113816d0482348a0b6cd4301ea34820a9c339065d0516114810719810226044804d0552048c00280a907161c7495485ee824f1c74717408985860d4c04440ff828a16aa044c12301fa002c002804d000e012414b8227055200b429f808901fe049c09bce2b1c0a091c70c4127800a048c07e800b009a001c0248297044e0aa4016853f011203fc093866d026e051612682431c9104de72986df047e3dec4604127867216aa07fc3b923461d4c5eb80928113232c7198e591d862c648d18243084e265475d404d80920aa401680fd0246001425084c1011203fc150804d005a123c1ba837b00720ca454d82b715ad03fe00282a9005a048c25084c1001607e4134827304fe09c407f8edb0b623e6c2ee40ff81120aa4016812309420014260804c81130014154802d02461284260848f0b3a001c4a485dd06520e942c584af0f1a191404b826b04e609fc138845706ae15b404483ef0b8a0652024c2a9005a048c0028007050e09f402484a10982025e01685dd0652017e00180f6809b128407f85dc809309f4142800b055200b407e8123000a012413c804d0ab60ee4032404d809209e413e8285055200b407e800500ca181c31382a3000a0aa4016828504fa012413c806507e60a1c26081f7009a017c1b48b3c80cb3a8c1a08e691cce1b44735405f800a012400580fd055207dc142827d04f2017c04b85c1044e00b4091903f00720164036834b0c3a0e2c1748b5d0b5d017e3a485f90d76463c1c8845b0e421e52026c33300c9012600580fd02460014026855b009101361438005000e09f40ee860d03ee002c07e8123009a112c21f86830092017c1c983ef0a12049c2b4856b0d6e4a9a093c20b00be07dc093823b057a05ac90441278c5e0654017404d800a0124003827d03ba18341438005098207dc154802d01fa048c09a805f22fe44c411d86c1024d012613e8285050e07ec091400b855200b407e8123000a001c00580490086013409b828704fa07740a28153044e345401c806d00e20e9c26080a9207e17848bf84f10475054e25083a7098217720a2c005024604dc024827d00860a1c1428089055200b40a281db044d04de02182a9005a03f40918005000e04dc01c814d028b128424d84a3074e2b2209bc005207e010c154802d01fa048c0028039026e) (ReplayFast.packedGroup 6 0x24943a892c704010106088853f0b3a0b2c01c807100822c5c5bc89250b861814094817301e1010608885bd008205063aa8ba10091010616580408183030432840f18d9e03c209ac6cf1825049e3678126812f1b3c04b410b8d9e042a00dc6cf0035047636782a282231b3c201410f8d9e4772084c6cf0931041e367848a81ff1b3c25c40f58d9e16a204fc6cf013d00b625d802c81cf1b3c19440d18d9e24a2067c6cf0ce102e6367842e80bf1b3c02f40b58d9e1c72051c6cf20650266367829280bb1b3c815404b8d9e44c201ac6cf1dfd00ce36785f8804b0d2c05540178b422f2a006c2a9002e003401680250d26048c14081dd01fa0a2c3048217007201c431c80f5071d009600b828f000a009407c8035002e00343498fa505162cf2012c017001a1a4c3e5864a802f001400686931f4a048c00b81dd004a0aa4016803301f2129c2de868700b203f401c80710c7209fc14187ad009618140888ec68097185c4928fe9031e035a019c025001a1a4c00b81dd000a153409181e103ce09fc7c74025855200cc016800d0d26005c0ee80051f4a012c30b802504fe0a0c2d48854804b1cb4012404b8c0a1e2402c8211019d00ce0068693002e0774002854d1f4a11ec091858b094e116420a80330c0a1e245d0805906960e2c35c84d70b0a09fc0e4877b0bde1db440c4033894e03e40068693002e0774002854d024600cc1c580fd005a00e431c827f1a72072406885ee806703e401680fd00720d2c31c80590f9237d200bc00d042a041a009c059112a4a6c39e400d800a00cc0068013000a048c15480fd0072012c1458281050e0a3c04c87910e1601742d4873f1f4a0b143bb836904ee028c16c8017001e1cbc97f808f009d028e50191df1da20f84165848300e208fc648409980960a0414582a9001a004c2fc805d9bc60d046de404b81fa00e4154802d001a004c02585f900ba0ff420e82c10c720a8c6fa405d8552004c02580fd007200b400681230806026415485f900b230643828de306960a3438e8dfa80970aa401680fd00b20034009800508f6048c02e80a306f600ec0e485770a9a26d42d4866d08fe1a8436d89fb117e32fc1a5804a81470aa40098123001a03f402e8403007200b404cc059001a004c0918099075e0f1439e834b0b0217bc1c5877b023a4a6430e836121da193204cc12300260164006800508f610a439e834b253617bc1c5877b111e03447878d351a72343c20c86370739017601c802d02460ff420e82c10d9649d40388639054611e464f85230596024c01f8b1c801b0aa4091801303ce001423d800d0d0e016401d805d06ea0d2c39e82e921a2193202ec005001a1a1c1cd800d000a051c091801303ce00ec343802d03c20174201841d01de0b047c7854d0cda17a404c80390c72028a04cc0ef1db6059c11886d50bd5017609181e103ce0ff404c8545000a051c31a906502aa103c341826b083e021c7d2854d0cd60a3c02e4099805a11ec04c86510e3a0bc41c54099800a1a1c07b408d95a22b9454f83311ef900ee32e837b028d00360838013024607840f38005006a35fc201854506f6059c2d18af90e7e003449d801b04060f0c59e90570a4d0036009812303c2001401a8af90e3203f4009812303c2079c0b38005006a0dec6bf84030a8a0c64006814116d9003601c8005002600d439f85a920b63e941f8829504ee055c00640358bf200ce0738024801b1a5434185a90b8a0b4c006401381fa001404681231e7600b401c80f900e200d4253858b0b3a001423d8429007602642de85b902522de458b8c7901e20f0415181bf02e607043138c8301fe004c0198cb68133016401680390c7201c4054853f0b86327c01680390c7201c43aa83c10ea633340008099194a1dac0ff88bf10ce3de465180b507021c72020c0390c72403201dc0591e7600b401c80f90c72129c23d80a90076044436e403b8a82048c07c803900e200d479d802d094e162c2ce804100762de458b91b3031203c201dc1231e7603e42538035116e02a42a08059005a00e431c80710b7a3fe400090ad193e1d5465288b10efe00ec04dc38b05d213243264041916e02a458f84f1008216f40cb4041807201c40168b170782342c000871d00770cc41c08a9b1a8a290201acf3b005a129c07c858b0b3a11ec091842900d601043368683007603f401c82cb0c7215048d9818f031a1b7c49c88bf10ce201c0568103020a026c01a80b90ff2086c05485c5236203c422f861b054631bc6218c050c321c74198822c80770104084803b01fa167479d86950d0616dc00c85bd00b219b401684a701f2162c23d8123007218e436f88b7117e22c443380a9026a119c295810f0126236c35c8a9d055e2b7a00cc01903d5043e5868743007e043a09ac05912920e2c56b85c5055e233c54d86bd0125042602082770152137428b8519008200ec2de869500b2129c07c8f3b0246387401f81350bd2042411c832505fa088422f811117b9042602084dd024603e401d85bd1c3a00fc28a85170b3a064c09a85e901523cec0168e0906061c143aa810901fa0a3401c8639189904d600c811381fa024a084c5150a2e18cc119855a8083048c2ce80f90b16001422c856d007603f408485bd0a82107c3e48040821f233c0494041828217144678093007e01044af839a8213)) (q (ReplayFast.packedGroup 6 0x660088007000603f401c828d0512000401b8011005a1344006839f01fa00e40e98019074e16ec003800900060a0c0ee86830d260a3c146829f0b46042c0914011805a004c006800908aa136c00880331afe048c04e80910022004c0068009168e115426d802d00660dec07a828f009e144a008c00d0012115426d8b470002162c1cf81d308a615d407e8039003201dc1ec80110a420dec3d8828f039900660008123059602ca008c00d0012115426d802d01fa162c229841d073e16ec0e986830d2619b402985a30002048c20684c50032023c008801300b20004091839b06960e1c1c582e90e0a26fa016c009005a003402d402d80120004009800d0246016401884d10006302422a80fd0d2600e401d80a7010202740168ec280630004006812309a203f41448039014e022404a80810139002e3d380328013048c13a827904e200242a7800b01fa000c01c8fd100620a1404b8001001a054a005c28d02460034004800b051e27a42a78275018a000407e82890072012401e804d012602ca026c00d0012162c00585410b7e27a42ce82750002034c374818f01ae24e4376874f1f6100f613a8009001600342c5803d051e0a2407e80390092153c13c85150c560f4402683ef1f6e02a405c404d800200da024c00d13d2153c000812302d2012403480b306c90126000800d024601fc2508144807b0a3c0048123001a179c78283cd018a044c004854f024600342f384a100ae0a42005c0090a9e1674062800d024600f401f80491e0a35c42f3850f0a421454250800b051a160c148806f12090126009800d001200fc01e854f04f209d402c8001024610a40248061069a0d2c30e80e7071603f4026837b00723acc0b880b510c621740934061809200242a7827104f200c2024c009007e0a34024403f8a9e162c006803f0245012601e827500020a7c07e8289007200dc004858b0b3a09d40628001001a048c04782cb00c20eac29e866702761d3c0244031801a00040098059024600c4032403d850e00242a7827904ea000400680fd051e00e401e812e804b0a3c001400989a209c413c8275018a0004006812301fa00e404f809d025a02840f08025001219f41448088801315140b3800100260034019837b00ca0024144828f002e38447c783ef009f158c02740258246027400980590c7201c401240a1801a048c06280fd0072027c04e802e813f03f40068123083a03b404a84a1012605da04ac00d014101de000800d00ed00fe094861e80630d2c07340018586003409184d1013e00c432884a3007e089c000812d02ce004c02c863500e215141cd819d029e04e435c80c10a521e043e84031813e1344091803109421afc0734031813e0034000858b0f1a1dec2a092150b5e04f401f801300b21344091822701fa00e4038839b059202a417480851e4a06d4326838b0f460252000c03f00260164268800106960034091861d006233fc037820501020782018c123094612840408650800300fc268800d024600c401c809f0c3a01b4000833b08fe1d5480784a30942039c2ea8650813f004c07b407d867a01b4000404183c2355c50c4031807e004c02c84d1034e0364018403f84c601ac009805909a218d40068123007200fc052804109420b2c74d8e330a8e0d2c11f8b190156396402a82891811010609184d1007e0294006842907920ee458c80550c7a027471989651d6a180442e403f802613440068123014a00fc25082cb00821d5423f893b01ae3e140c789e9013e2fd4096403f89a2029407c8013015e00341dc83d5007e01f402984550c061a0c3aa893b01ae17145cb407d877200fc05280bd0eaa24ec03e864e807f029407c803f018a1d5448e8048807f048c05284d101f2004c057800d00a6115430186830032023c01f81168217006404740f982460f242a382ca81b300346bb8122815f16742d0803280ab003402a8122814b003448a805a80ab079c102404f801a15d47db827908a5010600680411d36386417a87551d31010600682e7054e1d5471940138d2a003435d890900b607741418002801b03f40068123002603e435d84a70a9e02c402c80390c7201c423d81051012230436e80a9005b0d2c05a4013805a003435d812308f602c40358105100a004a016c00d0d7609d4138804101fa00e42248447018a02f40028123009e00b41fe854500aa09ec1e18201050a189c0a480a5047605a405781e717ce42c45f28bf2815f0a14143828901b2042a052c1f702d60c7411b84f9033901562a2803900661a3c39f8055081e0d6c1b280af217e07dc14284f90475015639f854507860f841e3875512760da40528edf0a4e079c26f85710a3d013e02c803900e2134431c81110b3e013c0198d7f03ce0502027c07116f22c5c49286050ea2151c10080f103ee1402020c00d01fa11240028123085209d402080f903c2013c6d38df91bd217ec175885c809f0104199800d024603e40f080fd007209d413886bb09a2111c062800500661a3c39f8143028e013c20781f7050a319c29182950e160154162414784b2023c86d88ce82871d5466680488083003407e80390d76016413a84d10892111c0628005024618e403882cb0082129c0f08ca70283327c3aa907480830b2c01c80710c7204442ce853f0082050c2de8141193d050e0388b1716f2) (ReplayFast.packedGroup 6 0x9406d889b10a20aec01780c700821514083807b000a103c03e8ff9148101f606381a7007201de1aa8f9e808303f401382bb005e00e40208077066202840128837140901de063810700f6009c03b86cb00fa042c19e812f019a44f423c8573241d01f6506925101ed01de0138077143e02ac5024077804e0aec19e812f055a057c1ac8a508083009c01c82bb005e041c6bf8b830e0a0104506833d0559010601382b702d2287a013c13b01a203f401c808d004e2864048833d020e01dc5258d7f17062b944998a9e804f023402080fd12a201f408380c700420fc4043807f013e009c31d804100fa0084063808712a201fc07e808d020e024c04f802704d200e4525828d0d960a243858ae5140602dc1338903153d027e97f8f7302620b8c23f409381de131a03ec547011a010407e8039027603444a8812d0b46059c3568375153e0cc403e408d8082079c0f08547011a0dd43a18f1b1f6a309c8ef8701050e0a24811815b0e4600c2046c1e10a8e079c0b385a3008203f401c813b01a22a7c198807d020e35fc15b8ae480fb30d474a87110dc62d9472482431c32001c2e68275038901de50c815f1e31010607e80390276034403b802f018e0ebc1e280411dbe43b40b3815d153e292c1988f1880ef04ec07e807d07c20f1c0f381e102ce151c2d180d112a2027c0c7808d0a2a136426e8077057a0ffc08380ef06d90236046813b01fa01f41f083c703ce07840b385a30072041c1e18d7f01262b9415b8a9e811b078409d80d101fa079c2d1816700fa027c0c785470072254408b87530a4e035403d8045011a40a439e404582ce0dd46138e5d23be04c414385eb008a07ea08bcf0d1d360dd41988a9e813f0f841e38547007206741d783d500b6024c02f8a9f06623a6a03ec1e703c2059c2a385a30072034406382d1031e00dc078805b98ca00a408b40378c12181406b4021818e041c002807b08d10066336803e802701640108019002600dc016835d02c601542e88349024e3d2c23f403799ae0d540b4805700aa046c57c847e804304ec1a48059004211fa00cc01900b200dc00e813b00aa016c82a802c80b74cec012816b0a82167404f8049004240fc0ac87c908fe032401c83891e5a03c419b8c42806f007402c801900aa223406c8013005a246c012803700ae17b479940378026246c012835901b2046c186847e803300640c08059018e041c002908100ae007403e803708fe060c09d403782fa420402b833300f6004c0c48039034e0a642078f1b0e12016c7af803680b701ac93f813f06b2016a0c4c33d00da04ec0f7847e80fb0ccc3918f1b09860ebc03e80388303007402c8d8704b5002e00584d0811b0234268409b81361342078c0f109a105de58b84d0826b04d4268411fa5b21342000c4d10002047a011c0010046134200dc01b09a1047608e84d0818f0004063410f89a20004087410989a20004084410789a200040834171856a13420b6c64109a101ce03984d082d312d426840ff81fe13420abc00109490056000801482a70f3c268414d800210c20a4c4d100021202075c0eb09a1051e0c084d081a30344268407580ea1342067c4d10002033a06dc0db09a1051600082b0828700041b5414183fe134209dc001159104be7f084d0824f00048c0405f80be1342089c7bf09a104464f384d08217408426840f98d62134205ac0b509a103d60d084d081db1f3426840e780021cc206cc0011289031600089f28183165c26840bd9226134205cc86909a102ce59484d0815f2cdc26840ab96a21342053c69909a1028e26880010145029610e84d081431e3c268409f8aaa134204ec36f09a1026645e84d0812f3c2c268409593de1342049c09909a10176268800100b9012e000804b09a100d601a84d0811f2f242684089a1221342040cfd309a101de000912880d3000437d40678d4e1342032c67309a10186000875f09a1016e0008b4e80af000456340558002284a029c49309a1013e24b84d0809b126c268404980022b12021c6d909a100fe36d84d0807b1274268403b800218a201bc00115e500ce36e84d0806300cc268402d80022b3a012c001148d00760008a98803305e40098059207e0242009c4d10002126c2518ac90c5211ec81f80f680233cb438a83e10f69003609c889c8013247c6d640038f821ae2000c00d0012016c00c8011003a000c00689e9031e035c2a080090002004c0128455098a1a0c34d839a804b004400c800d13d2000c0c7893901ae007403f8087099a00042a086e9163216740048123004a14243a7854880070074000800d081a000c01880fd051200dc01c401d8032004400689e909a20004091801d01660b0a00ec03b09a2048c2508019001a00444f4818f01ae007423f802d0086019a016c03b0032004400689e9031e035c26881230942007423f83010e0224e40c685410b3a002422a80530bd203f414d802d007100ee006800900b50046008803f0033004400c805480630a34001401980221344009800d024600c4005812d091a0062018c01309a200cc39f8031001200340018b470f6100c63658018805b134409184a1000200340a24019802213440068123013a04b2008c4d10002004c00681230b4600b4008800700060a3c07e8289051a00e414f801900661cfc6bf86c7013a00dc0488b39005d))) (q (q (ReplayFast.packedGroup 6 0x14cc037822705963d7c32681610e761e6c0a688df0e12204c826817f001a11fa010c0110d4214fc36486c3002a04f400985bd090e0324235846f0a661dbc01286b909ae008442f886111623bc484789750fc21c24841864c8043004435c806f02f200847f7887b1162423a012c351000a0af43928ba08043004409e86b90732139c05686630c6a055423f401588f640fc00880590b0e0194009804d03ae17bc067805300f611ec2ce8179002a232c010847f062e19343a189a902de45843aa8121096100862c485ef027a01443948ba1075200ac87b864c802b016406786b909ae00443b585870f321bf4080859b0d4210540a94013802a004c008804d00a6033c29e80e10041004e00a87eb002a01641a6847f005e001405d8011000a004c2f7801502f21ae406080fd07160324243806f07320b2c64d40158022004c2f791b90ca1004e00880130ca2013c298916f111e22c43b7801501da0e2a00acb831f721932009c011027a05e43cc801500262e0c077864d0e0a1cec351902f0dc2237446f8ef110b63f1c00d87090a7e0084299806f004a00145d086b909ce0e6431f81130071009600880ef002601345e182271f0a32d2010c0c90b82157c24f401381be004c2ba8487247e1a4200ac76f071600543268011082e16648428c190346033405c887318961ae405786a2802b00441c580cf06c6022400a86a3003b02540084015830a00ba009c48701be31643484011807600f4009802501ba0094020801d004201540b381cf0066036401e805925ea158c2b885750aee011400a888f11623ee40168049098e020c05f8063000a151c39f87b32182005c23684850021012603c854715f20662022c021008a0152020c0250042010402a40158276015c09382531b5e11ec00a4041839e1652010c041005a00cc09d803d00b2009491c80208083009402080330276037407580ff0092007425683f50aea127a020c033027601cc01c8033027600947af8020806700cc01e86a28067009401e801303ad00960128033000e04ec02d804100a9016e01e804780b2022c3f54041806604ec640882111ca010400e80a91f7200b2020c15f006604ec0038179007a01640ac8d87053a40fc01c847f009201d40c24033807a16940208059004a074407f8357069200cc00e847f0e46130c09280388083010401e8059004a015400e804500ae473c47c802c808b00f402c8f4b04b5010601e804100b200941b98cd700ad010601290f7005900f61a5803a806f030c7f580608067014c01e813a800302a40c280c9000100a66bf82e8804f1a8428d402181fe007200fc0a90ca1006e3b6834b0076019483c4015893e0522003c25b000e0d2c35a4011802a00441e383e103d10056207800b914a0d6c391871f0231001e01382bb0082079c2d181e102ce03f40058007031e007c010890300360bbc00a9081028a1c14463402181ee1c8c12d401f806e007c3aa805f0052035a00fc0c51d35001e01382bb0082079c0f080fd001601dc00380c700420f841e3810700f6059c2d1801f1886149c3a8834b05be016200fc1670b461d543a9893b0a4e157426e81f31afe00c2003c03902ce168c1138071000e007c1ff819d00d23a6c61a87530265007e2d18167044e00e40388007217e089c03883650a42059c74d87551276011414a829707be084c13a82c91a4e03a402340078072103406980070a2a0d940fe91e109e201a4481400b81fa00e401382bb006618d4128824d00160084658400b81fa00e4019824d048e09443888635008207842a3833708fe05e4198801f03ce059c2d180270576021c03f805b020e00141f88f91028a223c44d88b11012040c066832d0702019c3b191b1032a1c8c005823480cf1cd43a1873f20c22a9202dc54702ce168c02d85170a421d0c3718401000e381202dc547012500ce02081e101fa00e42a3833708fe05e4198801f03ce059c2d18027057601f4035818f011a00cc0ec805b032a019c049c7630e4603da033c0f107a9016e02d8c6080670aec29087430e7e2a9400e80db1136225440488bb020600cc06686a100ce11dc54d408d80d6151c15d8107018e00141f883af1f22051444d8895101222ec081803302220334350866d256e11e411a81550abe15cc0ca801700621d3c3ca407d8082078407e80390a8e0cdc23f81790662007c0f381670b46009c15d819d0592052c0a78145111e225445d80330d4201f408380c7004201ec0728235078e4adc07d407d8072089c03881570a4201ec1b285eb0bca0dec1a98aa5012e2a6a03bc0410a8e0782020c027057600bc08380c700f6010403b816701de142c0e58575131901de01382bb005e031c0208545020e01ec2cf807702d62c347fc81910e860ebc78d82fd0a4d01de01382bb005e031c0208545020e01ec0028077099a069c207407780ee009c01c807d003a009c03b803900fa24dc15d802f018e0104083807b01b6223c0468967013e193c01382bb005e041c03b807d01b6223c046889511763c4406380410a8a01ec002840f0c6a0444336806500b2024c23c80cd2545024e26987550a95023635086cb0f422a9203ec331014101de01382bb005e031c0208545020e01ec2cf80251246036c44d8851101201f403584cd010e01fc1708103007202c40668509161201dc520407d804e) (ReplayFast.packedGroup 6 0x1ecc005400f82d60b742d0807b07ea191c583920b02ae0eb42b681ae80170004174877120a6000e00082e901520054001800f0016005c025800105d21cfc1bd839b0146017410a9186802f004400082e900b201941c58651009e005c30e907311263f1c00d810f016602440bd80388037194444888951176216c00cc00105d21cfc199801b00321d8a00dc01100020ba409e863507c20f1c05383690d42118200bc1670a8e005c631810f020e0b740e790ac802b000c000902905d1004e0088651009e00041748187111e094c85d86b90a62335c30e8d5b0735003e00883bf0a42148c328804f0006000417480db111e061c005838b082e118c85480cd0d420dec96087b08017000c0008028800b00040b2400380020ba405486510bde193400883611f2a036a000c0110f321dbc00586510afe00042f780850ef620ba000c01100161944009838b000601ec2cf804f0afe003c09e80010c3a1e640b380050c9a1c1439d91530a521ae42c88721210226a41d48320800b000430e816700161944009838b000601ec2a2859f095a15c430740038022002c3288013071615fc00780010c3a36bc4478895116222ec7dc864d02d600142f78b8306ea03bc0e78003018e4c62002c011001619442bf8daf111e22c47dc864d11263f1c4488ef10a5e004c1c5804f001e000430e876f0f32166437e81a5200e05d428180052102151c00a86b8801700443cc80010c3a006c0e980850ef616bc01081b10a0e141427d815d001e1df400581b3019a4294326801d071615042ce813d0ede16645bd879d10be237401180c900f6127c90584150ae6108c212814318960af43dc86b88047051c0ac803880430044007877d0016006c000861d0b5e00741c581d30ef61e640428541027a1dbc41088e506ce1e74326873502b210143e4903f23621d8401c86b91022032200ec09d2441006e3f5800f800218743cc800f0062006c4588fb90c9a071c5bd85ee80370044000861d00361e6400780310736039c35c92ff10f604f400e8167019604e427380e30cd1007600880010c3a006c3cc800f00620e6c07386b910f6151c3b785ef0ef60d9c060864d07162c34876813909ce1a9416e401b80221e6400780010c3a151c018805900ca161c3b781d3011616bc3bd804d06ce2dec32688b711a21d0c0a08782801f004402c858700ca000430e876f0036003c0e985af0ef60d9c5bd864d11a23bb4512400f8022006c000861d0a8e1dbc2e391750d72003c46888d7116203b44298fb90716193406489731619003e008847b00b2161c032876f001d006e3288011009e01642c380010c3a036c2e888910c9a216c51280198e12006a00ac01112ea404405e4013802215fc20b808e801f1e0c38486ab1f1620fc1d78ede801b031c095810680170004023861c8003004400981790002078432881e5009e14c48b7888f1126061c4588fc7001a003c0bd8039002a1dbc076838b0d9a175c2ba83f5211e002a00ac011002600040bc81e103ca1944027853122de223c4588187001e05ec01c857f0f32193439d80f90ede1e6c013809a801f004406680df01720e2a006c01100021944027853122de224c7e383bf111e061c0b6838b00f6002c01c8179002607840bd400b8e223d92001c0110ca2013c3cc800326460d4c0e68f2f0e0a19b417687110085000e00887090e42000a000c0110f32005400680b5071600042878521077e4004439885b001e00442c683bf200221cc778813d0f92101435c800b0cda173c5de870909d211fa005c011077e40040c388b7008611f431a800a801f004402c817100ca161c3b58b9d0f050006008800d0716105c3cc80b5002a004c29f80010b7a1f2402c817100ca161c3b580230c6a03b435c886d013210ec1cb8400800300443cc8015001a02d400c853f0716004c0bc8001019a045405c812910ee1dbc0df88e10f36026c39a8f5f182a003c01c4019802214fc761903f00b201945ad81351d810006006838b0f3204f400981790002006401081291ebe1b8400e84f4804300341c5801303ae03d42f740198022004c2d9800d07161e6405a80150b3a00e4007856f0ed215dc01a80ed10be200445b80b3030a01b401f8005020a10dc75c4001802214fc006838b002605e43cc874118e200e400787690aee3054076885f0166061400083e1025201647f986e50dc1003e008800d0716003c0c280811f5a02ca007c011002616cc006838b0f3202d400a81090ede00040768059116e00643c9400d802605e4006800f0b7a16cc24380c9025214cc03780ef004211e495b85730aea12b4326802500562c8c01c402b8e82190c08640258022032409e851d004a016401b86b900ca242c6844021802605e409480ef07960044009817902521484037853300423d7c01c82cb02ee04dc08e8cf510620e6435c40218c9a0efc29081790f321b8459d83bd09ae1ae2007c00d002a04f400981790f32008409480ef22b611dc23a84c106ea0f34212806f0dc2089c165868d01e6003c1074021801a004c0eb80e10bde11d420a8011207e01642c38f8909fe0c7a006c6a1002a004c29f8021207e016400681d7020217ba006c01100b2161c032801302f204a4077800d00f6127c2eb84150c9a1cec7dc80a511ba18d443791f709950036008801302f204a402c876b00ca)) (q (ReplayFast.packedGroup 3 0x483c2b78573024604b46c2800d0a86223a005c011009e117409181070259002600082e9003e0044007800b0006000417485a503ca0784004815b0d4213f400a40098022033406f80090715003e008800300020ba40078065111a0162007c00105d2000c00580050ca2047c38881508017000417480a90022002c02c806500060004174813d0ca2036c199888f112222540c3886f10b622ec00b81e703ca0b740b5800f0716102c1cb83770e9a00641df90a90d42155c162877906d20f1c1c3401986661d2c2d0920b182a11a41e38da4801f05ac199874b0b4201ec4d4800e802f006432840159afe0e2a005c00105d2) (q (ReplayFast.packedGroup 1 0x4400286510012000c00082e906ee002c2f7907d02e635fc0e580130d4245141c5400b802200140d68651009e000417480030e960694005838b0d96) (ReplayFast.packedGroup 0 0x400381228003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30848 : (runProg 6 (evenMask 217) (s30848,get4 s30848 0) p30848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h64 h78 h87 h88 h92 h93 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z905 u22 22),Z4897,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1879,Z6384,Z1879,Z1879⟩,⟨(R u49 Z2532 49),(R Z7401 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3716,Z177,Z177⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5115 u14 14) u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2052,Z6742,Z2052,Z2052⟩,⟨Z2769,(R Z7722 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4044,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5273,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2221 43),Z6874,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z588 u16 16),(R Z4340 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1626 30),(R Z6040 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2332 45),(R Z7247 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,Z4940,Z934,Z934⟩,⟨(R u109 Z1925 109),Z6442,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R (R Z7452 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3794,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1200 87),(R (R Z5134 u14 14) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2068,(R Z6775 u16 16),Z2068,Z2068⟩,⟨Z2787,(R Z7802 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u88 Z396 88),Z4120,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1408 u92 92),(R Z5473 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2238 107),Z6953,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z617 u92 92),Z4576,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1756,Z6140,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3555,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R Z5061 u14 14) u78 78),Z992,Z992⟩,⟨Z1980,(R Z6564 u92 92),Z1980,Z1980⟩,⟨(R u124 Z2662 124),(R Z7487 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z286,Z3832,Z286,Z286⟩,⟨(R u88 Z1253 88),(R (R Z5163 u14 14) u78 78),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2090,Z6801,Z2090,Z2090⟩,⟨(R u87 Z2828 87),(R Z7839 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4154 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u30 (R u29 Z1468 29) 30),Z5701,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u107 Z2275 107),(R Z7085 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z756,Z4732,Z756,Z756⟩,⟨(R u43 Z1789 43),(R Z6240 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2483,(R Z7345 u16 16),Z2483,Z2483⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z5082 u14 14) u78 78),Z1031,Z1031⟩,⟨Z2017,Z6654,Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R Z7587 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3884,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1313 30),(R (R Z5183 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2155,(R Z6844 u92 92),Z2155,Z2155⟩,Z2867⟩,⟨⟨(R u43 Z522 43),(R Z4196 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1584 29),(R Z5990 u92 92),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2316 109),(R (R Z7178 u16 16) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨(R Z824 u78 78),(R (R Z4767 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1858,(R Z6286 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2513 113),(R Z7375 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R (R (R Z4906 u14 14) u22 22) u78 78),Z920,Z920⟩,⟨Z1884,Z6406,Z1884,Z1884⟩,⟨(R u113 Z2552 113),Z7408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5120 u14 14) u78 78),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2056,Z6758,Z2056,Z2056⟩,⟨Z2774,(R Z7743 u92 92),Z2774,Z2774⟩⟩,⟨⟨Z381,Z4056,Z381,Z381⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R Z6880 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2946⟩,⟨⟨Z592,Z4468,Z592,Z592⟩,⟨(R u88 Z1671 88),(R Z6064 u92 92),(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u109 Z2356 109),(R Z7271 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3189⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨(R Z959 u23 23),(R Z4954 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,Z6502,Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R Z7473 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5149 u14 14) u78 78),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2078,Z6779,Z2078,Z2078⟩,⟨Z2801,(R Z7807 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z401,(R (R Z4128 u14 14) u78 78),Z401,Z401⟩,⟨Z1412,(R Z5494 u22 22),Z1412,Z1412⟩,⟨(R u43 Z2243 43),(R Z6997 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u109 Z659 109),Z4596,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,Z6174,Z1771,Z1771⟩,⟨(R Z2457 u16 16),(R (R Z7310 u16 16) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R Z5066 u14 14) u78 78),Z999,Z999⟩,⟨Z1985,Z6606,Z1985,Z1985⟩,⟨(R u124 Z2669 124),(R Z7525 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3854,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1283,(R (R Z5167 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2095,(R Z6808 u92 92),Z2095,Z2095⟩,⟨(R u87 Z2832 87),(R Z7850 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z495,(R (R Z4162 u14 14) u78 78),Z495,Z495⟩,⟨(R u30 (R u29 Z1520 29) 30),Z5792,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u45 Z2299 45),(R Z7129 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z774,(R (R Z4752 u14 14) u78 78),Z774,Z774⟩,⟨(R u107 Z1819 107),(R (R Z6256 u16 16) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2490 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z139,Z3660,Z139,Z139⟩,⟨(R u87 Z1071 87),(R (R Z5087 u14 14) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2022,(R Z6688 u64 64),Z2022,Z2022⟩,⟨(R u113 Z2726 113),Z7619,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3976,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1319 30),(R (R Z5189 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2178,Z6856,Z2178,Z2178⟩,Z2878⟩,⟨⟨(R u107 Z547 107),Z4216,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1603 87),Z6000,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2320 109),(R Z7184 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3105⟩,⟨⟨Z828,(R Z4812 u22 22),Z828,Z828⟩,⟨Z1863,Z6296,Z1863,Z1863⟩,⟨(R u113 Z2518 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R Z4912 u14 14) u78 78),Z924,Z924⟩,⟨Z1888,Z6422,Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R Z7434 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z189,Z3759,Z189,Z189⟩,⟨(R u87 Z1185 87),(R (R Z5125 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2060,(R Z6765 u16 16),Z2060,Z2060⟩,⟨Z2778,(R Z7748 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z386,Z4076,Z386,Z386⟩,⟨Z1368,Z5353,Z1368,Z1368⟩,⟨(R u107 Z2229 107),Z6888,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2971⟩,⟨⟨Z604,Z4492,Z604,Z604⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6086,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2361 109),(R Z7289 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z968 87),Z4992,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1956,(R Z6540 u92 92),Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z7477,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z5153 u14 14) u78 78),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2082,Z6787,Z2082,Z2082⟩,⟨(R u87 Z2817 87),Z7818,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,Z5612,Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R Z7057 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2992⟩,⟨⟨(R Z747 u16 16),Z4620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1775,Z6202,Z1775,Z1775⟩,⟨Z2475,(R (R Z7319 u16 16) u64 64),Z2475,Z2475⟩,Z3263⟩⟩,⟨⟨⟨Z87,Z3619,Z87,Z87⟩,⟨Z1009,(R (R Z5072 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1990,Z6624,Z1990,Z1990⟩,⟨Z2677,Z7546,Z2677,Z2677⟩⟩,⟨⟨Z309,Z3873,Z309,Z309⟩,⟨(R Z1301 u93 93),(R (R Z5173 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2099,(R Z6829 u92 92),Z2099,Z2099⟩,Z2841⟩,⟨⟨Z505,(R (R Z4170 u14 14) u78 78),Z505,Z505⟩,⟨(R u30 (R (R Z1545 u14 14) u22 22) 30),Z5846,(R u30 (R (R Z1545 u14 14) u22 22) 30),(R u30 (R (R Z1545 u14 14) u22 22) 30)⟩,⟨(R u45 Z2308 45),(R Z7135 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3080 124)⟩,⟨⟨Z809,(R (R Z4758 u14 14) u78 78),Z809,Z809⟩,⟨Z1833,(R Z6270 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2505 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3306⟩⟩,⟨⟨⟨Z160,Z3680,Z160,Z160⟩,⟨(R u88 Z1124 88),(R (R (R Z5093 u14 14) u22 22) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2043,(R Z6710 u64 64),Z2043,Z2043⟩,⟨Z2745,(R Z7631 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z348,Z3988,Z348,Z348⟩,⟨Z1323,Z5237,Z1323,Z1323⟩,⟨Z2204,Z6863,Z2204,Z2204⟩,(R u88 Z2882 88)⟩,⟨⟨(R u107 Z556 107),Z4236,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1607 87),Z6007,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2324 109),(R Z7192 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4867,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,Z6320,Z1869,Z1869⟩,⟨(R u49 Z2523 49),(R Z7386 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R (R Z4916 u14 14) u78 78),Z930,Z930⟩,⟨(R u45 Z1905 45),Z6432,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2575,(R Z7447 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z193,Z3763,Z193,Z193⟩,⟨(R u87 Z1191 87),(R (R Z5130 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,(R Z6771 u16 16),Z2064,Z2064⟩,⟨Z2782,(R Z7757 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u88 Z391 88),Z4100,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1397,(R Z5431 u22 22),Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z2976 124)⟩,⟨⟨Z613,Z4556,Z613,Z613⟩,⟨Z1742,Z6112,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z980 87),Z5046,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1963,(R Z6552 u92 92),Z1963,Z1963⟩,⟨Z2647,Z7481,Z2647,Z2647⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3828,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u88 Z1239 88),(R (R Z5158 u14 14) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2086,Z6793,Z2086,Z2086⟩,⟨Z2821,(R Z7831 u64 64),Z2821,Z2821⟩⟩,⟨⟨Z459,(R (R Z4143 u14 14) u78 78),Z459,Z459⟩,⟨Z1425,Z5664,Z1425,Z1425⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7063 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u43 Z3016 43)⟩,⟨⟨Z751,Z4692,Z751,Z751⟩,⟨Z1780,(R Z6230 u64 64),Z1780,Z1780⟩,⟨Z2479,(R Z7326 u16 16),Z2479,Z2479⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1021 88),(R (R Z5078 u14 14) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1994,Z6638,Z1994,Z1994⟩,⟨(R u49 Z2694 49),(R Z7556 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3880,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1306 u93 93),(R (R Z5178 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6840 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4182 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1576 29),Z5972,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2312 45),(R Z7169 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3092 124)⟩,⟨⟨Z813,(R (R Z4762 u14 14) u78 78),Z813,Z813⟩,⟨Z1850,(R Z6278 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3310⟩⟩,⟨⟨⟨Z172,Z3688,Z172,Z172⟩,⟨(R u88 Z1137 88),(R (R (R Z5097 u14 14) u22 22) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2048,(R Z6730 u64 64),Z2048,Z2048⟩,⟨(R Z2757 u22 22),(R Z7694 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z360,Z4012,Z360,Z360⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,⟨(R u43 Z2213 43),Z6870,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2893⟩,⟨⟨Z565,Z4276,Z565,Z565⟩,⟨Z1617,(R Z6026 u64 64),Z1617,Z1617⟩,⟨(R u109 Z2328 109),(R Z7201 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4872,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R Z6348 u64 64),Z1875,Z1875⟩,⟨(R u49 Z2528 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3394,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z906 u22 22),Z4899,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1880,Z6392,Z1880,Z1880⟩,⟨(R u113 Z2549 113),Z7403,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5117 u14 14) u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2053,(R Z6747 u64 64),Z2053,Z2053⟩,⟨Z2770,(R Z7732 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4048,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5276,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),Z6875,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z589,(R Z4352 u22 22),Z589,Z589⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6050,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2334 45),(R Z7251 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4942,Z936,Z936⟩,⟨(R u109 Z1930 109),(R Z6446 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),Z7463,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5136 u14 14) u78 78),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2069,(R Z6776 u16 16),Z2069,Z2069⟩,⟨Z2789,Z7803,Z2789,Z2789⟩⟩,⟨⟨Z397,(R (R Z4122 u14 14) u78 78),Z397,Z397⟩,⟨(R Z1409 u92 92),(R Z5480 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2239 107),Z6965,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z2985 124)⟩,⟨⟨Z618,Z4584,Z618,Z618⟩,⟨Z1768,Z6142,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R (R Z5063 u14 14) u78 78),Z993,Z993⟩,⟨Z1981,(R (R Z6566 u64 64) u92 92),Z1981,Z1981⟩,⟨(R u124 Z2663 124),(R Z7488 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z289,Z3842,Z289,Z289⟩,⟨Z1254,(R (R Z5164 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2092,Z6802,Z2092,Z2092⟩,⟨(R u87 Z2829 87),(R Z7841 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4156 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z5773,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7089,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z758,(R (R Z4733 u14 14) u78 78),Z758,Z758⟩,⟨(R u43 Z1793 43),(R Z6242 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2484,(R Z7347 u16 16),Z2484,Z2484⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1034 88),(R (R Z5083 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2018,Z6658,Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z7611 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3885,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1314 30),(R (R Z5185 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2175,(R Z6845 u92 92),Z2175,Z2175⟩,(R u88 Z2873 88)⟩,⟨⟨(R u43 Z531 43),Z4204,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1585 29),(R Z5991 u92 92),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2317 109),(R Z7180 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R Z825 u78 78),Z4787,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1859,(R Z6288 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2515 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z4908 u14 14) u78 78),Z921,Z921⟩,⟨Z1885,(R Z6410 u92 92),Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R Z7410 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z186,Z3738,Z186,Z186⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5121 u14 14) u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2057,Z6759,Z2057,Z2057⟩,⟨Z2775,(R Z7744 u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u88 Z382 88),Z4060,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1361,Z5306,Z1361,Z1361⟩,⟨(R u107 Z2226 107),(R Z6882 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2965⟩,⟨⟨Z593,Z4476,Z593,Z593⟩,⟨(R (R Z1674 u92 92) u94 94),Z6072,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u109 Z2357 109),(R Z7282 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z4960 u22 22),Z960,Z960⟩,⟨Z1949,Z6506,Z1949,Z1949⟩,⟨(R u113 Z2613 113),Z7474,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3811,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z5150 u14 14) u78 78),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2079,Z6780,Z2079,Z2079⟩,⟨(R Z2813 u23 23),(R Z7814 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,(R Z5497 u22 22),Z1414,Z1414⟩,⟨(R u43 Z2244 43),Z7010,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2989⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4600,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1772,Z6182,Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7314 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,(R (R Z5068 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1986,Z6608,Z1986,Z1986⟩,⟨(R u124 Z2671 124),(R Z7526 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z299 u78 78),Z3861,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1284,(R (R Z5168 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2096,Z6811,Z2096,Z2096⟩,(R u87 Z2833 87)⟩,⟨⟨Z499,(R (R Z4164 u14 14) u78 78),Z499,Z499⟩,⟨(R u30 (R u29 Z1523 29) 30),Z5807,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u45 Z2300 45),(R Z7130 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z775,(R (R (R Z4753 u14 14) u22 22) u78 78),Z775,Z775⟩,⟨(R u107 Z1827 107),(R Z6264 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2491 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,⟨(R u87 Z1072 87),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2025,Z6694,Z2025,Z2025⟩,⟨Z2731,Z7620,Z2731,Z2731⟩⟩,⟨⟨Z344,(R (R Z3978 u14 14) u78 78),Z344,Z344⟩,⟨(R u30 Z1320 30),(R (R Z5192 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2201,Z6857,Z2201,Z2201⟩,(R u88 Z2879 88)⟩,⟨⟨(R u107 Z548 107),Z4220,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1604,Z6002,Z1604,Z1604⟩,⟨(R u109 Z2321 109),(R Z7186 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z829 u78 78),Z4826,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1864,Z6298,Z1864,Z1864⟩,⟨(R u113 Z2520 113),(R Z7383 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z4913 u14 14) u78 78),Z926,Z926⟩,⟨Z1889,Z6426,Z1889,Z1889⟩,⟨(R u113 Z2557 113),Z7441,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z190,Z3760,Z190,Z190⟩,⟨(R u87 Z1188 87),(R (R Z5126 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2061,(R Z6766 u16 16),Z2061,Z2061⟩,⟨Z2779,(R Z7750 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u88 Z387 88),Z4084,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1369,Z5356,Z1369,Z1369⟩,⟨(R u107 Z2230 107),Z6893,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2972 u60 60)⟩,⟨⟨Z606,Z4496,Z606,Z606⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6094,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),(R Z7291 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z969 87),Z5023,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1959,(R Z6542 u92 92),Z1959,Z1959⟩,⟨Z2626,(R Z7478 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z260,Z3818,Z260,Z260⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R Z5155 u14 14) u78 78),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,⟨Z2818,Z7819,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4138 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,Z5615,Z1419,Z1419⟩,⟨(R u43 Z2251 43),(R Z7060 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2997⟩,⟨⟨(R Z748 u16 16),Z4624,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1776,Z6206,Z1776,Z1776⟩,⟨Z2476,(R Z7321 u16 16),Z2476,Z2476⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R Z1012 u24 24),(R (R (R Z5073 u14 14) u22 22) u78 78),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1991,(R Z6628 u64 64),Z1991,Z1991⟩,⟨Z2681,Z7552,Z2681,Z2681⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨(R Z1302 u93 93),(R (R Z5174 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2100,Z6833,Z2100,Z2100⟩,Z2843⟩,⟨⟨(R Z506 u78 78),(R (R Z4172 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,Z5960,Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z7146,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3083 124)⟩,⟨⟨Z810,(R (R Z4759 u14 14) u78 78),Z810,Z810⟩,⟨Z1837,(R Z6272 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2506 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨Z161,Z3682,Z161,Z161⟩,⟨(R u88 Z1125 88),(R (R (R Z5094 u14 14) u22 22) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2044,(R Z6721 u92 92),Z2044,Z2044⟩,⟨Z2748,(R Z7689 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z353,(R Z3992 u22 22),Z353,Z353⟩,⟨(R u30 Z1324 30),Z5239,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2205,Z6865,Z2205,Z2205⟩,(R u88 Z2884 88)⟩,⟨⟨(R u107 Z557 107),Z4240,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1608,Z6012,Z1608,Z1608⟩,⟨(R u109 Z2325 109),Z7196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4868,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1870,Z6332,Z1870,Z1870⟩,⟨(R u49 Z2524 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R (R Z4917 u14 14) u78 78),Z931,Z931⟩,⟨Z1913,Z6434,Z1913,Z1913⟩,⟨(R u49 Z2576 49),(R Z7448 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1192 87),(R (R Z5131 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2065,(R Z6772 u16 16),Z2065,Z2065⟩,⟨Z2783,(R (R Z7758 u64 64) u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u88 Z393 88),Z4104,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1398,(R Z5435 u22 22),Z1398,Z1398⟩,⟨(R u107 Z2235 107),(R Z6924 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2978⟩,⟨⟨(R Z614 u92 92),Z4560,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1745,Z6118,Z1745,Z1745⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7297 u16 16) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R Z5057 u14 14) u78 78),Z986,Z986⟩,⟨Z1964,(R Z6554 u92 92),Z1964,Z1964⟩,⟨(R Z2650 u60 60),(R Z7482 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z277,Z3829,Z277,Z277⟩,⟨(R u88 Z1240 88),(R (R Z5159 u14 14) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2087,(R Z6796 u92 92),Z2087,Z2087⟩,⟨(R u87 Z2822 87),Z7833,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z463,(R (R Z4144 u14 14) u78 78),Z463,Z463⟩,⟨Z1427,Z5671,Z1427,Z1427⟩,⟨(R u107 Z2272 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z752,Z4696,Z752,Z752⟩,⟨Z1781,(R Z6234 u16 16),Z1781,Z1781⟩,⟨Z2480,(R Z7327 u16 16),Z2480,Z2480⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1022 88),(R (R Z5079 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1995,Z6642,Z1995,Z1995⟩,⟨(R u113 Z2708 113),Z7557,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,⟨Z1307,(R (R Z5179 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6841 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z511 u78 78),(R (R Z4184 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1578,Z5978,Z1578,Z1578⟩,⟨(R u109 Z2313 109),(R Z7173 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3095 124)⟩,⟨⟨Z821,(R (R Z4763 u14 14) u78 78),Z821,Z821⟩,⟨Z1851,(R Z6280 u16 16),Z1851,Z1851⟩,⟨(R u113 Z2510 113),(R Z7371 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3314⟩⟩,⟨⟨⟨Z174,Z3707,Z174,Z174⟩,⟨(R Z1146 u94 94),(R (R (R Z5098 u14 14) u22 22) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2049,(R Z6732 u16 16),Z2049,Z2049⟩,⟨(R Z2759 u22 22),(R Z7695 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z366,Z4016,Z366,Z366⟩,⟨Z1342,Z5254,Z1342,Z1342⟩,⟨(R u43 Z2214 43),Z6871,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u49 Z2898 49)⟩,⟨⟨Z579,Z4280,Z579,Z579⟩,⟨(R u87 Z1618 87),(R Z6028 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2329,(R Z7214 u64 64),Z2329,Z2329⟩,(R Z3153 u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4878,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z6350,Z1876,Z1876⟩,⟨(R u49 Z2529 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z907,(R (R Z4904 u14 14) u78 78),Z907,Z907⟩,⟨Z1882,(R Z6398 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2550 113),Z7405,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z181,Z3722,Z181,Z181⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5118 u14 14) u78 78),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2054,(R Z6748 u16 16),Z2054,Z2054⟩,⟨Z2771,(R Z7741 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4050 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5293,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),Z6876,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z590 u16 16),Z4424,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u88 Z1659 88),Z6058,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u45 Z2335 45),(R Z7255 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u23 23),Z4946,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1931 109),(R Z6448 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),(R Z7467 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5137 u14 14) u78 78),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2076,(R Z6777 u16 16),Z2076,Z2076⟩,⟨Z2792,Z7804,Z2792,Z2792⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4124 u14 14) u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1410 u92 92),(R Z5487 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2240 107),(R Z6994 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4588,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1769,(R Z6168 u64 64),Z1769,Z1769⟩,⟨Z2435,(R Z7305 u16 16),Z2435,Z2435⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R (R Z5064 u14 14) u78 78),Z997,Z997⟩,⟨Z1982,(R (R Z6568 u64 64) u92 92),Z1982,Z1982⟩,⟨(R u124 Z2665 124),Z7496,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z292,Z3843,Z292,Z292⟩,⟨(R u29 Z1255 29),(R (R Z5165 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2093,Z6803,Z2093,Z2093⟩,⟨Z2830,(R Z7842 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z488,(R (R Z4158 u14 14) u78 78),Z488,Z488⟩,⟨(R u30 (R u29 Z1474 29) 30),Z5789,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u107 Z2277 107),Z7101,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z772,Z4745,Z772,Z772⟩,⟨(R u107 Z1815 107),(R Z6244 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2485,(R Z7350 u16 16),Z2485,Z2485⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R Z5084 u14 14) u78 78),Z1042,Z1042⟩,⟨Z2020,(R Z6670 u64 64),Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R Z7617 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z3886,Z341,Z341⟩,⟨Z1316,(R (R Z5186 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2176,(R Z6846 u92 92),Z2176,Z2176⟩,Z2874⟩,⟨⟨(R u107 Z542 107),Z4206,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1588 29),(R Z5992 u92 92),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2318 109),(R Z7181 u16 16),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R Z826 u78 78),Z4793,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1860,(R (R Z6290 u16 16) u64 64),Z1860,Z1860⟩,⟨(R u113 Z2516 113),(R Z7377 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z4909 u14 14) u78 78),Z922,Z922⟩,⟨Z1886,(R Z6412 u92 92),Z1886,Z1886⟩,⟨(R u113 Z2554 113),Z7418,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,Z3756,Z187,Z187⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5122 u14 14) u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2058,(R Z6763 u64 64),Z2058,Z2058⟩,⟨Z2776,(R Z7745 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z384,(R Z4064 u22 22),Z384,Z384⟩,⟨Z1362,(R Z5317 u22 22),Z1362,Z1362⟩,⟨(R u107 Z2227 107),(R Z6883 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2968 u60 60)⟩,⟨⟨Z596,Z4480,Z596,Z596⟩,⟨Z1678,Z6074,Z1678,Z1678⟩,⟨(R u109 Z2358 109),Z7285,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z962 u23 23),(R Z4961 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1953,Z6518,Z1953,Z1953⟩,⟨(R u113 Z2614 113),Z7475,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5151 u14 14) u78 78),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2080,(R Z6783 u92 92),Z2080,Z2080⟩,⟨Z2815,(R Z7816 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,Z5609,Z1415,Z1415⟩,⟨(R u43 Z2246 43),(R Z7015 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2990⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨Z1773,Z6190,Z1773,Z1773⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7315 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z5069 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1987,Z6610,Z1987,Z1987⟩,⟨(R u124 Z2672 124),(R (R Z7530 u64 64) u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1290,(R (R Z5170 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2097,Z6812,Z2097,Z2097⟩,Z2834⟩,⟨⟨Z500,(R (R Z4166 u14 14) u78 78),Z500,Z500⟩,⟨(R u30 (R u29 Z1526 29) 30),Z5828,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u45 Z2301 45),(R Z7131 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z776,(R (R Z4755 u14 14) u78 78),Z776,Z776⟩,⟨(R u107 Z1828 107),(R Z6266 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2495 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3304⟩⟩,⟨⟨⟨Z158,Z3671,Z158,Z158⟩,⟨(R Z1093 u93 93),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2028,(R Z6698 u64 64),Z2028,Z2028⟩,⟨Z2734,(R Z7622 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z3980 u14 14) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1321,Z5196,Z1321,Z1321⟩,⟨Z2202,Z6858,Z2202,Z2202⟩,Z2880⟩,⟨⟨(R u107 Z551 107),Z4224,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1605,Z6005,Z1605,Z1605⟩,⟨(R u109 Z2322 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4828,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,Z6306,Z1866,Z1866⟩,⟨(R u113 Z2521 113),(R Z7384 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R (R Z4914 u14 14) u78 78),Z927,Z927⟩,⟨Z1890,Z6428,Z1890,Z1890⟩,⟨(R u113 Z2558 113),Z7442,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,Z3761,Z191,Z191⟩,⟨(R u87 Z1189 87),(R (R Z5128 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,(R Z6768 u16 16),Z2062,Z2062⟩,⟨Z2780,(R Z7754 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z388,Z4088,Z388,Z388⟩,⟨Z1371,Z5362,Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z6898,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z2973 124)⟩,⟨⟨Z609,Z4508,Z609,Z609⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7292 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z5036,Z971,Z971⟩,⟨Z1960,(R Z6546 u92 92),Z1960,Z1960⟩,⟨Z2628,Z7479,Z2628,Z2628⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3823,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5156 u14 14) u78 78),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2084,Z6790,Z2084,Z2084⟩,⟨Z2819,(R Z7822 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4140 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,Z5616,Z1421,Z1421⟩,⟨(R u107 Z2269 107),(R Z7061 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2999⟩,⟨⟨(R Z749 u16 16),Z4648,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1778,Z6218,Z1778,Z1778⟩,⟨Z2477,(R (R Z7322 u16 16) u92 92),Z2477,Z2477⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u24 24),(R (R Z5075 u14 14) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1992,Z6630,Z1992,Z1992⟩,⟨(R u49 Z2682 49),Z7553,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3875,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1304,(R (R Z5176 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2101,Z6834,Z2101,Z2101⟩,Z2846⟩,⟨⟨(R Z507 u78 78),(R (R Z4174 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1573 29),(R Z5966 u16 16),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2310 45),(R Z7151 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3089 124)⟩,⟨⟨Z811,(R (R Z4760 u14 14) u78 78),Z811,Z811⟩,⟨Z1840,(R Z6274 u16 16),Z1840,Z1840⟩,⟨(R u113 Z2507 113),(R (R Z7359 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨Z164,Z3683,Z164,Z164⟩,⟨(R u88 Z1133 88),(R (R (R Z5095 u14 14) u22 22) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2046,Z6723,Z2046,Z2046⟩,⟨Z2755,(R Z7691 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z354,Z4000,Z354,Z354⟩,⟨(R u30 Z1325 30),Z5248,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2206,(R Z6868 u64 64),Z2206,Z2206⟩,(R u88 Z2885 88)⟩,⟨⟨(R u107 Z558 107),Z4248,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1615 87),Z6018,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2326 109),Z7197,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4870,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,Z6338,Z1873,Z1873⟩,⟨(R u49 Z2526 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z4919 u14 14) u78 78),Z932,Z932⟩,⟨(R u109 Z1918 109),Z6438,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),(R Z7450 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1193 87),(R (R Z5132 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2066,(R Z6773 u16 16),Z2066,Z2066⟩,⟨Z2784,(R (R Z7762 u64 64) u92 92),Z2784,Z2784⟩⟩,⟨⟨Z394,Z4108,Z394,Z394⟩,⟨Z1401,(R Z5441 u22 22),Z1401,Z1401⟩,⟨(R u107 Z2236 107),(R Z6926 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2979⟩,⟨⟨(R Z615 u92 92),Z4568,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1754,Z6120,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R (R Z5058 u14 14) u22 22) u78 78),Z989,Z989⟩,⟨Z1970,(R Z6560 u92 92),Z1970,Z1970⟩,⟨(R Z2652 u60 60),Z7483,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z283,Z3830,Z283,Z283⟩,⟨(R u88 Z1245 88),(R (R Z5160 u14 14) u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2088,Z6798,Z2088,Z2088⟩,⟨(R u87 Z2823 87),Z7835,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z474,(R (R Z4150 u14 14) u78 78),Z474,Z474⟩,⟨Z1430,Z5685,Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z7076,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z753,Z4708,Z753,Z753⟩,⟨Z1782,(R Z6236 u16 16),Z1782,Z1782⟩,⟨Z2481,(R (R Z7331 u16 16) u64 64),Z2481,Z2481⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1027 88),(R (R Z5080 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1996,Z6646,Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z7558,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3882,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1308 30),(R (R Z5181 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z512,(R (R Z4188 u14 14) u78 78),Z512,Z512⟩,⟨Z1579,Z5980,Z1579,Z1579⟩,⟨(R u109 Z2314 109),(R Z7175 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3099 124)⟩,⟨⟨Z822,(R (R Z4764 u14 14) u78 78),Z822,Z822⟩,⟨Z1853,(R Z6282 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2511 113),(R Z7373 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩⟩,⟨⟨⟨Z175,Z3708,Z175,Z175⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2050,(R Z6738 u92 92),Z2050,Z2050⟩,⟨Z2762,(R (R Z7696 u64 64) u92 92),Z2762,Z2762⟩⟩,⟨⟨(R Z375 u16 16),Z4020,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,Z5257,Z1343,Z1343⟩,⟨(R u43 Z2216 43),Z6872,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z586 u16 16),Z4300,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1621 u93 93),Z6034,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2330 45),(R Z7226 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3158⟩,⟨⟨Z883,Z4879,Z883,Z883⟩,⟨Z1877,Z6352,Z1877,Z1877⟩,⟨(R u49 Z2530 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3397,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z908 u22 22),(R (R Z4905 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1883,(R Z6400 u64 64),Z1883,Z1883⟩,⟨(R u113 Z2551 113),Z7406,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z182,Z3733,Z182,Z182⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5119 u14 14) u78 78),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2055,(R Z6754 u92 92),Z2055,Z2055⟩,⟨Z2772,(R Z7742 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z380,(R (R Z4052 u14 14) u78 78),Z380,Z380⟩,⟨(R (R Z1359 u92 92) u94 94),Z5297,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2224 43),(R Z6877 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2942⟩,⟨⟨(R Z591 u16 16),Z4432,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u88 Z1660 88),(R Z6062 u92 92),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u45 Z2337 45),(R (R Z7256 u64 64) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u23 23),Z4950,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1939,(R Z6494 u92 92),Z1939,Z1939⟩,⟨(R u113 Z2605 113),Z7468,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5148 u14 14) u78 78),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2077,(R (R Z6778 u16 16) u64 64),Z2077,Z2077⟩,⟨Z2795,Z7805,Z2795,Z2795⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4126 u14 14) u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1411 u92 92),(R Z5493 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2241 107),(R Z6995 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u109 Z657 109),Z4592,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R Z6170 u16 16),Z1770,Z1770⟩,⟨(R Z2456 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3599,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R Z5065 u14 14) u78 78),Z998,Z998⟩,⟨Z1984,Z6602,Z1984,Z1984⟩,⟨(R u124 Z2668 124),(R Z7523 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3847,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1278,(R (R Z5166 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2094,(R Z6805 u64 64),Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R Z7847 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z489,(R (R Z4160 u14 14) u78 78),Z489,Z489⟩,⟨(R u30 (R u29 Z1475 29) 30),Z5791,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7118 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u107 Z3041 107)⟩,⟨⟨Z773,(R (R Z4751 u14 14) u78 78),Z773,Z773⟩,⟨(R u107 Z1818 107),(R (R Z6254 u16 16) u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2486,(R Z7351 u16 16),Z2486,Z2486⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5086 u14 14) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2021,Z6680,Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z7618,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3898,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1318 30),(R (R Z5188 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2177,(R (R Z6847 u64 64) u92 92),Z2177,Z2177⟩,(R u88 Z2875 88)⟩,⟨⟨(R u107 Z545 107),Z4208,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1591,Z5998,Z1591,Z1591⟩,⟨(R u109 Z2319 109),(R Z7182 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R Z827 u78 78),(R Z4800 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1862,(R (R Z6292 u16 16) u64 64),Z1862,Z1862⟩,⟨(R u113 Z2517 113),(R Z7379 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R (R Z4911 u14 14) u78 78),Z923,Z923⟩,⟨Z1887,Z6418,Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R Z7422 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z188,Z3758,Z188,Z188⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5123 u14 14) u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2059,(R Z6764 u16 16),Z2059,Z2059⟩,⟨Z2777,(R Z7746 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u88 Z385 88),Z4072,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1365,(R Z5319 u22 22),Z1365,Z1365⟩,⟨(R u107 Z2228 107),(R Z6885 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z602,Z4484,Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6078,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),(R Z7286 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z967 87),Z4981,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1955,Z6526,Z1955,Z1955⟩,⟨(R u113 Z2616 113),Z7476,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5152 u14 14) u78 78),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2081,Z6785,Z2081,Z2081⟩,⟨Z2816,(R Z7817 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4131 u14 14) u22 22) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1416,Z5611,Z1416,Z1416⟩,⟨(R u43 Z2247 43),Z7024,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2991⟩,⟨⟨(R Z746 u16 16),Z4616,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,(R Z6194 u92 92),Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7317 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R Z5071 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1988,Z6612,Z1988,Z1988⟩,⟨(R u124 Z2674 124),Z7541,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨Z1296,(R (R Z5171 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2098,Z6813,Z2098,Z2098⟩,Z2840⟩,⟨⟨Z501,(R (R Z4168 u14 14) u78 78),Z501,Z501⟩,⟨(R u30 Z1532 30),Z5831,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2307 45),(R Z7132 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u124 Z3079 124)⟩,⟨⟨Z808,(R (R Z4756 u14 14) u78 78),Z808,Z808⟩,⟨(R u107 Z1830 107),(R Z6268 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2499 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3305⟩⟩,⟨⟨⟨Z159,Z3672,Z159,Z159⟩,⟨(R u88 Z1122 88),(R (R (R Z5092 u14 14) u22 22) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2032,(R Z6706 u64 64),Z2032,Z2032⟩,⟨Z2736,(R Z7629 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u87 Z346 87),Z3984,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨Z2203,(R Z6862 u64 64),Z2203,Z2203⟩,(R u88 Z2881 88)⟩,⟨⟨(R u107 Z554 107),Z4232,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1606 87),Z6006,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2323 109),Z7191,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4848,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R Z6312 u92 92),Z1867,Z1867⟩,⟨Z2522,(R Z7385 u16 16),Z2522,Z2522⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R (R Z4915 u14 14) u78 78),Z928,Z928⟩,⟨(R u45 Z1892 45),Z6430,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2574,(R Z7443 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z192,Z3762,Z192,Z192⟩,⟨(R u87 Z1190 87),(R (R Z5129 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,(R (R Z6769 u16 16) u92 92),Z2063,Z2063⟩,⟨Z2781,(R Z7755 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u88 Z389 88),Z4092,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1383,Z5384,Z1383,Z1383⟩,⟨(R u107 Z2233 107),(R Z6921 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z612 u92 92),Z4512,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1731,(R Z6108 u16 16),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z979 87),Z5043,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1962,(R Z6550 u92 92),Z1962,Z1962⟩,⟨Z2641,Z7480,Z2641,Z2641⟩⟩,⟨⟨(R Z270 u22 22),Z3826,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 Z1238 88),(R (R Z5157 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2085,(R Z6792 u64 64),Z2085,Z2085⟩,⟨(R u87 Z2820 87),(R Z7829 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z455,(R (R Z4142 u14 14) u78 78),Z455,Z455⟩,⟨Z1424,Z5630,Z1424,Z1424⟩,⟨(R u107 Z2270 107),(R Z7062 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z750,Z4680,Z750,Z750⟩,⟨Z1779,Z6226,Z1779,Z1779⟩,⟨Z2478,(R Z7324 u16 16),Z2478,Z2478⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1016 88),(R (R Z5076 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1993,Z6634,Z1993,Z1993⟩,⟨(R u49 Z2688 49),Z7554,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z330,Z3878,Z330,Z330⟩,⟨(R Z1305 u93 93),(R (R Z5177 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6838 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2852⟩,⟨⟨(R Z508 u78 78),(R (R Z4176 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1575 29),(R Z5968 u16 16),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2311 45),Z7160,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z3090 124)⟩,⟨⟨Z812,(R (R Z4761 u14 14) u78 78),Z812,Z812⟩,⟨Z1849,(R Z6276 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2508 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z165,Z3684,Z165,Z165⟩,⟨(R u88 Z1134 88),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2047,Z6725,Z2047,Z2047⟩,⟨(R Z2756 u22 22),(R Z7692 u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z357,Z4004,Z357,Z357⟩,⟨(R u30 Z1326 30),Z5251,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2212 43),Z6869,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u88 Z2886 88)⟩,⟨⟨Z559,Z4252,Z559,Z559⟩,⟨(R u87 Z1616 87),Z6020,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2327 109),Z7200,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4871,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1874,Z6340,Z1874,Z1874⟩,⟨(R u49 Z2527 49),(R Z7393 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,(R (R Z4920 u14 14) u78 78),Z933,Z933⟩,⟨(R u109 Z1924 109),Z6440,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R Z7451 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1194 87),(R (R Z5133 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2067,(R Z6774 u16 16),Z2067,Z2067⟩,⟨Z2786,(R (R Z7765 u64 64) u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u88 Z395 88),Z4116,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1407 u92 92),(R Z5446 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2237 107),Z6940,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z616 u92 92),Z4572,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1755,(R Z6132 u92 92),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,(R (R Z5060 u14 14) u78 78),Z991,Z991⟩,⟨Z1975,(R Z6562 u92 92),Z1975,Z1975⟩,⟨(R u124 Z2659 124),(R Z7485 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z285,Z3831,Z285,Z285⟩,⟨(R u88 Z1246 88),(R (R Z5161 u14 14) u78 78),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2089,Z6800,Z2089,Z2089⟩,⟨Z2827,(R Z7836 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z475,(R (R Z4152 u14 14) u78 78),Z475,Z475⟩,⟨(R u30 (R u29 Z1467 29) 30),Z5692,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7081 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z755,Z4716,Z755,Z755⟩,⟨Z1784,(R Z6238 u16 16),Z1784,Z1784⟩,⟨Z2482,(R (R Z7343 u16 16) u92 92),Z2482,Z2482⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1028 88),(R (R Z5081 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2006,(R Z6650 u64 64),Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R Z7560 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,⟨(R u30 Z1312 30),(R (R Z5182 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6843 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u43 Z519 43),Z4192,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R Z5989 u92 92),Z1582,Z1582⟩,⟨(R u109 Z2315 109),(R Z7177 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z823,(R (R Z4766 u14 14) u78 78),Z823,Z823⟩,⟨Z1856,(R Z6284 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2512 113),(R Z7374 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3320⟩⟩,⟨⟨⟨Z176,Z3713,Z176,Z176⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2051,Z6740,Z2051,Z2051⟩,⟨Z2768,(R Z7711 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z376 u24 24),Z4032,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1353,Z5270,Z1353,Z1353⟩,⟨(R u43 Z2217 43),(R Z6873 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z587 u16 16),(R Z4338 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,(R Z6038 u16 16),Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R Z7238 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u30 Z3165 30)⟩,⟨⟨(R Z904 u22 22),Z4894,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1878,(R Z6364 u92 92),Z1878,Z1878⟩,⟨(R u49 Z2531 49),Z7398,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30848 ok30848)
