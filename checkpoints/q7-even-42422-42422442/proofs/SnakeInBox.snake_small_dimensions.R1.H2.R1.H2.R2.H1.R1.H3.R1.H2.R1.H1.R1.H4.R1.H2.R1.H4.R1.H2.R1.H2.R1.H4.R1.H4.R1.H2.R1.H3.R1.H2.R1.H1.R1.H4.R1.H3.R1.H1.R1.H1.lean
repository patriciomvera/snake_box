import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 7674638261661448142890) (lf 57349)) (node (lf 11342749829) (lf 10200743952) (lf 11342749829) (lf 11342749829)) (node (lf 12953452704) (lf 9371873831031705026614) (lf 12953452704) (lf 12953452704)) (node (lf 1990885) (lf 747672308961034248) (lf 1990885) (lf 1990885))) (node (node (lf 40134926016521) (lf 3440973) (lf 1071964470836232252) (lf 40134926016521)) (node (lf 26941055131661) (lf 8264898033328603856920) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 136354475212896) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 6567779557548658819084) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13892837519) (lf 107212987154448) (lf 13892837519) (lf 13892837519)) (node (lf 11289920815357025861650) (lf 12885426204) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123159329751244) (lf 116009886548010) (lf 123159329751244) (lf 123159329751244)) (node (lf 2040053) (lf 738668408241160206) (lf 2040053) (lf 2040053))) (node (node (lf 119307817394313) (lf 116561319460908) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126002723126591642) (lf 9371873823335123632168) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 122607358115888) (lf 14564270233) (lf 14564270233)) (node (lf 1148555360443547838) (lf 129753110380604) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1098971775351881770) (lf 1204363)) (node (lf 1384489) (lf 11274616848) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 801715504489578504) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294652502150) (lf 3539287) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926403915789) (lf 7084387477402337886232) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 1044951121154342920) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 765688906225369100) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605734408) (lf 107212584615960) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16375906452) (lf 819741997224263710) (lf 16375906452) (lf 16375906452)) (node (lf 134705007206597) (lf 129756533358700) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783987) (lf 1071934784022216718) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550627467) (lf 1144021519950659638) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956063) (lf 12214255660) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 116011630624824) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 8781415881189735350308) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3309881) (lf 936845484885508144) (lf 4630814725)) (node (lf 57727112224777) (lf 1144016568389681168) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 116561118134336) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 8781587002582412951560) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 11476983951) (lf 123155503644696) (lf 11476983951) (lf 11476983951)) (node (lf 8707854107422429315212) (lf 1044951121422778380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 9002803818478277361676) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 109964249595932) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 9150422816960100646942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 1044951123033391140) (lf 1777863) (lf 1777863)) (node (lf 136905708437736) (lf 1071938082557100052) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 105014166282395) (lf 13423108168) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 954875276826345516) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 130856849883196) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 882795691481989156) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 104457765879864) (lf 9597689991)) (node (lf 1044931881915957412) (lf 17046683664) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912455598217) (lf 9150539935839179931724) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 8559955859918876213260) (lf 15503777959) (lf 15503777959))) (node (node (lf 112159649513604) (lf 3228021) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737416605737) (lf 1144006672784883740) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 1071979316391034894) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1062926485121630220) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 918826688060948520) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 122606955495466) (lf 8120901717) (lf 8120901717)) (node (lf 16846250171) (lf 1062942981286101034) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880453079192) (lf 1144030866671910996) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356260913) (lf 7084387493895012302902) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 639585917903945736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473689) (lf 8560081975002093977638) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 90119) (lf 3326245) (lf 801734196187250730) (lf 90119)) (node (lf 10846928731713944436742) (lf 92361661317136) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 6567806576947399835656) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869319544422404) (lf 3440975) (lf 1098992666072973372) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 819738698689380376) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 116009215262728) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 7231862344203410636812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898509) (lf 109964249595920) (lf 44531361898509) (lf 44531361898509)) (node (lf 12550824083) (lf 13825064988) (lf 12550824083) (lf 12550824083)) (node (lf 942163) (lf 122607493185586) (lf 942163) (lf 942163)) (node (lf 16443547861) (lf 765690006005432334) (lf 16443547861) (lf 16443547861))) (node (node (lf 972865490711134344) (lf 136350381572140) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33539064438813) (lf 123156577386536) (lf 33539064438813) (lf 33539064438813)) (node (lf 1007709) (lf 1044951123838697520) (lf 1007709) (lf 1007709)) (node (lf 8523817057) (lf 6494001601647080685604) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1597587) (lf 3244337) (lf 8560226092389193351210) (lf 1597587)) (node (lf 57727112241189) (lf 112155286667280) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9371954898024021098554) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1044909887320424456) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 7822284261949826400280) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 122606285062156) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 7674611223571009454092) (lf 16846250155) (lf 16846250155))) (node (node (lf 82814444134824463330082835) (lf 927848735823216664) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638441930791) (lf 10603560990) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 134154579869812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 1044923084413141012) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164980977407000588) (lf 12483584058) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216672799) (lf 918836583665713196) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 130856849883192) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3195197) (lf 1098975073886765104) (lf 13221568645)) (node (lf 57728185999369) (lf 1008911876090232848) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 6493893502061884063756) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559941) (lf 3178861) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040419471) (lf 86864371630108) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 116009215311886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648378493627318350) (lf 76969840934924) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 14295408773) (lf 116561319460892) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 9150449838557864919070) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 950356289538883622) (lf 2023635) (lf 2023635)) (node (lf 136905574121688) (lf 90170691387428) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 8191210140627843104918) (lf 1008918479804039244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 13825065004) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 5239505895649074839560) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 1071946878650122276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 129749620326456) (lf 10134610055)) (node (lf 1044931881915941000) (lf 819738698689249304) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035209) (lf 139651667968076) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 765699906978791436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204103) (lf 3408249) (lf 17043571204103) (lf 17043571204103)) (node (lf 11215908654132547092496) (lf 360476) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 950352989795991572) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 8560145011103226118156) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 1144021518340046878) (lf 12282159239) (lf 12282159239)) (node (lf 34638576115755) (lf 100066832859176) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 950373881993625642) (lf 6510288921) (lf 6510288921)) (node (lf 16779215084) (lf 855780696961564720) (lf 16779215084) (lf 16779215084))) (node (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 4362592305) (lf 7600923349557583544374) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764448) (lf 7674512142180183867400) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 1044926379994841126) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 855777391849963562) (lf 1138821)) (node (lf 10847144912192639614982) (lf 109955994845200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734143692805) (lf 7600923351756606799930) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925283) (lf 7674611221371986198536) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111943) (lf 3391829) (lf 1071986461069115452) (lf 110512261111943)) (node (lf 33538393350181) (lf 954846689523761176) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 950357387037261832) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8781388846397831544844) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 123158389325840) (lf 26939175837705) (lf 26939175837705)) (node (lf 12013838485) (lf 16643981340) (lf 12013838485) (lf 12013838485)) (node (lf 1990867) (lf 14161281084) (lf 1990867) (lf 1990867)) (node (lf 8523817079) (lf 792711603769704462) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946378259) (lf 878304194132918326) (lf 1946378259) (lf 1946378259)) (node (lf 1423172670715281436) (lf 139649252048936) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1007691) (lf 116010422566962) (lf 1007691) (lf 1007691)) (node (lf 211114689232960) (lf 6494019616045590200356) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 801737494722134064) (lf 1409359877)) (node (lf 31338833174537) (lf 864791188308672528) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302198343) (lf 8265042170506912530496) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1044909887320457224) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 16040468651) (lf 109961363914776) (lf 16040468651) (lf 16040468651)) (node (lf 121510062301325) (lf 1004396184787566604) (lf 121510062301325) (lf 121510062301325)) (node (lf 1639370194860933196) (lf 9002776796880513089548) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 7084369466302363254814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974937) (lf 950356289404665892) (lf 974937) (lf 974937)) (node (lf 8121131113) (lf 765693304540315668) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020038557708) (lf 1008911880586788928) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11732696719620923899934) (lf 1144016568389681196) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 2056347) (lf 116012436029500) (lf 2056347) (lf 2056347)) (node (lf 3211529) (lf 801730897652367396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3211583) (lf 9003056039848619868208) (lf 11074183301)) (node (lf 97318121824393) (lf 13422362640) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877828) (lf 113263120072776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 720657313635139596) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583311) (lf 10603446300) (lf 16040583311) (lf 16040583311)) (node (lf 114912858267791) (lf 950352989393338382) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718443) (lf 1044912086343680012) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080579607) (lf 1597468) (lf 2080579607) (lf 2080579607)) (node (lf 35737953443865) (lf 116558836432926) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 1062965521677123622) (lf 1826967) (lf 1826967)) (node (lf 2089211) (lf 91270203015206) (lf 2089211) (lf 2089211))) (node (node (lf 106113677910169) (lf 954876383787122766) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551866527) (lf 14227767340) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 6493884492663606050824) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 8707800041680603316260) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 936853181466918972) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 1008889885857382424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560226109437932765320) (lf 9371954909019137376334) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 882793497290637324) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961593097067841052682) (lf 3219847) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11215908654132547092496) (lf 864793387331960860) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535388905489) (lf 950363984912433172) (lf 44535388905489) (lf 44535388905489)) (node (lf 1675405039932162148) (lf 8560226075896518934540) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10330428896601853558792) (lf 11275624488) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911211163) (lf 105564391079976) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1062965521945559082) (lf 15101272277) (lf 15101272277)) (node (lf 16376496348) (lf 104464342564920) (lf 16376496348) (lf 16376496348))) (node (node (lf 1400995) (lf 17046683683) (lf 1400995) (lf 1400995)) (node (lf 4362543153) (lf 9150449851752004452406) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 6272631650169745866760) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 1044926379994873894) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 936842186350624810) (lf 1138823)) (node (lf 127005875314855) (lf 136347495137296) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 109963645616186) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 792708305234821128) (lf 1876069) (lf 1876069))) (node (node (lf 756688309476966532) (lf 3539285) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477755949) (lf 1143997876691894296) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344237589254090412032012) (lf 950363984107126792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 7231871351402665394188) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035244958226898321416) (lf 139651063988240) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11946721428) (lf 6862945487022662680606) (lf 11946721428) (lf 11946721428)) (node (lf 102762974726248130400632900) (lf 122608701145156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130803) (lf 882783596854083598) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671579283) (lf 12214362166) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 900819985864507436) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 14160461880) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 7010528450110397169700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 1062946276330897456) (lf 2483134469)) (node (lf 26940786647049) (lf 1144014369366392848) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 8265069192104676802624) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 7674701293364533772296) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 12819243151) (lf 112160387203096) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629901) (lf 116007872462860) (lf 130306960629901) (lf 130306960629901)) (node (lf 1639370194458083372) (lf 7231916387398939181068) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 10182728842672787832836) (lf 107213658325020) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855784546461073558) (lf 9371765731446508404766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 116009483075620) (lf 974871) (lf 974871)) (node (lf 113643491687329514818043960) (lf 855765297222090772) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613777399822) (lf 12885450816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117051) (lf 1008916274136809516) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 129749620514876) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 855774093315080228) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 1044932977064640562) (lf 2617319431)) (node (lf 128104984289445) (lf 14227767312) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035271) (lf 136352864600136) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 666609714691473420) (lf 16577847527) (lf 16577847527))) (node (node (lf 9463480452) (lf 3342703) (lf 9463480452) (lf 9463480452)) (node (lf 1071961176731369614) (lf 900812289282998300) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 116008006680590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 855760899175579660) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080563207) (lf 89620801224734) (lf 2080563207) (lf 2080563207)) (node (lf 11511056563710617518104) (lf 136350046027806) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076798002143725928598) (lf 950357389318963242) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816755) (lf 93469226270762) (lf 17114816755) (lf 17114816755))) (node (node (lf 105563922088088) (lf 1008922877850550356) (lf 105563922088088) (lf 105563922088088)) (node (lf 17114325151) (lf 1144037459110920236) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 7231754255613330292744) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 7010528451209908797478) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133315338247) (lf 3457353) (lf 1098982770468175932) (lf 40133315338247)) (node (lf 15772115115) (lf 8264852997332330070040) (lf 15772115115) (lf 15772115115)) (node (lf 1663051) (lf 9371954912317672259668) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1098966279404814348) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124955787) (lf 3506559) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225878437907) (lf 1116994970222805020) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709085573325) (lf 116009483894820) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712114419) (lf 9003056020057410568204) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573028832560988168) (lf 107214866432044) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855786745484361882) (lf 109962437656616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272265) (lf 1098994318964588586) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 104464342564924) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773348923201055662114) (lf 83564762955792) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953567408) (lf 9150503894947532996662) (lf 12953567408) (lf 12953567408)) (node (lf 942115) (lf 7674584199774221926408) (lf 942115) (lf 942115)) (node (lf 3473695) (lf 792726996664057898) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 8560081977201117233194) (lf 90117)) (node (lf 15369314469) (lf 1116976278524854288) (lf 15369314469) (lf 15369314469)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163))) (node (node (lf 40134926082057) (lf 3457357) (lf 1044949469739221052) (lf 40134926082057)) (node (lf 59926672416811) (lf 92369177608216) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 139653010145376) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 738667308461096972) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394254614662) (lf 10939105296) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550856883) (lf 13422362652) (lf 12550856883) (lf 12550856883)) (node (lf 123159329751240) (lf 122606956314666) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905641205973) (lf 8707601871202370748430) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 720660063086346376) (lf 123156241842220) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 116559507521576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711884953) (lf 116010288382000) (lf 16711884953) (lf 16711884953)) (node (lf 1148555359906676926) (lf 130852622024764) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335435) (lf 3506477) (lf 8560145027595900534826) (lf 1335435)) (node (lf 26940786663461) (lf 1144006672784883728) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 116560715481146) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 7674647250169005228040) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812294652502148) (lf 3359067) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59927477723149) (lf 7379535382582227583000) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323595) (lf 1004380791624548364) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 765688906493804556) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 878301993096364056) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 864777994169057310) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 129757338665068) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 765699907515662356) (lf 16577880247) (lf 16577880247))) (node (node (lf 837756402512576650) (lf 878307492936286266) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148511) (lf 1116992771199516716) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 127557509644344) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 792723698129174564) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 1044931877553012784) (lf 9463472261)) (node (lf 31339370061833) (lf 900825483422728208) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 9150539929242110165056) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 9002947931467330224136) (lf 1892455) (lf 1892455))) (node (node (lf 15944059559947) (lf 3260777) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040419495) (lf 9371954879332323426328) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898083468) (lf 1062965519932293132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324303) (lf 801717703512834060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876933) (lf 112163272884252) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 9371783745845017919518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 1044957720103157796) (lf 2023641) (lf 2023641)) (node (lf 136905708437720) (lf 765702107344224292) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88521357582479) (lf 13423370312) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 13690830892) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 134154579509308) (lf 15101305045) (lf 15101305045)) (node (lf 3375377) (lf 936838887815741476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 107756703416376) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 1144050653250650128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595131529) (lf 123158993305676) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 8707529812508821061644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13691363460) (lf 3277173) (lf 13691363460) (lf 13691363460)) (node (lf 26941055115281) (lf 100059182366748) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523156041) (lf 116009215361044) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846332147) (lf 1071933684510588940) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175639) (lf 1008913529518686238) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 11274649640) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 950363986388828202) (lf 5973385241) (lf 5973385241)) (node (lf 16846332141) (lf 1098971778305130538) (lf 16846332141) (lf 16846332141))) (node (node (lf 123158188531864) (lf 15033720928) (lf 123158188531864) (lf 123158188531864)) (node (lf 4362592317) (lf 102266795671606) (lf 4362592317) (lf 4362592317)) (node (lf 123709890896033) (lf 7674485120582419595272) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490073) (lf 801731997163995174) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 7674647268860702900266) (lf 155655)) (node (lf 10847144912192706764834) (lf 2953019408) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663171) (lf 9371954895824997842998) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 765686707202113544) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209030) (lf 3457359) (lf 1062977062656868412) (lf 79791760605869320014209030)) (node (lf 33538124898317) (lf 837753097467297816) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 950352988990685192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129196200) (lf 7674584201973245181964) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 26939175854089) (lf 112163272884240) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 14227767324) (lf 102816619585683) (lf 102816619585683)) (node (lf 679955) (lf 10738098232) (lf 679955) (lf 679955)) (node (lf 2007269) (lf 7010528438015769264142) (lf 2007269) (lf 2007269))) (node (node (lf 972865490711117960) (lf 136352529055788) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738221912093) (lf 9150593959243499175976) (lf 35738221912093) (lf 35738221912093)) (node (lf 761883) (lf 1044957720908464176) (lf 761883) (lf 761883)) (node (lf 8523817025) (lf 747687701855387684) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 8707800044979138199594) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 360464) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 136351925076026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 855758700152324104) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 11879669927) (lf 8265006119719660945432) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323589) (lf 950349690724188172) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 8560054939110678544396) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 954870333587488792) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1116979577059901470) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 134155385176180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372063017957968363702) (lf 738671706776043540) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164998020038606868) (lf 12482797626) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11732417495893935570974) (lf 1008908577555300396) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1728667) (lf 116011227922492) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3244349) (lf 8707718983484380266544) (lf 10000375941)) (node (lf 97318121824421) (lf 12885426192) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166948361) (lf 136352327729216) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 639588116927201292) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 3195245) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819161231) (lf 819741997224149020) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 122606285078542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648386740300103758) (lf 855760899175546892) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 954846693886673028) (lf 123156241842204) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772715033) (lf 9371810767442782191646) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 116009617293350) (lf 1728663) (lf 1728663)) (node (lf 2056315) (lf 1044925284241702948) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 13691805772) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866551) (lf 1117005965339246636) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810645) (lf 5460866824533992112136) (lf 1810645) (lf 1810645)) (node (lf 3490065) (lf 1098968476816998436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 130849266171960) (lf 11208351879)) (node (lf 1400875) (lf 837753097467166744) (lf 1400875) (lf 1400875)) (node (lf 128107668906121) (lf 116562057658446) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757368004680) (lf 792721504743063564) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381414440) (lf 139646432804892) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523123217) (lf 950356288330924052) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 8707718963693170966540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 837761900606865448) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9371765736944066543656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 1004417077522071594) (lf 8120901705) (lf 8120901705)) (node (lf 16779215068) (lf 1044931881311469616) (lf 16779215068) (lf 16779215068))) (node (node (lf 417827) (lf 16643981347) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 7822284278442500816950) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714698912) (lf 765699906710355976) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440925) (lf 855775192826740774) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1062942977796014122) (lf 1204357)) (node (lf 12282306727) (lf 113254932381712) (lf 12282306727) (lf 12282306727)) (node (lf 97926681079912863791333380) (lf 105565599039546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 8560054936911655288840) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3424597) (lf 1099008059235991612) (lf 92919001325701)) (node (lf 26941055082509) (lf 1008889885857513496) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 116007603994632) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 9002749775282748817420) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 1335312) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443138213) (lf 17046683676) (lf 16443138213) (lf 16443138213)) (node (lf 1728659) (lf 14966587452) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 7674638246268285353998) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378251) (lf 1008913531129298998) (lf 1946378251) (lf 1946378251)) (node (lf 1423172670715166748) (lf 9372062974519473537064) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 614427) (lf 116010422599730) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 6567806592340562624548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3227955) (lf 96761050234928) (lf 2483101701)) (node (lf 57728185999399) (lf 918834384642424848) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528711) (lf 109964048269376) (lf 4899528711) (lf 4899528711)) (node (lf 15638241477) (lf 1062924286098374664) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 12819243175) (lf 9150485864056349065240) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323533) (lf 950356287794053132) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 792710503989641228) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 1116999920173121560) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 7600878300367170224158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 1004399484933111844) (lf 729111) (lf 729111)) (node (lf 8121131065) (lf 792714902304587796) (lf 8121131065) (lf 8121131065))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 12885426220) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 122609505796156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227913) (lf 7674647265562168016932) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3244351) (lf 9003074054247129382960) (lf 13221666949)) (node (lf 128104984289447) (lf 1117002666804314128) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135164195684672269221896) (lf 116561655005256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 6124985642184786214924) (lf 16577798375) (lf 16577798375))) (node (node (lf 80999653353768227677749252) (lf 3211631) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780697633505422) (lf 1116979577059786780) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967695) (lf 1004396184921784334) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 1062926485121597452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1677910023) (lf 136350381572124) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023593) (lf 9150539910550412492830) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 1071979318001647654) (lf 2023623) (lf 2023623)) (node (lf 2056435) (lf 792727003643379754) (lf 2056435) (lf 2056435))) (node (node (lf 123705863954585) (lf 1008919579315667022) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819292319) (lf 1144030862041055276) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 6567671468958578475016) (lf 1040479) (lf 1040479)) (node (lf 3195157) (lf 8707908128071660404772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 1044939574134423612) (lf 7305658333200028598407)) (node (lf 90068884532266470469812234) (lf 10200776728) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262138234951729288) (lf 136353267253326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757367775272) (lf 936836692819181580) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9961593097067841052678) (lf 3416479) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12953460905) (lf 918836583665713180) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395921) (lf 950367283447365652) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724918087124272316500) (lf 8707800028486463782924) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330573011789929414664) (lf 13087604776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 9150449844055423057960) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1062972119015325738) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 107762877497400) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 9371810780636921724982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 6493992579054663139336) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 1062940778772791334) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1044928579018129450) (lf 1204359)) (node (lf 12282290311) (lf 864777994168942608) (lf 12282290311) (lf 12282290311)) (node (lf 125907840344261) (lf 112162668904506) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 7674638242969750470664) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803497552822404) (lf 3359063) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416781) (lf 6863008534118911098904) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 1004407179635572744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 8707610877302113878028) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 878288798956634136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16376021156) (lf 7379454321087469649950) (lf 16376021156) (lf 16376021156)) (node (lf 102762089264516544363790356) (lf 116012436684880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114800375) (lf 936826793187835918) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579275) (lf 13087719478) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 918834384642424876) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 14965768248) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 7674611236765148987428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 1098975073886732336) (lf 4630618117)) (node (lf 57727649128485) (lf 864793387331960848) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 113262583201856) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 7674728314962298044424) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3195235) (lf 11476885643) (lf 11476885643)) (node (lf 16040583345) (lf 113259898847256) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 122604942229516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 7674638245168773726220) (lf 15906726093) (lf 15906726093))) (node (node (lf 10182981044251920580612) (lf 100066497314844) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989974220161190) (lf 7084387480700872769566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 122606552842276) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905775554793) (lf 882786895388966932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777367054) (lf 13087801408) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 13422362668) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 129756532932668) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 1044925280483213348) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 1062947375842558002) (lf 2617368583)) (node (lf 128104447385737) (lf 15033171984) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 139651399532616) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 7010429357724455305228) (lf 16040911047) (lf 16040911047))) (node (node (lf 112159649513604) (lf 3482023) (lf 112159649513604) (lf 112159649513604)) (node (lf 1071961176731336846) (lf 1008898681950502940) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297806) (lf 122605076447246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 882782497342455820) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 107212987269150) (lf 3691241495) (lf 3691241495)) (node (lf 11511308769138242404392) (lf 139648580960286) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777753) (lf 116009885696042) (lf 1777753) (lf 1777753)) (node (lf 17114816747) (lf 882798996190953514) (lf 17114816747) (lf 17114816747))) (node (node (lf 123156108132504) (lf 14228414548) (lf 123156108132504) (lf 123156108132504)) (node (lf 9371810785588751548574) (lf 16643981356) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2089183) (lf 7674476113383164837896) (lf 2089183) (lf 2089183)) (node (lf 3375385) (lf 8560054953404329705510) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271621) (lf 3539273) (lf 936856480001851452) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 86871619387416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 136353669906516) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 6125057699778824273932) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480967) (lf 3178881) (lf 10671480967) (lf 10671480967)) (node (lf 11289668611578869858322) (lf 1144016568389681180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085573321) (lf 122606553661476) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007283) (lf 9003074034455920082956) (lf 2007283) (lf 2007283))) (node (node (lf 10330573028832560971784) (lf 109962102112300) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004372998078634) (lf 9150485872852442087464) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711950553) (lf 950357389721616432) (lf 16711950553) (lf 16711950553)) (node (lf 140204578824383) (lf 107762877497404) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274378863047984037892) (lf 837753097467133968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953567392) (lf 8265069186607118663734) (lf 12953567392) (lf 12953567392)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 792726996932493354) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 8707655929791062081578) (lf 155653)) (node (lf 1026913085091496068) (lf 1143997876691730448) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 581699) (lf 116560447045686) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131))) (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 1062963868517138492) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 9150341748868272947224) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 139654620758136) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 738667308729532428) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9346855575561) (lf 13086588944) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 954875276826345500) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 116010289201200) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712114405) (lf 747675607495917582) (lf 16712114405) (lf 16712114405))) (node (node (lf 972865490711134356) (lf 1335340) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738222026797) (lf 9150539916047970631720) (lf 35738222026797) (lf 35738222026797)) (node (lf 761939) (lf 122607358148656) (lf 761939) (lf 761939)) (node (lf 1148553160883421374) (lf 134151156957244) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3178801) (lf 8707718980185845383210) (lf 1597579)) (node (lf 31338833174565) (lf 100059182366736) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 9371900854828492554298) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 74770817679368) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 102264782405656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 950340894631034892) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 7010528436916257636364) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 900827138058944536) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930803) (lf 918821190502809630) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406084) (lf 130856044986478) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 87970862825492) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 1008913531397734458) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 1144014369366392876) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 127558314950712) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 792723698397610020) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 1062946276330930224) (lf 10000343173)) (node (lf 57728186064937) (lf 918839882200645648) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 9371900858127027437632) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 6051171644292049518604) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740152582155) (lf 3309929) (lf 24740152582155) (lf 24740152582155)) (node (lf 12819193999) (lf 136349643374616) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 1098994316951322636) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 7674647252368028483596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 113262784528412) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558569) (lf 7822284265248361283614) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 950352991003951142) (lf 1777815) (lf 1777815)) (node (lf 1121531563521933528) (lf 792723705108496420) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282383) (lf 954875282128011340) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117023) (lf 1117004865827602476) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 1044957721847988286) (lf 15101305037) (lf 15101305037)) (node (lf 3408145) (lf 1044925280483246116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 114354578489400) (lf 11208302727)) (node (lf 1044928033423917192) (lf 756688302966538264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 9371954907919625748556) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 738678309214519308) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 102258474057756) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 122606285127700) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 1098955282677465100) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 6863008542915004121128) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 1004407181917274154) (lf 6510288969) (lf 6510288969)) (node (lf 16443613405) (lf 96767761121328) (lf 16443613405) (lf 16443613405))) (node (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 9150422830154240180278) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709622460577) (lf 6272559592575707807752) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522841) (lf 7674647266661679644710) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 8707664936990316838954) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 102258473926672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 765686707470549000) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869320014209028) (lf 3539279) (lf 1071984262045827132) (lf 79791760605869320014209028)) (node (lf 59927477723179) (lf 864774695634173976) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679437) (lf 1004396184519131144) (lf 1679437) (lf 1679437)) (node (lf 1117020815994978472) (lf 8560027917512914272268) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44531361898505) (lf 116559171977232) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 15033171996) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 14161281080) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 8560054940210190172174) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 139648916504620) (lf 1269787) (lf 1269787)) (node (lf 11658630518499585654812) (lf 9371954888128416448552) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 680011) (lf 1062965522348212272) (lf 680011) (lf 680011)) (node (lf 8523620417) (lf 747687702123823140) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1089541) (lf 3326257) (lf 8707908131370195288106) (lf 1089541)) (node (lf 26940786663433) (lf 136347495268368) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 139650460008506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 882780298319200264) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 12819243179) (lf 105563317338136) (lf 12819243179) (lf 12819243179)) (node (lf 114912724033677) (lf 1004392886252634124) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 8707628891700623392780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 1144001175226777630) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 950352990869733412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 747678906030800916) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606860) (lf 13087752250) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11732696719620923932726) (lf 12482723884) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056395) (lf 122608297689148) (lf 2056395) (lf 2056395)) (node (lf 3457287) (lf 8707655926492527198244) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 8707800048277673082928) (lf 11074117765)) (node (lf 92919941079177) (lf 1116998268757737488) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 7674485122781442850828) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143965709) (lf 3244397) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583335) (lf 864777994168942620) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 1004392886386851854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648386740300070990) (lf 882782497342423052) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1237015) (lf 123158389325852) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 9371846796239801221150) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827015) (lf 122606687060006) (lf 1827015) (lf 1827015)) (node (lf 8523833451) (lf 1062939682751217700) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140627843072142) (lf 1144026468625399884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 1144027563506122796) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 720652915320127496) (lf 1810637) (lf 1810637)) (node (lf 3522833) (lf 8560145024297365651492) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 134148203708472) (lf 13355835527)) (node (lf 10994520700901422022666) (lf 864774695634042904) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769540) (lf 9150539936938691559502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757368004648) (lf 87970325921804) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9961376916589078724614) (lf 3506553) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369121227708629008) (lf 12214255644) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750412305) (lf 116008409301012) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 9002866868873060663308) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 878304193193394216) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550600218) (lf 8264979106917989695528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 1044951123436044330) (lf 5973286937) (lf 5973286937)) (node (lf 16779149532) (lf 97867272781874) (lf 16779149532) (lf 16779149532))) (node (node (lf 1351843) (lf 16643981379) (lf 1351843) (lf 1351843)) (node (lf 4362575929) (lf 8265006136212335362102) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 87970057519112) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 882796790993616934) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 855777391849996330) (lf 1335429)) (node (lf 15503532199) (lf 123151744991248) (lf 15503532199) (lf 15503532199)) (node (lf 97926681115941660810297348) (lf 9150449853951027707962) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 8707628889501600137224) (lf 1597603) (lf 1597603))) (node (node (lf 110512261111941) (lf 3473749) (lf 8560172060188781084734) (lf 110512261111941)) (node (lf 59926672416805) (lf 10200907800) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 116007604027400) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 6272640659568023879692) (lf 7449960523) (lf 7449960523))) (node (node (lf 44533509398541) (lf 1597456) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443138197) (lf 1144050653250650140) (lf 16443138197) (lf 16443138197)) (node (lf 1744981) (lf 122608298491966) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 78069352562702) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959660571) (lf 12214255651) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 837769590141796396) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 122607492366386) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 765702100364902436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 855780690384846896) (lf 4630585349)) (node (lf 57727112241161) (lf 12214255632) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 1071931485487333384) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 11879637135) (lf 9371846792941266337816) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629957) (lf 1004399483322499084) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639370194860736556) (lf 792710504258076684) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 46731190542357) (lf 1144021517937393688) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 100066161770526) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 116009483042852) (lf 680007) (lf 680007)) (node (lf 66528306077753) (lf 8560081965106489327636) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960965571011592206) (lf 12885426211) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575611) (lf 1116998268757737516) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 127557509644348) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 8707664933691781955620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3277119) (lf 97860561862706) (lf 13221798021)) (node (lf 128104447402121) (lf 13690830864) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 123158724870216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 6272559594774731063308) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731369638) (lf 1144001175226662940) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405532717199) (lf 116008006647822) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718439) (lf 1071933684510556172) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691192343) (lf 136352529055772) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 123155906297886) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 950356289807319082) (lf 1630359) (lf 1630359)) (node (lf 2056427) (lf 801734202898137130) (lf 2056427) (lf 2056427))) (node (node (lf 123708011454623) (lf 13825761358) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325175) (lf 15033172012) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 630578718649188360) (lf 778271) (lf 778271)) (node (lf 3227925) (lf 8781713118765142343716) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1062953972912341052) (lf 1122313)) (node (lf 10994736881380117200906) (lf 1116976278524887064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769480) (lf 139651802185806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757233557544) (lf 1044923083876270092) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12886352040) (lf 1008908577555300380) (lf 12886352040) (lf 12886352040)) (node (lf 53331750363153) (lf 1044951121959649300) (lf 53331750363153) (lf 53331750363153)) (node (lf 1675403390463279188) (lf 9002947933666353479692) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10330573028832560988180) (lf 1116999921246863400) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 102816351084699) (lf 9371810772940340330536) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 1071972721200316458) (lf 16711885013) (lf 16711885013)) (node (lf 8523833455) (lf 127554087092280) (lf 8523833455) (lf 8523833455))) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 109963377180726) (lf 106115691323553) (lf 106115691323553)) (node (lf 942183) (lf 738665109706276872) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 1071947978161750054) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1062942977796046890) (lf 1335431)) (node (lf 15503646887) (lf 10603446288) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 113262180548666) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 8560081958509419560968) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812293645844612) (lf 3424599) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538124849165) (lf 8264961083723387158552) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 950373879711924232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 6494019602851450667020) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750796) (lf 878294296514854936) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16376021140) (lf 92369580261406) (lf 16376021140) (lf 16376021140)) (node (lf 102762974726248130400632852) (lf 122609506451536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 1044913185855340558) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550660251) (lf 1116992774085738550) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 927841584031383596) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 116011227922488) (lf 2056413) (lf 2056413)) (node (lf 3252619) (lf 8560054952304818077732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 855780690384879664) (lf 2483200005)) (node (lf 31338833158153) (lf 918836583665713168) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 9371873836529263165504) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3178857) (lf 13624500363) (lf 13624500363)) (node (lf 16040468623) (lf 8265096191712208519192) (lf 16040468623) (lf 16040468623)) (node (lf 8117504253868195217548) (lf 1004407179904008204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 8560081960708442816524) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981046451145187332) (lf 107214597963804) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107989974220161174) (lf 7822257243650597011486) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 950363985986175012) (lf 1777875) (lf 1777875)) (node (lf 136905641238745) (lf 1044916484390223892) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572064459407374) (lf 1116998271643877440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691372703) (lf 1117002666804314156) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 129749620613180) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 1062939679261130788) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 8707718984583891894322) (lf 4765048839)) (node (lf 128104984289417) (lf 1144037459110920208) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 113263388508236) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015))) (node (node (lf 112159649513604) (lf 3178869) (lf 112159649513604) (lf 112159649513604)) (node (lf 1071961176328683662) (lf 11274616860) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125265038) (lf 1004407180038225934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 936825693676208140) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 10268893331) (lf 10268893331)) (node (lf 11511308765289750265880) (lf 837761893560320040) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288981) (lf 122606955462698) (lf 6510288981) (lf 6510288981)) (node (lf 17114816699) (lf 936842191719497770) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079192) (lf 14228676692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 17046683692) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 8559919828922833928200) (lf 1826975) (lf 1826975)) (node (lf 3408153) (lf 792724797640802342) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 1044942872669356092) (lf 22541666230281)) (node (lf 26941055131685) (lf 9150296712871999160344) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181295691) (lf 139652204838996) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 6272631652368769122316) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955783) (lf 107212584452112) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357227327522) (lf 918839882200645660) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085556937) (lf 116009618112550) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114405) (lf 87970460172302) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954929289) (lf 109964249595948) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998078618) (lf 112161460944936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 96762593738800) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388927) (lf 114359947362364) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10773348921001831055364) (lf 864774695634010128) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115624206496) (lf 113261912113206) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 7010555475006696325162) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 9002803834970951778346) (lf 286725)) (node (lf 1368103) (lf 86863432089616) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9371900852629469298742) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 6494019600652427411464) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 1071971067906097212) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 9371702677753190219800) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 950340894362599432) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 7010501415318493364236) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 26939175854093) (lf 107214597963792) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 13690830876) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 122607358967856) (lf 696403) (lf 696403)) (node (lf 16712114389) (lf 765690005736996878) (lf 16712114389) (lf 16712114389))) (node (node (lf 972861642219094152) (lf 1597484) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026781) (lf 9371900844932887904296) (lf 35738222026781) (lf 35738222026781)) (node (lf 761931) (lf 1004407182319927344) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 1099005863165591656) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3211569) (lf 7674728333653995716650) (lf 1335443)) (node (lf 22542605918217) (lf 102258474057744) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 123157785346106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 936823494652919816) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 9150422813661565763608) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 116009215295500) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 7231889365801174908940) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422773267) (lf 918841536568459288) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 1008893184392396830) (lf 31339772796967) (lf 31339772796967)) (node (lf 8117540287063797563540) (lf 130856850292846) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783927) (lf 882793497827508244) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478020865789331144716) (lf 12482723875) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705567) (lf 864793387331960876) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 129756532932664) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 7010555471708161441828) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3178813) (lf 1071953475719888944) (lf 11074084997)) (node (lf 57727649128457) (lf 927847081589604368) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 123158187999296) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 6272532573176966791180) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 3342697) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040583339) (lf 139648178307096) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 950340894765252622) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648386740300103782) (lf 8707664920497642422284) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 14295441557) (lf 116559171977244) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 1004396186532397094) (lf 1728711) (lf 1728711)) (node (lf 136905708339416) (lf 90170691354660) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 8191075032088930599054) (lf 954875284275494988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 1144026463994478636) (lf 12819325111) (lf 12819325111)) (node (lf 1843421) (lf 1062972120357503038) (lf 1843421) (lf 1843421)) (node (lf 3440913) (lf 1062939679261163556) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 127550328635448) (lf 13355786375)) (node (lf 1044931881915957384) (lf 83565836730392) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311039013001) (lf 136353133035596) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500738633) (lf 747685508469276684) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 17043571204107) (lf 3252619) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416572945) (lf 112155286667292) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 950349691261059092) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880243) (lf 7231979437793722482700) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282224791) (lf 13087522846) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487979) (lf 8264961092519480180776) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 950367284923760682) (lf 8120967257) (lf 8120967257)) (node (lf 137455329968348) (lf 96767761154096) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 4362592313) (lf 9371783759039157452854) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764496) (lf 666607515668217864) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375389) (lf 91263492096038) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 93462515351594) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 105557411463184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 139650191573046) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 7010528434717234380808) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 3375445) (lf 1099005860212703292) (lf 110511187370119)) (node (lf 59926403964941) (lf 900803493190008856) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 950356287525617672) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8707601870102859120652) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398543) (lf 116561319460880) (lf 44533509398543) (lf 44533509398543)) (node (lf 8929061901273685835922) (lf 1117015860944044060) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 14966587448) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 8707628892800135020558) (lf 2023543) (lf 2023543))) (node (node (lf 2080612379) (lf 837769597188259894) (lf 2080612379) (lf 2080612379)) (node (lf 1423172670715281452) (lf 136350717116456) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 679963) (lf 1098994319367241776) (lf 679963) (lf 679963)) (node (lf 8120967233) (lf 8560036937906308562980) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 872488965) (lf 3162419) (lf 9003074050948594499626) (lf 872488965)) (node (lf 57727649128487) (lf 139646432804880) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 7822320312737077985344) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 936823494652952584) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 11879669903) (lf 9150449835259330035736) (lf 11879669903) (lf 11879669903)) (node (lf 130306960662733) (lf 950352989259120652) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 8781415867995595816972) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 6863008537417445982238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 1004396186398179364) (lf 729159) (lf 729159)) (node (lf 66528440295481) (lf 6494019607249497178132) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663780156267462668) (lf 1144021520219095098) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11732696719620923932702) (lf 1116994970222805036) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1663131) (lf 116011630624828) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 9002803831672416895012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3162431) (lf 8707908134668730171440) (lf 13221601413)) (node (lf 128104447402149) (lf 1144019866924613648) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 8707502790911056789516) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 3342701) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040386703) (lf 954849988058529820) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 1004393985898496014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 936825693676175372) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910035) (lf 1335324) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 9371873817837565493278) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023647) (lf 1004407181648838694) (lf 2023647) (lf 2023647)) (node (lf 8523833403) (lf 765703206855852070) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140077751713934) (lf 954876381639639118) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 1008922871206674476) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 6272523563778688778248) (lf 794719) (lf 794719)) (node (lf 3391763) (lf 8707718976887310499876) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 882809985133166652) (lf 11208417415)) (node (lf 10994736881380184383522) (lf 918817891967795224) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7969930299079227113608) (lf 123159127523406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 87970325954572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369129474381381648) (lf 1116992771199516700) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750395977) (lf 116008409333780) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528306159701) (lf 7674728317161321299980) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 31337759285257) (lf 954870334661230632) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 8265006128515753967656) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901657) (lf 1044957720505810986) (lf 8120901657) (lf 8120901657)) (node (lf 137455329968348) (lf 10737909816) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (node (lf 4362575921) (lf 105565330604086) (lf 4362575921) (lf 4362575921)) (node (lf 876645) (lf 936836692550746120) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 936839987327369254) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 882798990016872490) (lf 1597573)) (node (lf 100616656707719) (lf 229392) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 9371810782835944980538) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 792708304966385672) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350157) (lf 1116976278525018136) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 122604673794056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 747674507984289804) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398537) (lf 136352529055760) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443023509) (lf 6715371534432717832222) (lf 16443023509) (lf 16443023509)) (node (lf 64327135043605) (lf 116011631378500) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 855761998687207438) (lf 8523800631) (lf 8523800631))) (node (node (lf 3959676955) (lf 12215148598) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244535) (lf 864791188308672556) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 1062965522482430002) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 765702100633337892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1044931877552980016) (lf 1409392645)) (node (lf 31339370061861) (lf 1116992771199516688) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 112163071557696) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 1098953083654209544) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 16040468647) (lf 8265060162915189489688) (lf 16040468647) (lf 16040468647)) (node (lf 130305886822541) (lf 116007872430092) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 7010555458514021908492) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509573) (lf 107212987154460) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642742935) (lf 9150404802561591132190) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 122606552809508) (lf 581655) (lf 581655)) (node (lf 8121032761) (lf 81367887446036) (lf 8121032761) (lf 8121032761))) (node (node (lf 10551960982613777399830) (lf 12886237248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405471) (lf 1144019866924613676) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 127558314950716) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 90163980468260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 882803388063383602) (lf 1006706695)) (node (lf 97318121808009) (lf 13825064976) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 9371954905720602493000) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 6493920523659648335884) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953479747289230) (lf 864783491727163420) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 122605076414478) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 1098955282677432332) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080563219) (lf 139651063988252) (lf 2080563219) (lf 2080563219)) (node (lf 66524279021593) (lf 9371954882630858309662) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 1004399485335765034) (lf 2023575) (lf 2023575)) (node (lf 2056379) (lf 93469226237994) (lf 2056379) (lf 2056379))) (node (node (lf 123708011454617) (lf 13826023502) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200551833759) (lf 1117015860944044076) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 7010393326728413020168) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 765703200144965670) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 1071961172301299772) (lf 13745036271623)) (node (lf 12550758539) (lf 7084261376612771282968) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443753096) (lf 123159530176596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 1062937482385784844) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 12482723868) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1062965520469164052) (lf 114912858317001) (lf 114912858317001)) (node (lf 1675405039932047444) (lf 8707908114877520871436) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 84628054252196339615170568) (lf 102265520603180) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 7822320299542938452008) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 1071979318270083114) (lf 14564368537) (lf 14564368537)) (node (lf 8523735103) (lf 134151156957240) (lf 8523735103) (lf 8523735103))) (node (node (lf 10773096719422698307588) (lf 17047249022) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115624206496) (lf 112162400469046) (lf 106115624206496) (lf 106115624206496)) (node (lf 942187) (lf 7231862342004387381256) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 1098969576328626214) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1071950177185005610) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1116979577059786768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 9371873833230728282170) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 8707655911099364409352) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793297612932) (lf 3473751) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59927477723173) (lf 100065759117336) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 1004417075240370184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 6567806579146423091212) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605750792) (lf 89620398571544) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134152365310100) (lf 9371702681051725103134) (lf 134152365310100) (lf 134152365310100)) (node (lf 134704738771141) (lf 127557510103144) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130743) (lf 1062927584633257998) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 1116999922186387510) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 1008906378532012076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 122608297689144) (lf 1810587) (lf 1810587)) (node (lf 3260675) (lf 8707628904894762926116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 882802288551755824) (lf 4630683653)) (node (lf 57728185999397) (lf 12482723856) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819194023) (lf 116558433779736) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132620) (lf 950367282910494732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833233612) (lf 8707655913298387664908) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268876947) (lf 107215269134364) (lf 10268876947) (lf 10268876947)) (node (lf 1107986125593821334) (lf 102265185058846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 1004407181514620964) (lf 1827033) (lf 1827033)) (node (lf 1121531563521933528) (lf 1062930883168141332) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521357615247) (lf 954873085252239432) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200686117047) (lf 1144024264971190316) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 129757338239036) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 855774093315112996) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79187223900077411688054791) (lf 3473729) (lf 8560226096787239862322) (lf 79187223900077411688054791)) (node (lf 792726454291169416) (lf 16643981328) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 7674512144379207122956) (lf 16577781927) (lf 16577781927))) (node (node (lf 13691363466) (lf 3195253) (lf 13691363466) (lf 13691363466)) (node (lf 1450033) (lf 1116985074618007580) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 1062972117136277518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 1044912086343712780) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 954852741804097566) (lf 10671562903) (lf 10671562903)) (node (lf 11511308769138242289688) (lf 864783491727196200) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 5973385289) (lf 116009885728810) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 1044928582776586282) (lf 16846315707) (lf 16846315707))) (node (node (lf 123158188531870) (lf 1117009268907638868) (lf 123158188531870) (lf 123158188531870)) (node (lf 35738356260921) (lf 1144050653250650156) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 6493893499862860808200) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 792724797909237798) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 1062957271447273532) (lf 40133852274697)) (node (lf 33538393350187) (lf 6862945483724127797272) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302214667) (lf 9372062998708729348180) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899561) (lf 6493992581253686394892) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892706439) (lf 13086457872) (lf 13892706439) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 954868679756480540) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912791199944) (lf 122606687879206) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712114389) (lf 6272631653468280750094) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954912905) (lf 116559171977260) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998013082) (lf 113260972589096) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885001) (lf 116010288349232) (lf 16711885001) (lf 16711885001)) (node (lf 1148555360443678942) (lf 127554087092284) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10773348923200854310916) (lf 918817891967762448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624206496) (lf 9150512902146787754038) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925349) (lf 747672308692598792) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 7231916403891613597738) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p35211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x389c7118ddb034a0fac3ea8ddb1c760e4470d81ed06c20d8c13d8e390d420b1471f84c314511f560f58125071a211c42587950f3a20bc3ea87d902720c941a58e3916ba0ed45af48cf8c7e0e4470d81ed1c2207a41028317062601346f48e271c4638bc6ed83eb06ce43ea3d4c7a9119d441e477880a9453125451451058f3a203a881c69304dd440634e869f0b6543de17590ed901623bc4124b61901a1b76478881887231b7487686dd21ee2d841c850f783d2435a5b0d0d715cf0d94717439196c237a436e824b21ca38ec8808e430a2e18a471381ed0722004405282050c6a18ec71e8e3f05561cd4708869304ea205c3ca90f687232d8436e824b21ca38ec8808e431c4e07b41c8804d040a18d471e87351bd2145c314803f08061bdc47187a110d6105c24680da8723376c5b08de90dba092c8728e3b2202390c28b86291c4e38bc1ef8ae7034a18ec1c8884b0f3a238437b872d0e6a38f432b8686a2031b741258b611bd2389c0f6863f040a01341898ddb1c4638bc0d2812506c60c941ef82fb105e1e54423838d0516435e1558e108dbb1b7471747d9824a0bea36ec7d91c721b7472190d706c60c4c71150d79c061f6471c90d71c22389c1ef832903ce0ac41578e411bc6193402d8211101e1e7442990ff8eee0eb286bce270fb238e41ef8e0306521b74721863f03ce2d846f481ed06ca43ec6ed804d040a088412c83131c7a388c324812521ad43ee0d280a905160e3413690f3a1ea211a86bc2fb10621e64406820a8fb338bc36e8e430c7e380c0f38b611bd2389c0f687d9055a38441458ddb009a081412c83131c7a388c3248125064e0d9c17d88310f32203411090dd0572378a6f7c82f11de20ea3ecd0d721fe37bc36e8e431c06389c1898e23064e0d9c5cb83c7174d1b767018b611bd207b43ec8e2f0dba38f412c863521ca081471d802d009a145c8798dda8dbb389c39a861d0466192436e866c9093101c02a864108511bce20380550c8210aa36ece270e6a18741948e390de6388c5b08de903da22fc3cc88491196237c37b86f10a2a145c2fb86dd1c76101c02a8641085a123471790fb1c7e1adc14690ff855a384287dce2f064612dc6ed81a521ae0e441c9836105160c3c708802121f31a8413d47d99c062d846f48e270fb2088412c8e3d0c3a1cd432490f90a2a145c71d840700aa190421584410ce2230c3d0883f21ae0d6a87cce030fb2096471e86491c4e1cd411081e721f243ea87ec79911be1bda87dc61d21ef237437b47d996c237a471390e51c7618a428b90f71c7a1cd487d86f68f4b1e943ec50fb846619240f388dd21f31e54405820aa1ef2d846f490e51c76145c01f81ed0c6a08140268ddb1c5e43ce0d290f295cf376c6f481a515ce38ea87ac8ef102d43ce71786290806389c86b87330dee2384471879d0f42212c4358393082e0a8c145848d1c7e3844873c6a10d7d2b9e71f84c3092a0a8c57346f383ce2d846f48e27024a1b7c19382ff105e1e5446e90e721ca38ec31485170e661bca873ce27064e079c36f8b611bd2049417f88310f32203411082591c7a19241054b6183da01445b08e3f0c76081412c8311062e38f47118e430c3a439a878c80d21df23c44184b6180a2389c0f68b611bb60c4418b8e2f1c46390c0f586df0c46439c10285ff0c6a38f439a86f111ba1e54405882f08ee380c87782fd06c20d9c70880b104f543be19290ed856638e223bc1eb04660c9c23b50e78dbe07ac8768e2696c3439c70880511c4e0c4418b8e2f1c46390c15181eb0dbe188c5b090e521db088412582591c0638f419387350de223743ca880b105e11de23b800b80160bfa5b0ce431c4603043578e2703da38ec261849516c2081412582591c0638f4193873517362f1438f833f0a8a1d125b0ce270c6a080c71e8b61046643ae1558e02a1cf02a414790e71c5d130e2e684c28f7722a43dd50e98b9614a2873c69303d20c4418b8e271c46390c1b386230dbe09cc40b881b0f2a1e7442388dd10660e3c378834905f921a64738868a1cb07b402a8641040937be1fa8deea1c70c9c71350e1919a437e47388028d571aac05e827a9453376c6f18107145143760f4805b0419436e3e190d991ee1fca62ec6390ecd314629d87f711d62272627cc4f18ba29542718a56989f294462784e718a1435e71783ed1c4d317627884eb18b9435602c8649041921e62eb85e50efe16b426b468d91b621e2345c68d0bfa1a2a869c5d70af617a2868c5d709f2120426c50b58bb242d2867c0b101b143363b0875f0c2d42a685481cf033600aa865c3eb06b111de324820e88e311dc2a084708d4b1a9435185b2a19316040c350c78b020622862c8ad0ceb23cc44846738cea17b433950c38b7e146c0d490c1912642fe47587eaa17b16ec0d485e121771fa447988aca17311ec24c50b78bb210dc24084f709b142d621b84dca16710dc858c5d709f61362857c75d0f0542b62eb84fd0b8a179a6fecdfd1c2e08cc70e48f982f20dee3f988f70fb5062e3fd88b511f1060e0c5854503050de61bd85b106f142ae32286970d9142a60b28199039d429e3188684a14b1aec851c6bd0c2d42862ea818f2139427e0ce81c8a13b0e7484dc15b036d426605780b30b65425e0f4836504dd3a260f281fa9bef37dc01c80331bb137de744802f1bed) (ReplayFast.packedGroup 6 0x145c20a4a2980360c3a460c697212d10b631b80071bf200b4020803d007238ec6f48ddb080e148c21647d583ca18ac0fc40d3814e041c069479d9006239c425838e8f2b0894713477b8ae615623a4ce1b046e389a37ac2fd07230c94713400b80e2087a003ce2f0722386c71383eb00161bd42f985ef0faa093c71e8e27000e08841c88e1b05d620a43ce8737118219b237ac7d50016093c71e877b0c8a390471786f50f2a38e23a0c7410a861d223bdce2f0faa002c1278e3d1c4e001c11083911c360fac3bd83131c86187439a88e185d619b43dfc8290f33239c4604795859a002a37ad0f71c222b9c37a477ba1ee384471183670deb0e4470d86f51c4d06860d0819f005502961da8378801743dc7018e1103d2001c3ea82211c4e002c0528e23064e082c4068799103220c471783670f4217dc13740a58faa088487b8e1103d2380c1c8800b1c4e029471c83290416202c3ca88471c360f940038ae721f902961c88e271c36446400580a521ee380c70880070faa0884717820106220c4c6f4877b1c7e1a4c88a8795108e23841c9477b993e07b43ea839104ce18d451486510d361dec87186be8ef716b43a9877b0c2e1b6c20482d109b103d63df80f4945339041c88e1b21ee389c3ea8a29000e08847088e0300161a5c88f911583d2202c40b820d21e700241384a2987220fc470d400b8faa08047178e030c9a39042f990f71c2207a4003800b04de09c457380ab224a38e2005c3911c36389c1f58a290faa380c87b8e1103d2088440b88190f2a1e6441d880d06b60824004800b1c460c4c3998e42945343dc71385f31c06193472083291c7238440f4800714521e5440b827101564492871c5cd0ed528a67138e031c5e446c6f480a5108e4454470c1a501b2376a37ac3eb21ee38440f4800721e609ba35bc795108e0e3a052ca290bea438c71180110722380c00387d50442386c71382670c6a0c441898de91c5e390c1f580a5102e1e544128847119223741749129145217b43268e4111c2378c0838ddb01c6123437a86b71c7d44561c88e1b07d6001c1c948e1a1ee384400383911c3602b41688ddb1c7206944704a298722386c71390e31c461f5471783eb21ee001c11080a5102e1e5442383111bd244547018a291c2144a63ea8391014a205c3ca88471c36389c8718e231c5e0fac1888de9222a43dc7018e11000e08842f98a29a1ba378c0568a28814b445405290f71c0638440f480070faa0884136827115ce17cc34b8e3921ba449e720912585a2378a88ad0e31c46029400890f7072238440f480071c36202c40687950f32211c46e881904e217bc2fb86931c7e18ec18883131c4e37a47178e4307d628a437ad1150de9438e05290f71c2207a400390e3101a1e6440c826d06ce38ba871c0a5001643dc871400ba1ee380c70881e9000e1f5411085f30bea09c440c881b0f321e74713880d10660c9c0058208a1c7380c70881e90faa0884871820aa2431a5c720511b8622438c71147938f26003287bc3911c36389c87b911987d638ba87bd11b1c7244640f3911b1c72389c00387d504420e4470d82c51bc643dc3cf511f8f2a2094175511b872a001c1c883f91765443e08382e8a1fb0e3c717482f833e0df23d0c1e7064e0bf23cfd12300b638e488d820c8f2f1e5c00643ab91ce212a17dc1e704160834195805b1c720b146f140078722386c88787d504420e4470d81ed1c5e0a5c13f82991bb6384471f80b10d4209ec1b0911d1c76001c20190fd1c860c5c1898de91c4e388c1f581eb024a447c70182bf058238e46f1832505f620bc41888350f2a1e643d0882510a21e7c17783ab01ce03a4006511f83d61f54110832705f620c43cc880d2246082c71c911b8c9a0b1c72050fd9c5e0e4470d82991c7e09fc70882971bb6389c05886a1223a38ec31481ed04f60d8402687d50442447c3ca880b105e446c711831106de37a471c91152246380c12791211c7a22fc39a90fca247079c194820b0412193402d8e410592378a890c7d50442093c1618e3d1c821cd4322866ca23707ac36f911b05f9447e1c88e1b07d6327405886a1223a38ec314840303da013413d8361000e1f541108c9f10762194070848d097212a488884171bd2145418887571c4616cc0958371029638e40b5832506b1001e3ea822100020014003803f1bd20c5c1888e431c46389c31486df060220bc41887950f32237440686f10e6a38f41278e03064e082288ec04d096e038288dc325064e38e488cc2bf1c05445e3cc88cb0d6143b687682eea22b145428b8e3b2227101c216c4b70859444620186290a2e105a25ac5730a51129e25a84a70b651f561c88e1b03da1f548888205009a376c14b8e2ea2231f541c88e1b221f18ec71f82991c5d43ee477882e91c30f841b2838c8f571eac3f247d58faa389a3b8d0fb105d1da63b4859d0ee11f563ea8e4311c218a48728e3a9453376c71781a5072501b6036855891c323845145109880e10b2470d1091bb60e4470d8e2f07d61f54721805500a238ec6f481a50a2e0e4c425879d11c21ccc37b510d8ca21a1a885c86b11c7235c4715109809a28a2879d0f3071d43ee477884694530e4470d81ed040a18d471e824516c51f563ea8e2e919f23c441347d5919e18fc1c88e1b03da4394102831706260044016804d1bd2)) (q (ReplayFast.packedGroup 6 0x20c42fb82fc87230aac15b91211c2109be0718e390036388c137839101c638e400d8e23000e37e40f2879d1c820ac415b82bd1c22380c6f1836900b602ac13a881b11ce203c3ca82088f3b17d40718e390036388c0038df903ca193470182ab056a38446f18369015609d440d88e7085b20cc17e426f84de38fc3ce842d1c811e760718e390036388c0038df903ca0ac415b82bd1c22380c6f1879d0656016c40d9105042110b61378e3f01c638e400d8e23000e37e40f2842d11e220643ce8e11055e0aac6f18e0300b60cac17d82108f3b07941b4828922051d260718e390036388c192913307ce38441b483ac885b038c71c88d307571ddc36342fb901e1ddc47388d50d8d09be21680e31c72006c71180071bf20794717836304de0a1470882af05560ac46f18e031c82016c19582111016203c47788e70ffe214c0fe8a2904420bd2137c01b1c46001c6fc80e31c720d8c0f281ff0ffe23bc405881704de0eac7088e03055e0cac84b8de285d30844004827481c70ba40038df90e92038c174c0071bf207941748e0305660afc16682cb1c3638447208de304fa44f440d88e710061f52174ce2f05d238440038df9050a0ba470880071bf21f5489587ff1bc623bc16891151c810ba600d8e23000e37e415682c71c36390432682fb101623bc3ff86e70fa9006e0038df903ca389c00d8e1b046e1e745ae87ff11de202c1748e03172a38e45cb8e11058a1e7c6f14b97972a38e41748e030f3a2d743ff88ef1c4e001c6fc801b1c3608dc88a912b224d2e561748e030f3a2d743ff88ef102e202c71380071bf2006c70d823703ca0ca4891820b041238442f990f285d30ba471c879d16ba1ffc4778817000e37e40f282bf059a0b2c8a18e108f3b006c70d80071bf21b9e1488e2e85d3389c00d8e1b07ca1b9c0038df9046e07cc0f28b951c220b046f182e91bb643dc71f8627052a0bac3ce81f885d3389c0038df90036386c11b82e8972b389c00d8e1b07ca001c6fc823704fa2d74467c80111e2209c17542e98526041c5ae82e90f3b233c40046e79c4e001c6fc801b1c360d843738e3907ca38bc148879d16b92d7e194864d22692d7671380071bf2006c70d82370fa91b9e1b0836f1c4e001c6fc8e2f0036386c708827d07d608dc3734a8d817616ca00dc1f316ba006c87e8e2e8037006c1568e11151a001c6fc82b30572380c8958de296bb2a3400d80071bf20d841b78e111c5e0a143ea87ff11de205c88d4a8d8036038e71380071bf208941598e0280e318dc3b5401b9c5e006c03891291bb6001c6fc8c9d193e0a7c1428e3f1c220dd41bb84b900e244a46ed8e27000e37e40f280b101ba00b40278e3b0c5a0aac8998e031016089489840df81be0044071407180360c0c0384a2987ba43fa1d5c2ab11823842136c3ab100501c603882f300e20f7400d836104da38bc373c79d0fa909b61b08e2703e6001c6fc8225047e380c71e8657043e0aac00780191c2209b440d881711ce23bc401884707ba0d840038df903ca38bc1c680d91bb600e40d281ff224a37a2038ce391c4e07cc0038df9193a327c3738a291c5e0f7c5cb8b5f06960ca41a6823f151a380c5da8e3d0b06195c10f82b700e201bc72085590e361ddc5db4a8b8b06061a136ce27000e37e40f282251c060ad46f180ab04d928a6181801a8dcf006c71c8e270dce380c19483031c4e0f9c5cb46e78442451c708801b06c2001c6fc81e504a638f431082b71c821a5c137881b11ce200c0fc401b9c72389c0f9801b044238bc1ef90fd0faa1ffc477880b05e62e9c1b291448037006c71c8e2703e6001c6fc81e516ba08945ca8e031c220ad46f180ab1c5e0f7c87e8365151609b41a58819056e23c4720885121fd0cd60f986e7066a28a410f4b5d9c7207cc86b8e111c5e43f41b28b5ca1af07cc8a390f91c5d006e71c81f31c5e43f486b801b1c22451c5cace27000e37e411290ea803707cc87e8e2707be001c6fc81e5193a327c1b28b5d044a08fc7018e3d0cae0ad46f180ab04da0adc40c8e4111e2214400d832321fd006e5ae81f3172a087c1a6801b00e201bc5d7830f0b061b9c2ac50d785e607cc71790fd1c4e38e41ef8ba706ca384486b8221228f1f543ff88ef1016451a86bce2703e6435c87ec00721fa37e286bc3df000e37e45af8ba7044a0d9486b8e02a29b18bc32b82530d0d452e0f2883b107e23bc46b880b100a082c10485ed000207f28a4c3e706b1451e8998e26a28b44cc70851158d2e44528a1ce411bc644f634b913c8fab001c6fc81e50fa944ae02d81e5228608342f685f303f244ac89e514383ca202c40688ef11e21ffc40c81f90bde44f23eac1f90faa07dc3138e43085a38fa892c315224921e62a0854310f1213646b884ca2831c0489fc7510ed544f60558270a22b193488a513b8c9a1b1a89cc5c30a5144de2bf86830e8944d60f28225041544ce0038df905560ab47018e39044a448a898c8ef0ffe07f2897c5cb0ed523060038df9050a0794460826d1c8202ac15e8de2a25b17cc108512ba1ea1ffa436c8a910d944a60038df9053a38ba892c62b1c85447e88387fea237001c6fc81e50576448413744b9895212e42d951198c9219c287cc0071bf20a7414f90f91bb543f614e8285053e376c70890f99c7e43de05890f8a12f016c1084ae78806) (q (ReplayFast.packedGroup 6 0xc6a8d5c5830e021e343a1871b17b946a638d8742a34f01440a551958636465418e51a597aa468e8d18bda8f47003445487a2828f1c340a351a38f1e2eca8d0c62f0c2d467e0a88174a33b01f40bc519b945e03345e34b9b944a03345cd5199826206aa84dc5d50752426a1e5c5db0795465e28381310a3946560288204a3270f3c8c3518d8fd21f12292c525231a2ca244bc8b5112d1f3643187cca31b171c8c8918c910b23dc44251918eae463e380876aa31b2ecc0ce8b63231a0d4c1a28ba307922a3a8c6cbb3230a0b9a547c7571c350b9e51582f516c60b9c547918b8af242b406f8eb3019a2f0a8c4c2e714552a3e5b180a11c2e01f40408a8e82f7010c06c417182f614cc0b851858b8e45862eb81d322c143a628690e88a6314cc2988332a20714348815183819a139c08e479d8a1a1e728adc6690ad6020421884eb08a9427e3c58bd8964f15142ab8742964717343b34525a306427c5938b230eae0f3c8c3878f1655107620e8524a13f1d5c1e885db230a456c84f51878bb61c6c3c044b58a1a172c38684b4a30b0f442ed8757033a0dfc0af81cf059242ba8c1cbdd23062eca874c6ff21d1460e3c68bd4a13f17740f1909ea303158c8aa517f9fe6124c74b41478a1a172c0a34dfd9fc209246fe480f8e02203a8bec5cd0ed945ee1ea8780a2f314340a350bf82e6170406687df217e06a28bbc6ed0ed545d60a48141005545ce2ee8167033a073a8b8c5550aa60cf28b7c5cb0edd45b606681a886771f9c0d643398672155c19d516b8b7e04d40a88b96a2d31c9c71151678b3a167c1be46b78bba1ada8b2c5d722c123a633a88e8877f176c3a88727077e1e02422c8f31089458e283840f0a3120de47b8836a2c315f42f4515f8da2457244dc8f7113614ea8aec7210e4a185a8adc5570f01222e46d888aa2b301fc0bc51578e1a44ba8aac13502e9454e2eb88508a5317741e8909e828f051c294430da19a0c3264ec30306390c361e3837d06fe0c3464e51518cae1a228a7c71f0e85451e03f8172a28717748a151458aca13d42f05143876e427a407c50d101d44e628691388ffb218c3fe513d87a60cf289ac5b10ed544ce3fb832f107323ac41c5131915e44b647587dea2571cfc894c71d0e32185a893c5c7224b1d5c3b551238a761f6c47b889aa243176c1e281c90b621e026fccdf90fe51d6e2b485cf032e028c0db47598eb61d6430b511b8a1a172429451158a1a14a2881c4190a493da67b883eb1ed143fe2868524916722d445950fd8d36084287cc195070e06aa879c1ab103b1fa43ee437b831e054440e81b681470dec0ba40a18142003c05150eb8ea2435e2e3876aa12f194431786889c8319943a34e3f8da21b5430b4e3d80fe114a71dc135119f141c4674e3986060de2713c71b1c47176c3a887809c370c0c1be4e038b0606126fcc8f7115537a62ee83bd02ce07225cbc5630a0e2e5a430c8b510c123d647b88f49bc704140d44c9f86060cf264ec2790c2d1ade1e48167213d0d0e10e834287970f2c35b48ed8bae23b25dbc43708e92ed62ea8399032e06da5d3c457112322444798874912723ac4494b978a3a05d45cac89111e61f725aec5db07721e02514c89111e61fd2476c57b10a1233e28e889311d61fac0d548c18ca21dfa429c6f90dfa185a3f4c8f30fd121462e385e8906b1fcc47b88589063063c850881d835620663f988f70fcd205e0af909e901f172c2ba852890171c6c401c7070fc715d43a147d58862114a3cfc5690bc107ee02081fa8f3b172420c85268f2b0d542b78178891312248594749810e1bd640588ef0f5d1b9e330865f0ab11ade3ae842d8e4e1e02071c61d0e6219b2005c1ef0cc2002a00dc01b1c36001c6fc86e701c50e4647682e9916a1f8a071c01b1c36038c71c80071bf2389c11b83e5119e1f52137c62f0d0d084631786be8037038c71c801b1c46001c6fc81e504de390c31586df05d20da470882af05560ac46f18e031c82016c195864d0422202c40688ef11e21ffc41882ff000a1e540fe42e98036388c1378e430dbe001c6fc80e31c7207942168e1105d2380c15a83911bc602ac13a881b11ce20cc37a42e9885a384400d8e2304de390c36f80071bf2038c71c81e506560bf441a88d71022207435b8de3057a390434b864d05d11ade055805b225a09d2216c01b1c4609bc72186df000e37e40718e3903ca0abc15582b11bc6380c720832b00b6193417e90f1042109be0718e390036388c0038df903ca1e7413786190bda18b43138e3b1c7e10b415782ab0d42378c70186bf0656016c25b82111bb638bc405829d06c60f8c35b442d8f3a09bc0718e390036388c0038df91c220da43a48de3056a380c3cf832b1036239c216479f81c638e400d8e2306d21e7a216c5f103ca10b23a4c0e31c72006c7118e1106d2200c72080071bf21e740f280ab04ea206c40c88e711e2389c40788510eee1d22401c79d04de17b40718e390036388c0038df903ca0ac415b82bd1c22380c6f183690656016c055821116c209d23cec0e31c72006c71180071bf207942f983911c060cac3ce8e4105620af47088de306d2016c108880d11e220643cfc8c11c5d1e7600d8e2301c638e43ce83631c5d1e760038df903ca0e4470185f30036388c0718e3906561a5c70882af1bc6016c108880d11e2) (ReplayFast.packedGroup 6 0x1e6c3dc48e7869644c246fc0450092149a033c0670ab1236e21090fe91b3125c264888510f9235e2e8918691a313ac897437b8baa0dea465c5bf1c75231e2ee90a89177141c86148b98b9e42f245ac55f23710eae32283aa85c30b848c448a98b9e45120fdc62d03f51f660f587d8914f08d486a41b98baa06e2104c1e704110bfe0f582fe85fb07ac17e430183d60c02106c1e70419082e0f3820a84e307a4138427383d209ca13ac1e904e9104e2018412882b100c20a44178806105a0fcc1e503f107fe0f281fe89971744265451d8a0e147228cc5070a3106f62ea81bc836b17540da41bb8baa06ea3bcc5d30ef1133e2e884ce8993174426444cd8ba213320fec1e503f907de0f281f68f9722d43e547ef916a1fba3cdc8e70f351ece47387b2913b23c444e479791e21e5a452c8f111bd219e47888668fa723c43e9480191e22002451c8f11195017e46d805e9107236c44147c991b61f223d3c8eb0f4d1f3e47987ce825323cc094487f91e621fa438c8f710e1210e47b884290af215c46c48a190ae231a437c85710dd1f0645487c08f6b22a43da485591ae215241fc8d7107d1f5e46b87d68bf723bc2fd479391de1e4a44fc8ef11a1213e477884e8f7b23bc3de45fb917217ea44ec8bb0bf51656453859490e3228c2ca47cf914a165229dc89f0a751eb6450853a8f4f227429d443590e210d2094c7cf0251017e3d6805e801b1e9c006479b8f3600328e7c649041f079c10751cd82b606de2ea81b6a38f15a42f0c5cf0bc1440e2b985c9220546f60af81c8a13b175484e441d8b961072460c5db118121462c191bc8cbf176c42843358cbe0cd2888c03f222142be2ed90ae884b101c212442b880e10aa375c5110dd504be289812e840b07b4102421f83de087a2f5c5d70bd517a62eb85e88bcf175c2f3452d8a1a14b2293c50d0a4d14ae286852a8917102c2454427880e109a214c407085113662ec84d884f707c413d44db8bb2136a26bc5d909ad13762ec84dc89bf176426f47878bb61e1a3bfc5db0efd1e0e2ed8782861f07cc18741cd8bba07320e3c5dd038d07262ee81c8839717740e547818bb61e023c2c5db0f0945ce1e49172a1ef07c487b46ab83e21aaa856c579215946e627891b8a38b19943a041cf8bba073a8d2c395213d464e21c8558a30f06d42c984caa26305543cfc5690b9e05e4898879ea2ab010c04c441d8a1a1c2420e48c18e4a2302874c75108592eae6ea8e97046a3b7a54cc8450fe923a622e855890c30d2c0aa8b9690bf058c0c348178bb61d748d247df91d21ce23add0f302e11ade0e986b68a4b175c0e9881685cf2d8c2928bb310be1d6c17387df0aea15ec2bf8baa8fbf2a643a882e7230e0e5442f8bb30a4a2d8c43087df1759427e2ea8151036d2f5e2df813521f10b9e5b18bb310be1d6c8c982e717a91d6e42f8a99176614945b18bd70eb615d42bf8bad213e0d4454a509f952a2f448e28bba8eb72f5c5d688610ea2461c1ca8a9507b22ca40a8875b026204d48748bd090bf2ecc42f85830afa2f5c5ea485f9532470454c87510bb62ecc5b1885f06a6427a42fcbb3238e0e1c54c8bd70bb62d8c5ed8bd50b8e21440e985e71652462417a8a2b09c20e648aa83f3215a13ec42f8bc31792236c06680eb0f9204728e3c52517592f5e3c78bda95332ecc2928b6317ae2e7c8e385750af615fc54c8baaa38f2d8c5d98bd7173e21845d98bd716c614945cf8bad17ba0e6c3efc387152a462451583f300fa21748bd88eb17a21f7c8749035826205c25ebcbb3238e40d42c1857d17ad40d65d98b63239640d41a291b1174140d65ee8b631766471c8e58525175a0e6c5ea918523120bd48d883db2069472e5d98b9f973e2f728e4c7550ea6185a8e3cbb317731e345ee487791d621da28dc507026a43e4860851a97572ee45d58bcf15262f4e041835122f52a665e983510f1a2a625e9d1c70f1a2f4a430c34506a246c454447fb8ff621841f951c78f1a2ec2431c98b07e51f963f2845310c621ea3f8c8630fe12f4e54c8bbf17a64716041917b8b7e04d40b8881d21f1427e1a2917b17452f5e84f8bd69067239c41951c38e3646ba8e0c71b237f160c8d751bd8e3e1d1a8ddc7010e8144be040912ea2f71c9c8bd51b98cd202042078456828f15dc0a3442d8bba0f5c21651b58a0e146a8d5c0cd035946961e78780a3270d4c1a88a96a2db16fc4c4c135172d149629285c7232226225efc0810241262e3f4885a931314945d985c70bae1d5c5cf916d131626245ef876b0eda1c2c1e78781215e462e34d915ca2db149417a8b63176646241a99155231628aa79acf351d7a0694821515596c60d4c8c4868b177619a481b512fa2b6047c43b88eb0f8d2e7e3c58bda931b10c422a47f38b8245b2292c5250eae2d8c8d28bb323562634549835102a22e7c3f988f70fb645542b18bcf0dfe44ba5cfc18f0baa42840db8b9f07420f2c5ec5155a2aa05d45e78131101d26368d591a5131a15742b491b7152126368d28bb323260f2c3c6898d0e020c0c18d831d00a2081431d8768a32746945d987570f1a46d48c98bd3236f172c8c851b58a4a2ecc8d5878d234a2d8c3ab9193031e175454c8ba506a2054409a80a3213946ae8d58bd4919f16fc46751b38b061d0a8d5d1a523562eca8d8c71f235f1c043a151ad83da)))) (q (q (ReplayFast.packedGroup 6 0x43cc0b94a258ac604d40ea85bf14562ca40c7815116421bb42e39125175a289454987f50fee1fa489681a902e6033403f8bc3215a2eea512cbdd077e2892473c8e715292e966fc92bc97470d5c03e8170973b13cc06688b891cf2e745748a9117662f549638bd511ce2e8496a81da91e7040485b48e7a58e04d42df8a2b11e62eec3808987130a1d0433e86770d0647245b1807d11ce13cc8718bc2973b2ba45488bb3026a16fc5ea8bdd077e1d445d08155173a2f6c1a7924b172e44b437688af0bc21dac2e68bc309e628aa5cece2725a64b5c1fa8b290dda2e72479c07f115213d44794b9d831e04d42df851d111e43648d283f89733004404d4b2b8af646c2590c151031e158c09a85bf23a21474447889921b21fc46f181b4945b21c43f34a298dda4762512c1350b8e16fc0ea8a2512b2256c5908b2d02aa1d445ce9219165528962b181350b8e16fc0a88a290e5a28945d18ba5145a1d445cc807f22ee47425d1c151026a16fc1a7924b172e1f6c37690d9224a497489f8bb0944b04d42df8a25145e2e5c3a89176973b171c95c4a2d82a2063c2bc85e725ca13ec0d48bbf173928a60a88563026a171c2df8a2d14522e8c5e28bbd00fe47440b986ed0fb6449486c925d175d2f160c78579215a179c5e284fb019a47dc5e54bbf81d647d2514c151031e158c09a85c70b7e15ec8fd8a2925ce466c5e381a91176103c3f38bbf21b213ec92381b49453389c96b83950dda06dc514851c945b171c4818905145a28bc95cc57b25714b965cd85c5215a179c5cc84e109f201fc9728b9ca5cf171485685e7177e138427c807f179a4b962189242a5c71c0496b52e1819a030c006c41310de003296fc04d01b14b7605b802a944b28941a78a2ca5b70eec1fc52d98c5e1da296bc7410ed218bc3b487510e361dac3bf85cd24ad4b5638081670e3e0ef41a087410e8615fc32b876907f218bc1298688a5a70f1471352d1877a2a3a967c59b0bcd4b363858768a59744b40b948f3915a23cc45752c980fe2eea8cec35723394b1e3c48bdaa58b01948aa52c3881616ca960c8a100194afe1da83f8a57b16dc2f052bb8dda449295cc7510e361dfc8d487470eda1bf437c865125594ade15b83f8a56b155c0e752b38ca218c430b4c9f8a8a150c1d98c9e951f067454751a786062a3c18e831b0256469a958c67b0d02185a957d0d915254ab634d8616a5570bcc1fc52a985560de2953c18b1525496e075925b09994a963418746a54703ac08d524781d62f325e7c0eb03692a4e0cb924695232a4c5488569179d2a4e2b1855d15251b4e03e88e68d9f1b4c3678616a54318e421452998efe1e0436083952532133a94fc18f21354a760c781b6a3ef03ac8fb529b8a3247cc24f5299911a1ff40dc52978fce43644429261a4c206d294ac63d08494a4e05680d8a5231d743c3528f8262061a946c55308e94a2e21b84d6a5134294943d1c90ecd4a162c8849ca507063c0d5528188f621c293fc04f084d49f631e842aa4f703ac0dc5279885618e425f5277839e03de07b80fb005549d66fc85e0a4e71d44938c71b0efd49be3578766a4db15042aa8186a4d719fc30b52698c824422933c0972191499627985e0a4c746d433a88ad0bc1498629b84caa4bf0b0c13b825f040200aa92ec3a3032e473292dc5930369496636a86d110a5495e34d86bea4ab171c91b52538b8a434a928c7570ed9493e2a984dea42f033490b524d8ea21c9c1ea8780a49705541a79180a46310bc91852498b5a1dba5d3c40f0b7a2e9c8da5247874e427a922c04f0851490e0a880eb02e64906896920aa47f02b406e523d8aae072291dc43101d648ec90551d1a3a2147291dc87708a948e643b8452a46f15e42f452098ada1bb4296840d08ae482422952358b5a130210cc2190e52198a919c049013548c603a8472a45f1274916c8830fd948ae3a883d90f0148a63a092278d0619fc21451b9a37205c2912c0610135235e0a880eb11ad488e1e892218eba1e0290fc88b0ff148762558768a43712cc06e51978dda465a90cc34f22ee2e5a90bc5c10fd221fc0d485930931485602580d8a4272e540b847238906185a375c3d3238d0c1e39183070dd5484613b837e883f426406e4095812a107c237453b8a761a3422a520f833a073a906c0450135224622b88910a31482e3fb888911ad482629b873502f1481e2ba880f0dfe04c487f8173081a1a9629b845289ab010c06e80190135122e35284d5091548160aa834f02f1480e21884caa403012421351ff91be026a8fec6370e8947ee2bd85e6a3f305440c781b4a3ef06a48fac819036947ce4418894a3e315c48a951ef8b5e137a8f6c3d91c4d47ae332874491e719d443b912d0a3a05cc376853711e547a68e4876aa3cf120426b51e58b8e17aa8f1c593099547863108e8882cb059409751df9122114a8eec70d21fd476e2968849064147663578768a3af1d443c14e3b8b8204d48c0840f1c7547562e385790bcd474e3198428a3a32e540b951c784260d028e2c5c30ae2179a8dcc7330a3946263a8877ea30f16ec8e3514586060ce2898c5750e8243fc88a867f217944be87f9115029210a286ac6830e81430e2a98746a17b014c21450a98e0e445271dcb95236923de109833891e7471422a48f18afe1a0c23985530e8923be2e285e691d7) (ReplayFast.packedGroup 6 0x25e44b5898f185525ae71187510f0625c434d92ab1f9e17dc17b896d12d64d348ae498f8db21a6c39287210aa6150c3a88669183226b44d4915d21461c2c31c876b08da171c28049799fe23e3c1428fda8bef1d443c181b11c460d844bc9011256e17da4bcc97105ee1c2c31d831a92ef1d443c181b107f20ac44bb82f70ea21e0c1fc82b106f22eb24b8c75105ee1db48b38971175a1d441fc876d1c461e0c0d8876905ee459c385901112ef0adc2fb49718ea21db42e683bf1c461e0c0d8876905ee459c38580df20224d444b88a0d0bee0da41b1801d203a0a841fc824b1f2d25c63a8876d0b9a388c3c181b10ed20bdc8b3870b01be404495b8e9b1d2a0a3474b45f78bee3f641b18fd6803b1c9410f86d1003906c63a882f71c461e0c1df81b112e21db43b485cd22ce1c2c80886d1065625e41b1836901be25dc75181ed173628cc49e915c92f3263c4c8915c92ef037c1b483631d4640747cb82a1173525c671187251c4e25c4955826e92e31d443c1869b03620cac17b8e230e4a1c8471383bf12e20fe49a782b10d7e0de44bb836906c64d0c8078737133a267c85149718ea21e0c34d81b106560bdc71187250e420efc7e783f906360ac438583790d7e25dc1b48363268625c47cb4977931e26448514273845208bc7d241b187f23ee451382730ea21e0c34d8e230e4a389c158897703620bcc9a44977872618ec7e642738ea21e0c1ee83f9056225dc1c9863b0c7209cc81149779c461d443c1869b05ee0de439287211c4e1afc4bb934305e609ba4bbc97712f2428a513ca271c461d443c182f70eda459c3b4870b2022173406f9350a6934ccc1028fcda0463f341429072a02307c4353934904f5289e3a8876d0b9a037c17b91670f060efc9a583f9056240441588a26a697173406f83bf26a93ee617b87510f060efc1fc8fb90eda17348b382b101be4d449a593559db22e6c1939060a697037c5139011a6963a92513cb9b064e289c1b39010944f289c57280cd17514d469a89355204a0a2c7755355851a0a8c7525351a0ea40541478ed8a6970d9c5d64fb9a6961d443c183f90d36388c1798fcf16c608cc1148fb8a6970bdc3a8878307f21a6c15883791c464d2c1798fcf1f7e3e64145836726a23a1a9a9c4b301bd4d4671187250e421d443c189ad1352428c06f534f84064d36385831aa6970fe41798971845207d43a887830d360bdc71187250e420c6c38589710d7d42560d185b2a09705fc04c401d803a007c8ae4fcf8c7606c4102497192e225cc851484b9096412c7e782991f7d412e148829520e9212e7d3904b053e40f2423c047106718ec102427384e63f322fbc36706d23faa139d073212a18b41b3838f0bee212c42390df21ea07fc00182728bef17dc2f78367071e212c86f883303fe00141805349804a45729a3c7371d912e6e5cd8ae2a68b1cdc8075343a6860da41b1901aa68741cc1b39022a683178499fc121267b1f3445b533b83a207225d2c55d17494ce63a882b10f054cde0668120a66b13e42f34a3d83ae454a506ca0d01a2032c51e533387261a1a998c13525f12bce73482851cc9283650680cf15e528ce06880cb14654cbe1508f96a65b1d443c1837926570ac41fc4a25944a1fd2994c2c9039d42ee93a81b498bb172c3848c5d21fd3ed685d81ac9d8f06b48c6811c9d8b3b147da8289050e3b1a7dacfb5051e3a02762d00d1f260a8474f458b8aa6150c31c86bd01be14042368c4f1d8a0a1c7d941b1802a005c8ae41af8b8203440d741a7834e162c0d853278b0e1782992c7830f0a1c943ac5323809e48fa990c0b101b50cc60f381eb066145de8bb88aca63f1fe444587f70baa03ac21887a7263b1634265531b8db242ba98cc56f02e94c5e0ce81daa62b16742cf837ea62716bc0e7479d8ae61e72988c6070d094c3e025804f0a4d4c368e4876ca61718bc1315309a2ba1e12983c759260b1e048afd15f0f052d763ae8b5ca6070edc0ce837ca60306740e552ff8a8a155423952fd915e461a97dc5cd224905960cc8164a1471a6c85152bb8b9a4aea97cc55d0b7e13cc06685e1117222b42c9887f0cea1274514851ca5c3032497052f78cde021c97ac7b511894bce05892f18086036a977c789158d4bb63ab837ca47b16b43c14bbf82aa2efa051c1350ac6063c0514acb82aa05445655121a47a17a42a18545224148f62cf859d078a48f41e28780a5d70f040e6453b8ba210c429d47df8ac21f7c28e49898b7e05544c452e9831e427a902c56f00fe4812973c60d0d7d4a6e2de840f25354b9623d8bfc8147056c05191cca3ef10c48fb52d98a8a17a2923d2471851401e803873120054b1e96392e525b23fec14e8e9ca5cb09f414982911d454b6614282871d694b1e9638fa51cfe0a2c7c852c7a58e39f414b8f96a5af09f414a829120394b4e142828920894b1e140827f1d094ae68248ec10516401a923c3a316ad490e0a880a3213d48660299108a3ef01fc9214a7d82b6055453e445988ca11642ac51f38caa194c2ac51a589b20b4426b519b872647228bbc87f093944fe2de849d23e614721c9c63125b109b60fc826d0725378e388871314712f2e0aa8174978b103c8da4bbf82a22cda5dec6dd104d239e5e888e7152928963f481ac91cf2ecc4738a2515d12ec60a88a930fee1ccc8969180975f)) (q (ReplayFast.packedGroup 6 0x2c5c9c7cc97271b176c9c680eb14c14e362ec85db18e9325e2ed85dd16b52c5e2d285a3072a09ac1bf938b162e0adc3bb8dc096cb177458e4b17872a17749a58d4d0652325c58b8b6499bf16942d1839504d60dfc9c582b5269635346cd832916d2325e11882250466325c69d936b1b6d33360758a4e9947336c142828d0516333466f883319454e2e1ca854f0aa20bcc8e38be0a713096410253878556198a9c2c2ab06fd4e0e16682669ae735cc6b082891b7d35ce142829f1ae54e066838d13052233ea453c1e7114d4dfe88f81fca6fb019404c537b83e209ec307802aa6f309f469d5377802a03829bac63b0edd371e9ba8dc721ee35941428d3f106701344195375851a0a7c6b28d3f016209ec02685ff04094dbe14c827f26dd4dce31a9371809a08129b7cdc721ee35929b6c25f16c532b69b68cb519760a44656536da6da34cc14b8d3aa6db0a4c14e8d8497171e345c552bda57a0f7491f536b8c6a4daa7c9c5d70aa2177429f8f92a6d7096c9b4c04704094d5e12a9356a6cf227c45e5365900e1ed404253638c0e1afa176c28105d94d8612e82f4a6bf131c52b473980ca197410f439187221ce29aec5d90bae417a9adc2bf07f14b3637d8616a547195c10f4c1780ca018416b4bf38bba2b345a28a77026a33925f0c5db0bba4b345f092a3182e2d2a5f0d2cd0bb617745988bf3074e2f829acc5f105fd4d5e32b935580ca087a9a7cb13161a1e24588534d8f1231ca9a5c54f0aa20d029a4c6910d6542ae26390aa9c3716942d18e1aa6831e2456d533f820a015c042533986261daa997d11f201130be2b28c2ea65b1b7c37852cd8bba4b34995c3a1073e0e6c59752cd8bb617749668be707322ce2966c5db0bba0e5c1ce8b42a57b344c1f68d0ea56f2b6c3c68ae0a5470ea41d28b3aa53701647e74c178746305a91fc5d70bba077a8fec3290415457e02c820ea14717642ee80ad1b01417e2348502a0471a5c13850118c8a19ba805d00b05720acc667500b99ba0ad46a7500980b63f3a7f2c0650055300602d8208966717642ed85dd18022d3c1d28b32980317642ed83a70746300258bc3a7162d3f6e02d820c9fb319442ec85db0d361b6a7e7c64d04193f3602d864904193ee60c785bb03513ece2768b7e9f27061c0ee4ec591563a6e2ae92bc8f671ecc4144df98cde369645088149b0301840814d43862e1dba69bc03903ed29f653e8da51b0208ec69b4bbd8b061d1a53eca7d1b1608fc6994a7d846e09146a1409f8afe160c04f49df80663a224e9d0e10d650bb605482ec93a3118442442ed8d2e0bb45de8270938f17b42f986b290df21bc3db49c5886213a426549bf938e271401549758aae1dfc166878092df010c91f49558aea172c37f90fe928b1b0426f494188c618cc024842a9273139c95149338a3a43043f949298abe4a6a492c62f23f904ae09580b5005514be29785370bc237e40db491d9d6a3e941509044922f1b7c3d049078d42234631d86be8b170134070401d9c461c844688e9b0b161d443b685cd003a1e0c1df92ab07f2005c01480250c06038410282b1262a0c3c762898691a323442e6890691a32344483ce9b0b16183c30186be91a31d442ed8e9b0b16102c71185490b66180c3c188d120220dd499648d19d36162c00b860311a223fe955820491a33a6c2c58017004a03643a885db1d36162c2058e230a9216cc0c6876b0dda101c014801d0e42155c2a187831c4e0efc25e84e11f262834963830f05be0fec8ab8315033a245c85684f9147a0bcc499891d124a241c49c8937128a23fc4688940924b25bc4b0890f137e23444e849078ade16fc09a851d11321eac3f8924b0352032c483491d923a246c494892511fa234607588d09267267c49989df12aa29f44ba834b22d9245e0ce9317030e01d44e98fb3122e277c4aa85b70aba032c9a04fb38ace27744a88915257a032c99f49d38d82264c4b1894d1222056c06581210f864364442925b0db2274a7c9ce9b130e162a74fc5cb0b9a442274dc1f103da07cc00e8e8b141a2612745c015004603622c5c58b07f13a0631c863d0ed1313e7d7829d1d812e6e5cd901b1f8a09f48214b9b973609fc1488f9c97373eac14290029467289c7e28edf0526410a513ca271d7a0a447464a27853a0a5c7d5458b8ea225dc2c585f78b9a1af43b6458b8bee25dc2c587511c46150c1c9801d0aa61e0c513870b0ed61da42e3863b0c721b64179850116c611b46278fe520be08a47d94a27a67225dc3a88e230e420efc385876b0ed24c5431d898e8b1725dc71187250e421d443c192cd2146162a506ca0d144e402414e8e9e944f0a141438ec2941b3e4c7d8828b1d0126a64d48fc3050e3b722c5c3bf1c461c843a88543259a18ec31b876b072618e499c93150b8e00742a987830db214042368c4f131e162a4d4c28b050a3a2a4c8d0191d520a747cd458b8c76162c805498f864225e6096830e92ef388c3a8915e92e325c44bb8ea305123a124bbc28f265d25c67708fc7050e40724b6c96d05160a747cf496d9d5a0a14747496b851e42122fbc751256e1e0a0d8c1cf03b5007671187250ea21e0c1df89710d3625dc9558fcf03620b0c10f801d001e006435e82b701c24b1a0d8c7510f064cac71387510f06388c3928971255609bc34d8fcf0bee25dc0d882f706f2) (q (ReplayFast.packedGroup 6 0x46763888c0ea2ef265c4cd802aa28b18e490c512180ca027288ec4db09be10dc282511380fe4822878ca2100fe2de283cd07922290ece1d9830307f24aa419c50798ae6476a82ec1ed06312f9e1ce839917cd2ce69958b391685412e17082e516c5409623d80eb036a487c265500d8b124a12805c3c722893e4e7d6850b20093c3e78f8f03050a3c3a1b2c365204a41741b3907486cb0d9480e836320190d961b4836520b53da68098735205d3ce6204850f0ab13b06581866915b9386e137862f26c5371e15b82b30f0d04be184812e9b8b3b0428b8e56825f05740974dada07e412428b8f329b533ce4837851720f1367e81f9041091e411259cc3991671252603089478086027249ec5070b7a1f3a49dc947129200aa046c93d127600aa045c08b000202326c3c3d50e4e058c8e34d7786420c64372830e9adf072c0e6859f25b135ae3a88781260a150c62e4bc58b7a2f1259cc39707362ce26b2c5c1235535762b7919c974f157c5d34d53808a412a285c27d25a502562b98094886b16ec94141298a1604a2202c4050869343e2ed8d0e96d718f45b54d4f84a24b126a3c65104dd34fe2e29334951f057c99d458b8162162a1e4c57b235107ee1e48a8e83cb07940fd4d338aba16dc931477b82be1dea5e6c571179928f62be8a3c9a5f07548904d2b8b8e47ea20ec5730839349e3ab91569a47075c8f8477b83a2450a245c50d0ef502e62d980b90915236623d88d8916313cc24f88b11d3534660ce85dd0eae17342d94d15833a071a689c47b1389343e28784090b061c6c2ac43e19ed20f7c1f08f649a1341a4764849520c5341e38087689a0715c42e190fe99ff005c3018cfb84ae08124d4c5b10ed926464d4899099cb4abc4474ce183ea25c414f896c86e30dc42d94c978e4e325a66ec7570b65335e1d3927a99a716e4272847b22ee3a6a458c8831161333e2db8fb51d3526864d08ccb8b0646c265ec259232932a612c9372994706544654c9b8b06143c204871f192f058c2ac4c8d878a00725d2cba5036d31161ea8e2697e70ed41fd4beb878600725f0c35526312f362e1852696d7148c2154b658cf249aa465c56311952d5e32886a30c2d2b562be865e947316941fc47a18f4228e46b082911a5d28e613f93788f43361469982851aad16961da90f68b2f003c00c80dc8aa3013c31c91128a9f153c95e8bb3144648fc9c0454fa47e28e411092bd1766288c6838d1315aa09fc14c8d031a4643dc1b08d0f0aa20c4418b8d090a9e34ac15f82c7058a1b7c67f8d2719961e8487890088aa3288c68392bd1766344c14c8d2315aa09fc68180b1223a343c68c90f70bb2165c29f85270b1612cc68e8551062634242a782bf058e0b141e38cff1a4e332c19384c717d1154695e853f0aa206145f98ce51766288c6838d1304fe340c56a82991a4643dc2ed831d1a560dbc18185171a2a31141d48bea8a9f16942d1837d0a9e154419e8be11b0e4dbc6d64a39a57a2ecc5118a39040a013402880471f262b566838d13052e32a251cc5a30b2e18ec31f876e94472d5c51c82b9055a288c1fa8b6b0bb2332c5b28ad496d728e451183f516ae0ab42ee8b2916cb340c689828b17992d5e1798a22947328e4511ca23257a168c2eb85970ed61c046258b178f12311a51cca390bba0bcc5ab8d9f16ca2c5c6a782ab191a2ca25abc2f314722dac64682af055633746a78b570bb228840758b7e991b36b42d285a31aca0dfc6e3828b19792dae1798b6316ae17648058ad5979203ac5154a23947216942d18ad505e6288c5b58dad1b3e323464b837f1b8e2d8c58b938d2015325e157938d19b932366d685a50b46176c2ee8b1f165a2c5c6e393851a9d2dae5b58ad4979b340c146828519f5288e56a8a3914462dae1fa82b9271e332a511ca2305e617642ed85dd1aca36b465e828b16c62cb45178bcd01d6402c5abcb171b3d288e17985d90bb6177415682af055633746a78d9f162e288c5c08b3381d62c7a58bc233044a08c46e28d3f26d6326a56ad2bd162d28e695e8a3915aa2c5e2ed8c4c95ab2c5c56a8a39257a17745a38a39072a4af42a7855106820ea45f74a39962e0e5466b8a3915aa4d2c59983a707522f8a599c39515aa4d2c59982b119452cce1ca934b0bba351c6ae832916692b5615b82ab0eee35da51cccd716ae2c5c2ed85dd14720ad41558d6119a64e345a18b2d07122b5251cc3950bb64d2c64b8b33147213b466782f30bb60abc6b58d5d1a8e0ca45b58231046632349ae8d6e947329041d18a38966717642ed8b33183d335e2ed85dd19ae2d6c66b85a50b460e541bf82ab055e386c667c5db181e4e346674cd78b4a168c1ca837f05560abc1588e1b19460ea42ec877719c22ff40758a349947177459a87771aa52d5e58b83950b4a168c2eb85dd1946386c1bf82af05562d5c66b8b549aa7354c1948da899af175c1d48c0896af17642ed85d70bba2d5c52e8c71181603ac667cccf0652335a651c3950bb2176c2eb85dd19462d5c52e924718e2302c075934b056a0aac6694ca38bae17745aa85d7074e309a58bc5a50b460e54135837f162e0d942ed8c2d162e16942d1839504d60dfc1b29391175a4e2c9c98ca3147e17640758c1ca7270ea41ca82b526962f8a67dccfb195220cc69153918bba2cfa66fc07502412c5e66f8cdb1b36) (ReplayFast.packedGroup 6 0x131c637543388b21a2a637cc3b18de1e3463a540f962e503a037c00b043e01bc2ac532fa65e07f2a18c4df09fd50be00c8011013925c600c8011013125b64b8896d05460a3473e542d8086433aa15c125027550a636f82fea84f18ac01e81fca84b004410254238c4207f20c2c3270309508611281fca83f08340048270a83b4c8c4b7846ea83716c40e7541987420dea5e5c347179545662b69158a82f075c8b25213a4262f129f0c88521b2063c9f0522d8b8244e46818131081a48b40d35415824a04e221cc43908e5504e31e9244a82315fc2bd8504890f121c26f540f989632043c68c84962f2c1458b8c4c960b1e2c3c78c828b6f16dc2dc85bb16095036005821f0cae11ca8fac1ed03de097a3d9c7b301153ee60c791f51f7142ee0c785670b7642ea99ecb8f26532e243c48b909ecb4cf408e4f479eca3d1a910c3d1033a488485785572651061688390fb22be17d417f412b8b0606240c28061008a04aa95ac61b0c92113c33751fd8c3e229c8d5c41322f3219c4064fbb8c5a20040fe491da2ea44e23b0c91d0ec102e605c92b488ab14cc29b845499cb46ac13d416d8ada14dc0b684548aef15dc8bc4bb18ac616fc5d88ce527b5347611591fc8d531aa413d4d1b9a3634742d943bd877a0fea7b5c0a701ad3d2e7d18fbb045e3e2a7a3cf451e8e09147a5491d9ed6247414882931dc124767b58ebf053a24727b5c29f05420a5475a47619ed61d8473f82a312391d8614c87609ed73eb474782971f8d3d967b2823b046e3dd27b2cf6b047e3d92a05c717066550260af81d1218d4fee44290d924c14c9e2e587510ecd047e27a811ea63f1134209525ba7f6311a921c135248530f609a837a983f065c1cc81b8982330441d383991879304660883a1183d2f9e3c68c7c91b7221486c925a8e071c0c2ba88da96732f9c59c4bc58abe2f12903c5cb240d24ce2df8932a49f13ac98f48918abe224271dc5631c7547462b191d099af493c3c2452f874e065c07584ed19ae14bc99354078dfe440a948c5750dfe453a861c54121853b16525878d14c11ff627692911d89133607587fd09994a4627681baa3ff006c21f91fea19b0f3c948476185363a123afc75f0ec22d94866871d0e893c4e20584070981393672681111e2517ee2fd86f0a80b42dc15e928aa80701f4a01511b8aea446aa01c34b02f106ee44290d901d606ec0dc853723c54fae04b9400861b0f1c9f5830ca803160497f8186860f0c1c37d86170e160c1a961c50f25854fee9fd8c32a7ff041476f53fda12640841419048a7f713d4525500b8436402a82ec1f320b94fe604790c8a7ef120426d5249898612fc291924895370d5454d53f58fae21aa9d4c4812752137a9f9c2e517414fc62768bfca7df114c03a8186a7db108c29353eb843a0b6a9f4c867117d496e075925b0a6e133a945c48109ee4a2a9f3c3cf26094f961da938ca7c70eec955411f80fe047a42fc07510bd4c9e3fc90d9111622ac99384caa4cb16e493253e188f649860759260a7bf1d449bc443d887a15620c5c18b037948460d0921100554f761c48bb286870f1c1a153db826a1472884c38927612dd631c910896df2dbc3c48b74a7b30a247ac53d78066189c0fe53d591824d2c8538766a7a70d241aa8a9c96d7014c5b553d190ae2052183c307279f42943b7412f827e04ba5f3c3a117cd4f363869138a7970f3c9e4c65f0a86388a9e3c22d25354f161ef83e51ecd4f0e86c8bb49ef30f847bc53c183e607c41bc516f8e1a45ba83cc5cb20f14efe1e790aea77b01ac10f53bb8c7218dc87f488d8096052a3fec88d0ffa06d29dccc1909d2307247cc15111f206d254cca9906d94ede030802a9317262c0d6419f819a103c45d412f833e04ba93cd27909794ed62c381aca767024c0a18182a4ff12b493f45fb8bf623729d8c5c101a206b286dd0db03714ebe27d8bfca0970b848258a20a75b065c66b53ab819606b2916c47b245a12629d4c5470b6510862108d02a47348e445753a78db24de294bc0eb08f64a5c0d653a58cd22e0a917c0cd245e35929d1c39d17c54e8627d8c32a4bf1d741e7929106fe0ac492f51938e52464a9cfc63908494b3638592cc88a315ac2de840f0a321cd4228539d91821a123dcd1050f714e6e2bc935ca733139c85c5397a0f6125476e539584d60db2918c40d24614e4e27384caa72315243bf51398ae244e29c7c579086e13ec237538d8eae0dfc13c86bea7171abc24d53858426402a71ec4f11c794e062078bd0a1b7436c08e536f8baa4dba9bcc7270efd4dbe23d80eb09ce40940da85350f9e1fd29aec4fb0bcd4d2e3178684a6770e841ce8c0aa66b229c02c8748a6571c2c37d8e3e8f471e8c40946e78dce087a98cc60b0c261cac79c52e78c06182c34252d9a3e61a12969c2570ee149a602a9268a58b3a0421252bd91824cca957c5ff0c0e1a1a954c63721cd4a16234868a931f263c18d46118c0a184435f52838c024b9a24fc6a104f5126e24d8587093d41e63869078a3a7117c8e9443b88760244239527b81d6132a935c06101314676389919c8ee318fc9b8438d8ee20e32931c63d009e4422923c151179d14fe29f85b2a47f18dc31c852ca43f10ec23a52198ea21db28edc6af125146ae05b82daa05b0ee48574f699ed240b2806c6af2019290652080eb183d))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc0988c8d101e222a0c4c15717de30241db920f0aae0622228c14d0a8a2bb402f8a9f21fe4454206813102e6485c03f81cb97ee440c5fa41998b9616ca0c4cb5d181e1e248db8c0c82af302451a81b915da017c54f85bb0ad21784457912d10ee22b43f483dd03c6055c5f1819d03960f44a4641578dda2bb402f8a9f032a0e1c87c8d6502622fdc881911b0b922fd48898c0c828b15f42e385e70dfe2554407814523661d0438e91d30c6612ac943405f8b2206241ee805f0aca114460481d307b62cd40cc8aed146a2f8c1c38c0f0e9e0e6c0ca84e102d6051c60285bf0f1630343808ba127e63b1c06580eb035a2ff43f387ed0fd213e427d90d910861f2442d80df17ea06dc1b5853907e63bb40ab8dee8b231144a2e8c088acb1144604818900be303c2e3878b0a6746446064451a90e06220ccc18900be303c0cc878d181106e622884f517e906662be91ea83132fbca47812b82562fbc0c487e915da16ec0dc8533035a0664a418be283332bb451a819917ea13d429985bb115222dc3e68ba10a7251345b4453985c62f7a049c093030d14ce51a8aed0a5f032c5d0419980be303c0cc85908337057c0e892ea833311442c0856503122bb42dd81b900be303c2e98533180a141c60f8be30e9e1f3c23c852f166a057c0e89409038e023c70180450332066c8bb452f8e9e2bb42dd84510bc222ac47a90d9074e14bc94e8bfd0a7210dc4a28778983f0ed41fc82df17422bb42dd85e1116e1f340dc80cb11720484098807509b6061a2b3c7070aed15960c485650ace15745fa8c0d180a1144299caed280e25544078bf7083b1034098921683132bb42dd805f181e1fd44568189166a1e246068a3511522fd4228841d0bc1114627993f1216e2fda20ecaed0a66157494e8c05074e46dc5f14189915a057c0e881c70332066c51a8aed0b76265c4cd88a908a22fd460685811c0606240478045005506e6576818f032a2cd43bd8be282572bb45f78a3501ca16ec02f8c0f132e266c60f8be3032a04ac59a8789074e30340dc90d9115622a45fa841d180a3a6c27993f117ee5014a4583f8883b107489dc6ff28b504ae02f8c0f132e266c0af81d107822a3c0958590983f2fbc60f83b507f20abc98a9190983f017c445c591181d206e09887f28b231e2460644db8aae46ba228d48900bf017c2288c8d17dd11462288c090f1e30348f6805e88a3017c0acc1d315a9017e51a9259181215f402f84e123d5017e576949117de52545f18387166a4e8c92c8c090afa063c02f88ef17ee170406681ad252e1f9c5fe90d90db206e407292cf09b5017e576949117de52545f18387166a4e8c92c8c09031e1dcc4cc899508a2032406580cd01862fdc27e84f917ea2ff421880eb0376307c3f387f50ff2211444584cf24f61a542c8858706da0dac87c8271024a206c40f879b10ae01e40ac913b00bd11465d0949117de52545f18b3527464964604857d08a2051c60244518ea20b945768387031e16fc0d68ec70fce1fac3f480eb21b221dc449885b17fa2ed41f98d3f0db213ec29b8bf724e22fd42288c0ca92b496460489971336462e1e7918a9d8f2bb45d093f301963b1a94bc18f019a139c94b5493a15a2fdaa48d259291f28f4604525997d6523c5f7899713361e3c606858324b1523e38d8c0d0f1e2fac5f7548d8f1a303a89bc1730a3a01fc376913717e9522e94582d1216d52263c48c0ea90f1e3c3c68c0d2382303aa42c1ab29070e245d054818afe11d2a3fc4ad264551f60f981ef06714c7e30f931ea83f06743ae83d106fd15563268697283d15362a685410aaa151c8f9825d08ba1a22a3dc20d1b4a19b2813c18f01d623e2708d027089a38426fbc0351bed51e61e88e26a8ef0f6408087870b5a16c426f8555039d51d62778e9aa18f025c863547382ba04fc7014a8d8d561a84546827aa8e31c342e591c51a061da43b5863909561d5435f546f8b9a1afaa36c10502e551ae28091030a0551a61ce839917c9519e0f981f1070506f692781bca8cb0b9448a504ba0962ecc5b882e31495518e3348a50a7470e649d14c978bb6325a033c16100cd51861478f90a8bf07bc0f882d690bf04c442f51eb8b8e179a8e8c4310ba215b428381350b7e47440b986ed0fb61f8444d868d0e1e47ac4c647ad8a0e2f5c3f887aca8bb171c8b2450ba8ba4b5c2858ffaa8bb3e947e382831f2d516e2ba85cb288105de1a5807d02ed5166009830ea8af08c46f654518e6e5142a2ac23d04623e32a29cfef044a3f0a95ec75125795146399908e8d031a041018264a78714cc9e187e69bdf0d746f79428a89f00c430e844d0a2e10549f486708a7710c42b7853b0f5a1cdc3d5915887730ee400e544d876a4aaaa25d43b0701243e0ed83fa921b243c48694498af6171c68387010e0a51020e6c12b0399511e0ea88eca31743ac2e387570eda18dc711918b215d51162e39190a4b3462492c91a8a8871c6c92c9188a8831dac3a087430ca64722047c161011e431a0bac155069e05d2a1fd15d231150f62a5853d030d48e62b2843109d248e42f047058e0a18bc3a053c582ce3de60f181c887c33de41f093c51edd50ee1da827aa7bb0e1c9ee52458e361e1291fd23f0a5a445425b85732489442e314910aa87318cc2155437891e1124209510b8a2e2b9c88586f6a86b) (ReplayFast.packedGroup 6 0x28d40068b35023e10bc60286ed22062bb40c7805f153e05443ed912d21b222bc5e781b5230e2ff40728c0921a213e489c843f241a006a217caed031e017c54f81510b7e04d42b181730fb61f7489690d90fd219d44578bcf02321fcc8da918717fa03045fb840d181212040e5c5c509f212f208fcaed001a2cd40c7805f153e05443768a35023e072c60281350ac605cc3ed87dd21b21fa40da81090231072e51a86ed09c2072c8e28c08823f2bb40c7805f153e054403f8113021a2fd40da87f50fd2046460281cb220630245fb881b227104662df81350351003651a805f153e003408c807500fe01f45b48bf509c2047c8ea8c08823f2fd427093f1086e047c60681578f1e1e245f78c8d181d047e3419480823300342708157146a04645f7811f1812171c0ea85ea823f04049f84119801a138402f8a9f023e30142b18aed026a16fc0ab80e5146a26644ca842f17c643e48bd87eb0fda0d5489688930f9230340b991b51a56053c0a98629181213d497083f1023110be1ee800d15da017c54f811f180a04d40ab8a35084230240f184f327e22fdc07c80fd090234642898ce3191201148bb44218dda449a006c11f180a1084604800d085e2fbc37684cb224e2f8a265c5c715da017c54f8997133645ec1aa8351181a2da42bd87410cfe5102217c6ed03aa171c6f785450ed616c41e081c880f715e46f7400d8842302451a805f153e01fc5fa85791c0628d402f8a9f00fe2fd403b80750842302408f8c050ac62bb409a85bf02ae03943768999132a003426587c30f8a1f1c4428675225a46d4217840d0c5214dc0a7938f25c22ff48f181a8801b017c54f807f17ea01dc03d80750ac62bb409a85bf0dda26644ca87e70fd622148968893085e46d429b814f0019132e2108c0902ae0394267400d881a18a49c78bfd099611ec23f800c899f28d402f8a9f00fe2fd457684cf019a524a267ca3527e60472217c05f153e01f45b4807f17ea2bb409a8be121aa3032210c05f153e047c602856315da04d40ab80e5146a26644ca8e9b1a6622dc31487cd084214bc08d88b900f601fc03b819103260032210caed00be2a7c51a811f2662301208fc15701ca1084080811e839713d427981ca823f017c54f8c090ad21bb45768a35133226545fe93f128d6461c45588af116e221443b912d0f9a14ac098842f17ee440c2e48bf500fe2714218898d023e046c0b881730b2211fc26782450c3a191433680c9029e054c960442f80be2a7c5769187116e1f34456887f11562214066847b0aca4e4c689811b081a10bc5fa80750ae611ba295c05f153e2bb49f89187115e44b443b88ad10fe22ac4428bfd0ad21bb448e8bf70aca344c2068bf50ae614aa48ec6ed00be2a7c88185c922362fd4606807f0b2110862b88421123a380e6f78bee923b2bb4253c38b1741128607e917488431bb46819139026210340ab8aed146a10840d3875f02022ff2210c6ed1a0610340ab8a35132e266c210875f17fa03e407e891c88431bb451a8aed019a2fdc8818bf5227204c42b8815700be2a7c2508be3032a06ac2c38def17de10842538355181937be0ea9152894328d43768d032272170c2ee819d0941129e51a805f153e01fc07281710fb622140808bfd031313ac90141578dda28d40ab818917be30346f784a717c51f963f28170894f170c89244a18a1a1d5c2d98aed018203345fb84a1094e49226f7cd032272014c2e1857115da307c5f783870f16303c99385e709564a842708bf709f6033468ad22d17f9307e0ea91f097bf28d46938be31a0644e4029840d0b8615c4210875f17fa34fc2f38a2da3a61d02210caed032a340c89c81310b86265c4cd87f317ee34ac210888b89561d9c8e4871d10051f5602f8a9f085e10dc5fa856d1c791d7e3f688830fd621dc02f8a9f15da15945fb910317ea15b403f84eb0fa915962e080cd273106260ab85c702ae30140c48bef0dda28d42b28c0d0af6017c54f856315da04d42ee89971336179c270888b06a21d0c3a08b690a921c6433286830cfe2d945fa807f174e2fdc27c848317fa263443a87e917ae2f8c0ce875f0b65222e2bd85e709c22bb402f8a9f026a222c6078bdf17ea01fc8bd921317c62fdc27c8bfd145a47425efc57b0bce2bb402f8a9f215a13ec5fb8bfd08f623c45aed19117c528b60a68945879a483a478c5d30b7e141c0ca8bd70e9e28b2445c05f153e2bb438d92230e7e2f8c8bd807f00fa2fd43418b688acb055c602818917de017c54f856315da04d42df86ed146a0d548938be3032a2f5c1c3917b0f161fac03a807f181e224c5fa8751236a15e48568767081a179c5fb86af271e1384972922e83131bb40ea85c722a615143b585b1038d055e51a8c0902ae30142b28a35181206e40c48be315da017c54f81350b7615a42f088af225a22b433a8bef03c634540a6855723022f841a88c0d226e2da22b2c1b9180a06245f18aed00be2a7c09a8d33081a16ec2b485e1115e44b437683b7241e05348c0817300ea01fc03e8bf516d223c43998c0c83132bb402f8a9f026a15a40ca852f1171055e6048a3503722bb402f8a9f0b7615a42f088af225a21dc376815717de06245f185cb0aca2fdc8818bf500fe16449038c0c8b234824098817102e61cd40b6456595da017c54f85bb0ad2178445687e9032a)) (q (ReplayFast.packedGroup 6 0x5b60618095181a15ec07c85c3238a1c1c88a90ff029228b208fc57b00be2a7c5768131026a30142e190a8812b28d4576805f153e047c03f8bf5012a04c409a84b51809025602f8a9f0ade28d457680f917ee033404a8bef018600340b6838717c6171c6939251180a1abc4998593227d05b651a805f153e047c03f8bf50ade2bb407c8bf7019a1704061800d034e1fac44993db180a471427d870d1a29047e04a8bef00be2a7c1aa856f15da03e45fb85c10186003408f81710fba1fa433a90f927b62f8c6938c04823f017c54f8aed026204d49e68c0481f302545f780c300be2a7c51a90ad17ea01fc07c8c050ae234fc5fe816d181a0d5420e811f02e1107602f8a9f17ea10c451a807f0ada030c3f0868d08a610340dac70d1a0505e62b68707099643fc098840d0fc905b607c8c0501861c1c5ef40f9946a017c54f80c3215a2fd403f856d0b8a02545f7800d15da16fc09a93db11321eac3f8817117ae0d542998be2812b030c576805f153e28d407c8be3032a02542e2842302da2ff485680fd17ea01fc0bc81d50bca2cd40a88bcf249e48ec813870f0cca1cbc3a38c0c82f32bb40ca800d00be2a7c8f88c052906232a0b6c5c509f203f60068a3500be2a7c57691c50bd630140ea8b211669025657680f917c60654061800d00be2a7c51a8bf7019a054c602809501fa1f9c3f690d90f92046c60f80e5166a05b484f8a9317fa0e5460786d9247a335a07ecaed032a047c3f9409595da017c54f8a35001a03e45f1819517ee054c60280c3023e030c51a805f153e01fc5fa8aed001a03e45f1819517ee054c6028c1f166a03f404a4153826a158c49940f982a6030c5768a3500be2a7c00680f9166a2c846028151084610740da87f710ee44b40b98179026244e45e6879d081a2fd438384570e6e303220eca3500be2a7c03f841c8847017c54f856d083b42b45fa41b581862bb451a805f153e00345908c050b8615c40c78151179e06d45fe80e509f242dc8ff90d082a72bb451a805f153e003407c8b35164230140c7815101862fdc0a98bf50ada01fc08f90be82a703e459a8a3517ee2bb402f8a9f001a2c8460280c30b8615c40a9816d26ba2ff20b6c0cd27c21f0c49c415381f22cd407e8153012b017c54f8a3500fa2da403a8bf715da00345908c05018610fc066818f0fe61f9c9f08bfd09f612249c78437012a036c2918e5e82a7017c54f8a3501f22cd4576800d16423014061811f82624f3207eca3515da2fdc06685c100be2a7c0068b21180a063c0a880c301ca06d43fa87f90fd221fc3e487f3023604c40b78bcd081a4c8c85c93af1d9d03e606180c983aa450c2a28dee8187003402f8a9f15da30242dd8569230e22b433a93db180a047c5fb85c9116e1f3451a80f90192440c0618bf50262069403f91150a5a048408d8541081a039491c8bfd0902136425584ad1df60a645d040c9801a017c54f8aed181216ec2b49187115a19d49ed870d1809030e253841d001a017c54f8aed181216ec2b49187115a19d49ed8c05023e2fdc2e488af225a21dc3f48a3513322654881845117ea01fc0b981710a6e053c0a9816d08a6187c07e80e5018606a40c68195039e0edc5f140c38192030c3c98865082d03f651a805f153e2fd403f8aed1812461c45b87cd0a5e046a07cc4a7083a003402f8a9f15da30242dd8569230e22b433a93db180a047c5fb85c9115e44b43f48a35132e266c2178be3076e03f438684512112483ca3580f9094103f6604805f153e2bb48c388ad0fd200342dd85690cea4f6c602842f17c61c3451a805f153e047c5fb800d15da30242dd8569230e22b433a93db180a1e745fa807f083a129c1db85c9115e44b4228852d1c6e42249078423013603f4a35442f95da16ec51a8195085d132e383911a894f003402f8a9f15da30242dd8569230e22b433a93db180a2fbc57684a700be078c006870d1f09107608f8bf700be2a7c5768c09230e22dc3e688af225a22b43f488ab21b215a42dd8a35166a076c0a8818f213e2f3c0da8bfd01ca42dc5fa807f22b205cc20e842f8a5e06b220ec39515da06941ef84cb0241047e006805f153e2bb460485bb0ad2461c456867527b630143868a3515da03342468c09001a017c54f811f17ea141403f8ef509aa390a08fc00d00be2a7c57685bb0ad2461c456867527b6301451a85730b96445420e90fe801b2bb402f8a9f146a1bb40068b3502a2063c08f842f00fe2fd42678c090b76461c45588ad21b21fa40da8105023206a460281310ae6172c88a44cf946a017c54f842f00fe2fd403a811f001a2cd4376949315da063c02f8a9f019a10fc60281350ac622ec08c840d0fce4e3c9f08bfc887f2bb406685c1031e017c54f81511a0644e42068131242e1fcc3fa87ed0ebe06d44418bfd01ca126423c90b2885f047c576800d166a063c02f8a9f02a21bb451a842f180a10fc5fb85c1019a133c6819139081a04c490b87f30fea21d43ee87ed0ebe06d40b9888317fa03942b684990faa2fd423c90b0899f28d4576843f17ee03342e0811f001a2cd40c7805f153e054460481db230e1e7c45588ad116e43643f487cd213e06b499b839507be132e16f83f717dd10fe51a800d166a047c2178c0500be2a7c0a886ed15da440c5fa856d087e05cc0989139123a302443b92fc887f) (q (ReplayFast.packedGroup 6 0x1c1466b8a91076a32f64bc830f0642004c9c44a91997a0c6a517c40111ca0c8c3f18995152a1c04683874119ae2a442b491b7101e28bc4bc8b6304b20c6a548c7e3080223945488a2f05e62d8a66bc75321c64a0a517ca95069605541fd839508020f0415683b516522eb492e8f6f1eae1fdc1b3912d1072500c1978717145d239600688e50fc626549488bd091cb0f7428a88e7114b0eec1fd47e398122f543f189850f1e2f6c713871b130e1dcca2188a507aa46cc4724981a1c207924bfc4ed21751f8e3f18bd517d6468a3f1c71b12fe1f8c5e8497f8dfe26044bf9442987b0d1c0aa8c1f97ae303e40e9180981b00d498f4c0997d62eca602c70d264d2ff638d881697ef3fa411d8fdc97eb5154700483587e620d48504bef80a6109a5f0d03517992f7e0aa91589727063c2b1924297170554a014b69804a00a40d192c296bb1bb487546d389e61b4a59ac1d516512bb603e8ae7832e23e2537c5bf187928d65748a2b17862f244e2c5c1252d26665ed8a95175a2f44574924b103a2f5a4cacbdb17aa1e245ee49398dda2622499c5d109d601fc29d491d89ca461a274c4e91d35239654a8ba101462ba2452cb2907b22f72435c057089a021c97a86728fcb016c86e80ed0f82204a3c9c4ad23a500163c980050d5e1e7a244c64904661f92002c489000a0a0c14686af08ae3dec7b38f6f0c824394299822104b2092c6f68f7f1ea2192402c87b71efa113c95a88bd118a441c3da820f064e3db41888f250ff705bc01880888f6f12b406f466b864e082a2bbc7350aed133e11a84ce8c47010c9494489800a0a0c14687930d5e1e7c7b384890442095c12c824b1bda3dfc7a884cf8c9211343128df9114d122635787930f3e115c0268005051a4dcc3b88f7f09123c947b78f850e6a133c2bbc03f2215122614687711f0a01349b98f7f06223dbc7b68489099f110422687fb1bd9122639a828d05063d9c31284890ce619ac11986451ea20adc7c144898dbe1cd43128477917e229437840059eae1abc3c98f430aee11042678f5b0c4a188c3db8f6308ae01349b982051ebe17f439a84891e460c447aa86df0de22374472910721f621b423b8f4f10d6104c0028035285237ac191935490d71abc22b848d01bd12269b98f5f007e12223dbc63f040a013422b4623899e3d6c2bb84410f263d0c1108f5905323d4c12b824b1bd63d3c01a805913324762267c7931e8619042678deb0a6624ca267cf570f263d0c87282210aee11042678f63062e0c4c7918f591eaa00c40b78299024a3d4c1258f4f00b22652267c7931e8643942678f4f049624ca267c6230f263d0c87282210aee110402c84cf1e4600c40b780890f6e22847ac82991ea609647af8735223106160928184899f188c3c98f4321ca08842bb844106223d647aa8299064e3d4c12c8f5f0e6a192426791ce8aef1e4c7a186af123a37ac499886b044209641258f5f1e9e3d5c30d864912723d6c3208055085614544e28f630e6a15dc1888f55064e1bdc8af89ffa20e23722bbc0550c8227147b18735085621242e485771e46446c0b78ab3089e3d742568456938b0154320842b0a2a2dac1898f231eaa00c40b78125285606143e8493992661e4c7a1886b04b23d7c1258f4f0c9224746f580591eae088401a844d12723d8c4ccc31706263c8c7aa816f024a265604481850f5d24e6226861b0e6a513c3388f23117e0c44452932d1ea921ae3c98f430d5e21ac7af937308ad21ae3c98f430d5e21ac471c3170ed121ae48e8deb0f263d0c8728f5b089a00d43578f2308ae12268728f5b0c4a1dc47b1851715ce21ac47184890ded247648e89339ea60a647ac491d8f263d0c02386af04ae1fec22b413da22200fc28b813c91bf0974231942e9037006406c47fba85e036225dc5cd09751fc632487e580b651ea3eac25322a11f160b78f5688af115c7378e69051a39da3cfcf431e9a0a347a4479d857646223afc75f0f270a7c9ec475f9ec20a147c045f99f7622fa2c8c64928f514ce0238cfa8a5f29540688a168a5714ac7a1829d1eb114ae14582871e91148e33892f50111133e6d28670894f129c06780d113f1129e4ff80cb14dd12867af828b1efd122639a8f5688af115c7b0828b1f01115e151828f1eb111462288f770e6e3e1a228c7330e623dd221fc2811eb110be737827f1cd104f69fa813c884703ac0c780cb05ca04743e187c527f61fa49da441d812e099220ccb8b17250f262bf871f2549028e1ce8347014506f62df813507320e1c1bd41b987320d243fd925c82db056c38b83a9037904a620186290826219443588e30de217e436f81290f25055e6bf8d7b064e352207ec3cd0a49030e09a91b4812b1c041e4405f8e0a516a006ca35012a138400691c5181206e427a84f327e22fd45fb8481086e10642b985c908de12f446f9292801b025451a8c05018630242798bf70b9a03f46068b5d00be2a7c2b1800d15da16fc09a851d11321fc40ca9484823f17348c840fd8186302402f8a9f001a2bb451a8b2102ae2cd2061c05f153e158c0068aed0b7e04d428e88990fe228d45908b35012a138469585c7018630342f38bef0f16150c5eb8c0f24462f8a07cc5bf27b5030e2e3809509c203f204ac095181a28d457680f917ee030c006805f153e047c0b68c050ac624cc0ca944517c5) (ReplayFast.packedGroup 6 0x2344ab4b938af62a5c3838b9313ba2e864a88b9f00192e4e2bd8a9702aa00324b1d0ad1385247648e840712aa27740de8950923b275c5c9840712d21d444aa85db12c20d8449b8b6917ae171c2e687e912c62574456891c9727259c5d0870712a22e4c4ee4ba18f1a25345c9893b880e25544ec43d7880e005c0148025003e255449d408d802e00a4012801f011a0f5c7134b9f868e307a383c4070e0e340a594c75716512cd603f8dd8965317740ce92c295d334bc43ec75116d11e7e0ea83bc836b101c0da475f8ebe1e7a309c0290c260c3c00b86150e020c740a581d110f92a5e38f8a958bba059c79c4a35946a0a4c1438ffc946b3adc13e8ea4945729845ad80eb18e926a67b285e093070e249d546cd8b3e26a2365c757130517ce36585f30d9926668cd876c930f0e6461649859e1a1cdc7834983a2ce1db24bec151133125ee81b873320a1256e76b87371df1256639b903a92430b141fc4129895a036a03bc077025114ee685853a917706542b6840f019a04d445d491f997a24168d69194920737d41168f8c91af3dbc792816f1bd921f63808d070e821c1454884008bf744b467d4585868e0d2454b44518ea24f521f7c225206d05e607c80c30c5217ea0a2c87d0939017e02f85c702f2051446b878b176628f42c28bbb152a42b491b8bc314562ba44828151099905e60a2872d07de2e7c02f890302d605e4a3888e682f3017c0bc85c700be459454a417980be171c02f85eb028a138402f91f102f211043968ae917a22f2409a84f914562f0c03f840f174e2ca422848d787de2f7243dc07f0ad6054491d8737181105e621881450ad621ec4818a2b09d601fc229887321b2221446b81450e5a0fbc02f8ae902f22f448f891cb120b2cd402f490392062a5243dc05f081a06d4481887b15d1240e02f81450e5a0fbc48181d72395240ea2e805e90f72a545e8887b00fe28aa43dc1450e5a0fbc43d84e112062e7c4734903a3ca017a43dc14510eb04d42df856b10ea263439b873102e22e549ed487590ea21ec33a87ab237105e62df856d23be030a0a2c14502f22f6a3f1c3c107f50b9e47a877882f3017c2bd87e317662ba469585c7230a138454a8a2b12062f0c8568d3f17762f24218807f05ce2e841a3815523a205e45e842e78fc62ba437582e69207017c3f185c71a562ba4173848d12061bfc4aa874108be44c2481c7e31766017c8c28a9515d20b9c5e886eb17420d1c0aa916d1c761bb486a8bba8dd7059c38f86ea8fc7511c02f414597b605144ac895b0fc514d6075816c828b14d40a289830ba6017c2bd8a95178605442e290ad1a7e179c5dd8bc909c215b42188a2b0b1f01fc075923b241619943a3870f249e1e9c2c78bce828b260c02f857b130a261c5158bc315d205148568d3f031e2f445dd8bc90abe03ac0b68ccb174114d629a890512061f8a29ac91f02d6017c476947112f513362e0818f0ba611ec2739025179e133429a87f50eea1f3a48fc98300be24845f784e109f6247c24683a1179206ec07587c315d22f5451a497b83b20f744734921924225ec4be87e297df34ac02f4921891a037c57480cd17dd247e5d98d151242247c3f14d15947a017a5f7c48d00be2a5468a81d71a462fbc9c08e709a2b26144c3848d1306017c2bd83ef17660e842e3814505ce2f4420791bb232246c433f83db084a3b9a67dc56d228d2e4e2df8135074250641f68b92981303ac275843102a249048ac4bef97de48040c144519ee64a54212863308a12eb62e2941696531cdc5ed43ef87de30224ccc56d00fe48ea2c2c05f17764e6c5e443ef95d21dcc4c18bdb07ba017c5d68a9506aa0fbc59481d923e24f245e8839517250fbe3b9898307de2f245ed8bad152a0d543a8805f085a34540068d491a7e120429e85711a3226621f7c77313062f6c5d68a950ade0d5451583dd0ea2017c2e385d119f610b4006871302aa34546a490ad177601fc27591590a761f74283858f0b0a35f43f48bd107de46649e64d4994562f0c06f80cd1d660fa41ec8eca9a2b1dcc4c18751085a00344c3898524560f642ab87831ad60af4907899899f72a54515805f16520764813923725912eb63b9898314562f6c3a8805f0b8e46142be8d151652179c0c784e1175a2f240758cfb177642b45e18a35019a0f8c86d4cfb8ad633ea5d6c05f0ee6260c8c28b2917b634541ee8751249a1b640068783079e2eb49ee81b899f710c407592990e1e1c9c0068cfb21393456515924d07de017c594800d031e1c4c84e815b0fea1fdc3f4912d1aca2f0c8568bbb0ad648149278a95179215f469f4d138b8203340c78a25213933ee0ad924e97ab0fbc8c14bb9868e05545ae916c932b2e4c1f68a6e9307017c04a8bdc91cb0d1c4c447e3a892017a21ac59b0b5a1db20dbc18f086a20640db405f8fc6265402f88e5130607441ee814717aa332c3808d0723661c7438c8bb902562ba45e88985130e2ca451590a50752056c0c78bc309e62e925dcc7e317b928be234850491cb23945ea49838fc62ee402f87e3130628ba5dcc701132928be3f189950ed20fec02f8401237651cc382898519ae2a441da830e9307332c4ca405f97aa017c472cbb30fc62ee202fc3dd11ca239c38687690fc626544c2898700bd23964728a2f0fc6260c1fd8401064626543808d070e82)))) (q (q (ReplayFast.packedGroup 6 0x3fea5d0cebf200a0a2c8224b6196c20a4c14d82811f3d2d865b08e8f04fa3ab25b0c283052a39f21b9c55f22c509c634b929b16c209c21b8c37306e12e4e089808696d33b8c7e482a121212bb66e28eb8882b113420a4ae98eba4f9a54bc03523f92a56017933e82eb15bc0ba487d877221f248dc56d12351b4e2dc86d28187158c0614a358c4a50da20bc62d082d1c0e03a8df681f3158c07c45c98b921c0a186d45f06190c1e2e68306916316e445849e98bb24ea21a1c7290685105e020841693c320646b249df87764d5a4ecc71d0cae2ef247ec5bb11f9275e10e834093930e2c9d549bf8ec2017a4d7c3e905d526b60b780889347189c74449a18b924fb24cdc99b134237f412282431c0926864cd8dff1fba091c7f4499b93362684116822f1c5126864cd8e17046a40da4cdc22b046608c470e43ef93360fbc7a5822b04663eaa4cdc99b17ee08dc11f8fe093373e2c7c482451f1d0fbe111822907dd264e2728a5692d3004413d49438c4e277a496c627265d249e8a5835892471b640af83d9020251dc0e7855323dd246e27591f69233171c488c5eb23d615f40ec4525869e45aa1e2c543231101de49385250796266c4a883c512860d2403b8927124625b40c6909d21b221641ce86b707e6519402f46b78716017a292c3c51236250a1e2c9bb12860f143c48927077227da1e2c9270eae01dc4f385c7147a1dac0da893112a224543768b2113b901de03b89ad128624641e28525125a259c4d0894d13b204d40fd8993069e2ca42da840b0a1e34644e4856f13ae05d44c487dd0dda21fc48884e7137d14964b4896688ff155c91143c592ce17744a1872d02be0f14292847f0afa1adc98c447f8a4a259c1e2877b1232250c23f89b28a4b259c1e2891907a214944f343c592ce246403b89a50afa074c32f8077135e250c1e2878b13450f162ee857d03a61cb41e2859f282d246648c8966939b1c4c0aa889a8a4f43fc18b8526937f275c23d80cd23b212724d0c5cb165124d61e8819d102e155c7bc491992861e3c4dd89430f1201dc48c8c8d135d24664a187890816143c3bd8c8d12ae24d468c8b29139a24642e5933113c125b62eb840b0a1e171c66e49698b8e2ca24a1c9ef128605b24b1c8b70f9a046a26dc54509b5250e4a189ee92c30f0c9224943823e249e03b89ac90eb0e5494e43d7826a2f2a03bc07713de0f5c493887490fb176c43e49278f122fac4fb487587ae01dc4eb89e7147a24c44a88361080e005c01481b50b8e249c0a589dd13ee2ec44b381d50bd648dc27092e7138604d47938f29089a21d2493c5c70bae2ba243ecc8d10f90f1649383c5151d249e6f489268ae7406480082911f3511fe3c589e887af250c1eb89bb00ee15cc49589510a1e10242bc847f12c224c464b891a92c306f43c5896713ee1c9c54a447f801a1e2c4fb847f126205545d0457393ba0f5c2b9895d880e172c8ee494380ee27ba1ebc3d700ee24de4dd892b93de248e3c789e687af01dc4dd892306c2270c4f783d712a206541c38931036a27742df813512122452491c077124626ea493c15f2631248e4f7891b8f1627da484c35500fe1d6a480c47b0b8248ba383c56f06ae2bb2309cbcd062e340a23fc36107af176c2e38751230a2da203bc91500ee275c23f83d700bd13a60ca85bb230e032c1c48fb487af13b420389551262277474d88ad0fd225440ca80cb023102360cb924680ef023403b890106460d8420389550c2501de4b389011236242403b83d702b6279c38384e892372fac046490d80be33844b6490b946a3e9c7cc82811d0d24261d183a512d1023604689ba920301dc6658993011a04aa47ed27525391c1e5d38ba488ff01dc4f343d7832e065449b416d8c1e180c35f8d0680ef02344dd8a3d0af6023403b89bb0e0e05b46f7896082db275c03b808d137605b41eb847b091a005c38380290296175c1b085d1004a141c2de88ed03aa24dc06d8901032a04d427380cd0fe6397c3f385e310e21d2c5b443d78af637bc48d416d80ee02344dd816d0b8a434c0ea896682db15ec6f7895c80ef275c03b85c7080e25540cb81b30bae0d845b4874b0ea211fc47e83d7121a17040b648fd88f6065c2e885bd127a05b43fa8a93123111fe23d81970ba224ac47e8935127a1fd49d6416d82a24dba03bc1b30af6175c1b089d70ba2101c4aa85c700ee242c85688fd121229640a8856d0862141c5b4875112322a4c3fb87a70e1e46ba03bcd2b09c2171c2038955032e06cc2eb872d06c2275c2e880170052009400f816d124e26fc0a885070ac62f3c5b489430fea1fdc3a585bf164204d433a912d0f9e030c8fb817308fe00d403b416d832e24c40a88bcf0fee44b44b184e919f604d44a8408d811a26842bd816d152e46c44914a9782da26842eb8c9b001905b64eb8a9712ce26842eb819706c22e4c2e38b690ea2245407589cb09d227dc4b1855f02d92e4e4a884e9070e16fc94b8914934326844f34a979342023449889e703a623b24d0ca9712ce2e4c1cc81970f1a2e9c2748ba5029a056c68789a0974f275c2768914972702344984a978f1a47b44fb491d82be343a046c91d1726279c48e808d02aa1e344fb90e90019023604684e9880e25544ee408d93ae24745c98ba106462a5c2bf808d17ae1fa445689e709d2270a046c94d0f1a) (ReplayFast.packedGroup 6 0x8841c78d5919d2356c1af8d5503f234b4126824f191635b401894150f4a210417e438d864a0d8c1c687d8871f29ac0fc8d2d19d2357c2d485ab070235646ad8a670a9614f402f838914da0c9c6a2824d049e322c0c38d6d0a4605bc1c78aa294db07e469682211ab60f746af835f1aaa1f6487d883b06b6432c39b816f1ada4dac6454a6b83f234b453385a90b3220cc3b64a6786be35546af8caf14830a5c02f49ad8b520c5c3a2c5990ed5148e28685470a7a11cc23a84ad24d10d7e5208c8b03f234b42d585a90a9614f41af83170c7e33a429182050ee2003c6af8caf062606946ac83811ab6061c0b78a6714ca29ac1188249070a0d8c6a28d6d14da358c1dd92a28a47290464581f91a5a0d7c18b8ce90062088412582591a8a356c6b680590c92148c6b3844d135a1ebc883820f064e0c4c6ac452380b207e4696831719d200c428686f308820c4c4d68ba71ab10d7e52081f91a5a14342a3853d1af2148c1af8221049609646a28d5b1ada187439a874524d21bcc23a84ab095a357c6b88caf0546017a3a2cd6d0c92322c02c81f91a5a359c2268671117a441c1078327062235621afc1f91a5a01446bc8c8b0a8e152429e90e5040a359c6ad86351ada1d14239873504920d7a291cd5b1482322c674803103f234b4286854b0a7a05bc0c38b1f0442092c12c8d451ada0164324861d0e6a513c6b386f30882148a58fca41191605bc0fc8d2d0a1a43946b38517157d29060fc8d2d03da169c28685490b3214f412b8d5b1482307c6578b1f19d214cc9b590e50c7618fc6b687451ace13046b88d790e6a145c24a8c60963f07e46968a4100c2095c6a98d00948307e469685a90b32290418b93750a652a5e2d485990edd29066748cd11ab607e469682570b56169c28685470a92152c29e853326d6439431f8d6d1ace35e43a285170e6a2e141198d45056e137c1598c6d039e29640758b52928f1ddc515484d8576137a315c5990a7a179a213c651084d0e3e286838e87bf145c24a8bc08437113454b41f99ab6357c10d8d55052208dc0fc8801104e0f7a213c5110a1e18bc95643df9aaa357c1f582ea83f3086c6aa82371abe0a440fb81f907be189c6b843df8a1a010401c8d670aa232ba136c5a90b321db210dc26d1a8a16ac2d485a70a8e15242a582b71b8e0ad41598d7509be33446b181cf06fe086c1ef842716850f7e3bb8a40843716ac2d4826d1a8a0acc2a582b5039e358c66885470b4e0adc26f85491b8e086c1d38a2a843709b46a285110b5616a4159837f0a26357c6b183631ab20c3c10d854b056a073c2a385a7056e137c6ba85491b8e0f7c3bb8b4e87bf0f7c179854b04da351415a85ab0566073c66882b71aea15242d48dc71abe131c6b48427163e2cb411f823d053a35b46458caf0bdb11a44a3442784da351415b8d7505661ddc6b143df9abe09b46a282b31ac60f7c2d585a906fe152c15a81cf19a2151c2d382b709be35d42a48dc71826109c3bb8b4a884f30441d38ccc871f1104226844f1ace49fc6b4435f889a2dea17ec73707e20d7a136c2fd044a14342f688070f6a09b431686270c5618846b38d711af235b42a88941195e322c01c80591726021c042844102de2dac674426d85fa0e3c15c822504da32bc5e483271ab207cc1c78c1f1abe081c0fa8d5504be0a445b1438f8bda2f241938d590a220c8c289830f1abe0d84402884d084e35541f58291071d109e11285ed084e359c0208cd1265e35d415d82fc979317b43ff910705fa089410582090c9a016c6ba82d119a109b66808bc903ea09b42898321008a14345f7426d83ea08945e48d5f053a2f746ac831519d206941f6826c97bb081c2d585a90a1a144c2a4854b05ee0cfc1c08bdd19d201140a5817f1a012f7628981311aed2f262f684271ace010440387b50f760bf41128207191601645c9808719162e4c02081f50a1a357c14e936d05722964668840f1ed5109e40387b517ba32bc5fb88091142089428684271792322c4a084611ada49f432480e31af12f2601c82fd044a1434289805917262f240428ce902d6052a5c9c10517252fde17e82250092014c6458ce900b205bc5e48a951727044466882b91aa9109e5ee8caf007208946b484270092014c6458ce900b2044c5e444279ad232bc40488a1100e1ed42d3850d0b322e4c6b686490cde110493c8426972714344a094391916110402c8b9297bb202445088070f6a0894286804f17ee35b44a09439191611040198059011226b40b58bdd19d12fde286804f0c9219bc33684410e6a49f46bc45ed8bda08942868c8e85fb089428682fd101a20045fb8c8f8c5a189c6b38d710aa232bc69b829d1abd2fde17e880d100217b6a10802d006600f46458ce917ee340217ecd630652089428682fd21f61ffc64791cf041e35b42f69421008200cc6b389411915323e112850d00020164a109423191618b46b689411acd0bf66af8d63065215242a58207068208942d585a90a22144c1bf830f1ab2082c1b185f505f9307e021850f0a2602b49db4bf78a1a144c5f7c17f02952f76286851311192f56677816f19292f36675816f191d14fe29e853e9793089c019816f26ca50825e1c64d20122eee9e886c8974f06143d740ef898e402440987c101dd2e9613f8ee097432e845d28e9d051a3ad25d2c2a3051e)) (q (ReplayFast.packedGroup 6 0x2d8c150946096c739fc1448e9c96a7008400980d89533065c54c925c95eb1e2457a4b4f881e13bc6994b4b85be045c0858e4c8d0f18d43434b438daa1c9486643c5878a454a596cf6f1bda09247bf4b2582a215a447e4b1b80fe2c6a58fc19d06fd2bae51084f316f92b968788a8295c72e3c00e9328959317f4303930882c305849fc4aaf8eae48424f0c9e1253d07360e8815f039a46f20c5c4d709b21b04072818b0ef12aa6065853892c7258c74d4a8f87822a3a544c1870306057c0ef4a6d8af634fa1c1c75d070529ae5b08fad200a0a1c75f498b93160fca431c8631391299e75c82531d312906a348b37072e2d0205cc5490171282e0b383d324ed27fe5b2874091d7340c85e913891cf18ec29984ab11cd1bd604286f52535239e37990e504b211d2420c287051634e241ec5fd26c51f4e11a87d2907702a4113828704e1207e62a840f18ed1f4e01793348fa318d412c86888f7718d412c86868f4b173425e47a38afe11ba06dc76d0b9a036a3c3c077260e1b6a3a2ce2b1c1a0da471046f7a49e2f3a0ffc1ff1c011a9e2dd88a88cd704147004585a6ce1b1a0ffc1ff1fe1148e9a1905889ab057c0e981c888734b1c02f43eb8c764c2a19ec50b00bd086670c8235208507fe1208f8c83f3160c8a7403780be00dc37b40d380b61e8a01bc33d03f200c42a3854903fe00dc02f83eb0a4500de10c81ff01a60cf40fc803116c6151c2a482970a4643946778db50c7615dc6d78037040a198c02382c1192a3364088886a843307fc069833d03f200c42d585a90a1a151c2a4853d0432161414b852321ca33bc6da863b0aee36bc10286630022011c24f8c9508720afc226837d16ee145c26a458581a62d8c10cc21900be148e14b83df853636ea10cc1ff067a07e401885470a92152c29e85770cc60864126818707be29046cc43df85be14341ef82970e6e36d21efc72d07be2ecc473840087d715dc10a866287bf0d542c28a8883ff16640ff85a90ed907fe52081f9006215dc32b85a90a92152c2cc876b1a960c4c6c9833f1b32035e193800c81a7034c111822b1a6a034c117822d0456324c9b58da281a7034c02f82971a95034e06980d70cae07fa1c6cd39047636d20ffc1ff0a4635020ffc2370476368a06bc0d30dee16ac06b8221067a07e401885a90a92152c16082bf0f0e073c1c6821f00ca0f7c1f581a503fe34e21f5cae315d60ea456443df9a7a08e464c438d8a9607e401882c10b560afc0e7833d0a9216a43c380d301ae0c64181838d052e06945728aeb15920e9c69e82371b390e3669c82371b3107fe11c8c9481a7035c11081f9006207c406085a70a1a16640ff857701a60e34335942521ca18fc2608dbb1b8636bc14d83de871b034c64a80d304863662069c1f9006207fc06b822103e20a5c0d280d30d4e0c4c31f94250cd6324464983eb071a0afc64c46a78aee2a5a335c50f0a26011c7f240d38aee090c1238a97034a0a5c01b80c1062636446d181eb024a0b043358cd51b42029c02b80d3080623aa335c5a70a1a166493486f308be12fa2bbc1f10a22143c350863b0c2d07fe32b81ff0486091c6d141ff8cae07fc6508245192507fe11085fd26d1035e0fc803101ae0cf411081ff190e090c67641ff83e203042d585a90b4e143c28985490a961664023806500560b0415f8277284a1e1c0e78cf121ca18ec67b866b09820a6c5d48b25074e2f1a06bc1f10a22143c286857719ce0a4c11d823919ea321c16086571282331c67980a7020e18b40ff88070f76035c33586a123410fbe1178fcc867b0cf46cc833d19da07e40188297034a0b2466a810714150cf60fc8031058e0fbc02f82970a92152c35383131b56364c19e832500191a9e2a4854b03f200c402f82970d4e081c1a082df0a7a0fc43a18dc31b560fe4399832917e11a9e1618d4a8beb15242a585f48cd733dc24a8cf287df07e401886a703e20b7c19082c30cd60fbc37bc293052e34e2335c5110a1e4aca2fac2c3058e0d021f7c26107de2d8a2bbc039006e339a291c2451a6913561898dc2871f191430e82450e6a19b21afc64d04150d66115866a85fb1a5c8118645103e215c363420f8b524e420fcc28100bd06169f4866e806307e469689ad006104e62d48744806316a42cc876d14ce07e469688330062357c1af8d550a92152c6ad83eb041e0c4c6ac813926d609346b68d45067e0c9c380873717e104e667481f91a5a083c1898d59024a16a42d583810062299c6af835f1aaa356c1f58bb30a1a15446b3803f106608842a5853d1916061c0b78aa107121c0409c8aaf0fa21cdc0c28d6d049e3512107cd5f06be35546ad83eb14ce14342a88d6703f234b4419803119d2152c29e8d79041e145c3148aa905fa061a018c1f91a5a16a42cc933900610bf61108a6703f234b40f68c1f26d609346688d6d1a8a1cd47e689ff0ded083e6ad8a670b5214342cc820f1ace15443b7420f9af216a42cc876f06be35540fc8d2d03da299c0b78c8b183e3344286851714b2043c6b4816b09664dac26a8d6d088215da018cce91ab229ac01882211ab60f7453381f91a5a07b40b78c8b183e093412d8cd11a8a35b41938fcd102220fc39b835a806329ac110838f19d235640928d5b07ba00c46a2832706b220ec41e910721f61f4c17f94150bea0004107403194d6) (q (ReplayFast.packedGroup 6 0x7368f681cc928b2d540de8c2690b34ee46134795881e3b6a272ce27072a26543a88ab70b9a463a1eace2724e62b042ae839507aa1b640068abb02b6139447e41cd9c4e0e544ca871b102e0f5459f81b9987a00320acc5d10ade481427584310fb6221498e89cc825731ec0468c410f2a04ac0e681b902b22d420dcc1cd18f6023462081b90f2b1e2c63e41b9988231ec4ee89db249a003452c81b92316308a0dcc38703721cbe172805e89d3057c4a24451832a0e1c0d6412b8256073463d84510f1631f43a889dd13b613a2228c12b157e31ec1aa81cd0b8e02345a8818f02a21e2c63e872f001a1c4c84e839d0fee4364896883910b21e541998075040e273c629845101062e0c13382df0d6e0fca4e7c1d9246d1cbe63d878b249a31f2274c3d909d24c1205cc19d0eae0f34a3385c7165202e457486bd0ecd13a638590ea8723040498990b2839b04ac63d878f18ed04ae620808d9616023409581cd077233448dd91911a0e0e4c2cf93e4839b0e4451e8c7682570e4409589db13ba28f46468c77039a3342095c08d18be0e441ee872f09d21dcc52c8c2316a228f463b8cd1199604ac4f0838917a113a65f58c7c899b139463b43919616273c27480c907222afa0a2c0cd0b8211ec9f081448723023462f84e9139e29643ab85c70ed61bb41dc8361076a4aac5a88c7d170605442668c6b2736314c636856d0e2235749d2835707212a4e0218472939f13a44e781d50b8e48dc8f2808d12be13fa4e7cc23157e02345f58b5114b2317c2e08c7d15261fd43f4897d9306017a4afc1d5078204046b7472f831e065459e44e989d202341dc87570e5e06741db837f18ee1c1c668472f89d2076c5f947079a0e1c14873458fa23a14021bec5ad0b5e0df2274cb0b18462afc63b808d18be296427984e900bd14ee2cd83718b5a1daa1a1c195221102362468343011a2eb463b408d8b1e25f42eb85c5215a17a42f58a590a7a2afc046870700fe2c2c92884b30946017c0658e6f1b9a02841fd840106e2095c579408d957e25f42e2858f0bd613e42708a5924a642b45f5808d18f6314c6358c7d0e22174403f83bd001a05541a7853a811b0234611458f8b1e25f4383d0ad18a5163e2c7897d03aa2d422c7c58f09021c1c4be85c514da34fc52c85410ab643440728abf00fe1d5c29f818d11f231ec1a78c9f00191c1e4be90ad18a625f40ea858f09f212045368d3f0a82156c86880e517d62afc5a88a5900fe0544383872f1846062e0cb874f074e062a397c71118f51c1e6128c7f15ce1c1c1a7872f180d163e4be81d50b9a01dc60491fb09c2163c4af94488b1f296455f857b00ee163c4e794488b1f05442b685d50862163a604cc7b12fa29640ea8abf18d621ec5a84b8781d610c4275929892fb12341a18c768e5f4f8c5c3408da15a171492985e90bd6156c27084f914b22afc5a88c5318f631ac0a8897d011a3024397924e874746340904343961606de66e81b7196a47041a141b799ba32845f581b716a207443f141b799a2160c1b08ccb237e46ec380800d0aae1c6402f83a302b6263c1c481b726d64a3a4c1c1951305337662f8cdd196a33341a14cdd9942317c5f58abf19a217346838701174e1af402f8a5909d213d44ee8c530afe510266ac1db0801334663e878918f533362e691408687333462043078eae0f1c181834306f209e41834ccd8f1e31ea65accb518f9331e26f8076996b1e3462043418e022c9c1a04ca19942317a658d221283d32be06581a6994317346508c410f1e31b2650cca118fa0ee46114ca18f121734636cc7b2322308a1a0c71f23621c04683874107f20d042bf87050fa914a645b87cd155111fe23f852898c31d7405c487b89d621ea05cc19d0bba0f4491180b9215d313e6278c611f8a0a8c7464c61853e0a8476f4c4f9dee3f4c14e908a814b07c40f980a496e712b48e2477d90a61da220cc77d08312dbe5b78b728efb1e3c3c58b8c8e571cac3be829105263b923becc4f20911cae7e58faf052e3a4a2b9c5730e560a14630472b98da3f0a370c77d0dc21caa64dc0590c924bda64cc61d0e621fc264ace571ba205bc759486b806a21aa649c753061d324681f8eb905163ffa3dfc7bf05dd323e706901f278e3f5a645cdd51dc64f1c74b4c87849e195c9de4c6d8ae609fc7d44c61a03209f48204b6d87122db226bc4090816135c03b4c1180be142e2858c1118c209fc14c8f9e98c33eb41468f909823142c96b829f1f252a1e543805e905f20bc6088eb305323b4a608c2a3052e40e2417d0331d920a6c8344309861220ba607c0b121ee2fde354876c97e344a43a34bdd97ba08125f7d43b07f12f761fc801128752f2676c8eb705223a1a43ac15101f2223c1fc90d910e90dce2de8372978f18b49974bc197823edc807827d20652f065e08ff905223e525e0c28504fe3e8a5d4d0ed06bd2e9e00a8027029641725d2c18f02a2303c08c402380464dda5d0c38919452e4e95c8b931dca0a048104b93852e09fc7584b85970a361465a828b1aad2e165c28d61052e32c25c2c28104fe32ea543cba1150e2e141408ba4970b2a1c80e82971d592a1e14c829b05063a8a542ca870f122a120ccc50d03312df6894874296c3441c94d4a6b96c229aa0e6c3c103992dee2e5852c96ef0e9c5374b638e3e2c9c1a04a6b94d6) (ReplayFast.packedGroup 6 0x1fac896800d158e15a45e541cd98ca1704407813121f21fa442d87eb225a1f9c41b838712aa014c37f8575158646c46058bcb072e0d1c29883f302e208b49148b8c82f30154238414f89b201da060c34706a22d9a049c0c101260734615838714be0cbc0a7918516b215f48f584e1073e05e463389e1138a35940068c730fce1fac0b184fb21b221dc4498c59176a2f142af840f0a6e04c49f741798182024c615838714be0cbc0a7918516b215f48f584e109f227220a7c0c10ba20c8c04981cd185627ac4f68ac511e20e6c3a78195070e2f5c3f3884306da1a64465836b0dbe1fac44988f50b7e158c28d86290ba61bc40bc88dd0e2a43ec3bc94290c96053c3d645d181263112060c093039a1d5c19785c7224e1db437686af01822b142be80fd23d62d6452f84e10ba2319c0a280cd18e624a427d8c588ba31adc52040c18126049c0608b5903f600320e6c093039a32122cac5d1250111462cf913487af165418d439f831e06545a040c1987a03021a2c0e509d10cbe0e6809302870f74a074127826a050a07dc2a11cdd022e33992f5011503062e985630a0e23940aa83d7068e1c5c1cf8b950fb61f74896889b080618a441b88f50cea502c1988127065d024e04988ed039a16fc1ee8b2b288a003437583db16721c8c8df91bb01f6154c387871d0e320304228867d0e9e0e1c0ca8b2b001a1c0469584e10b8e25944b3805f05ca032c4c188630fce1fb41a288f50f922c743bc811d0cfe1a0c5b286c101ca4a2424384fe88a319f459f40c18e022c9c8dd8b2b001a51141ee8a1d147e42841c3874f0fea017c4188a990fd204c41358451151603049b0936b12151c8e1ee81d88dd7024c595800d288a171c695857b039a461440e86eb0e460e1c380805f187a24bc498874f032a0e7c38b85d309c216fc28382e50196260c43187e70fda0d1447a88710f921d0c3a08a830ef211e408e85530e3a1c6433f86830d82039426f928909fd1c8e1cf87170ba6141c55289a71356158c1eb834711ca05543ed87dd225a2e5441b88f5113619d4314832f2816049e32781268dd7280461e8a3e81f72cac006918501f519f64ce805e83571bac0064093839a06ac2df8ccb001a024c33e878d16aa017c4ce8a5a8cfb332c00680fb96b6017c4ce8a60812706ac8df87190e3a1c3c665800d0e022c9c8dd85830b7e145428380fb0cfa174c3c6839f184e279c4f18a5b032a0e1c3a7805f1306032c17287e710c6210c47a8871068a0dac1b6877908f22e24193826b0d82024c341867f16ca50e462a91c90d5a429406f8c63081e299a33ed1bf0e321c748dd8701190627dc4f98c2d032a0e1c02f8a611202032c6348ccf0b9a4a2427a867d18b506ae28a87230e9a00340d581bd0f1a251456041bd958e2d6c0de8c2c8e9b1d343c6839f16aa2654560474d958e028c5ad47238b7e0f743a6881d0f1a2b046138135032a0e1c3a7839b21f21f9c3f58843225a0dac1eb82f70e46003240ec5bf158e04d461690f90fd644b41eb800d0dd646c45c8857f17a6316a3a6c70107a206741e691910ed215142ab85cd124a4e321d1c3a313050f1e09a83d706f7207456a41ab878e1d320a1c99507c6063c2df81ab0fd644b42b1837b07ce467a07dc4e9020201dc07d8757079a0674a33815f025e1c0455781430642011c545474d8e02469a34ac6ed0d291c8e38f816722791a568a7800c897f05cc0898118838f03dc0e3441b898612fc20d87228b2b465c18c430189f2479a093c6df0ac6174c2df850702f21bc43a688dd0ef243ec34a8301024e165256ac6b7195e017a537c3d327891f5631787d4933f41a41f290748da31c5c2e9929f02b631421ebc56307ad0f460ce83cd1ef10736926800d039a1b441e88ad503a61adc2be899f14822d646898c66948347ac2708d3f16b22726639842317b5267e0e68a5e933b063c85088191391067e2af819e8da300340e686d100be2d640c785bf21421fd43f489c914bd24d62e687510bee1db43b586bb265650fa491c75d0bee2ba2480c4f3019a333a368c1cd19020f4449181cd00be0e2c6588c7314be30ac06584ed032a333a049c14301250f4692681cd07a22b12210d32b21d50f4649a83d1084207345df8a410da229bc59b4421839a24d4210899f133a462a210c34708422622368c1cd070e2ee45f243d1839a0f4449a83d90ea2171c71187830a861c8439286d10db247ac03b84e1173e26745f28a3717fe4b340ca83870ece1abc852890117f12e7e5dc893487a30f4449a496d98120af459e43d187a21d740ce946712da462a59bcb37173e2d0249ac935039a2b1463d8395132a2d6263dd169126a07340068ac501462d6249ad0e9039a24d46224b958b7e46045ca80c2926b0f7449a4c459856003461e8ac4984b3c947bd85171f0930261e890ae980f166c3564bf38f0a1e0c2ab941a97070f6416c4b3da4460f442ab920e828b139c0a24b2f8c3e1fc2573cf6f07e23d9a54eca9d068a2a0218fc14b063d21865978b19026a218255bc6d900ee38fa3acc75924e129e609881a519be2a2a4edc23d1f490cae82a8fe706564182467d033207a0ca47ef44e5879600321eac18f0b7e06ac9e188ce839b47040e6857b07ba47b40ec865e839b47b40e68c4507aa29ec0068a0124e60e7436c87fd15750f5653c83d509c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc0f587e910720ccc09589e50a0e15842df87a7106206b4327805d024a04dc06342e1801a028c0db82e11711031e106805f101a031c3cb4387a49a050a093c0a316aa024c3c5812686f738640828f10824f15d409380a314b5049e0a0805f070e43a404980c1028e04ac2df837b024e0b94065838b0146309c0ca898b072e00321bdc2e507160dec00643878146320a1bdc19d09d20f343ab837f05820abc4674143814603040a143538d2e01640e6c64d041a4f4436341bd8e6a410a0dcd3471dbd052631180ad25be097a0a0c0930f1e2b04051c0930f16028a05cc5bf0b82317a051c0a3028206e492680b903660f7448c814914b2024c2b08507031e175451f800d070e1c4c850815b0fea1fdc3d387e9037a29549d8805e837b42b427c8a510862295a0dcca61028306e492680a3028206e405180b9031e06cc0a4809301820f7409581bd185a16fc2be839900be0b94065898307221fb439989190f920f54270885f024106e605c805f0d6e0b9400681b781260d240e64141870e30b2051c09301460d4c0a083cb270a2e420a0c0930146049e1a4800c8147028c48a891323162982051c0a30afa1d5c2e391eb0eda017c35b80cb26a63b22051c1270292030409580b91402298405184e4824f0f7405c81b303b20524060812b0eae063c2e38127139e449c38586fb22a6150c4978931158e0f143678abb170e2ac205cc39f0b8e02e40a081b9036e0504926814901820dec1c38195025616fc049800d06920e5c1c8805e86f7050405c81b9230a2cfa0dcc149018204ac1bd924d03721d4453d83d90f0624c4497842087230b94431437b86f643a459f437b829203040958b5d01260d54552898900190d561a48a9a82830f1c5308149018204ac2df85070172171c04983dd00be1adc17280cb185a06544c187e70fd61fb48968883158e04d41aa88cb17464604484817110c61bb40a68075072a05044fb89f306f62e4462d8213238e15e41c88681215a1ca48f58c75239231a42708595201a1d9a1e3d18516b502e63ab80b906db0f3c3c186d900ee4f048c540fd8dda476a05cc0b901fa2d6a05cc7570b8e175c1ee836d079e2d0c9e588170f0607642a185490e422ca405c819d12da318459e91eb0b660b24a338383214a017c252831314d50db61b68b5b14c207ec1bdcac7078e00321b6c149018204aa0dbd161143905260a3839f0a6229840db93cd0262024c0a4853118d217046938c2d21f21fb4441819506aa0e1c3ad85c30ae21c3487f840d00fe159433e939b18e905260a4870d2206316c0db809306aa4f340988a6100fe0dec0b841b781260f740db864b02920db20dbc093036a24bc0db864a8cfb0e7c62d464b8f162b1a094c04f0251181632686c88bf3196437044158c3e10522f3c4e727c1030e2df80c28ba300d451a45c9811a2bfa2c4c04f0f2515d63c7809281831cb40604567a782484229bc03d0bf1146e2b789cc89b702ac3f244cd99ae1da221ec4c717850e7e3c580928283273c5a64093812603040a0812a842f056c89990a08283051c26681411a4e085c8e284e10b86030428d870d279a340c098840d18ce485c3ee843d273631cc26d839e887b03045628347087914c638690ea8a37085c8e2870d243a340a0a0c141001910f65628bdf18b1108e1ec8976829347143868c050956340a0a0c093018204ac21e82170b8615c421183d30bce34fc03b81490e1a4f34681814109562c8c2d8947d141505260a489a0887b108c0fd80c1042e108c633843d0a3613341cf8c728a37030426dc38718550e7e06682170ae2170c2f384e1073d10f62b8895d07a6059c1c8843c899b030452f443d8b8615c438693cd225e05240a0860518ba16c45054423842e0f741edd1f1028e07621cfc70d24590db63868d03279a05242e38c05139e4a821a8c5d90e5210f2197c4090816331a10bc0c107ba503c04980c10256071e3a89156836f0f646b5416982d2085c19f40c18182071c2e18567036d071e0608b2b0182171c0e3809314b22d44006832f070e31b2197cd2b09c215ec6898c5f1a7e31ac2118bd0836f030447681c70e45030604981c7018206dc1a885cb028e1e348c8832e86a306dc5f380c0836f1c6c40191c11c4e0e5493980c116a206dc55f8b25099a1b6463540c181824a4463b40c192760f741b68c770b96051c0ee8b55267646441ed835101823dc21b6c80b2382300c55e834706da0e1c5fe8c2086db0f748e081dd1edd07361ce88348183030454e41c78126071c0e681b5073d014e407895500a61bfc0da85c706da34aa1cfc6ff0b8e34ac1cf83f383e646b21cfc80f12aa014c37f836d945a255437f85c911150736a2291ed230a2cac63e8a591a562afc611800d068e05540ca8387073607341f9885b10ba1fa48968d6522b2317c27e8c52839b1cbc52c41c7812607343c681c7028e31da0e3c93b18ee203c0a0814907ba078c26d915713c616c40e341cd81260e7c28d8147039a202c19741cd9016203c0988c2914ba2b0c0e6940718ae01fc2b6836d2522302a1b6c387032a0e5c1a38bcb0eb61f6c3ee912d0b12210c3f4885d06da069c1f9828117b1146e1ee91ed196a31e21cfc093236e51e463e4351901e255402986ff0b96200c3a0871d0e32278c3199289244d0cbe40781310aea16ec8d88c2d21f2) (ReplayFast.packedGroup 6 0x40cc39b90432562096c2418e1890630b6c8228b1112a22c1c00081ed0f122c4c3a887692312486431f915d0b36172c35692690b1640fc24a8eb48c971254249903f0c96410206ac0a701a90b6e68382da8e37173498642db85b61f9458887b9161a42b45d68b0314e60c04584871b03aa1fb650b887b15a10c0618085411a7d1ee63c48b130e47173490c406d820601a403643e9a8ca26ea16dca1705b62b74171805e85b7037c54387230002037c1f4824d160e2a1c13582db072a1ee41f88b0127c60f0c1e083b5001a2c4c5688af70e9e2a623dcc24d044234244e887b887d320c43f6883101be2a1c1f4935b04cd021e017808687d3037c54383e9142d20c6000936b1061018e031809902fa100242dc03719711f9658087e5162121568c4940e90973fdc7f685171e590fa61f4882490734af4a0748359baa38cc24a8e2c800f375408a80069063037c5438a170e462092416c07726191b860888ee31dc21b8474b4825904a37540838de0904b042c0888e4a903b044471a480390a644a43a385410cc5019e04e80a10b06019a3f6c6b115b91f963c7878b161a108458947cf849e0b5a3dcd06b20d23f9c78a90650d2210f2123c247045a3fc2034c06902051eb61158e248f53090c7f3479394b6297c3c48a608ecf045c7be475b8a821cfa2aacdc31b5e145c67742eb9c1a38d470082eb1052209488290f50aa91b260858dec8d631ac4718824320cd1ac612382451c49000635886c91f4a000470c823d20651b2635886c88e5f0a54845470f84563eda375c6eb1bea091c7e246eb847608e471846c980021b246fa82431f6d1b260008239046e389217dc9030472088c700400185f6000470c86b1937e1596a16833c80030bec00086eb0d62017c38786c91f861cbc9fb85651e011b2602f870f05f6000437586b1052a421439793f70aca1b22397c623137d1ac6358805e8e3710045738b008d6f0b1483a4001937e1bac24684ad000242447e4870f2102189c0f288090f5222844e386b7211a19b4359c73720d500064df82fb067a0004359942d1be91ace4df833d052a0cb6a168e32800326fc37584ad091a0cf40008fc71f821a4431286b311921ea4883882d135e3efc1628f0120120afc7c640018dd626fc256848d05f60cf438d87230e5e000478f832d1fe51cbe34c872f211641a431083ae8e5f189c39788cd21be079483e83af20c5000639788c9119a441c86f81e513463fb40008fce8e4724841f4cb0107d20fc416290608e3738cc71689810e5d1ade2c4908103ca200441386b705d51bae17d833d137e017c99080430d6337d414a8e3288fb19143268ff0875f191439b83f111c10cb683f9009223e079217dc723065a1ac42468fa5208a411c34883af08fa4114348833d05820bec7ef447da08e4104788810d08f91ac6358870f00bd1ac6196833d00be1ac47e38fc30d221c6c7c6843d05f63c02358c32d00be0a548428117142d11f636493f726bd0cb6391832d091a3e9482290470d22189c9eb88090f521ac21d7c62713a6250a196c723137e12b4246805f0e1e0cb41d78fc71f821a44312847d1f1a4f1c88b880c88fb1c6c19e43af80be26fc2568033052a1b2483f862d075e112e9978ff2875f042c02f833d057e212c1fc83e9141d0cb602f870f09c20cf41968fc7075b0b0434882fb1f190cb602f870f067a00cc14a8dbd1b7241fc31682c11fe64f1c375880d10ce104c222844b278e204442a80e500be26fc05882c505f6212c347847d0d860fa413d920306c222241d783ad02b60cb43d3474d85823fca397c62726911ca680888bf1002508a391c0df137d1c6e7db83f126b62c0238ac11702163c6a387d091052a3f2217dc64d058a4a6c17d884a8de319345dd929a8dd7017c19e86eb21224f1c40a88570be60b143bb884a8dd70a547e486e18d2215d2363c6c71f19036e8e480da8d933c4414a8f1e8d8f3f7c14a8ff28d6f0fc483540d5805e041406a4185830a3032352c62d0082089c02c844923563f3a186c62f03e201949ab82c1008643dc0d0830c81ab40243dc80d48d33019412a85ec8d030b343c3467da2ae49a2325c45f109118162778b028b2b264c52a4575a78e4f44302456d8c7614ca2b2c4c7161113960678b06894b2824532807f15b1120e50b8b0300fe29ca216c04324d510862e3921887ab01f458d439988f60e621cdc39b07aa261c626439b968e2d6c1cd8b3e87ab0e841d38c12878f186c2c8439f9ca239c428b8e78873b2d4c44640a380fe15b443b912d01450e662ea87cf0fea221c9304397800a3e021c8c4830d5650ec1be438b85263d221c3cec91f6e0a1c80740fb9f0203ec7a443339f6e0a8483442e19866103c61b421780ba032c0688a4483d73f247718287203d06de3b092c72776439a0d6d1010d7d030624a907c81471a9467d4093878207541fe405d8d6e15d41c3800d00ba028c02f81b705ca296a02ec57501462d5402e816b0146024c1ee80c114de16c42168b0482871ca44eb40c181261e3c02e816b014603041ee814307b207ac495800d13c6309c6b581ac83d7205c2ab83d116a906b661e812a8283078c7a8405d8aea0172093ce192082112481f405d8d6e0e1c02e40c786261da202ec12705c200341108141028e063c2ea80a301260304389834902b642841ce82170fea)) (q (ReplayFast.packedGroup 6 0x1641108aaf1e4207341568f16924b259c4928aaf821a0bcc54eca1700ba292a54dce2f12da0ac471a8691087a0abc6f04a999bea0a846ea4a6f8e3a2ef24d5d0451fbe410c8198f111117186c4d546fd9b0a360c44540fb81f61bf46838a6e951f1cdc2c84a6f80020174535cb7114132fac99e470f9a0e4af499e41cd8d221ddc0e646fd81f61bf47ef870f11d33fc41228fe68e1f1bf450480fb1fbe3f9c11b936b1f191bf607d870f0dfa1cf6117822b20cd1c3e504936b0e1d019e39d873d00cd1de63bc8fa480cf23a40334a0981f628243d44219843208bc1168e308f533f7c3d48e00941303ec3d6488b8ab23d9a3d6c88b045a1eb2445ce19046240ca387c0fb0ef21c3c7d24779844a088c819448585f61de47d2408780b2021a07dc0fb17d6222a114c3f51ea2515c7b740fb81f6121487282290b9a16762ce876c84531da407d87010c7e14cc872805f090a08a22d0ce971d9208c46ea422994ce4cf49a780d1141103ee242890d01f6017c48085a10b9a1db492882b10d520ab45b489430eee08a2516c4df0a0508a65c88a611626032c7428229044e08945168e248b43121448680fb055e0ac421a858e898716848f940fb8ed2121407d90e50986123c3808a6798ce318c3c48c6881f7017c24280fb1286243415882af16d225143bb8b91092227344e983930a9a131c26e8c7494bb4d1c64048d79e923d441128f6e81f7222c1fa8769090a03ec872863f062e130c24785330306235c55c40fb890a222c07d805e8b3b167491a488b8ed21c044454a5980ba29ca520cc69186e1e34631488b91161214a0787510eda166c2e585cd24d2290428086d9223a0ae48eb4a41891e2c1c02e8c3693cb0ab48eb4485890a268606f85cd24a2303a4c5cb7100ba2b724b8cc4700ba2c32445c88b092220e446f89038ed21c04a07488b919a237c25dc4bb1115237e93982bb1c4d233646684bb80ba2dc2242c1ff00be037c17a84850976010c31180d9124a02bca178971145a2a3c27b849113c912ee02f88ed05ea0f744b684bb0572255c4e688de8977017c4b688ed05ea0f744e684bb0576255c46fcae30e5a27443b8c059065208241adc811107e0d6a25dc05f12060bd2242c05f01be0bd43b880430c460364492942f12e250140cd848513162792242c7710086036406f848511be12ea3b8c05f12ce23b406f848d05ea25b402c8771021a1d7c49283f525260af44ab89d1139a013c19488f5041226848bc85d08ee3273451041ff8ee21da20c2c0df091a188c94981ff12da013c0c24a3596c6263a516c469285d2826684883504623a5a4f9ce0d1c660a3c6ea49ed9a9636641938d9293d72f546cc49e596fe28840758b1c93c335cc69d49d7808644824e9d45320c90a267988f2b05123cfa4e8d00f20d20a247db490392060b724e7c9e3136e1e344f949cd939a2fd47f349cd939a089ca2a8fb6939b37d41128e2492070fd43af46b3930223d44c3844d181a21b4462866f0ce619143594185930223b447a89870c9211340c244919206124483382251f8927267e48289203d26be7178dd5021237824d5c7370911269e7008e331c6a378471589a38d221ddc02d81cc934342447e386a51c6523d647a907e933b422c4cad01b051e3b7a4c9c99320fa113c7164993888e1124718498b89222602114ce8504523b7a4c3c61b0c423f1a4c0c93b211525b66fa8e3305123832248c4911205259e478908492bb25747e28df504923eda4aec95d047a08fc718495da0ce09047124957a02a3efc1449074892308cc1148fb6883310645b7448f891e42142488ee0921338c49ff8f1c83ff24240ff40fb87ea03ea4a2cf1f1c960a8478049439f7e41d41508ed8920324047f9493fa7be0acc564821e91db23b47f9493b9f8a0a2480d44878aa6121a484c909045208d46fa492b846608d471249259e3e242e78082891e1124267e28e31044e3fc2481cff11f1a08fc7f34491892241fa480ce9705423e32249ce9702123c12247d3970926123c76d48f59f820a2480b48f1a0320a247e148ed9f1a0a247eb48e5858e25da470d04320660fe411982cd1fbd2376324866c919f3c443f88fde905b0c9c1899030902f150c40b4779844e38621bdc37b1d691bf682186a3846640ca049c10d1e21000646480010ed220b446785c70eda1a8c04986fd0af625445f84093919e171c3b687510eae1d2c00086c115ee2c4c3f28b110e2228f4539809315a20e9c9538778919f1da438087e517d64d3a466d2b715ad232e4ab878d127d15660c0817d0ab120b63b487010726000432887691192429c46585c7273620b2465c39300021da4464934f0df62ada464c1ed03e20cf2446d2cd0ed1222e56f8ad70f1e2b6a444cadf26822b82003c7ed000d221e4438223045e3f12443cf8d04763fc2441c635221921c66df82831ac1218e9c183f88fdb045c0888edc8f7336ec14180308e2b1c54717810f1bc11b263648efc86ef3e347808fc519323f2a16dc3771925000616d904700021ee42e2830116121da43b6875116261ddc81e8701215a2c0c3f28b11175a0f043f68a728f73341c0008b110f722c32000cd070001217e3c69273162521764dd89f70f1a279a418c04726f9000616d80010fca2c444188b0d0b8e28f43b68a730ea61d5442e8add06ae40ca42ec95103da) (q (ReplayFast.packedGroup 6 0x3c40d40fb81f60adc06040fb81820ad419782530cae07bc41c839323921df4603876c8183341c2478ff3030a3f7c000805d01f608840608565150e26fc74b829b02823fc430d8fe712421cdc782910f1052209c3cc88a30ce619b422086ad138d05067f98fdf1d2e0a6c4df800100ba088412d8e0102220bc441388a30bf245fc24a86ad1fde117c7f640c1818219fc24781850002017407d940f0ea21da43b685cd0b9604ac9318fed05c2025c0a0467f830a03ec133867f01811ab6246849510923fb233fc48f030a503c3a8839311821ab4363805e8bf31ad42f786b889d33a7c3b6448f89d2061407d85f9137e2a1c00082210cfe096c490885f091e192e065805e891f03ec0c288c909d217e4325867f137e096c1fc87410c7e100448a87b9091e0f040ed8bbd0e3a1c6a3dcc0fb030a13a433f86c987f2100404b83c103b519fe274818501f6192c1fc85f9150e099c33c867f0d060b144df88c906f6245438d848f8a0a2954424848e8c9706142fc8a8709d2248432581850bf213a400080fb04421b2424687230fca1ee442f47e584421f92364c0010d92209442f8107019a3c7478a873718cd209681990431d6a1cdc0668c668f73041c0658f1d1e3e3c5432487370c36249a325c1850bf226fc54384e901f6096c1fc864b0e460b141bdc82506f51c8e39187928c972a1c4df86c9058a209432546c997d61e4a325d0451c323ad4788864b020a29522fccd070ac9164678f82831e111596274859101be1594364818501f6100437083f91192017c31192df135600943b485cd0eda0f043dc887105ae18fc37d875503b64f8c2fc86170cb615622b2c591030a03ec12d8564906b43b49e34591830a03ec13385910dc2037c2c8818501f618d446492df0292009416b86510e351b8605892de89d323b468380c1830a26fc000805d01f6503c3a8876d0b9a172c93486e104b613a40608c368dc306144df940f0ea21db42e685cb24d20004543805d186e123c41a800100ba30dc54e8501019a131475a86e105922092476cd0711d91ab63a8876d0b9a162c3b480010b36017446489bb259a1bec55b86ac91db503c3a8876d0b9a037a437d08b043641fa42fcedf1dc2392c9a3861b0fe11f96822903320862494788475f9dbe392c9a38b2e8183342439b908b01823b7a364c18504c203ea049c0932081164607d818504bd0a263648f66830b03ec1798289030a3fc43b48fe70e6e1c0427441aba03225ac76e418581f60bcc0c282af035513a63f2805d189506ae2748971153a0614158805f03563b8406587e510be2c020d5c0fb00be061415682b109d20a2411081ab0c36164412b88ec8b232a7407d8221134e0164496859103be2fcc58b41ab9e3a016c0d544e9830a0a2407d8221056202c486792df00860abc15689a700b2240484581aba11a0734839418581f60bcc3af80fb0512061484590691f021cdc15c81df20ea0f9c19481ab1895061607d8185121a095c144822100be13a402c888a8ebf03ec17980fb030a243412b8a9d0ebe3b8478f81051c651d7e07d8185121a095c14482210ebe0164274c05f133a21bc1e3418589d20a2405692df0309249e33688bf11461ae20c2c18500bd13a614480fb09d23c7c1798221203a422c32490dd101a219c49382571c66037c2468c0d20fe1edc842810d1539249e845805b1203261c49344e981f60bcc14480fb1202095c3af80591286095c3af80df009a036405780b3004a2d4c0f690671e3a36dc6da8a9d021a3dfc84181e303be12c42748a0b0b6600341938c9320b12406144890101f5250e30d89278442164406f8723162d2406493861b0442017c485890113a1249e4c0805e924b186c480c05b151d23b6493805f128a016c4c38a8e8ee31dc4764488b9baa0a3c706486f8e6e4d1c3b8c28f201d1d7e7188de111163892144c0fb0512096402f8901134223b2144c05f01f609643af890d05123b84834825d1c660abc12c8945020a0bcc12c890d05620ab45b4894307ce0ca43bb8a3127be293a3afc05f01f609741448e3304b23f1c019906904421d7c949804f20fe18b4a1087ff220e0af494d90908ebf03ec179828901f641a412e8e3304b208843b890910ebe0ab47c0907503be0f9c3bb8bf318991d7e06f8e8b01f60964492875f096221ba144c28900bd24b673781051df9189e3138edd020a3c6a313c113021a392a144c0fb0512096448682b10c4d249e7db82a11d91189e12c825d153201641108b69039a250c12c82ad12190a2607d825d04b20a24949804b0c4e0af4157825913a2088402c82b912ae07344934627855e25b2144c2890b1203ec12e82590442189c49682f30ee30ac44e880df1d160aec4ab83e70ee226ec49a8b16925b03ec110825904ba0a242c4862701be12c47458a9b0162433c90a802d00b20ab45578927039a24b478b49279f9241dc7a083e7065205bc493492d839a24b47df4aafa0d607348304a9b80b203ec12c82210ebe21bc1fa8957039a2722437c32f03be0b741ec940f0cf219fc98646279bea25b47168de10c4e0ac4020932f1c690a2607d825d04b2088454d8059155e4a4c027804b055e27444b388f5051211242e8886f0ff52abe07d822104b2097454d8aaf05622492557c0fb0442096412e8a9b124a01641108aaf210e07341569070955f) (ReplayFast.packedGroup 6 0xbcca07893501bd0d6e7fd904706a6386216ac3c305a90a26144835b05ae052421c44dd922a244c268c9ff16ca200a22ec793019e299a20ec69907610a2622e82b923ae117415c835b00be0bcc000940f0d3213440f586b30bf21ddc1448991083a128c62683e70aca13740ef85cd281e177408081bf00ee16cc3b189cf0d69137612e8ec91c4a3f9c7db883b201d1076280850502021a0c2b2841d03c10a262cd8c83051213d42768c5b251631ba268c35b05e6503c22e8001015a137425985010a0a504406e84d10d06013c54944dd88ba0d6c26e835b0c46099226ec4d705e6503c34c86b1000111762b988df06b6017c22e86b30ae60b7417980010b1e137403884a30b5a077c2e685dd038216cc3b187408d6b1aec35e90a522521d6c33146b38062210465c45ad8b9a128c341850309be15042a987430ec627a40e081de89bb0d6c179805f08ba15cc19780011322273c2cd80fb04ba1c14861874109ba200c63786bb09ce29022cdcec514b5163e02f845d0ac901c62c786ad0b3601c222ec00126a61172038c5ad00e1117622e835b0ae60bcc34c832f00021acc0f18a6f07611ace19786b18cf20ec222ec35b04423e0c7a88f5908ba3df234cc6f9099915ce16e835b00be0bcca0783d90ae61a62356c6bf0d3e163a34cc1df0ac91a465258a5f0f1e296a2b9c2f3281e0cbc00091890e421c941d8ce8b214a037a1adc35b0762288421c800100be037c21c84b30ae62e2427a8fb325162de233fcd391b0609f4018435b87620cf41ad867f0002188c16e862707ea037c2598f7c86b70d6c33fc33d00be07ac1d88a0912c215941fa85f90eee2e42335cfc51dbe0a1c80d45f99f7e40541438ed886b700049a9833d0762282439683dd0bf20fd43138e2f20e241947f7908725360ca41ad462797122bac5108fb309ea50145bc45f987f63d447ac8f7d1f060ae422ec697087a3bf21d8c33d08ba10e417d8273182e17b41d845658a5639ba22ec45d0921153698a876a88bb0cf422e89cd24e61cb41ee88d707ea13a40c0877719061ddc530879111f6227c2f984c509da417c4e9445d8922000419e845d257a2734942868b00be386c0f5899125161e4c2428c830eee235c1fa84e9a0c23fac1128fbe890b13b49a68c7488d74bbc562445d867a273431182dd07ea235a1d8c2d705aa0f0460b80ad1292040c235845d2516507219ec33d119a49cc25d433d85ea0cd682587791fbd09ce4438fdf04e6410a17dc48505f63f7a185c85323d10a262798a4081b718bc2a680da83033fd47e4822520d5036e5178469018f128c51640c18cd63a5a000c0c1018e036c543935b018e00040c087510eda036c4df85cd0ed218fc02e80c103de26ec5258c37019a39bc21181de847b003ca064181818e030406d8a8726b6240a06dc0c70182036c2b280c701820604000805d0ed218fc4dd80db0cba07bc38d80de8303036c06383b10181036e0c0823d01b60f0c95540db847a03040c08215018e4d6c19e824f049a10041fc83c10596076c06d8741177a160c2ab8317030d036e19781810182093402680c703de1e4c3b4863f01b61c6c8e480b314ce163c27487151b3d08f60608181018e000402e8a4b047a0afc165833d049a0a240ef8b831205060618580c10bf20602185c181018e000402e89bb1a0e03040f7940f26561da20ffc6b1208640cc1248e18830307fc0c080c7067a4d6c06041858dd63e9470c824120850606063800100ba26ec5b8833d016203040f7818512ba3d1c53e8065008645540be8d5303be00ac0c0851302ca1b9c185833510a221520c2c0c7000201744dd80c10cae07bc0c280de8bf3031c2b2c2cd07f1125616583f8891f38647889033207e410c39b886a87630b0c19e40938e2a024c70c42f1849e11a40239120818f030415580c6853724b46f640fb8c4e26ba063c0c1056e0bc480e90910d2e0a6c02f80fb018224348458ee101520acc9a883ab11a61b7413a80c706c90a6e06080fb121a0adc14d42f181820adc17880c101f62434125805f133a0ec444582f507ba017c6838a6b04921dc21d8c1ef19fe14cc2fe85ff11190bc607d890d01820a6e0f786570c6a0ad419787bb13324724603877c81f7030415b80df091a017c07d901d0182424414d822104a6092c128908b13a238cc32289870e6e1acc33687b7009e22f48429293113e42ac78f429b83fe03040f78141056a0cbc49f80fb21220acc83a87771f8e0a6c8458b91047f08fc834429b81820ad40f7832f01be195c0c2419b80ce07e20c2c5cd133103ee06082b7018203ec12581fe81f7030407d82f103de017c06f89c9030a25b46a7806504a2275c311928b065e242c159819b127e0a6a0c2c05f1276017c4e4869101be123415982b512ae06141d587b711aa23d44348c0c85e3030415b82f086c3475ca0742f181820acc11ed1d7120503ee06081ef056a094c65480fb056e0cbc11e8d4f00ca275c34c89df033624fc85a805f1216272414dc94712ad08f602f80fb19520304129896d0e1e32a44e4869113c20ad448583dd04a6037c2468185056616244ab88f50eee189414d89d1006a195c11e8d391f2e02ac040841310ca43d4427889f04ea17cc1b08369098a03ac7d8850307620cd4232832300dd0a6e391924514c106164e4890b11e24fdc086935e8283)))) (q (q (ReplayFast.packedGroup 6 0xe4c31b92f31466031c398872a81b73c440849040817b07144f280218002071415282930d420dc400081c506560a9414980210d4207c419780bd000218ec48385cd0302036c3c9837b008e0fe41bb83c119a90dde1bd822100be025c0a3842b269e032c114432b854a00841308021054a09cc010933d000207140f886a112e602f2149c0210002071435081f1281e217405e40c79466186431b872b018e233c149837685b73ad40878edc854b00848dd82db054a1e4c1798001038a241c2e680db0ada0f7402f802114d615cc5d542db854a0bcc15281c500020abc19780210d4207c405e83dd092229aa152c1c500020abc19780210d4207c4a0780bd8e0a02f2114ce970ebe3b6a0bec0191731031e74b8c991c9502f64018740804300040e286a103e218bc01080bd018e17340be818107f250ec01282290d321342114c1c50002008405e80c70b9a05f41fc936b04521e4a0c0c6a117b905f631786a1281e0fa433c8205232225a206dd0f710664644a26940e818f07140008907004102f60e280010042017c9b581f50c5e1a8413586af05be09646548211054a081487288230b9a004415688b3093e1d5c8c88d270ed6503c99e808d06260ecc2d083910f26032c3d2800d09c20cac74d834d161d008600081c5018e117406d942d0c5e1a8402f86bf195a13742e683f928760eec01080bd017616cc3b182db0635036e0e280c708ba0004157832f285a18bc350821104ba07c406d82ad03021a6430b86770142160c89d83fb128205f43d285a7098506060e28001018e097415682af0d42084406d93f7267a1e4c27489d3030212143bb8c82820f04540838f1a88bb503c06380010c5e07141f486790cee1c7432a845d20961bf4050445da81e00040e2862f07d219e417a44599b8236cca1a8cda818f031c12f81c5018e0bec22e845889bb34e46c18293197111760008a39144224841bd4459818e0bec12f88cc87d31a840f886bf0d3221748524371816e2fba063c371000218bc0e286a103e20abc108832f0d32185c5b286770caa031c00081c5055e4fdc4e682ad0c4e28846d890871e3641c407d877721ee12a45c08d1916650dc61b882fb04be4cf21b8d40f05e6273499e428985120dc482087ed1c5d0dc608981151c310a2675a87ed1ba908a635085a5287602dc1bd41c5838a46ec144936b04510bf6718823120cd0b5603e8e18845308a416a82fd05e6099a17ec2d5038a19e4341828904b208a411083dd000218ec02f869905fa0dc428285030d76131426e92db0aea163a1b8c63b03da135c003913b214a294435a9269024d0bf6026845d065e0ec216ac1c523760b5400082890452071431d820500a2100438083f9164e0f0454581da85ab000414488330452071431d81ed040a4394380801700a22554593808d1516155416a8701120a1a6417e85430e3e510465e83b526290bf63808b27144646bc22c85412822140c25184df02020ae448742d58e0209c441e87d10afe1e8c2a991ae848f02b490d42198432091c7ef4229838a46ec11482d7038a49cc000828926d61a6416a86830cf20bf40f6859b10ba001c852850485fb013422e42d58452071493986b1119909c62e683710f4908a60e2828905ea09648dd41c58452071416a81c50ee60bf41448271008e08a4000863b03da0b5c8eb875123124de4390872508ba017c102822107b213b41f48691126a0b9461b81df019e39ba276cfdf1ff6411c819869709da0034416904888bb07b405680dd0966135c85241c5851208a413882fd281e0b5c1ad80e508ba10041fc81c50f2601d402f858509c2076c9a78147019604ac76f896314b9161602f879303b64d3c04b814701961bcc76f8edb1dba4d1c2238c5888bb0a24114827105fa503c16b835b008e4cf4935840102fe1a8c9a7435b808e4a4a17ec27126d60a22175c85b1b0509c611482eb05aa09c411482eb0ee60d6c123828905ae1c3c348858508ba044470682fd1c610d6e7ef8ffb208e386410c835285d709c4114835b05d6091e10c824686b73f7c10c82eb84ce4cf2138c2eb0d8e09c2175c5ad04e21dcc375822104520d6c348858502223834712828107e20baa2d6c2710512000406f85ad0966135a2d6c63b03da46242d680de84e31baca0793e304e1117640e8ee284e309c414482290f261bac16b870f000e0884000845d0d76017c2bac5dd001a07b474b8ec90aea0c9c2628ec300ee140c18984cd25611176a0783dd0f2614042628575022211741754271851208a437582d70e1e08847ef8ffb208e386475a80a904e21c562b987928e1f013494946eb84524af4a0783dd0d6229aa123c2471c011b1e11482d485fb02a414082fc8d73396476d85171dc91ad61778829220a322c1408c8e8d631eb43d446a38d461ab639e88e88d473f7c3518f348bbb0a040888e0c8aeb3b8c74b8ea31baa1a5c2ba458f9fbe3fec8238e190d2e1bc2003c0071c323ad408990408b0b3b8c74b8ea306a637521adc35b1fbd13b67ef9047208619342c280e284530a24276822905e6163a2d6c6bb22b9163e000856d0c7607b4a0791d723120ae43908725065e429435680fb0d2108a627680010512017c2b6863b03da081417a8017141208a415c93250f2616842b9c0cb269d08a611482dc89db0a24026929300020a2441981ed065e) (ReplayFast.packedGroup 6 0x8eca07869101260dec25985010db201c211dc18100ce00045f5879301260dec259886300e108a66db8d85047634ea0fcc37b106606120c0c067237502f69ad843880df059c0ed406780420004114865704de18bc344857f00ce46c49ab40678042019c15b865704520004317868903de0cbc1378699214a01c485a823d00be0aac06f80fb1322165452d4067800208a4010865704de18bc34481ef00de060419787590b3602f41f48093216a0194186804326ae455422c82d9066e07e4033904b1b05060632b826f0c5e1a6c0a7885d05a501be00082290042195c137862f0d1207bc96d800b25464d5c007801f03021e8c74f91c900de0dc43b541818042000411492db254601bc259859680df01bc9ab865704de0dec0c0406fa546007c32b826f0c5e1a242bf81ef0d36109c7ec912900dd08a619e802104aa094c000822907861a4420a837a87870cbc010825504a60004317865703de1a0c3ac859b07ce0dea114c33d0042095412980010c5e195c0f7869b029e2174a07859b04520c2c04985cd28210cf6010825307f20b3415f83c307820cf212dc25b1c310cf60108253049e10e4200825500020cf43c9841581260fa6259807087cf024c1c8c4b30a090cf61978021000218bc32b81ef06560c9635d80de85db176c0108beb0ea225d4176820f27be49cc8c484bb1072150c0c280650dcd0bb63a88beb0042000434d82cd029e389c3c0839309761c9c39c818485b7313402e8b1285a707bc32b86890afe08a211ec57f0ada081487291b104790606382832f03de195c344857f04521a848d8843900be0814872800f008e4a8c0ff818084e73c241438f0084c30b6c6ea425b9c1a09f46fa4181891e060412d82610e6e0fc43df861f0ce619b422686451c69096e12d8eda84c341ac76482ed201d096e84082ed202d086601a8414829f19740f786d90d01041e1708c4081ff093c8dd40c790a61d0205ec0bd08d20dea010c0c704b60bd40104099829e252a010c0c704b6008441c84bb04e603fc000402180021c1400080210132333492b40ff908e0862063c021020e0af400080210132041c07f8261018e1d4436a82bb0f020a9639083b084c312cc19e41499896017458840ff820e02643a8825b0042000436c86d511be0af415882bb0d221e0407f805f0e4e1c842fc81491322124c1c383e706524fc45f6414980ee140485281f3141a0e1c1928996820f026401086d5020e052413085cd020e02642ed87510002017c010869b04b60e4435e83e90cfe426425c82d3079e0f6415243e98db201dc0f888e484c30004010869b04b602643a8839104c2008487e8000872307b446885cd0ed64b343808936867b1b64280410784b6026401080010db21b5419e86910722140408380bd05a203fa1c8c6d50db21a6c35e839101fe1e1c0f8843887231b6403b82c7087207b449a437795560d3c5f6433d804202640008e27058e10e40f6863b0d322ada152cb530345096e5f58098820f10e416480bc81ff1a6c0f6863b0f0d036e3c68b12813303fc06d80990042041c152840107f20b441e082c7087246ec0f680010e0a1a6c328825b06f62454195c61722521be48d981da854b036c8dd80010042026406d80ff020e0a9419584b3145d0cae000802101b603fc08383f905a2031c328841c854b0fe4168869b10c6097c8fa88d10d3212cc0638b648453214c5be41078042000404c80db23761a6c34c82a50c2a036c34c80010132008434d89cf16c903fe01082bd01b6026401082f301fe08a402f859b05760ac4000869b0e0a1d0492b8765020e0cf40f6856d065603ec36b8502867b0004382869b0bf20e1c1f3925b1322140c36b89cf0657217418542298132036c34c80210576000412c90fd0b9a08a2152c85d16c908a63809191146903fe06d802123761a64000865121fa12cc06383b081b708a406d80ff281d08a606d82a50f2602f40008021067a18ec92b84ab00be026419582210e2a08a2152d40f01b60264152833d07f20f041da93e30802000431d81ed00421a6c92b84b3018e0ddc36b90a5259a13321bbc00d0db6182432d865903b62d4c18789ed0ab235346cd83271b290cf619580db04c2026219ac33d15190cae15280db281e026400080210ca21b249a542a581b60264010800104ce0fac34d86510db64d2c85b925681b7503c179809981320cac06d80ff854a0082060d0831c5e113483d40998656036c0608021066a46ec00088330c7607b434d86510db603fc269859b0512011c04c91bf10ba44a219ac33511990dc637f8550867b4c5c2d9432b818246ec00080210d36194436d9097216e43f2083c57f280a041c3a342db9c1a0a1c6fa42939d2e3b7c6ea821b1db5036e06080db2375041e38e86da81b70004010869b0c5e194484b86db280a495a060c0010042351c99e80c10526503a060d33d1a8e1e4c15e80db092215b45d581071256030478241079c62041478e40db9066124205ec0bd020e036a152c2d107f10a4e35688e0838b51448074181a0360a0476f414f80ba26c2063c4090816053a05ec2db1c95008600081c50d42008405e80c7205a0f0c67240c78042083c2ed81c50002031c8eb89070b9a1d441e78a8c818f00840e291d7058a008405e8001038a0cf4110832f0d4207c48c487210e4a457402f90a507d6)) (q (ReplayFast.packedGroup 6 0x1ff460e8be3239a056c3fa88fd0cea13cc1d18c1b0ea217342fb921910fa1dac35d86fb22ba1b3c8c443b187622d6a1c6c39107190f9e8d98741072644a21c6c3e7031e0fa466591bf0e3246ec20a89790262154c380853b1a0e0b64046855d0bbe0e3402f92ab0d06032c18688b910b213848d2441599961c048df8719131e2c9c9b58a8a87d3057c2ef81db0e0246ec6838401114a0e4c1798699197a0e321f0c18f0aba054484f83e116490f9e0af85df066e2cfa1f0c1350fea1fdc3f4912d097d0f5e457912d115a1fa445590d9031e04d40a891f928da04621e6c5cd279d0ec63c48b5885b30ec416c85df07721e4a1d8c2d907231c048dd8d07232211441da8390874707cc0f683d6868b51d4862837285b328fc167c5df066d067634c8cbc82bf0f9c658811f8746047c02e8c4c823f06740a383a30bbe0ec43b9819d023e0f843c4805d1886057c16c92f90262499c20c83cd182a15742798bb305c60d1416743b187c2047c27982d9033a057c1d185df00ba310474d88b723761f3400092f90d06412c53c42d987460f8408f805d05b249944568675019a12341d88c40823f0f9c1d1805d0f12312c3b983a30bbe047c52043e7879a0e8c02e8c1287c31dcc1d18ec487a31c041f943cd8746177c1e1d3dd00010ec661982e106e628a445843ab8b7613d429488a887470f040ce81d107f50e364c7863b12090c6e38087530eaa263c5b282032255067618d85df071a0674658940e833b0c6c0ce83cd0bbe0f442ab85450e02464439f8769072317341c9938c871b017418d8bb307060e2460943838bbe000219bc30d00bd0c6e64685df0636000419b83250712017a19bc5df06360f049558ae307060cdc2dd805d25a2349c006802102aa1b4c1a58135172e4aec53343838bbe0c6c3c94377a7a60dda114c4e304510dc630d9010845f08bc64c419b811a066a1b5c24d10610d86789841a846b08d464d433d91ce49a2080c22f0fe103de080807701ed0cde18d846a86574b1c24f876086370f0438091bb25aa4aac1fc839306361a6448f4325985a1e24615431b876e06743ab837f023e1c1a186c38900010c2e006924b1895036e02e80da85db253402e89b285cf296455642d98aba30ba169d0f302e90b3e2dc80cf13510b360aa871312650b2e2738b088453103c2de8228854b0f3c98d42699306206494f425b85ce1f9a11ec80d201108ee0b5807d094906be86081ae845310c446c4215832e2bc20ddc8db0eee06ea0b9c563026a05ca0f7c0cb0745066e5a2805d159d060650d805d140d053e521805d142103fe0758b3081f72ab41a7800c818f063c59d40bd962a2be41d38ad2813f17fc9884083879e0e0a033c10f022a3722031c1131c91008609585c88017002c03e80811565002e529808314050006010800b056a0004010800b00ce0b3c16082cb092a018c21c8361085a07bc60f80432146027c0b1819b10a1027e21689d92779018e0338001008e0084005849500d602f48dd809f2362321a000c02101f6019c00080c71066018c00582cf27be2334160805f2096096c4ed8bc081f7000403380c71066008400582cb00c601ac0f793bd254617f4305818512ee2332063c02100160b041678439018e08749ef800100c6019ca0788cd0c7607fc344857f2361031e000800b00420b0421c863b03de0b2c03393bd0c1625dc03592a300c6019c0ff88cc8183264c060407180ba2c0a033c00b004207bc00082c1059e0b2c10a806704aa093421c83f92146010c60f8361248a1d0442e86f90ec61d94852841e80cf002c01082cf0596018c1b0802100160b2c167924500c60b04000806704d210e434183910b36135c03883e124b638bc3b3904080e3002c01082c1087200043828215059601c430683b080e308540f7830b10a644a4195859f164e46cc7bc406781fe0082031c021092a002e0108063056e07bc0338251065e019449f800b0302503a033c00100c6019c0058021056e0cbc15991d705ea503c10a841c80cf002c0108063056e0acc033800123ae503c2cd80fb05ea0adc19781ef042a031c35d80708017008403182b7065e0acc03382f3029e08a401089d71a9e160400081ef01be12dc259846d0cc2002c85291710dca1332114c02100c60adc0f782f3065e053c032893f000215b402f82ab0566019c33585f903d61ddc1c38737237632120fcc6970755053e03182f300ce00040a7883303f2257450441f98002018c179814f1066019c4ae814f00c60bcc01082b7065e019c0f780010c4e037c35e86bb096e12cc89484711c5e2ef4572414f97d6018c02f82f300ce46ec5048793121215cc6ea82491d91018e0338001029e07e4419818100c612ec05e818483f30604031869106f6053c05ec001281e211c176406387ba053c0c08067004200045f58a6b0f2607e403280bd1066010c8aa82292242018c2c0823b25b61b9a11dc38d1b0502f6010800100ce053c1ee818117d629ac3c981f9017a211c000414f804208ec12682150302000411e940f059a10e40a7832f054a46220a7d40f0d36053c49b860107610b3616182bf23ad08f6010823b049a0854109818100ce07bc0008beb07f20e5416682bf076a0f041978439001a017c5cd8bc10e6e32145ac8c2b0e9e065c92e87f5108a0dac17b831b064a4b3211dc1810002) (q (ReplayFast.packedGroup 6 0x101409a8563175e3cf41378f3a892b133414584950712032c51f4495892a285c56e810507fa384a266c4cd0a9a29cc50b8add04760ff46ee454d871204d455244cd9cba394c6e5821b1cc101be1ba87690c760d043a9816d03da134c02f90e5106608140288011093e2dec046839f07ea050c0b1806e86831da431d890506ea017c8728833040a0144008849f16f602341cf819d07ea007486b800106820efc266816c8683017c9a78389184d06761fa91bb068206721bad0e50ed218ec102805116f620cc02f8757011a0dd41cf83f50a990dd63b4863b120a0dd415692fb2719156683487352115123e3ab944b25d90e7e612839f05163d6c79185171ec506f65c981bd1b5a1ae41408f310a2e405a10fc68b043e4abc242d0ad0d7d06f6242848f15d901de03b9007051a4ff40de9032803f1d5c00f42fd85fa212a2a9c6d709ed14be54080a5101e071c542452b84624a6a265d0851f860a5482044a5826204d4265808c802f005c2524303802e0c0a1f4c01707d10ec600b83b0879b005c1e643e7802e0f9a18dc017063514a600b89228847005c2114527802e24d2183c017060d143e00b89fe8a17005c4bb44f7802e4b32276c01715d113a600b944889cb005c92f44e3802e2d5a0d0c0170341135e00b944289a7005c8e444d1802e4572261c017118d12fe00b90a48937005c30b402b802e00aa205c27f1ed101de8278077207110269a7830d043d101e2038fc50e5e410a203c40705220a7c82744079fa60a647d543fd84423b0458843b7853e0a8c741433584964dc2197cfa1053a3aba176c5051ce509be22687d283b714bc06584e48387220c8a6826f0d160b7432994050206070ca1941d3a0063aac14b901a810707c40f9808283a307c40f684388397005c0f892dc836b0a747ce4197802e177c38091bb1a0e0fcc317913b014a065a06dc94f0e02037406d819780020e4400b8701099a253c06e8b0d077e017c3b4870522762c2c3578741131e05b44ff868304b21aec3508b03273e2c1c20784ef28ea34cc1a288ad026221fc242849a82db263c48294590409036e4a7870101ba2c3406d8b0081bb005c3b487050b8e15eca20402995a205440cb85d516122f3c23d87f517d62c4c3a7893d28e22c2a00bc02913de03740da801681bb005c014893713ce1e242e5887d13ed01de39a9052804b171c9cd401f876e2c7a00bc01f1396005c012895100ba26ec05289e701b2072a00fc48d02da01dc2038017004a007c4f389dd0b8e4e6c4e1840f12a201744dd805f147a0374068891501362cd4498416d8052177c26b8936805312fc00b802501b2102c307850f0052180c00f816d03a64dec0e88d190d7e130a0e8c603002e007c014802503a607449bd41d382da0f0400b860311fe183c301816d03a6005c03b86bf11e6143c2058d19004a036402f860b065e0caa0e9c017004a036430181d282db005c01280d90c060bb40b681d3950e0bcc0e9416d802e009406c816d00ee101c205860f0c16180c35f81cb0f4a076c27b8401065f0bcc26842ed802e009406c816d00ee1764205860f0a1e00a4301801f28764dec197840905da1afc3ab85cd07fa072c19a4409803e00a4012801726f6180c0e842ed802e009406c84c283a7081426141d1a89a08120b6c4bf02da01dc205840907f6100415c884c82db05b448e81d303a20bb40af88ca82db134c0b681d700be138c4a6830d1349138e203895509af02944a844d38c1e180c683946f232105b60b681de8987017c486832f0ec105b626181cb02d9134634491ba839701dc203840b0395130e00b802501b112fe4a8805d137512f625988ee897716bc2cf84fd097910b62af8155026a01fc5d74303a70a0eec2b885c3060638e4216900b063209dc8ba41c585320a0c0e2423384662372252c3b50acd11ae4db805d129d06de17a81b6877f11ac1df85df094a0294665934e894b051c23544959e16261405e4493851a3bfa248c4911c8a0a8c7814491853e0a74727448f84fe395428b8ea6890b0a5c1458f2f0a2e3ffa235c3bf0bbe0eec1a083fb269e057c0ed446985c6285a22ece6b1cde0a4473244598ec2433c285442da1ca149a20ec52b15e61592197c2b1055e0cba16cc2d925d1056e0ad91cd069a44ca1c6c5bf080a378c1c6813528c61f7a1abc3571c51106e4bd873112b110668198737208510562e391e5246e13fa202c793147a28021f4c5a90b4647cc8e443b1947a2e9ca24417782aa05da1d5c091243d0e8e56081d116a90e361ab834b146d0b660a887f7225a05ca167c3b116a9087e1928c26826f2bec57a8af8826711ac56040e98ac61472073c07d023502961c682d9011a1574283815f0bbe173c16783b90762063c1da83b32556003499e815b07461e248ce834d13e227d41f484c5014a299c2799265173a1b4c85d88ab115e04c409b813308d603a4073889b10ee1e5c45a840518b6190c323864f02c2087c9998fe8814b0b6416783b902be0e341d883b3001a056c1d1878907d227dc2ef83b525564cf405285cd224a494402f86fb214a0eac36b928b18b50fa60af8a2b12fe31d21d1c15f071a0b3c1dc83b1076600340ad83b505b202342ae85df190a0ea43fe88fd18e613cc27a8a6718b250141fc42cf871a0b64046855d02be16ec1678325167e0efc00e818f072a) (ReplayFast.packedGroup 6 0x3b2c72d816f1bad050676c8eb717920a644838eea826725c409983ff002e25c40a0801f055e4c02099c017036625c402f812118c62c34068813319060e8c0a0801f25a2050c006870719020ac41a787771da9050e4b8801703660e8c02f812118c62c34068801f25a200341c88c81069e3acc764882f0522241c74140178266320c4b88b55002e0e9c1d4815b184d005e00b813112e2017c586812118c603440a18ed90712309c5aa818f0b8204cc64181a90fce436494f815b8766003200bc97100be2c340908c6301a2050c76c8389184e1d5c1848e5b20f231dc09a8ac102b6002c93482011dce207c0b0801682b73b647438321053e0a143858eeb21ce3a920a1c12101bd04ce4b883b902810486090897107f22c3419b83b5184d048602f81210266309a0a0cc2700be04ce1868b0c82432c344b883b9190617348c88c810e221d5c16f805f13c604cc3bd814714b62d5404680cb031e141c2b085bf0766003484d86d10fea1fe41d487e90cea1f240d485f724a2449409886bb0dda1bec24d8519081a048462a814100162e2418c82f702b5050633d93ea824311142218120826725c42e6919119022b040998b55026f349c89283b3011a1bb4292800c82672b042e6897123223204968800d069e349c8928939011904760a080d9034202c41bf40bd806202f413f827d1a7102f66c182851a61007600e806f837a0a5c13f8dce803b007414b828b03ad007664a827f03fd002e037863f26e24da418b8143003a04cc00583f51cda37340b78e50801702f4005806f0e020c4c08e4133817a002c037870106260474037863f02860fd43809369062e060c05e8beb026502f600e814300de18fc9b893690e02171c05e83f51cda373491b868b1cea092409b40bd8b8e28f405e801d001601bc0a18a230e1a023431f8205002600449b8936906260c5c376805f07f60de40ea81a302da29cc1c48aa482db05b46e98dcf1b960d9c09a8af682db017c0ff828d043e42b40d6813502d906b67318ca50359087e10f8389147e2c841ea421f8476285a0ffcea102de39520cec9fb14fe020455140bd803a002c0a1806f0c7e4dc49b48313062e00047378ea31d863b2472c8dd5147a0fd40b783791db20da4552401d8016050c037863f26d21c0402f80bd0002171c00e83f5246e3dbc34584a1165a04de39b8b8e803b28f4037870d011a18fc9b4870106261bb402f801d06f209bc09b80cb147e328c202413786f22bdc50b8a7300fa1d1205ec00b028601bc189831700be0a2c05e83890196069479183f506f228fa05ec0bd026e28f4539816d95ba01f450b40bd826e017c14582a30016050c037863f26d21c0418983171bd6382c6f28e091c2a0fd40ea81a5003a383c1bc80bd06c61cdc10f8e12826f017c145800b028601bc31f93690e020c4c18b816d1bd6379470483f5034a0074707837906c604da0b6c05f0516002c0a1806f0e020c4c18b819d02da1f14791419d80be0a2c005806f0c7e4da43808317033a060c7918f57034a29d45388a65069a0efc534419d8016050c0378701062605b61fa811d803a0de40b6400ba1ca01bc31f9371040a004408e85c703fe1c34380831324a20ed41be81430d421afc3d284e1091e063425d86af077203241d98a3d04d60b7c04681f500be002c1538821104643643f782e90f9606741388adf14e62bbc50b8563171509c608c8a8314062aa4559419d833a04645418a7b14022a7c554909b156906765398add142e2b2c6ae400b823a171c51e806f0e1a023431f820500224dc49b4870106261bb4872805f0766032492886a10d7e123c10e84bb001609bc138819d14e60ff41ab427184e22bbc53a83fd069638a2138c0cb14c6287c5018a3707520b62137cadd01962882005c06f0e1a023438086ed15ca002c0ce8a1700fa29ca0cec05f01960e3208ec06f0e0209bc1dc811d0e2a017a08ec06f062e09bc1d983b9028618fc15882ab040a00449b893690e1a1c0418990e503ea06741fa811d0d950676037863f26e24da418b81831cda37347288e670462067208ec75726060ee413582df00be1abc35082af054e0ed435f848f1042208c1be890f0f260b3c9a787a5031a43643e5926d014a138408e84df01d62fec84d8c7084df01bc3808beb02d907fe24f8bf683af3fe40b78f2e83873af41459002837b06f46e8419d80de1c340468701062e222409a852e82874afc200806f0e02050c64681d502d9050e02f806f0c7e4dc41028011257e050c24f840107f21c3404693690e020c5c3768beb077605b40eb819d038608740ff8a8310ea328c58c421d8d1642b470d41c395ba285c539846905a9067602f816d0802075c0ce8add142e29cc234807d192a06f61458e06833b017c1c485bf154a21d4430416d8812017a0a1d2bf07f201bc31f820500224dc49b487010e1a017c543827b0d522fac15f92af0eda266c2e38889000202945b6406fa1ca017c3b4863b10660814482801100a22dec03783f9011a06f41b7849e80df017c8728769106618ec102805100220dd424f8b7b011a0e7c03781d507ea00740eb83410ea605b40f684d30b5224140ce8a23001e4da441e848d04e213f410e8143038613e40a68103092a36a413780bd1d820bf456e426f8ed218ec102805121ca212c41986b900be032c2df8a3f032a))))) (q (q (q (ReplayFast.packedGroup 6 0xfa403f8579186503960ca8c130eae1dac37680f911321eac0fd830a81872c048968893061603e43768c9d27ba304a051c515073901f6580918505ce04d40a48515028100960129185155900962bd8b0100a616fc28382db0ba6158c09a80a3186642b461b80251876139c23d807d0d060f24006871702aa039489688930f4e05cc91880c281cb03343f588810fe612740ca86af1826171c928407d89ce2c0409a85bf131601f407287c720964cda072c563225a224c0bb86950a39028e09a857b0b7e11040728c3b1a7e30dc17080cd033e13c4051859311021262072c07f026a158c28384eb08620394006871f0e861bb407c88950d1a39044c640e58ba61c5c0aa912319f5014e23580a100a6170c8b082e7238a143458082db029203ac61b84fd09f230cc61d807f01ca161c23c8d19182625f43f58877225a046a072c5c322c2471427082e709fa30cc27c8c3b01ea01fc07d811b10e622140c480e507a603f208dc4310ade4714270898d08a61cdc2068be081fb059c0e785b122ad03ee0b3843116021f6c3f08843110a1a340c484c922b6039436087770eea262c1e991730426073c60982dd031a4f749ca40f5886201fc2b789b9136a003407d920502b2055416687db0fc216342848837110a1a34264915b131a1ddc36286c30cce502c44e823c81d703ac2e1916105ce05248e284e10ae21434580846b0bae03d461984b50e1a455c0988d0309a6103407e9217001a1f740ba40fd82ce464a07ac48d01d6110438688ea81d73a043848d0281cf007c54e40c988d613a2050cb0b00ba310203dc38515ed00a636680fd08a1007e00b805f005202840ed80df147a039c00f8e6f03aa01ec4b2947109d202340a18b5880f7171c00f8029014228f4073807b00be076ca38808d076203ac0a18b771909007e01480a1147a039c03d805f03b651c404683b10b8e017c1c480eb02b6007c00681d50192055491b8c2b1832306c1a78e3a81d72c845d286ed0e664494615401f8b8e017c1c4815b167e003489286ed003d01ee02f891314c201ec1c48a3f09d2171c0648133143901eea38805f03b6295406f80eb0b8e244c04681351cb245142748edb0266103c50e807b14a103ae2e3805f0ed249443768a3f032a51c40468135035e03e2073c0a101be017c0ed8029158e280455c80f5011a171c0738a7b03aa032491b8aa515624b141c4879481cf2ae402f80e7157600949628ab109e203ac20790d91db64a7c1c4800d07662a9207acab90b822804497805f0b8647c48e281d509c229ec0738abb27362ac407590d9253e00349f18a8305c602040f78303154903ae02f87c30fce14e41a18a83289a2a92073c5e7028a271407587c30532460a050c029175a42b407380f5158e28045588ac50ad602842b891c51a7e37bc2708abb14f6063c29a81bb001a21cc9f1915b1505028602f8029175a03d450080e7158a2b1c388892f215a171409585bf01421cdc08d8ac5026e048453d413794022ac427585bf0ad6017c5638711031e14d40dd86f7001a21cc3f3845507664f8c4c1819c81432eb40738029025603d456290ad156215ac5638711140204dc69f8def157629ec050818f029a1bda09bc029175a039c09585bf00be03d45008ac5158e1c4449785c50a8a028408dcabb060213e436091e503aa29ec08d8aa50e9e260c1d3825a8237494489286bb0aa502862838bad01ce03d456290ad156215ac563802900be10c40508389154a0ecc064800d0da229ea050cbad01ea28048568ab109d600a42df805f01962b1c0508aa5019229ec0c781bb0675028601485bf00be2eb407a8a01019642b45588ac70b8a02840068269074a29ec0ea83c1039217ac76c93530d9902869f18a830142020471240f581ce42b4014805f026e032c07a818f02a251c4095813516422e9408c87330fd617ec62c40f580be00a409b80cb01ce42b45d694710256046c0a180f507122d6c0648c2c823716fc02f8b5918b2075406483bd185600340ca8389085903d62e981350a0e51c402f80cb215a2eb42e2871102860e240ad800d02aa0d3c0ba8b9513121f6c3ee87e108061bb441b851b0fd21f248928331023230640c8819300fe0b34208843308861e6c07a811a82b70ecc3cf8b3e828704d40a0c5bf034e1fac44980e90e663b241ce8f36826f039c014805f14c2297c09b8a1d03aa03248f88a3f025606541c485bf026a0b4c1de800c826f1714099ca5f28e204dc0958bb1147d039e073891309d1039e5d680e7125e13a2073c029215a29b492981d5094a039c099896509d104ce48d89d509d1039e4e084e8805300a44a784e880532c4c588802901ce04860ea87e281cf42b45818a3d090629cc2b785c70e22285c568815110f62c2469f84f90902150426c818b01ca2bdc3ab853f031a23e41a7815a805328f45398a171626017c58381db02422b440998025161200a416580eb15ee06ec3e180e7289a2b72099cb07147a2c4450b8483160613c4a3880df00be076c1ee8021258a16f42078ecd0e6e1ccc448412183aa257c20a401f964226241a78b58802f25c402f8b0d002e0ed41868c26802f048406f801712e2017c0908c63161a03440998ed90712309c3ab877b003e4c0c560814102863a1c14f8eeb0d4208449548ee923763bb464087351d95050e005831104ae) (ReplayFast.packedGroup 6 0xde09c8313031a00dc01881ef05be00fc08f805e807f07b460f81e900be20cc13f936b049a33bc6d78db51b2633646a5803f0806049405580d307dd07be01b803105be06bc02f4037831a00dc16f81390c7e05ec2a3854903120bac0f78cc30aee4dac9b4824d24ae198a0c6c03705be05ec0c6818905d6241c66181ef8532017a0c6c1390a7a151c2378473006e0b7c31f81ed031a32e402f812126e2109c0a087ce831b00c413f805e8313162c0bdc05f02f613f42d385130a8e15242cc853d031207bc260863b042211cc023856d26d206bc04b8091049a00c40e585770cc606340d8c5ab0a960b1c0d883f68423084410fc25900160bd2108c63b035e00c42bb867b0cee002c102904b002233ac6c18cb3093e06945a1934e83df017c0bd84b303de4dcc12c81fa83ff50f44f5807c83df05ec259805f0a8e14f423981ef03f71b8409041ef8b521664969876e831305ec2d48599062e0624259876e83130624018831100be0c5c2d385470b3214f426081af0c7615b409b84728313144c028850d0296169c2a385990a7a1b8426081890aee025c33d847283af00c40d7c1af197209fc65941af85160a046c141918b5216646a1418d83c6017c002814e82f7151c29e846f26d611b20a7c50d0a8e14f46538d1105460a2c14b8d210062341431d833d0a660abc6448cc9020a053c12c82f4829f322468b85470a7a347c239844d029d001628680df091a05ec37080050062154431d8d171a2209fc6828ca90ada0cd468f8c89043633f20bdccf9031a06446888031052205ec6824191832234420c6c1af000b1b840028d2082f7037c259850d0aa212342d585a90b4e166405882b1055605ec6448d1b1a2e33e469286a519f9054e0a9828b0319070e0eb8f99053a070a0dec1bd09b9074e0e9828b0502410a0f5c18b053a3bfa0ebc5f90516070a0eacc9105020a5c80b41c9992209fc753416d9d5605b476f41c38bf23a941428e86837b32cc1488caa83772fac00f41b983d60cbc14582851d2106de018828b194d06d61428e7a835f348467c829f1a21054e0a98ec8835b41a41478ec8834f345c67185171a51018e2a585470a26018a0cecf0f12160a7c0ce41a392ce068c146829f1f35068e81582851fa1067e6f8828d1bf506762498f0e832f3bcc145902a832709cc0c54191850a33e20c4c63b00a208120a2c66b028a0a2c0c4418d9f2a3a8414e900e8317391c72282851c9506261428e8c83071a7c29d86370d7d05de15682b123ae007a0b1c1631df21ccc76841638e62256a0adc16302b505d63348e1c82e7171c29f91ea82e305c40acc159052e0a2c0e187371ff105c620c81b905024d1480d415982b23acc13f8ea082b3056439b816d84fe3af20b3c0df197227ac2534163989e1cdc1db8ed3053a3ef20adcc4f268e1cdc19941598e6e3aaa0a9cea1050a3a0a0a6d45120ce1cc48364145836a3aaa0a1c4911289029601a80a481bb0f7406e4141809a091a041c08309c904de1f98a908267134c3b641218062047e08f827f051a363208fcd83050636ea073c1f10c0e1834350836080e742b49124007809a011c0034067950e4b7c608406380e600aa00dc0630036039c0338dde8187047c82640638186018a08dc1210266046c6f94133852a0a646fa41219c3e37ec1488e32823f0a7c7d4411b853e3862084c10908ba0a5c1c5410988ba3d9c14e8f4481fb1a5c055827481f701643a493c681f336246c585b280cf2d2c03340f59492057c50740eb8e0a1afa073c10f02123742061c10d0185018e726811700c50396255850481bb005c3c7814881b7005c2798a4a819b134486640c989ae46a2061cb4b1c9a041475d407b80f62c02052c61f089a08d2051c2311fbd01f60128ac714b22fac55640258ee6007e012801f00fa177c0cb934e80fb009402f807d0712007c05280a31a4e0c92051c025032e007a03ec0250706007a012c07d05b60094625878900a5009603e8a4b00fa2c040518b47031e0b6c235802512e2030c006909b0752436445586a7186615fc0648c411a4e455c4aa85cb280e0c6c02f90e501be06da064c7010ed215741f09265155a30dc35d83e681874a4466591b118822ab42ad857f07ae1a9c61940a380fa2c0408f805280fb01f416d4053803e005c0738025804a0b6c0298b010366246427080a3186e13e461d81bb0fce030c86b87690eae12ac609805f1a06260c2df80a0818706cc48c84f9187642b461980c307b60282061c6ed160210c423585070b7e2c842af86d1155a00340b1830712fa304a051c0250366246427085c705b6014c580818f08d6170405186ed018615f406480a10a0e0334357876d0b521d2c3aa875707320e6c61d84fb18660dcc44784f721b24a7c94e800d029a0d42066c0cd09c2051449493a1187503260d98b01031e1bb40a380c385ce07640a980c2814706cc48c8b0121ae1da43ab86af1826051461d84fb1866028c17381d91176030e8f880a08147028c0a490d70eae304c48c84e118661da43578b01019a12340a380a1258a24a4170873327ba418a051c46b01b901f63c5814900ba036a012c2db004a014e3c580c9029100965808b4700a600943258b010b8e461417380e5026a05242df846b00fa06a43f5912d1126030c18580f90146059c37687310e663b4486b81710726)) (q (ReplayFast.packedGroup 6 0x1743ae83cb21ae32c437681d914ee2d2459891f1069e05548b6819a813301740f1847f168e01f408480cb03c601743ae814102a202640988135187e172c8b7870d01c905462b1856f187e202c62440998282063c084805d0eba02643f387eb21b244b49749247233e0e5461c8e27274e0ddc6244099828202640c7810900ba1fcc2948c34828305440c78109019616ec2b4814103523ee445c87eb021a4b2a0a0c13500ba1d748ab8bfd0041039625a852d247e496c0728e728213042402e814125c62932084c3b9141e017450a8bfd0f1e2862025c317009610e401f8cad03a218dc3b18765033e2a3205ec1df0211012e18b863700961d8c3b280bd107a1afc0cc86a10f42107a05ec763062e485405880af0f4202f425c419f89da007a0ccc511017a07c4350849a832f153c0cc41958b223c420c8c751003d00c602180ad006106362a1928c831312b402793208267116498789be8243171c09040f38b8e04ca078c1ab032e0a8c1468ea8801303c400480f280ef3044543937126e618fc03b8189038a102c2ac4189a7fa0a6413f902e82db074c0b6417b82f6062414b828b1ea5062621f8f6682f710bc73540878c3e021a063c17b032a031a0bdc215159900be017808482f305e414a82991f9105e684882911fa9021e2268649010e19c20b4c6370a15059e31b850b09a21e720abc1c30bf1054e0f681f11821053e12693548187132c061829905223f420a5d0af0f021a6c26840f5804a293c29880f482831cb4348413983aa072209bc04702f103fe10b80fe82431db43ab86a8823f25b40cf829f050a385208ec3e3000103fe50780cf15f903de7f98f1f0912422a066c1f104f20332073c2af1219035e0a98386817f02fc06b828f0546403a06bcea1051a06b205fd0131da60a2c8344087889a22fc46288670f6a303406780868123037c2e2809109664862051c1d9072d024606f85c517d623bc2f585430a8a15f40ec83d90f0a1e0415e941a811b03fc5f4407b9c32028c8194063a07e3864821821b1fbd00fe0de84dd052e0a746984037806e00945f58a04806f27f402e89f880630184015400b87a213a2002c50d000a0234002850d01410016136800b106600c41798004806318ec01b85a70a8e12cc0a0925728610016005805f0c560014136856d135a50f40f1400b8376002c4d6826d0ada50f40f6851303b20bd412580bf040203dc048400b8b32017c29e800b07f617a400082ad036d002e4d6800b00be329c6718d11034a01ea005c00b04da00c42b689ad287a166429e85e90002329c6718c891a1a06940b78a728063002c136856d135a18ec28680370de607b42d585a9009a0cd4949806301620e0418981a6801707b42d4800b0062013415d811c8063002c1588030801709b42b689ad287a00dc2d585470a92152c06b804d00620abc2bb82ad039e4e1c12c868b001651140ee4031935a017c28680370de616ac2d4803107020c4c2aa828b197e00fc65240d784da15b44d6943d0c7607b42d585a90a8e152429e820504b2092c331857706fe0fd415c809103c612f406f40918b56169c04840bf849609642a385490aee0ac43314091817e018a01fc517198900de08f809100be00dc2868941062e439409b831304b207fc06b803f1b19035e14c80d6812304e402f85470a7a11d401b80550a1a49a432081ed0a22144c2a4859921ca14cc048824d012e04840e586e101ce126c33188ef0362078c0a741398a1a00dc93484ab0b5245f208fc5a90b321dbc09c811f0a1a00dc93485470a9214f419e84ab08ea017c8728121049a15dc2fa866282732a5c02f81378a8e143429e8037067a4394090867b0aed047e01b850d023e144493481ed0b52439433d83cc8243143401881210aa206ba08fc11f00be07b401b850d24d2015487285130a220c3c2d485470b3214f43b7833d0aa212ac0d783ab006209dc015411f80be04dc16f803700aa143493481ed0a26152429e90e50272048408f80d7053236646c98cb9095a02c401581690756093c00683271a9504e601b831d21ca04dc16f80550a1a49a428985470a7a154425581af006215dc33d8475012e052a06bc03721ca0b7c02a850d24d207b428985490a7a369c6cb8121023e330c25680b1005605a41d5824f01ae354209bc0370b5214342a385990a7a04dc19e876e826f00dc09b805f21ca0884220850d1b1e35fc6bd8d8d0dbe15440d780310aee190c33d8d890e6a187423b8670826f16a42cc926e807f00dc87286af00aa143493481ed0a26152429e8121023e32cc25680b1005605a41d5824f02ae003201bc05f006e0c4418b85470a7a00fc09b84730ada04e209bc635026d04e60c88036823f047c1ef8d82823f0a5c1518d8c807f00fc0d78031006e0c5c0bd85a90b32241c3b740d3849e4dca01fc17b01bd00de2d585a90a8e15242a5853d027218fc1898037007e11cc86480d3023e0624654937100620e046bf8d7b049e1a0c0dd8bcd06ce0cfc55383551541047e069805f006e05ec08f8cb3035e0a8c01889071b19047e01f853d0a8e11cc12c82f50a7a151c01f847304b2002a069c05f0a9600fc864817b02cd00fe02f8139007e15b431f817b03da151c2a4936926d6093492b86630aee00c40d78c1f05ad00fe01b81390c7e017c2998d831b1a048415181891965) (q (ReplayFast.packedGroup 6 0xc41f7880d102a43bc450838f21260c5c79f831320b60c9c09282ff0be21cdc0804045805e412c822402f806200bc719804184ae01d2017cf81006201041558ff303760bd412c908b008a41fc0c480550c823b840178095009100be0188041008a41fc0c48ee10c8201540dd82f504b2422c83482ab1fe6016401b848d055e01242958f1f0882204c08280d508561ed4017805d02d603d40ec4049855e1f4c0828f1e808b00c402081bb05ea096484582ab1fe60114246821a808b00c4020805f03760bd412c908b20d20aac7f980370b163b8439b8086808300dc018804104ae096412590691c66422c7f9847d00b24a6c40988150f6a2284022804920fe187c22686710ff615640978f3e809300dc01880550c8202543fd8130808b00c480e804104ae38cc1258ff3006e4a6c40987b5101a1b7402f825908fa06ec34b848d10de12b477080a904ea011415c8f1f020a136c54a81b302d6028a022c0372536204441f9069006241d41b2832906260c448498f3f0ab205bc1ae4041837600dc4c5403d83762a7201bc039208a00c401e8e3320d2091401b403d818e411201cc22100e900de9b5908a80633f1c01b8039006200f471980610082039c4df4041844217b411f908a807b08e4113803c806300c460889bf065a01147f98037006226fc82280391f8e00cc02093c6808b00c401b82c1182100c67e380311c6600cc01c8037056a0abc7f9890d25360106406880128fe056a018c03720d2010448682b505723fcc83a8329001a51f419c8305006101061578036807300dc7e39069007208dc112803da08a0ad47f94039806e0104719906900c23f1c01c8f3f007a01140428099284e01940fe90930c5a41fc231894100920274290851f04ba04ca04cc03705823fcc7e387ff220e03b2042c0451f8e00e479f803d006e01047198061210a422c31086452846201440483210fae22843378441088e41fc024863d085648cc0e5851502d6048c09d40459f8e00e479f803d20ba00dc0208e33210a243402180310246026484586210c8a508c402880906421f5c450866f0882111c912907f02d618f42158515027500e683480411c66021484580fb0ffe02640208e33008a00dc03082c103963fcc091812d20b60c9c1af880d007243bc9ac40fb810a422c0208e33006e41a47e3910701320b047f980ed96be1ada04cc1511821021601b80411c6642147e386650c42191401c8809114219b43378559010a424a01ccfc703fa00e43118ee0810b11042238b6b20fd01960fb8fc6808301048229085006e0abc032407583760bd2032cfc7006e0ad47f982270066407448680ad02524a6c40987b50d2e0164044808509d61bc2020c075210a00dc7e382df022e08e4608804114420b041314041806e0b7c608874d05be26fc7e38239210a045c01980fb0882112483f8633009e026421540379f8e03b40209045182201947198033047200dc004d0451e3e02c40949085098e042c02b8109010a3fcc3d787b50f7a227c41580090be60bbc1d082bf20e900de78f8041208a0194719810b1f8e08e4019805701da304401b816b010a1ec4400818902b500de78f8041208a0194719810b01da30440588037025341a40b792151e7d01960768041182202c48228f1f0d820194842810f098e295c9fb92f080cb03b40218041208a3f1c03282210252095484590690c4211641d7412980ca0884076804300823c7c7e38ff300b63f3c406880108b241140f2907f0b1212b42309413211608bc849406581da010c0208c110162411478f8fc700ca3fcc02d82231f9e2034400814f03ca04a483f414f80821162032c0ed0086010460880b102a636ec6df806522424554015846708b605743738c97003d01060a78e33037603b40218f1f05ea01041108251210a3fcc21e8697219e4072020c14f1c6603b478f8fc703761edc17a907f04420944020862d0895053e0768f1f1f8e00cc0dd82f501be08842468155029e1edc845907f181a21b4403942282b741fc31681fc82ab3c7c360908527ee04342638a4700ba284a0a7c22104a616247f98bc720fd03b678f8fc71dc226fc486814f1c6606ec02b8105014e0aac7f982272012204c3da87c1152a03b40b581b303b23e020a7c9bf029e05460dd9360829f3f1c845823f121a26fc1558fc721163b8401c8ff32012203440a8801114247848348fc7211618840ad823281df016c0774141837630ec02e8b0881170034227808b06920d3c3d982ee8117022c33983470f7d03ce079800082633cfc337861d025f0c5c8494109845a016437a40c7848641a205cc84924d206342454099a38a000204ac441089a10a483f408f84560ca45d44083808e053c12685fd0409008616f85c7243200848f5935303a2197c3a890d70c6e020c02e904b0846031c0ec8d870a160e540478a3b030228c48e687f50a4e1fa41a18a44811f017406380cb18262d1c0068389028e149c8e680b91449008604a805d0ae215f401088170ea2435c376805d18262e8403e40838106037c7458528810732c4084809900ba077c098815101fe050409781552766431c04b808f0aae06840414155a0960bd473541518212077c09885288283017492d80ff05d904c60f681f1083904263ae836c81cb0f3c9e084ec8133026407281b303b24f2a072c099012a) (ReplayFast.packedGroup 6 0x24c05692df018501b68ea800080d738641418e0c80d3171c000406581322a32015c03d06f601e400085df00561a8405b82c904f64efc029402b807a0dec07d810f00f200ac14484af094600042eb84fd09f210e40bd85e5022218ec03280b5037e040c0368069001e01ac10282670e764b62088c001020f43ac00f4079807a0dec54382c9000600ac07d8289000213f402482c1010201e408382c5022a044477181cd1db1045682381cd207900ae01e837b00562a1c05b811382420002015c03d06f600ac21c86a105820bec01883eb0d7d00ae01e80fb0056043e6c18111197100ae31d803d120e1afc34e883d170a0a241bd81d10002171c86b910100961c0405a809d0d0e1a141009237005606fc06840fb9c32375417280cb0155030606080fb01be12cc001811b05061b8470641098006046c141858b1c1903ee0608001021202b406f84b3215a000c024829525be03ea084c00102163c6478e844d009242b406f40918002177c048805281ef386407b9042820f38047ef81111d2d040671889251bc103fe07f810113b63862080c243046e37d207fce251f6e08e481940fb8236101c2268fc080f701ec65489cc81ef113481f40f59c6a4204226908c81df38047f6844d1fe1030623880c1009103b62268048818f0b2415e843880bb2c1c02e80c681cf01c400f40218376008205ec1bb017903960dd819681bb06ec54440db837603fa046c1bb011902860dd80a081ab06ec0f140d183760762064c1bb03c1031e0dd8c36815706ec58040a783762442052c06f089a04e2051c0af01b102760b88084813306ec2a740958dc61ba418e408ba15a0122043d0eb02d21082042c1bb029101c6038800c80fb1d441c9939c80e343ac2108637084606ec235404980e206ec6194033879e10848758637009100c60dd898a805711940188161005500c60ae813f030d003601b801f010a00342bf91c2801b03740064027870a30aa006c1bb001a312c00f800d004e02142bf80c8804f06ec3a881f3002a009c0f6803123821c048ab831e801b00340dd870b0e5a007c0728032801b005c0dd8b01003e021461b80db0e5a1d443b585cb025615842da85990ed21abc2f088ab115a43643f4800d01a2017a006c1bb02be2d1c0c7811919a601f461d8581086e325c006925d054a304a042c1bb00020214043801701162c040958107186630dca3a8b4f068a13bc45681a50dda21fc9c58768811f06ec625408b838e007a043c1bb010a021c618801f186a06ec4058c3f24e61b0468386af04521b6461c40878376021461b8c33003e202c6208b01169e470409a807c810b007c02e811d002e03740428605160d02160dd880b0b6e017458380a116063a6c20788ab115a436443f8d0723821abc03e84970b26427c8f68ad0810701cc4864077855e050a039c03701bd01963b185b280c32dcc30940498eba052a022d00f050640ca021c5cd09a6010c37d876a8087134c25f917c806f007c5f580368083062c0c9828b03d500de00f846b0a4d00ce06e8b010786304a018c9bd00ba254a017ce97051e3f5a001c1bb153a000c0004009809a0b24608400380063e042f18007a432007a001c001000e411484281151dc2043c78f81171c663e044b780ad0006424400f80090db23602004c00321220b4402181bf09aa01ca003c1bb000e000c84882f5001238cc12b82b1121900260038ee1000642440828008800f0bd400382590061001e0178e3305ea001c7f990690462000c8488fc704ca00cc15d82bd20ea3c7c194810d180242144068589100241fc31694208063037c0178e33000e3fcc0019091091a0af478f886f021a12b4842402f8006424400382f5057a095c12e90691f8e422c310806080130af478f400780060adc84840038062000c0048025000d00260018031001200961258074801341140179085000600dc0188a21049a093c1098e3320d2022c8454003806e3fcc0209045000e01147198835133e000c7f98037008a38cc162901d004a0d4a001c0451c663fcc0208007005e421401b8f1f087a03bc34b8003014e40740048ee0808b3fcc0208007208a00c49b5908b20d2019483a804500923c7a022c045058a2a1a032c3e5011d01161ad8030800f411401790850062045408780071dc24a4c78f404180ea01140208e33005e421401b803104b2422c22780651e3e10f407785ef000608d2032c02f210a0104719803104b2422c227804500ca1f4c7704065806201140208e3304b2422c052907f00aa4a4a022c0411c6600bc842803102260434770870f1e3d01060208030805f0114719802f208a01940888ee102163c7c387803080cb06ec5259069005e0fc48224045837600c40178045150e0d6c0178045203a00c402380371e3e02ac0328ff3049a0dac89082f102d61104230908b20d241fc30f9011117a230c87a883f2046020c03b832306b9019678f9045006e00c4103864d1fb6203440a936b21de22848459069071e424c18b83131e7e416c193812505fe17c4030c73701ed0116018802f208a4dac8458645008a09348348ff300923c7c0309093071e22f48838d1d0d6d0186018804726d6422c834824d1fe6012478f80b700c2072c32283171e7e0c4c82d816506b20c9c6c0880d102a0b1426290ef10ae41d447b85f30fb20f941d38b308093)))) (q (q (ReplayFast.packedGroup 6 0x86001800f0002008c3818009055e0ad406382b90372055c01e8075044200941438021202e4a6c316937e804b088406780c50e063f047cb8f8d0d2e016494d880d1022204c36e8867107e1ed406b827506520da47d8802500fe4522012c4130ff618a479583151f95000e00480031c960ad400780231d0a3a5c11380590006392c0008edb0c5a1c0c0638ee30c9a4dfc106400380023b6c0118e850c5a000c0078703001201d411080250092113476f862f0faa3a5c9978ee3006e495a012c00900ea088400780011db6008c742862d00061c0c220802504a63a5c0158413091a43f49978ee2805721b440381fc804b002403a8221001e000476d80231d0a18b438181fd0012003c00080230e063a1476f87ff220e229c74b82ab056e00aa001c023001e0024001890d007a041403b400380462434001800900ea0884016402380120b7c0fa80250d5e00ec1548823112e003c0118e9700b2079c0008edb006a100c31d80750442096476f8ec90526229c22686490c3e12344068813102a1afc43387b511421a3c10c80890ff619c444e85bd0dde03a201dc023001e002402b821f0002002402d80ef0002002401e808100fe031406580cf00c241f401d8f1d20360af415c80f50d2e4a6c40686dd04ea148c18883131e7a04f484740618002002422688a7009e3c6440a9017057a0ae442b80f503f241ba02dc075044200f406780c500b63fb47828ff11fce187c15e82af057230347fa8fd71fd6219443686450d2e43d446282750ce20da439a8fe306263fda02dc075044200f4062805900b600ec78e906720360af415c908d0d2e4a6c40688130dba1ed413a87fb0a460c4479e405b80b201d4110803d019e0314453821b101a204c0278f1920c61b743da9017057a0ae43fd908120de3cec34b831104ea0da482b4057801e00be082803c804b000401780250006008c0078009007a01d411082af005a00ec08280cf1e32086c782404f807a04141578f18807700f408282af1e3900be31a800904b208140088113004b002410f800100060094011802f001e133c4ca40259db60a3c80b4023804a0022007cdd5001e38340548261000238b4004803d00ea033c1108259049638c47008e250c9200ec6f082bd057238d471586970652082c40686dd10ce09d4011874480770024007826100ea0964718824b1c0219240008e2d0c3e38941108dd5007a033c70680a903d2100c01d90dd00b6203487788670f2e013c71a82bb00ae38843a28917024a38dc18b8de680af00040118e2c809f219c36e81e9000238b4201869701fa227417c8e2100470c441898de7222238da007c0011c5a375401d8009055e378400782b1055638d47008075044209645e38df4801f002403a82211c62008c00482af1bc21a840f882ab055a0ac47008e2b1c6a192400788151142215c3bb80e301ce17cc71b84c502ce28aa011c0091baa000c1508df5043e00247188075000600241558e01000238b431282211c4a1cdc11988bd220e003e1578fcd1bc10006004800f000601d41108001004637544f982a11bea092c12c8e011c4a0abc08040238002002403a800f0006008c027890d0496096401780bf1dbe229c40a88a10c364d1c119404f8046000400480750442003c001802d85560ab415882af1d2e3b6477189a31c95008e000800900ea00f400780030542041401680770496013c1578f0500b2008a027c2af1e29008e00480750442003c00182af1e0209640118f1c805b003c001828f0002002403a8221121a092c12c802f017e406c02c80238e6e0f1a000c00101be12b4027800f219e00f408f81a3021a4a4c0ce400181be000485680610de5003e004801f0ea200b400f803d001e008c14d81470e1a43ac06a402d857a0ae43c1400f8c72003c01b842480433f5c1438e96801f008c31c8009088201b4255845f107a184435f90e716ea49a40a2806909a61a7c3598261001e004401680210b66015c742803d00ea041411080411e920ad40df8f8d0206229c02c84fb102603243da816b0111015e22090e724ae00ae0a282610482188439481b8804332ec6b082871a75002601580090042008e02784b70c72154401180e1015e02cc41e84d301c9011603e805280430004015804501be0084093808a804300f417280ab0042007a022c00926a600aa004c063001200ac049809900ae011406980f700f20122004c0090f6e00aa031c02b0126026402b804501a6002401e80c128fe12b40c481950216042202bc09303f600aa022c02b0126013400480df25be1b8494984b12132019c001802b001212b4035803d032a042c81f862508063fec34981e90126123403180451fbe01ec31a805702a6012403f80ad012a138c16b40ad8c6a0c5c188904920620c9c36f8209101a204444e883f0c860d74396868480c700ac0608062812700f4001811b1822024c171829502163c0416483ad02f1024e608802b01260b0c8238009031240fc7d280b10006485479980ad01ee101c0c2853706e102b607f80090056037c0498657023630440589215091a000c7d28189207e054c9eb880710da105c6d6863101e5024e17d825f006101e6015800901be019e27e8000801300f4001802b012602b403c92df2526019c08d804f0012045c81f90470ba20b0443282fb16c23f7a03cc02b007a) (q (ReplayFast.packedGroup 5 0x3401e8005001e005c872859d0c76000ca22821d0045005e0f682030086181c0098005001e041c015859d0ec6007c46084d104ce0b0c3bf4013801a004c005802080270014012801700aa0144543863b0002003c35f87550ed61c04009801d0402386c0ac94011589005e0028025001a2a1c31d81d7170a07b4007820509d2008435f92570eaa44043b5804b002648dc00f8087231207042ab926701a1004e00b801280430014012800d0bbe00040378a870d7642b40248027004204e4226804502d9009e006800f003e01c40534025801a013400781910eda037c25984a9014605ca011c031010a0b8c0408174804318e425586be802f00040248849120e029200ac00f000d004e31d89070d7e027c0b64009804e023a002c073001205dc00b80f1000a004c0178502800b00240bb8075000a096404140058012004c0028015005e140200ac07502ee002400a890d04ae001427e80210b02238c06e402181aa115a00ac005002a037a002c00902ee005c00780f1034604dc06c80050132064484c4009806e002200ac4fd0019002600a8009040201d2004c0150c761afc002800f01324404308883d09a600842b6800d001219f42bc80150c76081412c800f0c2220f4269856d25fe10ec92a876b00460c5ca0080d0804706fc0e084c28013081412c81770026005c024842909fe0022010c04d0132107a00ac00d0c2201d400a801f0572021a00ac1770026005c007803d01be2644020850109fe48dc00f8087249a43ac15d82b307b246240688557012e0004933831501ae28341f680db011a0c9c0da8e948013000400a80090516384200ac02d2105004e00680250042004c00a80110bb2003c011801f01ce1d4436c8033041e4252010c025002e05dc01080df005203c4282802f8842007a014c02502ee008406f8017005226442828611003e1b6404390eb23120ae424381668053008401292a10bb2005c00780050c761afc880800d0092184c02e80a103b600a2016cef1051640a2010c177004a005c06f8021005a2642010c025004200b627d800c804b009427c800c804b00342ef802c802f13840128049007a13d42758017028200b602986d923d621e41e24017804a012401e84f5002d00ae38686f2804310dc2ec80750042095c12c80b90a8a2eda012c00d09c24752011c1830869008603a825704b211c2007c5c7001900267778ddb1de211c40764003a84a127a000c0090122000c0078021004600040178f00800300ac01280210006003c00080230e06002401e804f020a0aac15682b10c5a3c1478a8f171e424dfc5af402b80720022012c003001e0084011802f0325) (ReplayFast.packedGroup 3 0x15f40be4007802601cc0028003001e1dac0b88006802701cc00284390c7600040238205000607443aa87530ec6143c04e400980e600140e880130019001e3808084800701cc002862f03a2067c039800500024dac21c8cad007e003c00b400180e6001400189bf08721a8400386bf0c6e1cac000862f144e003c3b587310eae00240028003137e10e435080eb000f001400189bf087232b401f800f000e005e0c88a8c800f001400189bf000e128c01f81d11a3202f4009c033003d001e00685df000a000c4df8439007a006c35e80b706560b2406680528007004c3708013001e000c48380068007003485680490026))) (q (ReplayFast.packedGroup 2 0xc03980050016021400d8017003a1d44029401d8d4209ec05d86ab151a03e414b8cc08037003c0008009000e1a8413d80130bd2002c042817f0bae000c0398005029a1d8c1758a8c802f001c0048003000a003c39b801b052e35fc00b841a803701cc00380090006003c0b18cb7002f1d8c03240138af2) (q (ReplayFast.packedGroup 1 0x5400680010012001c350827b0026004400c8003000a01cc0e891eb0016026c27e8485120e18dc519872b0e6213a4042400b801e002400385d70bbe) (ReplayFast.packedGroup 0 0xbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35211 : (runProg 6 (evenMask 217) (s35211,get4 s35211 0) p35211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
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
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  intro h16 h56 h64 h72 h78 h86 h87 h90 h92 h94 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,Z7572,(R u1 Z3 1)⟩,⟨(R u90 Z923 90),(R (R (R Z4747 u56 56) u72 72) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5692,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6797 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z160,Z3674,(R Z7779 u94 94),Z160⟩,⟨Z1098,Z4947,Z1098,Z1098⟩,⟨(R u109 Z1918 109),(R (R Z5863 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,Z6935,Z2670,Z2670⟩⟩,⟨⟨(R u87 Z346 87),(R Z3984 u72 72),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1279 u26 26),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6242 u16 16),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7073 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z609,(R Z4348 u86 86),Z609,Z609⟩,⟨(R Z1517 u94 94),Z5402,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),(R Z6456 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3260 u128 128),(R (R Z7366 u16 16) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7603 u94 94),(R u65 Z28 65)⟩,⟨Z989,(R (R (R Z4795 u56 56) u72 72) u120 120),Z989,Z989⟩,⟨Z1774,Z5738,Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R Z6830 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3724,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1970,Z6010,Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R Z6961 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4064 u86 86),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5210 u86 86),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2198,(R Z6278 u16 16),Z2198,Z2198⟩,⟨(R u107 Z3037 107),(R Z7142 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4512,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1582,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R Z6542 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,Z7420,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3586,(R Z7654 u94 94),(R u1 Z45 1)⟩,⟨Z1005,(R Z4858 u72 72),Z1005,Z1005⟩,⟨Z1837,(R (R Z5775 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨(R u87 Z1186 87),(R (R Z5047 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1994,Z6082,Z1994,Z1994⟩,⟨Z2787,Z6980,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z495 90),(R Z4156 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1411 u92 92),Z5265,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z6330,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7262 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z753,(R (R Z4606 u56 56) u120 120),Z753,Z753⟩,⟨(R u87 Z1606 87),(R Z5482 u86 86),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),(R Z6592 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3388,(R Z7454 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R (R Z7733 u92 92) u94 94),(R u65 Z115 65)⟩,⟨(R Z1037 u92 92),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1876,Z5825,Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6912,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3845,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1212,(R Z5087 u78 78),Z1212,Z1212⟩,⟨Z2049,Z6160,Z2049,Z2049⟩,⟨(R u113 Z2921 113),(R Z7005 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4232,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R Z5319 u86 86),Z1466,Z1466⟩,⟨(R u43 Z2245 43),(R Z6416 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3151 109),(R Z7328 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z828 u72 72),Z4692,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1627,Z5653,Z1627,Z1627⟩,⟨(R Z2457 u16 16),(R Z6739 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3436,Z7507,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z7579 u94 94),(R u1 Z8 1)⟩,⟨(R Z957 u23 23),(R (R Z4752 u72 72) u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5698 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6807,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z165,Z3683,(R Z7785 u94 94),Z165⟩,⟨Z1102,(R Z4954 u86 86),Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R Z5966 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u120 120),Z6939,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z357,(R Z4016 u72 72),Z357,Z357⟩,⟨(R u90 Z1286 90),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6252 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2989 126),(R Z7098 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4358 u86 86),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1527,(R (R Z5408 u56 56) u120 120),Z1527,Z1527⟩,⟨(R u45 Z2300 45),Z6474,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3270 64),Z7399,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7618,(R u65 Z32 65)⟩,⟨Z993,(R (R Z4805 u72 72) u86 86),Z993,Z993⟩,⟨Z1780,Z5746,Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6843 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1121,Z5015,Z1121,Z1121⟩,⟨Z1979,(R Z6040 u16 16),Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z6965,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z429,Z4096,Z429,Z429⟩,⟨Z1365,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1365,Z1365⟩,⟨Z2204,(R Z6286 u16 16),Z2204,Z2204⟩,⟨(R u107 Z3045 107),(R Z7183 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4538 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1591,(R Z5456 u86 86),Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z6560 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z7428,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3599,(R Z7658 u94 94),(R u65 Z65 65)⟩,⟨Z1009,(R Z4863 u72 72),Z1009,Z1009⟩,⟨Z1850,Z5780,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6889,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z258,Z3810,Z258,Z258⟩,⟨(R u87 Z1190 87),(R (R Z5058 u78 78) u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R Z6106 u16 16),Z2017,Z2017⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z6992 u92 92) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4168 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1420,Z5274,Z1420,Z1420⟩,⟨(R u107 Z2233 107),Z6354,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7298 u16 16) u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨Z1610,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1610,Z1610⟩,⟨(R u109 Z2360 109),Z6713,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,(R Z7458 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R (R Z7737 u92 92) u94 94),(R u65 Z125 65)⟩,⟨(R Z1041 u92 92),(R Z4909 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1882,(R (R Z5834 u56 56) u120 120),Z1882,Z1882⟩,⟨Z2648,(R Z6919 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z305,Z3859,Z305,Z305⟩,⟨(R Z1222 u23 23),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2054,Z6182,Z2054,Z2054⟩,⟨(R u113 Z2937 113),Z7011,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4252,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1477,(R (R Z5359 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u43 Z2249 43),Z6426,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R Z7335 u16 16),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1634 64),Z5665,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2484 u128 128),Z6758,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3452,(R Z7526 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R Z7589 u92 92),(R u65 Z20 65)⟩,⟨(R Z962 u23 23),(R (R Z4759 u72 72) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1746,Z5710,Z1746,Z1746⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z177,Z3708,(R Z7791 u94 94),Z177⟩,⟨Z1106,(R Z4960 u86 86),Z1106,Z1106⟩,⟨Z1956,Z5986,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z6943,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,(R Z4032 u72 72),Z365,Z365⟩,⟨(R u90 Z1341 90),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6258 u16 16) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7109 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4472,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1542 u26 26) u62 62),(R (R Z5414 u56 56) u120 120),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u45 Z2309 45),(R Z6494 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z7411,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R Z7634 u94 94),(R u1 Z37 1)⟩,⟨Z997,(R Z4839 u72 72),Z997,Z997⟩,⟨(R u43 Z1789 43),Z5756,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6851 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1178 87),(R (R Z5025 u56 56) u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1984,Z6052,Z1984,Z1984⟩,⟨(R (R Z2755 u56 56) u62 62),Z6969,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z459,(R (R Z4108 u56 56) u120 120),Z459,Z459⟩,⟨Z1384,Z5248,Z1384,Z1384⟩,⟨(R u43 Z2213 43),Z6302,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3063 64),(R Z7218 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4570,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1597 u23 23),(R Z5463 u86 86),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2327 109),(R Z6578 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3352,(R Z7435 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3608,Z7680,(R u65 Z69 65)⟩,⟨Z1021,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1021,Z1021⟩,⟨Z1858,(R (R Z5798 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6901 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨(R u87 Z1194 87),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2029,Z6118,Z2029,Z2029⟩,⟨(R u87 Z2828 87),(R Z6996 u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1430,(R (R Z5299 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z6386,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7311 u16 16) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z809,Z4652,Z809,Z809⟩,⟨Z1614,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6719,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3412,Z7475,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7770 u94 94),(R u65 Z130 65)⟩,⟨(R Z1065 u23 23),(R Z4916 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1886,Z5846,Z1886,Z1886⟩,⟨Z2652,(R Z6925 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z324 u23 23),Z3868,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1227 u56 56),(R Z5138 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2062,Z6202,Z2062,Z2062⟩,⟨(R (R Z2968 u26 26) u62 62),Z7022,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4298 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1506,(R (R Z5378 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u107 Z2269 107),Z6434,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7354 u16 16) u92 92),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4717 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1643 64),Z5669,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2492 49),Z6780,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3458,(R Z7534 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R Z7599 u94 94),(R u65 Z24 65)⟩,⟨Z971,(R (R Z4765 u72 72) u78 78),Z971,Z971⟩,⟨Z1768,(R (R Z5721 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2522,(R Z6820 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R Z188 u72 72),Z3715,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1110,(R Z4965 u86 86),Z1110,Z1110⟩,⟨Z1965,Z5998,Z1965,Z1965⟩,⟨(R u49 Z2700 49),Z6952,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4048 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5197,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨Z2176,(R Z6268 u16 16),Z2176,Z2176⟩,⟨(R u107 Z3028 107),(R Z7138 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4499 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,(R Z5445 u86 86),Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R (R Z6534 u92 92) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z7415,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7648 u92 92),(R u1 Z41 1)⟩,⟨Z1001,(R Z4848 u72 72),Z1001,Z1001⟩,⟨(R u107 Z1818 107),Z5769,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z6857,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1182 87),(R (R Z5032 u56 56) u120 120),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1989,(R Z6066 u94 94),Z1989,Z1989⟩,⟨(R (R Z2760 u56 56) u62 62),Z6975,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4128 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1407 u92 92),Z5257,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),(R Z6314 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3076,(R Z7257 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4575 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1602,(R Z5476 u86 86),Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z6585 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R Z7445 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7700 u94 94),(R u1 Z91 1)⟩,⟨Z1028,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1028,Z1028⟩,⟨Z1869,(R (R Z5811 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2612 113),(R Z6908 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3825,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u87 Z1198 87),(R Z5079 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2044,(R Z6134 u94 94),Z2044,Z2044⟩,⟨(R u87 Z2833 87),(R Z7001 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4194 u86 86),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1434 u26 26),(R (R Z5307 u56 56) u120 120),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2241 107),Z6406,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3143 109),(R (R Z7323 u16 16) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4676,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u87 Z1618 87),(R Z5502 u86 86),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6724,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3418,Z7493,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z148,Z3656,(R Z7774 u94 94),Z148⟩,⟨(R u87 Z1083 87),Z4932,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1890,Z5856,Z1890,Z1890⟩,⟨Z2663,(R Z6930 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z341,Z3885,Z341,Z341⟩,⟨Z1273,(R Z5145 u78 78),Z1273,Z1273⟩,⟨Z2077,(R Z6234 u16 16),Z2077,Z2077⟩,⟨(R u126 Z2973 126),Z7029,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4328 u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1513 u94 94),(R (R Z5386 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2273 107),Z6442,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3237,(R (R Z7362 u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4733 u72 72) u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5684,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2503 49),Z6787,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3464,(R Z7568 u92 92),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7573,(R u1 Z4 1)⟩,⟨(R u90 Z924 90),(R Z4748 u72 72),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5693,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z6800,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z161,Z3675,(R Z7782 u94 94),Z161⟩,⟨Z1099,(R (R Z4948 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u109 Z1924 109),(R (R Z5865 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z6936 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3990 u72 72) u86 86),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1281 90),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6244 u16 16),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2986,Z7078,Z2986,Z2986⟩⟩,⟨⟨(R Z612 u92 92),(R Z4350 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1518,(R (R Z5404 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u107 Z2278 107),(R Z6458 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3261 u128 128),(R (R Z7367 u16 16) u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3533,Z7607,(R u65 Z29 65)⟩,⟨Z990,(R Z4798 u72 72),Z990,Z990⟩,⟨Z1775,(R (R Z5739 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z6833,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3733,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1115,Z5003,Z1115,Z1115⟩,⟨Z1972,Z6032,Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z6962 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z406,Z4076,Z406,Z406⟩,⟨Z1360,(R Z5212 u86 86),Z1360,Z1360⟩,⟨Z2201,(R Z6280 u16 16),Z2201,Z2201⟩,⟨(R u107 Z3041 107),(R Z7175 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4516,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1584,(R Z5451 u86 86),Z1584,Z1584⟩,⟨(R u109 Z2320 109),(R Z6550 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7424 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7655 u94 94),(R u65 Z62 65)⟩,⟨Z1006,(R Z4859 u72 72),Z1006,Z1006⟩,⟨Z1838,Z5776,Z1838,Z1838⟩,⟨Z2575,Z6872,Z2575,Z2575⟩⟩,⟨⟨Z249,Z3797,Z249,Z249⟩,⟨(R u87 Z1187 87),Z5050,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1995,Z6086,Z1995,Z1995⟩,⟨Z2801,(R Z6983 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u90 Z499 90),(R Z4160 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1412,Z5267,Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z6332,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7294 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z755,(R (R Z4608 u56 56) u120 120),Z755,Z755⟩,⟨(R u87 Z1607 87),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),(R Z6594 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3392,(R Z7455 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R (R Z7734 u92 92) u94 94),(R u65 Z116 65)⟩,⟨Z1038,(R Z4902 u72 72),Z1038,Z1038⟩,⟨Z1879,(R (R Z5828 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2626,Z6913,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3847,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1213,(R (R Z5090 u78 78) u86 86),Z1213,Z1213⟩,⟨Z2050,(R Z6170 u16 16),Z2050,Z2050⟩,⟨(R u113 Z2924 113),(R Z7006 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4236,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1467,Z1467⟩,⟨(R u43 Z2246 43),Z6418,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3189 126),(R Z7330 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4694 u56 56) u120 120),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u64 Z1629 64),(R (R Z5659 u56 56) u120 120),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2476,Z6742,Z2476,Z2476⟩,⟨Z3437,(R Z7513 u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7582,(R u1 Z9 1)⟩,⟨(R Z958 u23 23),(R (R (R Z4753 u72 72) u78 78) u86 86),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5701,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6808 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z166,Z3684,(R Z7787 u94 94),Z166⟩,⟨Z1103,(R Z4955 u86 86),Z1103,Z1103⟩,⟨Z1939,Z5978,Z1939,Z1939⟩,⟨(R Z2679 u120 120),Z6940,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z359,(R Z4020 u72 72),Z359,Z359⟩,⟨Z1292,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6253 u16 16) u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7099,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4360 u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1533,Z5409,Z1533,Z1533⟩,⟨(R u45 Z2301 45),Z6476,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3271 64),(R Z7401 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7619,(R u65 Z34 65)⟩,⟨Z994,(R (R (R (R Z4809 u56 56) u72 72) u86 86) u120 120),Z994,Z994⟩,⟨Z1781,(R (R Z5747 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6848 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1175 87),Z5016,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1981,Z6042,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z6966,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R Z5219 u86 86),Z1371,Z1371⟩,⟨Z2205,(R Z6288 u16 16),Z2205,Z2205⟩,⟨Z3047,(R Z7193 u94 94),Z3047,Z3047⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4539 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1593 u23 23),(R Z5459 u86 86),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2324 109),(R Z6570 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,Z7429,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,Z7663,(R u65 Z66 65)⟩,⟨Z1016,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1016,Z1016⟩,⟨Z1852,(R (R Z5783 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u49 Z2587 49),(R Z6892 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z261,Z3811,Z261,Z261⟩,⟨(R u87 Z1191 87),(R Z5061 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R Z6108 u16 16),Z2018,Z2018⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6993 u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4170 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1421,Z5276,Z1421,Z1421⟩,⟨(R u107 Z2234 107),(R Z6366 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3105,(R Z7302 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z774,(R (R Z4636 u56 56) u120 120),Z774,Z774⟩,⟨Z1611,(R Z5491 u86 86),Z1611,Z1611⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6714,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3397,(R Z7459 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R (R Z7738 u92 92) u94 94),(R u65 Z126 65)⟩,⟨Z1042,(R Z4910 u78 78),Z1042,Z1042⟩,⟨Z1883,(R (R Z5839 u56 56) u120 120),Z1883,Z1883⟩,⟨(R Z2649 u56 56),(R Z6920 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5101 u78 78) u86 86),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2056,Z6186,Z2056,Z2056⟩,⟨Z2942,Z7012,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4270,Z565,Z565⟩,⟨Z1489,Z5362,Z1489,Z1489⟩,⟨(R u43 Z2250 43),Z6428,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z7338 u16 16),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4709 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1636,Z5666,Z1636,Z1636⟩,⟨(R Z2485 u128 128),(R Z6766 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3454,(R Z7531 u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7593 u92 92),(R u65 Z21 65)⟩,⟨(R u87 Z967 87),(R (R Z4761 u72 72) u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1754,(R (R Z5713 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z6813,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z181,Z3710,(R Z7792 u94 94),Z181⟩,⟨Z1107,(R Z4961 u86 86),Z1107,Z1107⟩,⟨Z1959,(R Z5990 u92 92),Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z6944,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,(R (R (R Z4034 u56 56) u72 72) u120 120),Z366,Z366⟩,⟨(R u90 Z1342 90),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6260 u16 16) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),Z7112,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4496,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1545 u26 26) u62 62),Z5416,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 Z2310 45),(R Z6498 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,Z7412,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R (R Z7643 u92 92) u94 94),(R u1 Z38 1)⟩,⟨Z998,(R Z4841 u72 72),Z998,Z998⟩,⟨(R u43 Z1793 43),(R (R Z5757 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2551 113),(R Z6852 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1179 87),Z5026,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1985,Z6054,Z1985,Z1985⟩,⟨(R Z2757 u56 56),(R Z6972 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z466,Z4112,Z466,Z466⟩,⟨Z1385,Z5251,Z1385,Z1385⟩,⟨(R u43 Z2214 43),Z6304,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3065 64),(R Z7229 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨Z1599,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z6580 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,Z7438,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,Z7683,(R u65 Z70 65)⟩,⟨Z1022,(R Z4873 u72 72),Z1022,Z1022⟩,⟨Z1859,(R (R Z5803 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6903,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z268,Z3820,Z268,Z268⟩,⟨(R u87 Z1195 87),(R Z5070 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2032,Z6120,Z2032,Z2032⟩,⟨Z2830,(R Z6997 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z521 43),(R Z4178 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1431,Z5300,Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z6392,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7320 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z810,Z4656,Z810,Z810⟩,⟨(R u87 Z1615 87),(R Z5498 u86 86),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6720,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3413,Z7479,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3652,(R Z7771 u94 94),Z139⟩,⟨Z1067,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1067,Z1067⟩,⟨Z1887,(R (R Z5847 u56 56) u120 120),Z1887,Z1887⟩,⟨(R Z2653 u56 56),(R Z6926 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z325 u23 23),Z3875,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1232 87),(R Z5140 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2064,Z6206,Z2064,Z2064⟩,⟨(R Z2970 u26 26),Z7023,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4300 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,Z5379,Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6436,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,(R (R Z7355 u16 16) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4718 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1646 u16 16),Z5671,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2495 49),Z6781,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R Z7535 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7600 u94 94),(R u65 Z25 65)⟩,⟨(R u87 Z979 87),(R Z4774 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1769,(R (R Z5728 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6823,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3716,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1111,Z4991,Z1111,Z1111⟩,⟨Z1966,Z6000,Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z6955,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4056,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5199,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨Z2177,(R Z6270 u16 16),Z2177,Z2177⟩,⟨(R u107 Z3031 107),(R Z7139 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4500 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,(R Z5446 u86 86),Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R (R Z6536 u92 92) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,Z7417,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R Z7650 u92 92),(R u1 Z42 1)⟩,⟨Z1002,(R Z4849 u72 72),Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R (R Z5770 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6863,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1183 87),(R (R Z5038 u56 56) u120 120),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1990,(R Z6068 u94 94),Z1990,Z1990⟩,⟨(R u126 Z2768 126),Z6976,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4142 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1408 u92 92),Z5258,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6316 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3080,(R Z7258 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4576 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1603 87),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2333 45),(R Z6586 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3378,(R Z7448 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R Z7701 u94 94),(R u1 Z100 1)⟩,⟨Z1031,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1031,Z1031⟩,⟨Z1870,(R (R Z5813 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z6909,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3830,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u87 Z1199 87),(R Z5083 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2046,(R Z6136 u94 94),Z2046,Z2046⟩,⟨(R Z2834 u120 120),(R Z7002 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4196 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1435 u26 26),(R (R Z5309 u56 56) u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2242,(R Z6410 u92 92),Z2242,Z2242⟩,⟨(R u109 Z3145 109),(R Z7325 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4678 u56 56) u120 120),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1621,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1621,Z1621⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6725,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3432,Z7496,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z152,Z3660,(R Z7776 u94 94),Z152⟩,⟨(R Z1093 u86 86),(R (R Z4933 u56 56) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u45 Z1892 45),(R (R Z5857 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z6932,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z343 87),Z3887,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1275 u26 26),(R Z5147 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2080,(R Z6236 u16 16),Z2080,Z2080⟩,⟨(R u126 (R u90 Z2979 90) 126),Z7032,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4334 u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1514 u94 94),Z5387,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2274 107),Z6450,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3252,(R (R Z7363 u16 16) u94 94),Z3252,Z3252⟩⟩,⟨⟨Z906,(R Z4740 u72 72),Z906,Z906⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5688,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2505 49),Z6789,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7569 u94 94),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7574,(R u1 Z5 1)⟩,⟨(R Z932 u86 86),(R Z4750 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z162,Z3680,(R Z7783 u94 94),Z162⟩,⟨Z1100,Z4949,Z1100,Z1100⟩,⟨(R u109 Z1925 109),(R (R Z5870 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2675 u120 120),(R Z6937 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z354,(R (R Z3992 u72 72) u86 86),Z354,Z354⟩,⟨(R u90 Z1283 90),(R Z5166 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6246 u16 16),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u90 Z2987 90),(R Z7086 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R Z4354 u56 56) u86 86) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1521,Z5405,Z1521,Z1521⟩,⟨(R u45 Z2298 45),(R Z6460 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3262 u128 128),(R (R Z7368 u16 16) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7608,(R u65 Z30 65)⟩,⟨Z991,(R (R Z4801 u72 72) u86 86),Z991,Z991⟩,⟨Z1778,Z5742,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1117,(R (R Z5008 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1973,Z6034,Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6963,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4088,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R Z5214 u86 86),Z1361,Z1361⟩,⟨Z2202,(R Z6282 u16 16),Z2202,Z2202⟩,⟨(R u107 Z3042 107),(R (R Z7179 u16 16) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z688,Z4536,Z688,Z688⟩,⟨Z1585,(R Z5453 u86 86),Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R Z6552 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,(R Z7425 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7656 u94 94),(R u65 Z63 65)⟩,⟨Z1007,(R Z4860 u72 72),Z1007,Z1007⟩,⟨Z1841,Z5778,Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z6886,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z250,Z3799,Z250,Z250⟩,⟨(R u87 Z1188 87),(R (R Z5051 u56 56) u120 120),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,Z6094,Z1996,Z1996⟩,⟨Z2804,Z6986,Z2804,Z2804⟩⟩,⟨⟨Z500,(R Z4164 u78 78),Z500,Z500⟩,⟨Z1418,Z5271,Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z6350,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3102 u92 92),(R Z7295 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z758,Z4626,Z758,Z758⟩,⟨Z1608,(R Z5485 u86 86),Z1608,Z1608⟩,⟨(R u109 Z2357 109),Z6612,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3393,(R Z7456 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R (R Z7735 u92 92) u94 94),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),(R Z4905 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1880,Z5831,Z1880,Z1880⟩,⟨Z2628,(R Z6917 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨Z1215,(R (R Z5091 u78 78) u86 86),Z1215,Z1215⟩,⟨Z2051,(R Z6172 u16 16),Z2051,Z2051⟩,⟨(R u113 Z2928 113),(R Z7007 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4238 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,Z5352,Z1468,Z1468⟩,⟨(R u43 Z2247 43),Z6420,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3201 126),(R (R Z7333 u16 16) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4695 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,Z5660,Z1630,Z1630⟩,⟨Z2479,Z6751,Z2479,Z2479⟩,⟨Z3439,Z7516,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7584,(R u1 Z18 1)⟩,⟨(R Z959 u23 23),(R (R Z4757 u72 72) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1731,(R (R Z5702 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z6809 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z167,Z3688,(R Z7788 u94 94),Z167⟩,⟨Z1104,(R Z4956 u86 86),Z1104,Z1104⟩,⟨Z1943,Z5980,Z1943,Z1943⟩,⟨(R Z2680 u120 120),Z6941,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z360,(R Z4026 u72 72),Z360,Z360⟩,⟨Z1293,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6254 u16 16) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z7102,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z618,(R Z4366 u86 86),Z618,Z618⟩,⟨(R Z1540 u26 26),Z5411,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 Z2306 45),Z6478,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3274 64),(R Z7402 u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z35,Z3551,Z7623,Z35⟩,⟨Z995,(R (R Z4810 u72 72) u86 86),Z995,Z995⟩,⟨Z1782,(R (R Z5749 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6849 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1176 87),(R (R Z5017 u56 56) u120 120),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1982,Z6044,Z1982,Z1982⟩,⟨Z2731,Z6967,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1378,(R Z5221 u86 86),Z1378,Z1378⟩,⟨Z2206,Z6298,Z2206,Z2206⟩,⟨Z3052,(R Z7206 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4540 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1594 u23 23),(R (R (R Z5460 u56 56) u86 86) u120 120),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2325 109),(R Z6572 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3345,Z7430,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,Z7674,(R u65 Z67 65)⟩,⟨Z1018,(R Z4865 u72 72),Z1018,Z1018⟩,⟨Z1853,(R (R Z5785 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6895,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z262,Z3813,Z262,Z262⟩,⟨(R u87 Z1192 87),(R Z5063 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,Z6112,Z2020,Z2020⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6994 u92 92),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z512,(R Z4172 u78 78),Z512,Z512⟩,⟨Z1422,Z5284,Z1422,Z1422⟩,⟨(R u107 Z2235 107),(R Z6368 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3119 45),(R Z7303 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z775,Z4648,Z775,Z775⟩,⟨(R u87 Z1612 87),(R Z5493 u86 86),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6715 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3399,Z7463,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R (R Z7739 u92 92) u94 94),(R u65 Z127 65)⟩,⟨(R Z1063 u23 23),(R Z4911 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1884,Z5840,Z1884,Z1884⟩,⟨(R Z2650 u56 56),(R (R Z6922 u16 16) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z321 u23 23),Z3863,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (R Z5134 u56 56) u78 78) u120 120),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2058,(R Z6194 u92 92),Z2058,Z2058⟩,⟨Z2946,Z7014,Z2946,Z2946⟩⟩,⟨⟨Z573,Z4272,Z573,Z573⟩,⟨Z1490,Z5368,Z1490,Z1490⟩,⟨(R u43 Z2251 43),Z6430,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z7344 u16 16) u94 94),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4711 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1638 64),Z5667,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2490 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R Z7532 u94 94),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R Z7597 u94 94),(R u65 Z22 65)⟩,⟨(R u87 Z969 87),(R (R Z4763 u72 72) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1755,Z5714,Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z6814,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z183,Z3712,Z7798,Z183⟩,⟨Z1108,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1108,Z1108⟩,⟨Z1962,(R Z5994 u94 94),Z1962,Z1962⟩,⟨(R u49 Z2693 49),Z6946,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z369,(R (R (R Z4036 u56 56) u72 72) u120 120),Z369,Z369⟩,⟨(R u90 Z1343 90),(R Z5191 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2155,(R Z6264 u16 16),Z2155,Z2155⟩,⟨(R u43 Z3016 43),(R (R Z7128 u92 92) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4497 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1572,(R Z5443 u86 86),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z6500 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R Z7413 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R Z7644 u92 92),(R u1 Z39 1)⟩,⟨Z999,(R (R (R Z4845 u56 56) u72 72) u120 120),Z999,Z999⟩,⟨Z1807,Z5763,Z1807,Z1807⟩,⟨(R u113 Z2552 113),(R Z6853 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1180 87),Z5028,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1986,Z6056,Z1986,Z1986⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6973 u94 94),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,⟨Z1401,(R (R Z5254 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u43 Z2216 43),(R Z6310 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3067,Z7233,Z3067,Z3067⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4573 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1600 87),(R Z5470 u86 86),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2329,(R Z6582 u94 94),Z2329,Z2329⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R (R Z7688 u92 92) u94 94),(R u65 Z71 65)⟩,⟨Z1025,(R (R (R Z4879 u56 56) u72 72) u120 120),Z1025,Z1025⟩,⟨Z1862,(R (R Z5807 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6904,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z269,Z3821,Z269,Z269⟩,⟨(R u87 Z1196 87),(R Z5072 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2038,(R Z6130 u92 92),Z2038,Z2038⟩,⟨(R u87 Z2831 87),(R Z6998 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4180 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1432,(R (R Z5303 u56 56) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2239 107),Z6402,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7321 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z813,(R (R Z4658 u56 56) u120 120),Z813,Z813⟩,⟨(R u87 Z1616 87),(R (R (R Z5499 u56 56) u86 86) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6722 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3415,Z7483,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3653,(R Z7772 u94 94),Z141⟩,⟨(R Z1068 u23 23),(R Z4918 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1888,(R (R Z5849 u56 56) u120 120),Z1888,Z1888⟩,⟨(R Z2654 u56 56),(R Z6927 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z326 u23 23),Z3880,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R Z5143 u78 78),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2067,Z6214,Z2067,Z2067⟩,⟨(R (R Z2971 u26 26) u62 62),Z7025,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4304,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1509,Z5381,Z1509,Z1509⟩,⟨(R u107 Z2271 107),Z6438,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3213 64),(R (R Z7357 u16 16) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z883,(R (R Z4719 u56 56) u120 120),Z883,Z883⟩,⟨Z1659,(R (R Z5676 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2496 49),(R Z6784 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,(R Z7536 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R Z7601 u94 94),(R u65 Z26 65)⟩,⟨(R u87 Z980 87),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1771,(R (R Z5734 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z6824,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3719,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1112,Z4997,Z1112,Z1112⟩,⟨Z1967,Z6006,Z1967,Z1967⟩,⟨(R u113 Z2712 113),Z6959,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4060,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z5204 u56 56) u120 120),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2178,(R Z6272 u16 16),Z2178,Z2178⟩,⟨(R u107 Z3033 107),(R Z7140 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4502,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R Z5447 u86 86),Z1578,Z1578⟩,⟨(R u109 Z2316 109),(R Z6538 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3322,Z7418,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R Z7652 u94 94),(R u1 Z43 1)⟩,⟨Z1003,(R Z4851 u72 72),Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z5773,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6869,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1184 87),Z5042,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1991,Z6072,Z1991,Z1991⟩,⟨(R u126 Z2777 126),Z6977,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4144 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1409 u92 92),Z5262,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z6318,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3092,(R Z7260 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z750,Z4578,Z750,Z750⟩,⟨Z1604,(R Z5478 u86 86),Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z6587 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3382,(R Z7449 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,Z7708,(R u1 Z104 1)⟩,⟨Z1034,(R Z4897 u72 72),Z1034,Z1034⟩,⟨Z1873,(R (R Z5819 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6910,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3842,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u87 Z1200 87),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2047,Z6140,Z2047,Z2047⟩,⟨Z2893,(R Z7003 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z542 107),Z4224,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1437 u26 26),(R Z5316 u86 86),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2243 43),(R Z6412 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3147 109),(R Z7326 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4680 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1625,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6726,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3433,(R Z7502 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3671,(R Z7777 u94 94),Z158⟩,⟨Z1096,Z4934,Z1096,Z1096⟩,⟨(R u45 Z1904 45),(R (R Z5859 u56 56) u120 120),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2668,Z6933,Z2668,Z2668⟩⟩,⟨⟨Z344,(R Z3976 u72 72),Z344,Z344⟩,⟨(R Z1276 u26 26),(R Z5149 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2086,(R Z6238 u16 16),Z2086,Z2086⟩,⟨(R u126 Z2983 126),(R (R Z7059 u16 16) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z596,(R Z4336 u86 86),Z596,Z596⟩,⟨(R Z1515 u94 94),(R (R Z5393 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2275 107),(R Z6453 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3255,(R (R Z7364 u16 16) u94 94),Z3255,Z3255⟩⟩,⟨⟨(R Z907 u26 26),(R Z4741 u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5689 u56 56) u120 120),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2506 113),Z6794,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z7570,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7576,(R u1 Z6 1)⟩,⟨Z936,(R (R Z4751 u72 72) u78 78),Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5697,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6806,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z164,Z3682,(R Z7784 u94 94),Z164⟩,⟨Z1101,Z4951,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5962,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u120 120),Z6938,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z356,(R Z4004 u72 72),Z356,Z356⟩,⟨(R u90 Z1284 90),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6248 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2988 90),(R Z7097 u92 92),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4356 u56 56) u86 86) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1522,Z5407,Z1522,Z1522⟩,⟨(R u45 Z2299 45),Z6464,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z7390 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7612,(R u65 Z31 65)⟩,⟨Z992,(R (R Z4802 u72 72) u86 86),Z992,Z992⟩,⟨Z1779,(R (R Z5743 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6842 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1118,Z5009,Z1118,Z1118⟩,⟨Z1975,(R Z6038 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6964,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4092,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1362,(R Z5217 u86 86),Z1362,Z1362⟩,⟨Z2203,(R Z6284 u16 16),Z2203,Z2203⟩,⟨(R u107 Z3044 107),(R Z7181 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4537 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1588,(R Z5454 u86 86),Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z6554 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,Z7426,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3598,(R Z7657 u94 94),(R u65 Z64 65)⟩,⟨Z1008,(R Z4861 u72 72),Z1008,Z1008⟩,⟨Z1849,(R (R Z5779 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z6888,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z3800,Z255,Z255⟩,⟨(R u87 Z1189 87),(R (R Z5053 u56 56) u120 120),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,Z6102,Z2006,Z2006⟩,⟨(R (R Z2809 u23 23) u56 56),Z6988,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4166 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1419,(R (R Z5273 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z6352,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7297 u16 16) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z772,Z4628,Z772,Z772⟩,⟨(R u87 Z1609 87),(R Z5487 u86 86),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6616,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3394,(R Z7457 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R (R Z7736 u92 92) u94 94),(R u65 Z118 65)⟩,⟨(R Z1040 u92 92),(R (R Z4906 u78 78) u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1881,(R (R Z5832 u56 56) u120 120),Z1881,Z1881⟩,⟨Z2642,(R Z6918 u16 16),Z2642,Z2642⟩⟩,⟨⟨Z302,Z3854,Z302,Z302⟩,⟨Z1218,(R (R Z5094 u78 78) u86 86),Z1218,Z1218⟩,⟨Z2053,Z6174,Z2053,Z2053⟩,⟨(R u113 Z2934 113),Z7009,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4240 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1471,Z5358,Z1471,Z1471⟩,⟨(R u43 Z2248 43),Z6422,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7334 u16 16) u94 94),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4696 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1632 64),Z5662,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2482 u128 128),(R Z6755 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3451,(R (R Z7522 u92 92) u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R (R Z7588 u92 92) u94 94),(R u65 Z19 65)⟩,⟨Z960,(R (R Z4758 u72 72) u78 78),Z960,Z960⟩,⟨Z1742,(R (R Z5704 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z6810,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z3707,(R Z7789 u94 94),Z176⟩,⟨Z1105,(R Z4957 u86 86),Z1105,Z1105⟩,⟨Z1955,Z5982,Z1955,Z1955⟩,⟨Z2681,Z6942,Z2681,Z2681⟩⟩,⟨⟨Z363,(R Z4028 u72 72),Z363,Z363⟩,⟨Z1306,(R Z5184 u78 78),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6256 u16 16) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z7103,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z622 45),Z4470,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R Z5412 u56 56) u120 120),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 Z2308 45),Z6486,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3283 64),Z7406,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,Z7628,(R u1 Z36 1)⟩,⟨Z996,(R (R Z4812 u72 72) u86 86),Z996,Z996⟩,⟨Z1784,Z5755,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6850 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1177 87),Z5018,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1983,Z6050,Z1983,Z1983⟩,⟨Z2734,Z6968,Z2734,Z2734⟩⟩,⟨⟨Z455,(R (R Z4106 u56 56) u120 120),Z455,Z455⟩,⟨Z1383,Z5247,Z1383,Z1383⟩,⟨(R u43 Z2212 43),Z6300,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3061,Z7215,Z3061,Z3061⟩⟩,⟨⟨Z696,Z4552,Z696,Z696⟩,⟨(R Z1596 u23 23),(R Z5461 u86 86),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2326 109),(R Z6574 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z7432,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,Z7678,(R u65 Z68 65)⟩,⟨Z1019,(R Z4867 u72 72),Z1019,Z1019⟩,⟨Z1856,(R (R Z5792 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6897,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z3817,Z263,Z263⟩,⟨(R u87 Z1193 87),(R Z5067 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,Z6116,Z2021,Z2021⟩,⟨Z2827,(R Z6995 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1423,Z5297,Z1423,Z1423⟩,⟨(R u107 Z2236 107),Z6372,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3121 45),(R Z7307 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z776,Z4650,Z776,Z776⟩,⟨(R u87 Z1613 87),(R Z5494 u86 86),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6718,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3403,Z7464,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7769 u94 94),(R u65 Z128 65)⟩,⟨(R Z1064 u23 23),(R Z4913 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1885,(R (R Z5843 u56 56) u120 120),Z1885,Z1885⟩,⟨(R Z2651 u56 56),(R (R Z6923 u16 16) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z323 u23 23),Z3866,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5135 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2060,(R Z6198 u94 94),Z2060,Z2060⟩,⟨Z2949,Z7016,Z2949,Z2949⟩⟩,⟨⟨Z579,Z4292,Z579,Z579⟩,⟨Z1503,Z5377,Z1503,Z1503⟩,⟨(R u43 Z2252 43),Z6432,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4712 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1640 64),(R (R Z5668 u56 56) u120 120),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2491 49),(R Z6773 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R Z7533 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7598 u94 94),(R u65 Z23 65)⟩,⟨Z970,(R (R (R (R Z4764 u56 56) u72 72) u78 78) u120 120),Z970,Z970⟩,⟨Z1756,Z5716,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z6819 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z187,Z3713,Z187,Z187⟩,⟨Z1109,(R Z4963 u86 86),Z1109,Z1109⟩,⟨Z1964,(R Z5996 u94 94),Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R Z6950 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z372,(R Z4040 u72 72),Z372,Z372⟩,⟨(R u90 Z1353 90),Z5196,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2175,(R Z6266 u16 16),Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R Z7137 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4498 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1573,(R Z5444 u86 86),Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z6518,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R Z7414 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z7647 u92 92),(R u1 Z40 1)⟩,⟨Z1000,(R Z4846 u72 72),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R (R Z5764 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),(R Z6854 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1181 87),Z5031,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1988,(R Z6062 u92 92),Z1988,Z1988⟩,⟨(R Z2759 u62 62),Z6974,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z477,(R Z4124 u78 78),Z477,Z477⟩,⟨Z1403,Z5255,Z1403,Z1403⟩,⟨(R u43 Z2223 43),(R Z6312 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3070 64),(R (R Z7248 u92 92) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4574 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1601,(R Z5472 u86 86),Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z6584 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R (R Z7444 u92 92) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7698 u94 94),(R u1 Z89 1)⟩,⟨Z1027,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1027,Z1027⟩,⟨Z1863,Z5810,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6905,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨(R u87 Z1197 87),(R Z5078 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,(R Z6132 u92 92),Z2043,Z2043⟩,⟨(R u87 Z2832 87),(R Z6999 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4188 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1433,Z5306,Z1433,Z1433⟩,⟨(R u107 Z2240 107),Z6404,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7322 u16 16) u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z822,(R (R Z4660 u56 56) u120 120),Z822,Z822⟩,⟨Z1617,(R Z5500 u86 86),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6723,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3417,(R Z7492 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3654,(R Z7773 u94 94),Z146⟩,⟨(R u87 Z1082 87),Z4927,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1889,(R (R Z5853 u56 56) u120 120),Z1889,Z1889⟩,⟨Z2662,(R Z6928 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u87 Z340 87),Z3881,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2076,Z6218,Z2076,Z2076⟩,⟨(R (R Z2972 u26 26) u62 62),Z7027,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z589,(R Z4326 u86 86),Z589,Z589⟩,⟨Z1510,Z5384,Z1510,Z1510⟩,⟨(R u107 Z2272 107),Z6440,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3220 64),(R (R Z7360 u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4720 u56 56) u120 120),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5683 u56 56) u120 120),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2499 49),Z6786,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3463,(R Z7537 u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R Z7602 u94 94),(R u65 Z27 65)⟩,⟨Z986,(R Z4781 u72 72),Z986,Z986⟩,⟨Z1772,Z5737,Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6825,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z191,Z3721,Z191,Z191⟩,⟨Z1113,(R (R Z4998 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z6960,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4062 u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5207,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2195,(R Z6274 u16 16),Z2195,Z2195⟩,⟨(R u107 Z3035 107),(R Z7141 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4504,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1579,(R Z5449 u86 86),Z1579,Z1579⟩,⟨(R u109 Z2317 109),(R Z6540 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3323,Z7419,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R Z7653 u94 94),(R u1 Z44 1)⟩,⟨Z1004,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1004,Z1004⟩,⟨(R u107 Z1828 107),Z5774,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6870,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨(R u87 Z1185 87),(R (R Z5043 u56 56) u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1993,Z6074,Z1993,Z1993⟩,⟨(R (R Z2783 u86 86) u120 120),Z6978,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4152 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1410 u92 92),(R (R Z5264 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),Z6320,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3099 u128 128),(R Z7261 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z752,Z4600,Z752,Z752⟩,⟨Z1605,(R Z5480 u86 86),Z1605,Z1605⟩,⟨(R u45 Z2336 45),(R Z6588 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,(R Z7453 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z113,Z3617,Z7718,Z113⟩,⟨(R Z1036 u92 92),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1875,(R (R Z5824 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z6911,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3843,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1201,(R Z5085 u78 78),Z1201,Z1201⟩,⟨Z2048,Z6156,Z2048,Z2048⟩,⟨(R u49 Z2902 49),(R Z7004 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4230,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1439 u26 26),(R Z5317 u86 86),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2244 43),(R Z6414 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),(R Z7327 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4684,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1626,(R Z5507 u86 86),Z1626,Z1626⟩,⟨Z2435,Z6736,Z2435,Z2435⟩,⟨Z3434,(R Z7503 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R Z7778 u94 94),Z159⟩,⟨Z1097,Z4941,Z1097,Z1097⟩,⟨(R u45 Z1905 45),Z5861,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2669,Z6934,Z2669,Z2669⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z3980 u72 72) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1278 u26 26),(R Z5151 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z6240 u16 16),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u126 Z2984 126),Z7069,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z602,(R Z4346 u86 86),Z602,Z602⟩,⟨(R Z1516 u94 94),(R (R Z5399 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2276 107),(R Z6454 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3258 u128 128),(R (R Z7365 u16 16) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4743 u72 72),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5690,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6796 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7571,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35211 ok35211)
