import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 57349) (lf 57349)) (node (lf 33538393350187) (lf 1116998271643877440) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 9298276001523035996206) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 7674701293364533772296) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3350935) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 116559775957036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 9150593983432754987092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 8560081973902582349860) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 1405158271937331224) (lf 138553498501216) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2023641) (lf 1062965521542905892) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 9445831937515448074282) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 16644333688) (lf 1351843) (lf 1351843)) (node (lf 7084410014100092207262) (lf 7600878300367170224158) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8389369941) (lf 127558314950716) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 9445831973799331790956) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597579) (lf 3440927) (lf 1597579) (lf 1597579)) (node (lf 11879686309) (lf 112163273293900) (lf 11879686309) (lf 11879686309)) (node (lf 114912455598217) (lf 9298167919530025418806) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 8707601871202370748430) (lf 6912794663) (lf 6912794663))) (node (node (lf 1679533) (lf 3359055) (lf 1679533) (lf 1679533)) (node (lf 12953460909) (lf 102266795671606) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 122604673794056) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484301) (lf 9445588739837034741796) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759301653) (lf 3391869) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 7527046284777389129752) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 950357389318963242) (lf 5973385241) (lf 5973385241)) (node (lf 139104933028083) (lf 9002893910262034235440) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10846928735012479320070) (lf 918841536568459288) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362575929) (lf 9298059819944828796958) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 1153044112905076798) (lf 778271) (lf 778271)) (lf 114852675792889672658419772))) (node (node (node (lf 13221666949) (lf 3162411) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 95667712540696) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 9298167921729048674362) (lf 15772262603) (lf 15772262603)) (node (lf 1621361843598295112) (lf 1071934784022216718) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 927828394254614662) (lf 3359067) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443138197) (lf 12483280954) (lf 16443138197) (lf 16443138197)) (node (lf 1008921229322191048) (lf 116008006680590) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040943791) (lf 1044926379994873894) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302683) (lf 10201096216) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 837753102030815256) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1071979318270083114) (lf 16711884953) (lf 16711884953)) (node (lf 8523817079) (lf 1153029265336860728) (lf 8523817079) (lf 8523817079))) (node (node (lf 15637733513) (lf 878304193461829676) (lf 15637733513) (lf 15637733513)) (node (lf 565315) (lf 9150422824656682041388) (lf 565315) (lf 565315)) (node (lf 942183) (lf 639585917903945736) (lf 942183) (lf 942183)) (lf 69826975227967))) (node (node (node (lf 40133852209159) (lf 3309875) (lf 40133852209159) (lf 40133852209159)) (node (lf 105015240155279) (lf 105563719991326) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432139) (lf 9298167925027583557696) (lf 14027432139) (lf 14027432139)) (node (lf 8255283307) (lf 1153002877057728532) (lf 8255283307) (lf 8255283307))) (node (node (lf 46730922074117) (lf 3178857) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307581975) (lf 113263388508236) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 1062965520469164052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 15906709713) (lf 1153014971685601322) (lf 15906709713) (lf 15906709713))) (node (node (lf 105014031999119) (lf 12885450816) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638307647519) (lf 9298275989428408090648) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827027) (lf 1062972119417978928) (lf 1827027) (lf 1827027)) (node (lf 70926621024313) (lf 1098992666072973372) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 90067113590792198824411146) (lf 864791194952532022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747289221) (lf 9150422825756193669166) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 792708304966385672) (lf 1990819) (lf 1990819)) (lf 70926620958785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 105564056043584) (lf 59927477723179) (lf 59927477723179)) (node (lf 40136939708425) (lf 8264979114614571089974) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 8707800026287440527368) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269899) (lf 3178821) (lf 1269899) (lf 1269899)) (node (lf 1369129474381430828) (lf 11543756844) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100949364644899552838074382) (lf 9298276029010826690656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 801730897652367396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84022336846697872777953286) (lf 3178869) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399027) (lf 16912466044) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 1153037514090479652) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 1153018270220484656) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351717) (lf 16912449603) (lf 1351717) (lf 1351717)) (node (lf 864796144030826654) (lf 7527109338470707314718) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980386013) (lf 129757338239036) (lf 16980386013) (lf 16980386013)) (lf 16980599019))) (node (node (node (lf 2483101701) (lf 3178789) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 116561319805012) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 9150449853951027707962) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 7231889366900686536718) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879698046982) (lf 3293521) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11289920815357227327522) (lf 123157516910646) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12396644407632502292552) (lf 1062972116733624328) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1957999) (lf 8781713118765142343716) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 3539325) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 774702707247513624) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901705) (lf 122606955495466) (lf 8120901705) (lf 8120901705)) (node (lf 16443662549) (lf 9445795912016963928112) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282355879) (lf 1116999920173121560) (lf 12282355879) (lf 12282355879)) (node (lf 4362543153) (lf 927828393113272350) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1153037516237963332) (lf 1843297) (lf 1843297)) (lf 141304224768245))) (node (node (node (lf 2617319431) (lf 3375405) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 109961363914776) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634004080183119200394) (lf 8265042170506912530496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 6493992585651732906004) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16376021140) (lf 116561118134336) (lf 16376021140) (lf 16376021140)) (node (lf 942163) (lf 1044957718626762766) (lf 942163) (lf 942163)) (node (lf 1076488969238724782) (lf 792726996664057898) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671579283) (lf 13087522846) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956091) (lf 8265042148516679974936) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 1153044111562899498) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 1062953972912341052) (lf 8523800631) (lf 8523800631))) (node (node (lf 15637815433) (lf 1008913530458210348) (lf 15637815433) (lf 15637815433)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349)) (lf 115457138711701987074490430))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96218744414351) (lf 116558836432926) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432133) (lf 1135012667670364224) (lf 14027432133) (lf 14027432133)) (node (lf 109412288176133265261412394) (lf 765702100364902436) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10268876947) (lf 3309929) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 138552156323916) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 950352990869733412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 15906513073) (lf 1044928579018129450) (lf 15906513073) (lf 15906513073))) (node (node (lf 999903581552427150) (lf 13690830915) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 96114251527134608856891438) (lf 8264916051025648255006) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1728715) (lf 1153044111965552688) (lf 1728715) (lf 1728715)) (node (lf 113643491687329514818043960) (lf 1099005860212703292) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 90068884532267569981440010) (lf 1135014320695902262) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670170696942895236) (lf 7600923345159537033262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 7674647250169005228040) (lf 7315726437) (lf 7315726437)) (lf 17249050849)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 59927477723173) (lf 1008916280780783688) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 864791192469504054) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 9003074032256896827400) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 167130062790700) (lf 109962840309806) (lf 167130062790700) (lf 167130062790700)) (node (lf 131405532717199) (lf 116009886015530) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 882795691481989156) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282175639) (lf 3408249) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 7379409281792660979736) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 1004399485067329574) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 1044931877553012784) (lf 2007157) (lf 2007157))) (node (node (lf 1315106069256880132) (lf 1597566) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356260913) (lf 9297996769550045495326) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810645) (lf 134155384815676) (lf 1810645) (lf 1810645)) (lf 1135045111048913082))) (node (node (node (lf 1122437) (lf 3309861) (lf 1122437) (lf 1122437)) (node (lf 61026184060971) (lf 1135030264486920288) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769480) (lf 9150485882748046737466) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 7231916388498450808846) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3473749) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 105565599039546) (lf 12282388627) (lf 12282388627)) (node (lf 14027448525) (lf 950349690858405902) (lf 14027448525) (lf 14027448525)) (node (lf 69826438291535) (lf 765703200144965670) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 84122707067016) (lf 3441023) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738222026797) (lf 9150368770466037219352) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368585) (lf 1004410480452206634) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 1153019369732145202) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15503646887) (lf 819741998096760862) (lf 15503646887) (lf 15503646887)) (node (lf 96718788228421268288241712) (lf 9298275992726942973982) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1013431976714764496) (lf 1071986468652433516) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1153060609606975724))) (node (node (node (lf 10134560903) (lf 3244337) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 123155503644696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710789) (lf 9298077853035035983936) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016101) (lf 792714902036152340) (lf 16712016101) (lf 16712016101))) (node (node (lf 3422724115) (lf 3473761) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930803) (lf 12885934144) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 1071979316391034894) (lf 1990867) (lf 1990867)) (node (lf 16040960177) (lf 8560081977201117233194) (lf 16040960177) (lf 16040960177))) (node (node (lf 12550627467) (lf 13087653934) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956079) (lf 9298077831044803428376) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007691) (lf 116010288382000) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 936856480001851452) (lf 16577880247) (lf 16577880247))) (node (node (lf 127554490237064) (lf 878307492130979886) (lf 127554490237064) (lf 127554490237064)) (node (lf 55531042054213) (lf 9298276000423524368428) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925351) (lf 7674584199774221926408) (lf 1925351) (lf 1925351)) (lf 70927023841377))) (node (node (node (lf 110511187370119) (lf 3506491) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971407) (lf 10604232734) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480325) (lf 1008916276150272072) (lf 15906480325) (lf 15906480325)) (node (lf 15906726059) (lf 7674611236765148987428) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253525) (lf 3195245) (lf 1253525) (lf 1253525)) (node (lf 1107989974220161190) (lf 136353267253326) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778329) (lf 1004400584444756004) (lf 778329) (lf 778329)) (node (lf 17248690353) (lf 1153014971685634090) (lf 17248690353) (lf 17248690353))) (node (node (lf 6510092319) (lf 14227767331) (lf 6510092319) (lf 6510092319)) (node (lf 106115691405471) (lf 7084333437505344225310) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 14965768248) (lf 1663131) (lf 1663131)) (node (lf 141303956283609) (lf 1153051255569743932) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 129205167055019) (lf 1008908582051905594) (lf 129205167055019) (lf 129205167055019)) (node (lf 6912811079) (lf 9298023799943902789678) (lf 6912811079) (lf 6912811079)) (node (lf 7852630117) (lf 855758700152324104) (lf 7852630117) (lf 7852630117)) (lf 17249018049)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 954875284275494988) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135164195684672269221896) (lf 927841587252805686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 6493920524759159963662) (lf 7047274535) (lf 7047274535))) (node (node (lf 1417355) (lf 3375437) (lf 1417355) (lf 1417355)) (node (lf 1450159) (lf 123156980039726) (lf 1450159) (lf 1450159)) (node (lf 8781650092566125297806) (lf 950352988990685192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726061) (lf 1071946878650122276) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282224791) (lf 3539321) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 9297870665461944008728) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 1062972118746890278) (lf 1777753) (lf 1777753)) (node (lf 66528306045013) (lf 1153018270220517424) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1351813) (lf 878301993096364056) (lf 1351813) (lf 1351813)) (node (lf 70922862583865) (lf 7822284265248361283614) (lf 70922862583865) (lf 70922862583865)) (node (lf 1826911) (lf 140752454680636) (lf 1826911) (lf 1826911)) (lf 70926889558077))) (node (node (node (lf 1220741) (lf 3227943) (lf 1220741) (lf 1220741)) (node (lf 61027123601455) (lf 136352529105016) (lf 61027123601455) (lf 61027123601455)) (node (lf 7181279307) (lf 9150503897146556252218) (lf 7181279307) (lf 7181279307)) (node (lf 1621361843598311524) (lf 855761998687207438) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 113810124955783) (lf 3408215) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213631667) (lf 116560715481146) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 1004396184921784334) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503516619794991923246) (lf 91263492096038) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118757524684936) (lf 1335363) (lf 118757524684936) (lf 118757524684936)) (node (lf 1423172670715281452) (lf 7527109335172172431384) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16711950553) (lf 1044957720505810986) (lf 16711950553) (lf 16711950553)) (node (lf 16980549845) (lf 127550328635448) (lf 16980549845) (lf 16980549845))) (node (node (lf 11208532105) (lf 1134996726899245086) (lf 11208532105) (lf 11208532105)) (node (lf 17181450430) (lf 9150404810258172526636) (lf 17181450430) (lf 17181450430)) (node (lf 843877) (lf 1153051261945249900) (lf 843877) (lf 843877)) (lf 1153060609204256988))) (node (node (node (lf 11208351879) (lf 3162419) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221931) (lf 94568603549726) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249052440094493458500) (lf 8265096213702441074752) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1908937) (lf 1062930883168108564) (lf 1908937) (lf 1908937))) (node (node (lf 12013756563) (lf 3195235) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 123158724870216) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 950352989795991572) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248936145) (lf 9445525692740786323498) (lf 17248936145) (lf 17248936145))) (node (node (lf 1302559) (lf 12482797626) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 954846692342661144) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 1004410480854859824) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 1098986069003108412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32438747504683) (lf 1008913530592428078) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115943859833552900) (lf 8264961095818015064110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 6494019600652427411464) (lf 1990891) (lf 1990891)) (lf 70927023611969))) (node (node (node (lf 13490004101) (lf 3244349) (lf 13490004101) (lf 13490004101)) (node (lf 131404458745999) (lf 105564659515436) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523106831) (lf 1008918475173527628) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 9445498667844487168036) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220741) (lf 3162479) (lf 1220741) (lf 1220741)) (node (lf 35737953558553) (lf 136353669906516) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 1004407181514620964) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153052362329948336) (lf 8707908131370195288106) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 303139) (lf 15033172003) (lf 303139) (lf 303139)) (node (lf 105015911309487) (lf 783713205037154334) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321749) (lf 122608297689148) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933528) (lf 9445795919713545322558) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8633913990596238000266) (lf 918841539252813888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893181639) (lf 8265096203806836424750) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 1062924286098374664) (lf 7852564517) (lf 7852564517)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 1116999922857476160) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503777927) (lf 1116988373556199470) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885902347) (lf 3375425) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 123156845821996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 9298167936022699835476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478765) (lf 8707655926492527198244) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2080579607) (lf 3359091) (lf 2080579607) (lf 2080579607)) (node (lf 1405189058732695606) (lf 15033417824) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777815) (lf 1062972118612672548) (lf 1777815) (lf 1777815)) (node (lf 7986896947) (lf 96761050234928) (lf 7986896947) (lf 7986896947))) (node (node (lf 1368227) (lf 16643981379) (lf 1368227) (lf 1368227)) (node (lf 864796144299327662) (lf 7822239229252087496734) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8389369933) (lf 129749620514876) (lf 8389369933) (lf 8389369933)) (node (lf 8389615675) (lf 9445831974898843418734) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 1008922877850550356) (lf 15906250925) (lf 15906250925)) (node (lf 119310502109321) (lf 1008906380545622070) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 747675607495917582) (lf 16040927463) (lf 16040927463))) (node (node (lf 112161729888388) (lf 3408207) (lf 112161729888388) (lf 112161729888388)) (node (lf 1581233) (lf 105565330604086) (lf 1581233) (lf 1581233)) (node (lf 53331750412365) (lf 950373879711924232) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484269) (lf 8707745998485074772004) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 3416479) (lf 3825410071) (lf 3825410071)) (node (lf 138001260109995) (lf 8264916047727113371672) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 116009885696042) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 8707908134668730171440) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10847144912193109418018) (lf 954870333587488792) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 70922862567481) (lf 9150503881753393463326) (lf 70922862567481) (lf 70922862567481)) (node (lf 1843423) (lf 1062965523690389572) (lf 1843423) (lf 1843423)) (lf 114852675792889672658288700))) (node (node (node (lf 13221798021) (lf 3195179) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743823) (lf 100065759117336) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980235) (lf 1008908579568877626) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 1098956382189092878) (lf 16712016103) (lf 16712016103))) (node (node (lf 927837190347636870) (lf 3391835) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16443023509) (lf 109964048269376) (lf 16443023509) (lf 16443023509)) (node (lf 1728595) (lf 122605076447246) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1062940778772791334) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269907) (lf 13087473688) (lf 1269907) (lf 1269907)) (node (lf 35738356244535) (lf 8265006119719660945432) (lf 35738356244535) (lf 35738356244535)) (node (lf 778333) (lf 1098994318964588586) (lf 778333) (lf 778333)) (node (lf 8121147447) (lf 1153051255569743928) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879620745) (lf 878307491996762156) (lf 11879620745) (lf 11879620745)) (node (lf 581699) (lf 837764097147093036) (lf 581699) (lf 581699)) (node (lf 942187) (lf 7674485120582419595272) (lf 942187) (lf 942187)) (lf 115457138711704186634747998))) (node (node (node (lf 40133852209157) (lf 3326259) (lf 40133852209157) (lf 40133852209157)) (node (lf 131404458762415) (lf 109961766567966) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980293) (lf 1008911878103760960) (lf 13758980293) (lf 13758980293)) (node (lf 7315742795) (lf 6272640672762163413028) (lf 7315742795) (lf 7315742795))) (node (node (lf 1243006692703223812) (lf 3211625) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 65425170161703) (lf 116561923440716) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771141) (lf 1062972117538930708) (lf 134704738771141) (lf 134704738771141)) (node (lf 15906709681) (lf 855777391849996330) (lf 15906709681) (lf 15906709681))) (node (node (lf 999886538786652302) (lf 13087801408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672815) (lf 1116976278928293912) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827019) (lf 1071979318672736304) (lf 1827019) (lf 1827019)) (node (lf 66527500640313) (lf 1153035862406725692) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 90068884532267570048622626) (lf 878307492667850806) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670172896167502018) (lf 837765196658720814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 792708305234821128) (lf 1597603) (lf 1597603)) (lf 17249050873)))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 107215269642304) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874311) (lf 9150422830154240180278) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 8781587002582412951560) (lf 16443547845) (lf 16443547845))) (node (node (lf 1400971) (lf 3195205) (lf 1400971) (lf 1400971)) (node (lf 1369129474381430828) (lf 100067235512366) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912858300559) (lf 1117015861346893920) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788191944845590604) (lf 90163980468260) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893331) (lf 3195253) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399019) (lf 6346391613663047041048) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 1153044111160246308) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 855780690384879664) (lf 16443662515) (lf 16443662515))) (node (node (lf 1315075282931302404) (lf 16913031292) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 860289795624386718) (lf 7600896314765679738910) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843421) (lf 130856044576828) (lf 1843421) (lf 1843421)) (lf 16980598971))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 1117015865977405536) (lf 26941189349415) (lf 26941189349415)) (node (lf 7969930299079227113608) (lf 864793391492759610) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 8707628892800135020558) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105863866925062) (lf 3375445) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11289920813158002606098) (lf 136351656640566) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1513254010252525640) (lf 1071979315988381704) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69826438324303) (lf 9003074047650059616292) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3825410057) (lf 3359103) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998013082) (lf 7527055291976643887128) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 950363986388828202) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028069) (lf 9445831940813982957616) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745419399) (lf 1135014318682636312) (lf 11745419399) (lf 11745419399)) (node (lf 70922862534705) (lf 8265096195010743402526) (lf 70922862534705) (lf 70922862534705)) (node (lf 8657838161) (lf 1062972121565462608) (lf 8657838161) (lf 8657838161)) (lf 141304224719085))) (node (node (node (lf 2617368583) (lf 3457327) (lf 2617368583) (lf 2617368583)) (node (lf 61027123585063) (lf 112160387203096) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 9298059838636526469184) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 738671706776043540) (lf 16712016101) (lf 16712016101))) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 134152365310100) (lf 123158187999296) (lf 134152365310100) (lf 134152365310100)) (node (lf 679955) (lf 1062965520066510862) (lf 679955) (lf 679955)) (node (lf 16040960233) (lf 792726996932493354) (lf 16040960233) (lf 16040960233))) (node (node (lf 10671579275) (lf 11544059948) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211743) (lf 9150485864056349065240) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 1004400585250062384) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 1071961172301299772) (lf 16712130803) (lf 16712130803))) (node (node (lf 96768164659336) (lf 1116999921515298860) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663171) (lf 9150593961442522431532) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 6272631650169745866760) (lf 1990885) (lf 1990885)) (lf 115457101795695841518534718))) (node (node (node (lf 1188989885655097350) (lf 3178809) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 131403384971431) (lf 123155906297886) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832771277) (lf 8265096218100487585864) (lf 14832771277) (lf 14832771277)) (node (lf 16040960235) (lf 765702100633337892) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220755) (lf 3342697) (lf 1220755) (lf 1220755)) (node (lf 135802505322675) (lf 13691240524) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 1004396186398179364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248886993) (lf 1062942977796046890) (lf 17248886993) (lf 17248886993))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856825886) (lf 774706005782396958) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2056403) (lf 116010422599730) (lf 2056403) (lf 2056403)) (node (lf 113643749955258445145505848) (lf 1153049056546455612) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102816082665643) (lf 107214598553654) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412670172895966150788) (lf 7822284274044454305838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 74770817679368) (lf 7852597349) (lf 7852597349)) (lf 17249050817)))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059428) (lf 1135017070347386952) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 8265042165009354391606) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 9445795890026731372552) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3293511) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 112161863598126) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 122607358337072) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944442740780) (lf 936838887815741476) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 7526983234382605828120) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 116009617293350) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 1062946276330930224) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10773348923200854310916) (lf 878288798956634136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592317) (lf 837756400565698590) (lf 4362592317) (lf 4362592317)) (node (lf 16980353229) (lf 140746078969916) (lf 16980353229) (lf 16980353229)) (lf 2072701))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 34637904994343) (lf 123158389571680) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443753096) (lf 900822188511789114) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755017) (lf 8707655914397899292686) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955787) (lf 3490133) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308953267) (lf 109963645616186) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573321) (lf 1004392886386851854) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438094895) (lf 8707628905994274553894) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972861642219094152) (lf 3473791) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311931) (lf 7527091320773662916632) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711885013) (lf 950373881993625642) (lf 16711885013) (lf 16711885013)) (node (lf 16712114405) (lf 8707718984583891894322) (lf 16712114405) (lf 16712114405))) (node (node (lf 15503515783) (lf 837756396606275614) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744817) (lf 6715398563727063498796) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942040) (lf 1099008065611399276) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1153060609606975708))) (node (node (node (lf 11208302727) (lf 3260721) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510375) (lf 136349643374616) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 918839885556187200) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 792714902304587796) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 112163608428616) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 1099000914155307022) (lf 1728659) (lf 1728659)) (node (lf 17248936169) (lf 8707655929791062081578) (lf 17248936169) (lf 17248936169))) (node (node (lf 1269909) (lf 12214362166) (lf 1269909) (lf 1269909)) (node (lf 69823350956063) (lf 8265069170114444247064) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 122607358148656) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 1044942872669356092) (lf 16577781943) (lf 16577781943))) (node (node (lf 127555161342088) (lf 918841538044854318) (lf 127555161342088) (lf 127555161342088)) (node (lf 55531042086981) (lf 1116987274044571692) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 8707601867903835865096) (lf 1990887) (lf 1990887)) (lf 70927023841345))) (node (node (node (lf 13490004103) (lf 3522875) (lf 13490004103) (lf 13490004103)) (node (lf 105015105872015) (lf 95669054717996) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 1135017065716875336) (lf 15906611405) (lf 15906611405)) (node (lf 16846282987) (lf 8560054952304818077732) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295441557) (lf 3244397) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220161174) (lf 138552290541646) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729159) (lf 122606552809508) (lf 729159) (lf 729159)) (node (lf 1153052362330144976) (lf 8707718980185845383210) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 6510092313) (lf 14228414548) (lf 6510092313) (lf 6510092313)) (node (lf 106115691372719) (lf 7527055295275178770462) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056347) (lf 104459175182392) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360920) (lf 1153052355081388092) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6862972516324592599178) (lf 1008913531397734458) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 4899528711) (lf 864786794422992942) (lf 4899528711) (lf 4899528711)) (node (lf 7315693637) (lf 882780298319200264) (lf 7315693637) (lf 7315693637)) (lf 141303956119745)))) (node (node (node (node (lf 1597575) (lf 3375385) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 1008918479804039244) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485877768) (lf 8265096208204882935862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 666610814203101198) (lf 7449927751) (lf 7449927751))) (node (node (lf 1679499) (lf 3391821) (lf 1679499) (lf 1679499)) (node (lf 12953460911) (lf 136351119769646) (lf 12953460911) (lf 12953460911)) (node (lf 8781650092566125265038) (lf 1004396184519131144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 1098968476816998436) (lf 16980484325) (lf 16980484325))) (node (node (lf 12282159239) (lf 3187075) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610995) (lf 711652312464211992) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288981) (lf 1071979318001647654) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 7231979457584931782704) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1876133) (lf 878304192119652376) (lf 1876133) (lf 1876133)) (node (lf 4362592305) (lf 8265006123018195828766) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 1044957721847988286) (lf 794719) (lf 794719)) (lf 70926889492541))) (node (node (node (lf 1351813) (lf 3260711) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 138551552360572) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996939) (lf 9150512904345811009594) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 882783596854083598) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 113811198697607) (lf 3424599) (lf 113811198697607) (lf 113811198697607)) (node (lf 8929061901273685835922) (lf 123157785346106) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027432137) (lf 950356287928270862) (lf 14027432137) (lf 14027432137)) (node (lf 13503584176538449985582) (lf 855775192826740774) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 118757524668552) (lf 107212584542232) (lf 118757524668552) (lf 118757524668552)) (node (lf 11658900736126696767532) (lf 8264979098121896673304) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15101272217) (lf 1062965521945559082) (lf 15101272217) (lf 15101272217)) (node (lf 16443547861) (lf 129749620326456) (lf 16443547861) (lf 16443547861))) (node (node (lf 15637733541) (lf 1135014319085289502) (lf 15637733541) (lf 15637733541)) (node (lf 140750441922736) (lf 819749698637578284) (lf 140750441922736) (lf 140750441922736)) (node (lf 876645) (lf 1099009165928333422) (lf 876645) (lf 876645)) (lf 70927023792239))) (node (node (node (lf 13355835527) (lf 3195187) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155303) (lf 95668115193886) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285802504266) (lf 9298113881832055013440) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16712016073) (lf 855765297222090772) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 136352864600136) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 1004396185324437524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248936113) (lf 8707664936990316838954) (lf 17248936113) (lf 17248936113))) (node (node (lf 4228112399) (lf 13087752250) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 9150593950447406153752) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810635) (lf 1004417077924724784) (lf 1810635) (lf 1810635)) (node (lf 66528440295481) (lf 1153029265336860732) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 58826892337163) (lf 1135002774548742190) (lf 58826892337163) (lf 58826892337163)) (node (lf 117111747322053) (lf 819750798149206062) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 765686707470549000) (lf 1925315) (lf 1925315)) (lf 70926889590881))) (node (node (node (lf 13490135177) (lf 3277117) (lf 13490135177) (lf 13490135177)) (node (lf 7010555477762724118670) (lf 109962706092076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806735) (lf 1135019264740130892) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 792723698397610020) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3244399) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 1004410480049553444) (lf 1777875) (lf 1777875)) (node (lf 1153052362061512880) (lf 8781713122063677227050) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 319523) (lf 15033720928) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 6863008537417445982238) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 116011630624828) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410315186392) (lf 9445831951809099235396) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8633913991695749628042) (lf 954870336271843392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503794375) (lf 9150593962542034059310) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 1071931485487333384) (lf 6778560549) (lf 6778560549)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 1135012670153392192) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 1135002772065714222) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033517067) (lf 3522881) (lf 5033517067) (lf 5033517067)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 1008922873220038740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 59930564993069) (lf 9002803831672416895012) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3691192343) (lf 3391859) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058732695576) (lf 138555109113976) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1728711) (lf 1071979317867429924) (lf 1728711) (lf 1728711)) (node (lf 111830139851395719213236274) (lf 855780690384846896) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1400995) (lf 16644595832) (lf 1400995) (lf 1400995)) (node (lf 864796144299327646) (lf 819742002056183838) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 129756532932668) (lf 15101305045) (lf 15101305045)) (lf 8523833403))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906218149) (lf 1135023667417153620) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 1135007170112225334) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 6494019603950962294798) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1004417075240370184) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 8707800041680603316260) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677893641) (lf 3441021) (lf 1677893641) (lf 1677893641)) (node (lf 855786745484361882) (lf 9150359763266782461976) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 122606955462698) (lf 8120967257) (lf 8120967257)) (node (lf 16712114419) (lf 9445777897618454413360) (lf 16712114419) (lf 16712114419))) (node (node (lf 10847144907794593103878) (lf 1008895936929988632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362575921) (lf 9298077834343338311710) (lf 4362575921) (lf 4362575921)) (node (lf 1827023) (lf 1062972120760156228) (lf 1827023) (lf 1827023)) (lf 114852675792889672121417788))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 61027123585067) (lf 102264782405656) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 9298276008120105762874) (lf 15772278987) (lf 15772278987)) (node (lf 1908967) (lf 1152999578522845198) (lf 1908967) (lf 1908967))) (node (node (lf 927837191354310794) (lf 3440987) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11946721428) (lf 112163071557696) (lf 11946721428) (lf 11946721428)) (node (lf 696403) (lf 1004407180038225934) (lf 696403) (lf 696403)) (node (lf 16040911023) (lf 1071947978161750054) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 10940039198) (lf 1269899) (lf 1269899)) (node (lf 35738356244527) (lf 9298023787849274884120) (lf 35738356244527) (lf 35738356244527)) (node (lf 761939) (lf 1099000916034355242) (lf 761939) (lf 761939)) (node (lf 8523800691) (lf 882809985133166652) (lf 8523800691) (lf 8523800691))) (node (node (lf 15637815461) (lf 954870334929666092) (lf 15637815461) (lf 15637815461)) (node (lf 614467) (lf 9298077842039919706156) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 666607515668217864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 115457138711704186634616894))) (node (node (node (lf 1188963496369373188) (lf 3359031) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403519221903) (lf 112160789856286) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480331) (lf 9298276011418640646208) (lf 15906480331) (lf 15906480331)) (node (lf 7315742763) (lf 747687702123823140) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182981044251920580612) (lf 3228009) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 123158993305676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1153037513016737812) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248919761) (lf 882798990016872490) (lf 17248919761) (lf 17248919761))) (node (node (lf 999903581552459926) (lf 13423370312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672799) (lf 1134990677437808664) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 1098994319367241776) (lf 2056415) (lf 2056415)) (node (lf 113643749955258445950943320) (lf 1062977062656868412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 90068884478223274941366282) (lf 918841538581725238) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7822338331541218279556) (lf 7379562416274619760686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 7674638242969750470664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224751841)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 59926672416805) (lf 918844288233209928) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 9297996782744185028662) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 9002947931467330224136) (lf 16443547813) (lf 16443547813))) (node (node (lf 1663115) (lf 3227973) (lf 1663115) (lf 1663115)) (node (lf 167129056133164) (lf 102266258800686) (lf 167129056133164) (lf 167129056133164)) (node (lf 131405666967695) (lf 1135030259856408672) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590572) (lf 1062939679261130788) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399003) (lf 6420178589958019465240) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023647) (lf 950352991003951142) (lf 2023647) (lf 2023647)) (node (lf 16577880243) (lf 882802288551755824) (lf 16577880243) (lf 16577880243))) (node (node (lf 1315106069726666786) (lf 1335422) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1581121) (lf 8264979101420431556638) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 130856849883196) (lf 14832804045) (lf 14832804045)) (lf 16846315707))) (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994347) (lf 1135030259721961507) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560226109437932765320) (lf 7527172404258653405242) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 9002776797980024717326) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593105864873598986) (lf 3391829) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11289920815357025861650) (lf 138550679928886) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858317001) (lf 1099000913752653832) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324271) (lf 9445795905419894161444) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5973155865) (lf 3383707) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 7600842268271616311320) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901657) (lf 1004407181917274154) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028053) (lf 97860561862706) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15503581351) (lf 107212585287704) (lf 15503581351) (lf 15503581351)) (node (lf 8657575993) (lf 9298167906335885885470) (lf 8657575993) (lf 8657575993)) (node (lf 106390194929471084095537232) (lf 1062977070374420584) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 139104664527069))) (node (node (node (lf 4765048839) (lf 3178801) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 113259898847256) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 900825487046672448) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908965) (lf 6494019607249497178132) (lf 1908965) (lf 1908965))) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 16375906452) (lf 136352327729216) (lf 16375906452) (lf 16375906452)) (node (lf 1745107) (lf 1062972117136277518) (lf 1745107) (lf 1745107)) (node (lf 17248936173) (lf 7010555475006696325162) (lf 17248936173) (lf 17248936173))) (node (node (lf 12550660251) (lf 13087637548) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956087) (lf 8265060162915189489688) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 116010288349232) (lf 1007699) (lf 1007699)) (node (lf 16712130791) (lf 1098982770468175932) (lf 16712130791) (lf 16712130791))) (node (node (lf 127555161342116) (lf 1135014320024813612) (lf 127555161342116) (lf 127555161342116)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 6493992579054663139336) (lf 1876163) (lf 1876163)) (lf 2105473))) (node (node (node (lf 1188989885655097348) (lf 3277113) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 105015105904783) (lf 136350046027806) (lf 105015105904783) (lf 105015105904783)) (node (lf 15906513101) (lf 9150593976835685220424) (lf 15906513101) (lf 15906513101)) (node (lf 16846266603) (lf 7010528450110397169700) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408787) (lf 3391851) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 116562057658446) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 950356289404665892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248886961) (lf 1071950177185005610) (lf 17248886961) (lf 17248886961))) (node (node (lf 4362330137) (lf 13825065027) (lf 4362330137) (lf 4362330137)) (node (lf 106115691405495) (lf 6715398556030482104350) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 1062972119552196658) (lf 1728667) (lf 1728667)) (node (lf 141303956300021) (lf 1071986461069115452) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 129204361732267) (lf 878307492936286266) (lf 129204361732267) (lf 129204361732267)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 936823494652919816) (lf 7047258181) (lf 7047258181)) (lf 141304224555201)))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 109964250038344) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 900819989488533558) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 9445831918823750402056) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476885643) (lf 3375433) (lf 11476885643) (lf 11476885643)) (node (lf 106114751783085) (lf 113261375242286) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125297862) (lf 1004380791356112904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484331) (lf 1044925280483246116) (lf 16980484331) (lf 16980484331))) (node (node (lf 12282159251) (lf 3449251) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 7822131139562495524888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 122606687060006) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 1071953475719888944) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1417381) (lf 878296495538143256) (lf 1417381) (lf 1417381)) (node (lf 35738356228145) (lf 7379562407478526738462) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 140751649374268) (lf 1810637) (lf 1810637)) (lf 68727732084845))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1135043458626453624) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 7600977394952135344186) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 9002803819577788989454) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198697611) (lf 3539285) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 1004393985898496014) (lf 14027448521) (lf 14027448521)) (node (lf 13503584176538450182222) (lf 792724797909237798) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 118757524684948) (lf 3506559) (lf 118757524684948) (lf 118757524684948)) (node (lf 68723570860077) (lf 8264961083723387158552) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 1004417077522071594) (lf 14564368537) (lf 14564368537)) (node (lf 16712114389) (lf 104457765879864) (lf 16712114389) (lf 16712114389))) (node (node (lf 8486322024707295297670) (lf 918841536971112478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953567408) (lf 7084333445201925619756) (lf 12953567408) (lf 12953567408)) (node (lf 1153045214564942032) (lf 1099008066416705644) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1153060609606910172))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155307) (lf 138548666662936) (lf 105015240155307) (lf 105015240155307)) (node (lf 59929625468997) (lf 9150512907644345892928) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712016073) (lf 7010555462912068419604) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 113263120072776) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1153037512614084622) (lf 1744981) (lf 1744981)) (node (lf 16040927441) (lf 8781442906086034505770) (lf 16040927441) (lf 16040927441))) (node (node (lf 1810581) (lf 13087719478) (lf 1810581) (lf 1810581)) (node (lf 34638576148527) (lf 8265096191712208519192) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 1004407182319927344) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1117028513516142774) (lf 1062957271447273532) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 127555161325704) (lf 954870335063883822) (lf 127555161325704) (lf 127555161325704)) (node (lf 97926681079912863791333380) (lf 6863008546213539004462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 747672308961034248) (lf 1892547) (lf 1892547)) (lf 70927023808609))) (node (node (node (lf 10268778629) (lf 3178813) (lf 10268778629) (lf 10268778629)) (node (lf 131404458746023) (lf 100067101294636) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 9150593979034708475980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 8707628904894762926116) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876933) (lf 3309933) (lf 10268876933) (lf 10268876933)) (node (lf 1107986125593821334) (lf 13825458254) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 116009483075620) (lf 974937) (lf 974937)) (node (lf 1153052362330144944) (lf 8707746001783609655338) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 158336117096472) (lf 14227767363) (lf 158336117096472) (lf 158336117096472)) (node (lf 106115691372703) (lf 8264925058224903012382) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 122608297689144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153058410315284712) (lf 1153055653616320572) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8633913991695816810658) (lf 107214866989114) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6912860231) (lf 7600959373956556062766) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 936823494652952584) (lf 7315693605) (lf 7315693605)) (lf 17248821441)))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 1117004870861127756) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 954863185017077814) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 6272631653468280750094) (lf 7449927719) (lf 7449927719))) (node (node (lf 1417349) (lf 3440973) (lf 1417349) (lf 1417349)) (node (lf 12953460909) (lf 138550143057966) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092016033906830) (lf 1004399483054063624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 1153011673150750756) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 6420241640352802766872) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 950356289807319082) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250681444) (lf 8707718983484380266544) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15369347237) (lf 878307490654584856) (lf 15369347237) (lf 15369347237)) (node (lf 70922862583857) (lf 9298023791147809767454) (lf 70922862583857) (lf 70922862583857)) (node (lf 778319) (lf 1062972120357503038) (lf 778319) (lf 778319)) (lf 68727329366077))) (node (node (node (lf 1613957) (lf 3309863) (lf 1613957) (lf 1613957)) (node (lf 34637770743847) (lf 86871619387416) (lf 34637770743847) (lf 34637770743847)) (node (lf 7181295691) (lf 8265096210403906191418) (lf 7181295691) (lf 7181295691)) (node (lf 13282196222757368004680) (lf 1044913185855340558) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 113811198828687) (lf 3473751) (lf 113811198828687) (lf 113811198828687)) (node (lf 12013838485) (lf 136351925076026) (lf 12013838485) (lf 12013838485)) (node (lf 15101206733) (lf 1004399483456716814) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538181550126) (lf 882796790993616934) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269787) (lf 123158389325859) (lf 1269787) (lf 1269787)) (node (lf 1423205656265465914) (lf 9150422813661565763608) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711885001) (lf 1062972119015325738) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513108) (lf 130849266171960) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11879637129) (lf 107212987940894) (lf 11879637129) (lf 11879637129)) (node (lf 17181450416) (lf 7084387488397454164012) (lf 17181450416) (lf 17181450416)) (node (lf 942181) (lf 1153055659186454644) (lf 942181) (lf 942181)) (lf 70927023726655))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 100066161770526) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285802504260) (lf 954868682575216704) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1925227) (lf 1062930883168141332) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3309923) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 138551887888456) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 1004399483859370004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040730801) (lf 93462515351594) (lf 16040730801) (lf 16040730801))) (node (node (lf 86441664369572064459407374) (lf 12885426211) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705583) (lf 9298167903037351002136) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056413) (lf 1044957720908464176) (lf 2056413) (lf 2056413)) (node (lf 70926621122617) (lf 1062963868517138492) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 58827831894059) (lf 1135014320159031342) (lf 58827831894059) (lf 58827831894059)) (node (lf 125907840344261) (lf 7084387489496965791790) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 7674611221371986198536) (lf 1925283) (lf 1925283)) (lf 70926889590849))) (node (node (node (lf 900803497552822404) (lf 3326269) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 112161729380396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556239) (lf 9150593980134220103758) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224444023324234301610) (lf 7010555471708161441828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1745045) (lf 3285391) (lf 1745045) (lf 1745045)) (node (lf 66524279136281) (lf 14228111444) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827033) (lf 1004417077119418404) (lf 1827033) (lf 1827033)) (node (lf 1153051262549885104) (lf 9003074050948594499626) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 352291) (lf 15033172035) (lf 352291) (lf 352291)) (node (lf 105015911243935) (lf 7084369466302363254814) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389402717) (lf 122609505796156) (lf 8389402717) (lf 8389402717)) (node (lf 1153058410180968664) (lf 9445804936808404729936) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1417261) (lf 1008911880586788928) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 9298167915131978907694) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 1098953083654209544) (lf 15906709733) (lf 15906709733)) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 1135014321366990912) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 7084387493895012302902) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8560226073697495678984) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171595) (lf 3547567) (lf 1171595) (lf 1171595)) (node (lf 35737416622125) (lf 138550008840236) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929432590) (lf 1135023662786642004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792429645) (lf 9445525689442251440164) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3691241495) (lf 3424627) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 16644030584) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 1099000915631702052) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 1062946276330897456) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (node (lf 864796144299262110) (lf 7084387480700872769566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305037) (lf 129749620613180) (lf 15101305037) (lf 15101305037)) (lf 16980599027))) (node (node (node (lf 1409359877) (lf 3293473) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 116559172321364) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 8265006138411358617658) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 765690006005432334) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 3457359) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289668611578869858322) (lf 116560447045686) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 1044957718224109576) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 8707908128071660404772) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825410069) (lf 3506557) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 9297933715856727310360) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 116009885728810) (lf 6510288921) (lf 6510288921)) (node (lf 16980549875) (lf 9003074054247129382960) (lf 16980549875) (lf 16980549875))) (node (node (lf 10847144912192639614982) (lf 1008913529116033048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8657575997) (lf 9298086841542593069086) (lf 8657575997) (lf 8657575997)) (node (lf 1826975) (lf 1099000917779185732) (lf 1826975) (lf 1826975)) (lf 114852675792886373586534460))) (node (node (node (lf 1006706695) (lf 3326251) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 105563317338136) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 1116994970625966138) (lf 13893197963) (lf 13893197963)) (node (lf 16712016103) (lf 6272631656766815633428) (lf 16712016103) (lf 16712016103))) (node (node (lf 927837191354310790) (lf 3490139) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16376021156) (lf 113262583201856) (lf 16376021156) (lf 16376021156)) (node (lf 680003) (lf 1004417075643023374) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 1153012772662378534) (lf 16040714415) (lf 16040714415))) (node (node (lf 1532059) (lf 10603749406) (lf 1532059) (lf 1532059)) (node (lf 35738356244511) (lf 7822320290746845429784) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 1153037514493132842) (lf 761931) (lf 761931)) (node (lf 8523800679) (lf 1044939574134423612) (lf 8523800679) (lf 8523800679))) (node (node (lf 15637717129) (lf 1008900885470511148) (lf 15637717129) (lf 15637717129)) (node (lf 1614019) (lf 918828890439909420) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 7674512142180183867400) (lf 1892581) (lf 1892581)) (lf 115457138711704186097745982))) (node (node (node (lf 1188989884648439812) (lf 3408183) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015105904807) (lf 113260301500446) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510062301381) (lf 1116998269160849472) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960491) (lf 6494019616045590200356) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876947) (lf 3260777) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 136353133035596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1004393987374891044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248919729) (lf 936842186350624810) (lf 17248919729) (lf 17248919729))) (node (node (lf 999903581552459918) (lf 13691543628) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 6862963501421172195358) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826971) (lf 1099000916437008432) (lf 1826971) (lf 1826971)) (node (lf 113643749955258445950812216) (lf 1071984262045827132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 90068884532266470469812234) (lf 1008913531129298998) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412634141899923931268) (lf 7527136368864564609070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8707655911099364409352) (lf 1876069) (lf 1876069)) (lf 141304224751809)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 59927477755949) (lf 927851487487967304) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 837769594705231926) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 9445669789237164769288) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403045515) (lf 3293509) (lf 10403045515) (lf 10403045515)) (node (lf 167130062790702) (lf 105564793733166) (lf 167130062790702) (lf 167130062790702)) (node (lf 113813078204559) (lf 1135043453995942008) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429720636300764741676) (lf 855774093315112996) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 67624193466427) (lf 6862900447727854010392) (lf 67624193466427) (lf 67624193466427)) (node (lf 1826967) (lf 1004396186532397094) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 936845484885508144) (lf 16846315699) (lf 16846315699))) (node (node (lf 10773348923200854310916) (lf 1032259) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260921) (lf 9150422816960100646942) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980353237) (lf 134154579509308) (lf 16980353237) (lf 16980353237)) (lf 16846250171))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 1135030259721961539) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262138234951729288) (lf 8265042167208377647162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 792711603769704462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105864873598982) (lf 3424597) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12550856883) (lf 12214845494) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 950340894765252622) (lf 123709085573325) (lf 123709085573325)) (node (lf 61030076637231) (lf 6494019617145101828134) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84628054252196339615170568) (lf 3408255) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 8264925054926368129048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 950367284923760682) (lf 15101272277) (lf 15101272277)) (node (lf 16980582645) (lf 1062947375842558002) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282290311) (lf 878296495940796446) (lf 12282290311) (lf 12282290311)) (node (lf 8657575985) (lf 1008893186406088734) (lf 8657575985) (lf 8657575985)) (node (lf 9445746397716005191888) (lf 1099005867393450088) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 9445872513900345131228))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585039) (lf 116558433779736) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162635) (lf 8265060184905422045248) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835899593) (lf 765693304540315668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1071972719321268238) (lf 1728707) (lf 1728707)) (node (lf 16040960209) (lf 7674638261661448142890) (lf 16040960209) (lf 16040960209))) (node (node (lf 12550627475) (lf 11677491246) (lf 12550627475) (lf 12550627475)) (node (lf 35738356146207) (lf 9150503878454858579992) (lf 35738356146207) (lf 35738356146207)) (node (lf 679963) (lf 122607358115888) (lf 679963) (lf 679963)) (node (lf 16712130743) (lf 1153025966801928252) (lf 16712130743) (lf 16712130743))) (node (node (lf 1044931881714614408) (lf 864786796906020910) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734412161093) (lf 1008900882987483180) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 738665109706276872) (lf 1876131) (lf 1876131)) (lf 70927023841401))) (node (node (node (lf 10268778631) (lf 3391803) (lf 10268778631) (lf 10268778631)) (node (lf 131404458746027) (lf 138549069316126) (lf 131404458746027) (lf 131404458746027)) (node (lf 14832738501) (lf 9298167929425630068808) (lf 14832738501) (lf 14832738501)) (node (lf 15906726091) (lf 7231889378995314442276) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876933) (lf 3178861) (lf 10268876933) (lf 10268876933)) (node (lf 855784546461073558) (lf 123159127523406) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 1004399484933111844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15638077617) (lf 1098971775351881770) (lf 15638077617) (lf 15638077617))) (node (node (lf 6509813785) (lf 13826023502) (lf 6509813785) (lf 6509813785)) (node (lf 106115691405487) (lf 6862972508620426952734) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056395) (lf 14160461880) (lf 2056395) (lf 2056395)) (node (lf 141303956283625) (lf 1099008059235991612) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 102816082649227) (lf 900827140340645946) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302198343) (lf 9150449847353957941294) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 1062924286098341896) (lf 7047258149) (lf 7047258149)) (lf 17249018081)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 11879686315) (lf 927853686511222860) (lf 11879686315) (lf 11879686315)) (node (lf 57729796874249) (lf 8265060179407863906358) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 6272559595874242691086) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3408201) (lf 13624500363) (lf 13624500363)) (node (lf 11879702701) (lf 116559910174766) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 1004393985495842824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726093) (lf 1062939679261163556) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546503) (lf 3506553) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 8264852997332330070040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 1044957720237375526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 1098975073886765104) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15369347237) (lf 878297595049787416) (lf 15369347237) (lf 15369347237)) (node (lf 4362592313) (lf 7527136360068471586846) (lf 4362592313) (lf 4362592313)) (node (lf 2072797) (lf 140746079068220) (lf 2072797) (lf 2072797)) (lf 70926889558125))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 136350381621368) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 8265060181606887161914) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757368004680) (lf 78069352562702) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 96217938911367) (lf 3359063) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308986035) (lf 113262180548666) (lf 16308986035) (lf 16308986035)) (node (lf 15101206735) (lf 950352989393338382) (lf 15101206735) (lf 15101206735)) (node (lf 13503584176538450182190) (lf 8707655927592038826022) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972861642219094152) (lf 3539327) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311917) (lf 819738703521300504) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272265) (lf 1044951123436044330) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 107756703416376) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879637157) (lf 954870333990141982) (lf 11879637157) (lf 11879637157)) (node (lf 140750441922736) (lf 9150368781461153497132) (lf 140750441922736) (lf 140750441922736)) (node (lf 1153045214564909264) (lf 1153051261139943532) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 1139548161054703836))) (node (node (node (lf 10134610055) (lf 3326257) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510351) (lf 10201579544) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 9298086860234290741312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040041) (lf 81367887446036) (lf 2040041) (lf 2040041))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 116561655005256) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 1153044109683851278) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040927409) (lf 9002803834970951778346) (lf 16040927409) (lf 16040927409))) (node (node (lf 14765211796) (lf 12483584058) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148511) (lf 9150539907251877609496) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 950367285326413872) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 1071964470836232252) (lf 2039929) (lf 2039929))) (node (node (lf 1400875) (lf 1008901984982138926) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 7084369475098456277038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 7674593206973476683784) (lf 1892515) (lf 1892515)) (lf 70927023808577))) (node (node (node (lf 110511187370117) (lf 3195197) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384938639) (lf 102266124582956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 9298167931624653324364) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 8781415881189735350308) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295441557) (lf 3342701) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220062870) (lf 123159530176596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974919) (lf 122606552842276) (lf 974919) (lf 974919)) (node (lf 1071986469257216176) (lf 8707800044979138199594) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 158336117375006) (lf 14228676692) (lf 158336117375006) (lf 158336117375006)) (node (lf 106115691307167) (lf 9297942726354516951070) (lf 106115691307167) (lf 106115691307167)) (node (lf 1810525) (lf 140752454680632) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284696) (lf 9445615775728450175038) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8633859947400709554314) (lf 900827140743299136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 9150512897748741242926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1044909887320457224) (lf 7852564549) (lf 7852564549)) (lf 1157563659344150720)))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 1335435) (lf 1335435)) (node (lf 15906218155) (lf 1135019269370642508) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 9150593966940080570422) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 738668408241160206) (lf 7986798631) (lf 7986798631))) (node (node (lf 1679493) (lf 3457357) (lf 1679493) (lf 1679493)) (node (lf 1450157) (lf 11677974574) (lf 1450157) (lf 1450157)) (node (lf 1712209) (lf 116007604027400) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 8707718976887310499876) (lf 15906676909) (lf 15906676909))) (node (node (lf 13745439023113) (lf 3375485) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610987) (lf 6862963498122637312024) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 1004399485335765034) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250566740) (lf 9002866888664269963312) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1368103) (lf 900827138058944536) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 864777998329970718) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 1071979319612260414) (lf 1040479) (lf 1040479)) (lf 114852675792889672658419804))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 94568200896536) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 9150593969139103825978) (lf 13893214411) (lf 13893214411)) (node (lf 1621361843598311496) (lf 1062927584633257998) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 783713206178758790) (lf 3490135) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443138213) (lf 138550948364346) (lf 16443138213) (lf 16443138213)) (node (lf 15101206729) (lf 122605076414478) (lf 15101206729) (lf 15101206729)) (node (lf 16040943823) (lf 936839987327369254) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959676955) (lf 10939990040) (lf 3959676955) (lf 3959676955)) (node (lf 1423205656265465900) (lf 9297996766251510611992) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 14564270233) (lf 1071972721200316458) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 140746078781496) (lf 2023543) (lf 2023543))) (node (node (lf 15637815463) (lf 878301994438541356) (lf 15637815463) (lf 15637815463)) (node (lf 1597507) (lf 8264979109117012951084) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 1153055659991761012) (lf 876647) (lf 876647)) (lf 69827243663423))) (node (node (node (lf 1122313) (lf 3277107) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 102265185058846) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 1071938082557100052) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 3342691) (lf 46730922074131) (lf 46730922074131)) (node (lf 30239992635415) (lf 13422805064) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 116008409333780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248919785) (lf 1062942977796014122) (lf 17248919785) (lf 17248919785))) (node (node (lf 105014032031887) (lf 12886237248) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 1008889887871205400) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 1062965522348212272) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 1071971067906097212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 58827026554891) (lf 95668451393582) (lf 58827026554891) (lf 58827026554891)) (node (lf 117111478853765) (lf 8264979110216524578862) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 8707628889501600137224) (lf 1990851) (lf 1990851)) (lf 70926889394241))) (node (node (node (lf 1138699) (lf 3277119) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 113261241024556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 1008919574685155406) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 7674638258362913259556) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 3342703) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023577) (lf 136354475212896) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777863) (lf 1044957720103157796) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 9445795908718429044778) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (node (lf 105015642808479) (lf 7527091324072197799966) (lf 105015642808479) (lf 105015642808479)) (node (lf 6241820749) (lf 127557509644348) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 9445831958406169002064) (lf 2056315) (lf 2056315))) (node (node (lf 26941055131685) (lf 1008913531800387648) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 1008901982499110958) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 1152996279987961864) (lf 16443580645) (lf 16443580645)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p33112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77c6f28877045209b46e18ca307d521de11c8e01032a0cf40ef8de5030207cc0fb86771c1608dc5da836d176510ce134805903ee17440da4239811610cc3fc883504720d040cd8199032a37b419e81df1bca06040fc81f7060e08a4813828b1bae213c42881bb035606a413581ad0ff61ff470386f710ee23944df82d11bd20afc6fa8e0d067617ac80c49bf937e00942f282b51b8d08e66f681df1bca19c433b8e0b0dee08e40dd8dd702f60b5430e81a28867065419e81df1bca0604426808b051608a411c84329fc708e41454e03860e0ce26e3c5df0f1a00940a78328994b05ec16982a887d708a4813804b1c020fac0d24ca3906a216648d884d05111c7e4868878867b077c6f2901703fa077c6f281811bea08041078ddd1c12022c33881f903ee0c1c114833d1c1a0b0c15f8dc71bda37a41cf817f01a21c7c6eb82671c020b4415388590ff22134147471f82fe08a416982a710b61fec41b9027034638041f5c61d04de382a19ec1fd1bea077c6f2820f1c1208046ee8ded1946022c33883eb1c0617dc0c081f9060e07dc01d8ca5067a1fe441a8859204a37a415e832306420ad418c8dc71c0240748138dd7037606ac7f18e07004a238c3af83cb0ff615d448584730e3e1e4c3535027845205ec16a81a3034218740258e0b04e2370a7f1c1bb04d63f8a812c17f0e024094154433d83be37941cf8ca3011619c41f58e030bee06040fc830710ea238419e90198f32383c36686df1fc7382c703875f1fc50fae01d83c708e20fac35380fd0e724062812c2d105a638041338dd6a04719e42ba50219ffe0a3a80fd0030d4d407626a84d91c06406e1e3847107d540661e383eb0d4e401c2c7853109d5405e3048e09041e37d240fc91b10b12016402881e8f631ec42ae87b8a02b0f1c1f550138d1a0a2c808c8f1201f2474427500d8452077c6f28181046e08d47058dc301223e7a47bc5c5106e247446c4803900623da805c91b1069237e3fe883890a7171440188de904b214c47e8824a01319940f150038cda19bc2ba50019bba37947e7822d05d238027ffc835123621327fcc84d05193f7e41b885f923a210a0efc1b703bd1eb61858df483bf077c6fa41e781a20a9a0efc1df1c02400470681e70612400a0f3c1e70f5a37723ffc7ff10bd1eb66eb82211bda077c70082d5200238340bd8ff91b8e060404581c5057e381c6f4861901a20a9c42d87fb106e068c114824b086707dc33b8e0a83cf37b40ef8e011bae0b548008e0d02f63fe46e3823d0616071415f8e071bd2186406881a31ffe0a9a0efd0011c1a1eb46fa8e090866377410486651bae05ec7fc8dc71bda071415f8e071bd218642f480d105a60c44153885b10ba1fec3fe8837108a068c0ef81e6886740047068dd71ff208846f6818104aa00ec0e282bf1c0e37a4169808b1b8e37a4068861902f6328c65281f703e6176c33d8677060e0c7470582a710b61fec41b81a3086609340228dc3004a036c2898161092a03223d6cdf52002383430682211bda06046518ca50dc61b9c7038e0f1fbe1d848048ddd0ce209540fa81f7063a0c7c04b85750f5a16543535009a00238346eb817b1ff2371c6f682bf1bd203441698311054e0c0c42c891b10d5400e15f8de8a003375c80081c51c0d40066fa90030f3a1e648008e08a00737b43af85eb0c32400c31c5007878e010c30783e6a00b0f1c021860f07d1400e6f6875f0bd63fe46e388e30ff623c4485871f0e3a135426c85c31c060f1c021860f07d6112c238868b1c113fee48d88409ff33fec70481c5057a0b0c7038df51bd238342f58ff90f3240063738e0e9fff20dc7fec91d10b53fee15e82c31bea37a4706879d0be23fe6380817f1bda06dc0e28dd71c0e0b4c3af871d12121fe441a885908663fde00382aa9feb00540fb4ff38a7e10c27f8c5311fdf1644275488d921a22327f6c25503e5077e110807f0076028c22586190482077c70586db0da2383c704868f11e21fec47186390ec237b27f5c8f31fd324344164fe78cf6025c0fc48db8ffa236c2e24fe58cee07da7f1c6130c713f862c2852f0b6120860be804b047e0692063c4f91042245445d40c5818a00540634fdf9bea383c1d18dec9fbb012430c81a49fb705b45314fd9812e15d27ebc70b0bfe1cf27eac6c30bc93f4e048867103f53f46315866b0d913f3e6eb8de5045637727e6c5a30a721fbc2d94fcb8b4612bc21f84969f9305040b14e638b4a3e926acc17b02f205f47314d579ab2355c28b4fc78cf207da7e2c38919f13f0e1968fc18f1e1e342f24fbf829600927dec3fb07fa06d2219c619034d10b621984ff08593eee1e384e50c160faa7dcc6750ce615d209bc53f026d3ede0a1814500493ed629f81389f672334320c923115918fe32085b90c7d3ec649188cc9f5f10dc22c4fad888e12727d5c181030607427d4c78b1f4f07ac1954fa587f2126a7d1c78b0f6d3e8621f84749f3f19dc0fd4f9d8a8204e2193c82311aa24d209dc1f303ee051c33c867b0ae904c609d850302610c96193857306493e6e332868c9f33184c33386b89f2f09dc0da4f95829a05927c9c5110a0201ec2174f918a5a0bf43b34f8f959a2bfc2a1c17114d913c626284f10a86137a7c6c14102c93e2e6e381271bd93e26044808d0ae93e1e0be82450616078a7c2c179031d) (ReplayFast.packedGroup 6 0x427e3c09024a13b00c40514865925a219284dc4530f3d411e2c581410b4e043429d8fc9208e055a813c591204d42660789097828e1fe284ac0eb0049424e0a09028a12340d4487508f87de22de49688b709f13fbe2668feea11b14d4275508b8b4612fc29b85ae910b221c442508981ba055a843c0f10ff1421649988a79202229a841c7ed210316242d9507f86da0ed283ec141208941ee0788130a0f313442ba50779f12009283ac0b1004941ce0788134a0e3190c83687870f65405e2d18539202d41be2c384bd0b5d41b632585e50f5f1a543c487aea0d3169c834506b8a1a1454834c3711f29419e2c784ea976713345d950658ae61eca434c91510d1207648a881ca0c71d343a585e481db03b401250618b2e1e2c3d9505f848e3c5282ec4cd0b1a13aa273c4cd09d50f6e1ed84e6a0b7133427348d391aa234a82cc0f309d5415e1fe8516a0ab16243d950538e4a1ccc2f25051855e0c92827c78306661e8a826c5970f69412e1578328a093150409a50478272021c0279018a08b169c1ba811902c9410e2a08fbaa083162c0ab503f8a7a40f632a877a915b3f84456503b8216043c01250018b4614e480050398ce207da81bc8cb206b24b449550338f1640c62c986a10f6940be3a78119205b0abc179502b8b3e1d241a687c4a05303c40ab502781e6055a812c59f0e920d943e2501d8e920d34707501981de039c0124f8b8b463e2a80bc58b0b65403e1fc8430a01b248c49048af915e1e8c48a8924a003162c3f985b2912f248c44b4ff78a823f3a7fac915115d3fb61bd81191f29383e2cf87810fa6383c3e28fe592423f86491892e9f1714e47c54fcf821a04d27d8cfb112413eee08881348e431c8439585e4904723544114f8b8b121f942d94f8791a6235448b4e0f8fa638363c087a29c1704347ca4e098b463f820c7c02f031d381e298859109d13806045826b1fc937b60338835906a246c403419182f2064241cc8390f7a243447d86b69bd300e40124de58ce2022c10f81f89bbb213c1444dd7a01e20aa5dec6251779371e04a85749b87022c7f643eb830e0faa416c00b01451c7e38f882c978318ac33b8ff503692ef602c81b4937f199c123808103c9210e025823f02f2210c0d285b90b7e06344df8bb6908705e441a8837123624744148843031a16ec5db487b91fa21ea5dbc081047e07920c5c17903152ed640b88fd105d2ece2c284ea938714f432d877891cb024447249c18b2e1eca4dfcffb1051223e464888e91cb095c0fb486ba01620a242cc5970ae9210623284730ae91ff61fd84308ff3165c0ab47ad842e07e2176c22f01020bb23bec1870ba217640da801705751c363338f8687d7005400e81b50ba60aea19ec1790bf20632176c17903fe078211cc5310a2d064e0bc85ef0325077e0208fba83bb06543868ded047237740ef8de5067a077411687f91c0240046fa839f05d90cf66fa81df1bca37b41cf83eb0472377438686671c16199470485bf0b7606ec7038ded067a077c6f2828b0d9a214470787fd0ec2239431c470d87d606ec7038ded03be379443586131c1637d41cf88590f5a0afc700870d05d20c1c3fc88408eeb1dd4280877c90d737d41f581bb1c0e37b419e81df1bca0e7c42c82bf1c1a17ac3af87ad1c020ba43fc885d851618e4428885b921a2392386c3eb05d21fe46f681bb1c0e38343af833d030209d43158bb5176e06d400b82bb0e1a1fc43ba47f987d608e46ee81df1bca06043fc47ad847237740ef8de5045a1eb4420485983be37946f6839f047237746f48311108208b41768e009083077c6f28ded073e08e46ee817d067a078c3fdc85910810bb60cd819907d606ec7038ded0472377419e81df1bca06041148231045e382c6e1862b00b206d417687fb177a0dd45b3885b0dfa1fc43fa8bc1177e1d7c0b78e0d163e0b0c098485b867a27041f5862b033606ec7038ded030219ac36685e51c1e1d845e087250ee91fee1b689c31f8605460a8814f00491fe6118822f1c16370c31580591f2d0fae11c81df1f9e375c6ee817d067a37b43fc83eb1bd20b4c0d188370ff6210c42d8df5062232942e181e287d7077c6f68de507d61fe411c81df1f9e375c6ee833d1bea0afc706885d1c1219943ce89bf10d521760ef81d30d96382c0ef8de504723f3c6f6885d067a37746eb87f90cce21de42c886b82fa20d442081a5000a079242ec1df07d637923fcc1951bea21dc0ef8dd70b7e37b411c8fcf1bba05f419e8de5073e1fe40f28005194606823fcc1df1bca37b41cf88771bae08e47e78ddd02fa210442187f90ff621ac41b83010342001442e8de9057a3e2a4dfc7f910ea0cfa43bc23903be3f3c6f681d30b7216fc6eb861d1c1637d46f2839f05aa38046ee817d067a21dc3fc884103ca02046e182790da60ef45da48779bda375c1698de91bea0afc706887511c2077c6f2839f067a0cfc3ce90191c11217611c81df1f9e375c6ee817d067a16fc2e081e5108621143fd87fd1bda20dc42e82d31fee06822f8c84511be208211cc1df1bca37b411c83eb873e37d211cc08b047238041f58dd704ce06ec0ca81df030207dc33886770ded0fae11c8e01032a37b419e81df1bca06041f582d31bd20c6415f8df5201a383404581f90cba19c470485f10f3a404a1f5c08b02f608e47008ded067a)) (q (ReplayFast.packedGroup 6 0x454890514d8062028c00a807ca2971e143a087d50f8912467dc84910891435617e90d4a2930fe424b5147a18643943d95145813600928a1c3ef0905450631c913f9182238a89ec03707c944ee2208574a27314e43f785b6920f046c48351378a721fbc2d747e58a721f942d751358f021e7a7d9cfb309b544ce44d845aa2634214240512f913e22c245fc8bf126944b607e873ca257044c01251298e82449e3c087c4a24b058c0a68382a247140c7e4491b8a7a196c48d842ea2430ac406d511f8c160f9a88ec43f0929446e2c585b0a2331d0c29084c50e2e16047c8890f122222dc320840909b5445e7c28dd7052144561f784370905444e2bc87db0e2e16b47d984dea223044c06d507189de41b680382cca01300244614fd58f0a1f121fbc3f711853f1630083e69f2f19642164dc383520bda5e0c7db176f1c5c7c8492d886e1202491c2bd03760bd248ec2af05dd246e2888778922b06a4177491387f210a2486c033006e13a2485c67f0f3d241e08a8024920b115c24088a11131240e321906c920319ac7ea48ff8fc641c209dc185027523f62d38fc4831f17ec0c74433830a10ca47cc2171b851eb60c287ac91e305ec5db48ed830a2f020f3c17f03cd23560be9008834305ec0d0488783063e5a155c17f05550aa60bf82a8855b05fc15642a782fe0a9a0d2c17b0349068e0bd81a283cb05f40f241e182fa07820f1c17d03c507a60be81e887ab0f041ea43d787820f5a1ecc3c107b1138626284e0831b05e40c644838b3a120a26fc4c509bd136e26284da8b5b166c2d647c58b3e1f120aec5a102b91f1e2cf87c68f87167c3e147cb8b3e1f2a244c59d0911121e2ce84868903167424044858b3a1212439c88710e522fe46a88be91272354449480b921a202a460c91d118123ae48e890a911724744454815923a2052415c91d1055237648e88f0913f240444f4705922a1c1245cc9151171236648a8912918b248c4624669924619a245dc9231175226e491889a918f24b446348bd925a22f2440c88111fd232644088ea9123220444843f791920fda454c8c91151209e464882690272324409480d91922032084c8fd021121fe47e887e90db23f4436481791fa205a2e2c91b0b89235e48d88f89023246c4084705920e1c12463c9030e09231648287048cd323b433445c591ae1712461c8dd0b89230646c85c48aab23142aa48bf918e155245ec8c10aa922ee461855489f322f427c48b9917613e2449c8bf09f1206645c84f887ef224c1fb410990320422887c619034f05ec0d343db8a6216341ed510d8282436608681648f93167c3e44f918e863e42841c54121b13e9625a8fa49c0f13347034fd38b46420a5dec183177926fe0be89be91cb06144724e01830a38027e4c5a71f913f1e0c28fd29f7b060c7de4fad830a3f1a7cfc5a51f5937460c28f9e87c70f1c1f143e9878e0fa206dc4d301b506d60c181b483e706140f945b58b4616d22d8c5a30b6116be2d185ae89df133427744e9899a13a2276c4cd09d911261e5844887cb0f1c1f243e7878e0f9a24bc5a5092d16de2d185b683f706140fd41f5830a07d20fcc18503f107de0c281f68933169424c44958b4a125224dc5a5093512762d2849c83bb07746e842bb830e0aea885c1111f3905a62d3816882c7169c0b141658b4e059225cc537097137960c28de49fcf06147f351098b16422a80bc7cd202d441e2c585a30a6e12fc2d8510582320dfc0b5c5a702d541c62cb872f20e21dd2881c3411f1b169c7c644eb8a6613aa327c5970a7a1cbc3bb87750f661d3432790e489d7164426680fd0e6a13aa880c53d0fc619543b950ff829a0df40b3c5a702cd43f68488766a1f7017c09750e98afa1e043a090e8a1f3041417350b38b22133407e90b28f731a6c39b87b8a1ef145409a50f58b4a0fe428b50f38f9a1e043d186550e221de2878c37b02320bca25cc5a3097143be4598926a0df168c837489787de3ebc20c8897113512e62c384b90b6143a629287db21d143b617887a2a1d7161c2578474a1d324843d150e792221d92872c7890f0e1792871c55f21c315cc3db50df8bca1c843a58772a1bb1a6c86e50c58b12431286ec6950bc93e963638fa48b67168c2c487e90b65436e3b5890f125724b42cf892b0f8942062d190809fc31e142cf83590e921f12437cfe110dd43663a7877aa1af1cbc3ba50d58e861daa82cc53520b1434e45088949f4b169c05e8fa489bb131426e50c98b4e162486450d18b4616ca833c53320cd20060c082c6801300244648800a0b31ce482c50cf898a037426f50cd8a2604ca459c8d51165432e2d190c98a7616ca450c92d1141431e3c5904aa073061481c50c58fd2422a833c4cd20cd0f6e26683daa1871d343218772a0cf1cb48334e0b8b4e382a7cac5a71f294166266858f20b1398e25a8e62a18324cc425c901109542a639485e492431d9c178c2f1124137a6854876681ff03ac6f440ed81fe03b285fc7eb217b0a6c1db508d899a164407e908c85e3248c48842ef85de145417850bb81e6044485cc535026942de2ae855f065142d6262871709bd42ce39c84ea9fdb169c7f650b18a7642be0889072a15b123406250ab855e0b22854c6411221429e3a08e0e9fe313347f850a58a7e04d2433c2e5062a219c851c92310dd428626283cf09b5) (ReplayFast.packedGroup 6 0x24413481f6a59b00a47c242198ce2086447252cb9fd61a3a964c421200d4b1e90481e4a587012c96152c584e207da961c619258308d495fc28d1ffe069295ec5b90b7e1a3a95dc0672573224440752b78d661f1a95ac3ef094a120a959c5330b1e1cb482d52b18d860ffc24a51298f9e44a28b5c59322d54abe2128601006e0fa2956c523094a16b206ac0d5011e0092955c57d0b5913ce4998935114e234c24084f30b594aa604581faa54f00dc300842507cd4a9612c81f6a54703cc27452a18c0e182c3d84e819d023ba474a81ff1e213a067408201041639ca740ce81040a3b4294fc67723c94a7616680d7057539f673e929d1d3e083c747529d841608347a44e7d9cfa3c741088f0aa5372aec94cca4502de297a94bc26b0cee07d294ac07500de0092443c62b110d4a4e2c2852f21a1481e32c92069fab1d047ea52918af616b2947c57b094e16b2946c0b9251702cc012528989824a1e37e848d0de944fe89f863aa50b12ec35086fca26744cc46652838b222f52937c6450d8a1bea83ac1690ae2144c24e40fba4b249bc7c6814102ce03ec08b9074a50315742af832aa4ff1964218527d835a18ba93dc7cf0f021d9c84887c2a4f3144c08b849724ef111c01252758a6210c2939c363226146de01c91b6a2631acc1f7843722621f2a726cdd9024a393227cc483114e13e2938c5fd039d3efe92c816902ce045c7df526f8b223e3492c81410a06045c0b384e9010e00f4012526d8f061e8a935c087018549a631d9267919220ca932c1410b2a055a931c371077549863c2892aa41f165c90787b2a4bf05340b3525d8a06144c21748258e82209292dc7eb206149660a4811302c9495e3a482e4a4ab471c1ea511182924442929c11320d149462cb924f8282055a926c63b00ce492e40688e8a4930a8c1dd52478d461ed2922c1eb0649490e3c58328a48341a4895c117225548fe14e83ba968f147c2948b46a47b00c48b6508f8b3a423a908c587242148e605e816697ab051c0ab4b8f8e86484a48cc6890f4922d61ac8365171d206e5ef87d517c520160ff820d04163baa3b4c205040e3c4a1b0c3610ed20d9c1ae8b7a8ed32db41af8bd486c30d841ac836516dd0d861b0835506c62e4a278c5252471101e2628407115622d432088b7100a2444097840d0ed113860209014880f131427884e1247a04bc40d8805116e2464203523d8812105445b890f0ed148ee3e49037a06e16b291cc51f0a5a2d5291bc57f09bd48be9178496a46b15e426f4b5796ae149c640522f84f212528f8c5ff23e120963ea922e82fb05f40ff818e8e3f08141058ed8867f063438f833e82ef05dc4128290a3b7476c09752338d421a8c051492b925616b2918c5a7071548a63a09228a45f15e48c14dbf9b721e746df522d879e1372915d0ef1c1948a63a18aaea44f1e0487e87c4983b1d043a18c1c9f0f1d9c7c385ac966f1d043a18b36a44b1d043a18c22a447294c910ca6d02de2bfa90fcb090faa2c0290ec3291f5a0c9290dc3cf225d4866040822f03c1485e25b85b4a073087c81c521586de3e9a909c51f0e2e16048c15211897a16d2907c57302ad48367c8920ba1223f82904c85f109d481e1fc84b50861481603d81111f69381e1ef80fb1c0d480e24d84ff0b5d477e8ef8428a403200c347515fa18a162425e86a122be40c28ffc6a11f4124063d987b10ade1e1c480492b9256232a8fec5930d4211d2480c901092947ee38b8766a3f314f432a8428a3ef18940da51f5801a01f28f9c091004910ce0488432a3e317f43d851ef817a12728f6c4b70d8e1bea8f5c55b0b5d47a63c2835d0f8947868f087b0a3cf017c0cf81d2a3cb022c0fb51e3896212628f0c6e30ee9477e01b9014a3bb0f2c2ba51db80be10b28ecc60d0e79101e2038768a3af0a6c1b783b6a3ab13fc24a48db91b60ce28e9c5030a020db481651d186da194a8e7c1a90399431e0cd81cc8ca7051c86346498c92194c2f251cd8c0a472e33585e4a3933e148e3c8911065471629d91c0a387181c1f3414b829602cc0b151c18b1643428dfc91f0f3d44be2bf8faf225e136a8dec783117946ee083909f23731d24494c8b91261236e46d887890e721cc49451b7807a13a28dac511086146ce1fc8494a36301bc0878132a35f10dc45e51ad8b2e1c443d951ab807a0f928d4c54121ee46828d3c03d234b182c1f451a387de24b28d0c541233f195c3bd519d8cae1dd28cdc0b1016e00928ccc59721c1221e02c8886a1c343843fc51978b2a46567db81569f4312c47d051278e92449a328c6510bc9464e3889060a323183c80a518f821a3f228c6c55902ad3f5e1628fd70599234645388d0a31700f480a518980a607328c3c6a1097611d42b787b6a30b14bc85951839bd2137a8c0c0391f1145fe0938766a2fb03f4274517b807a0f9a8bcd0ef0f3d45de05c8fc8a2eb021c0515173814a452625a914888b7116c2a8879ea2e300dc03e516f814a05aa8b6c04f00f9415e49881051171015e02b9056a2d743942ba516988da028a867c711219d117633f845ca2cf1e043e15165885e458e288877aa2c31a8481887b922bf15bc23a803d07d145762a887c29f133e24051515b8bca456622286bf0929455e24a91558d7e17928a9c8dd11c545463c087410f85453e81290911f2144862e9873c822b))) (q (q (ReplayFast.packedGroup 6 0x784114826d04ce09bc65e8d111ac6012c91f42d18f361a320f0cd610bea0634417887b1aaa354c2d381e1059e0e241c5838d1c0507866a981e105630e846a741e19ac217d40c6882f10f621b46a98e03255217242ec8d4f06020c0c3ab833f0f261e746b381270e7a03f466e415b83da06540fe85670aca169c1a0815b060e0cac19481eb055e085c6a9821f1ac217d40c6882f10f607841588bdb16da0d4c1da8bd68563354c158834b06710ac61a085a716f20d341da8b7083c307846a782d51a224b549758cbd049e358a0f0c5a50b4e07845c08b850d66358c97692eb039907861a7833882b7078410b81e103da07f46a9821f1ac217d40c68829105e402c43682b102b6344416882d51a9d0b4611481a3034218740258d6304e232f20adcd5303fa087c6b085f5031a20a4805882f10da0ac4419880302f216942d3826b04d2358c65e81a905a2056c16b8ba906b22e0216bc5a506be0d5c60c415b88fa056c6498d53068207f42d382d7170a0d0c1da8b9e85af0c3c184830d0cbe16642d383590f821ac44d885c50d1e1a342c1879d0e0a1552168c65f0bea0634417887b1052324c0bc85a50b32169c0ad8b9313662e2c5bd87c10f7e1ef41a686b108f611fc6b4833b170e17146ad86eb0f3a1fc46ae88b51a9e1d8c16882d7118a2062158c08b030a07ec6e885d10bb2176c6b1870d1a224b5465e824f0562005c0d782bb06c2352c1848be285630d04286850f036a0b3c1798d4f05620e3c1808025006200e464e812919b91c362d285a70c3a092c0d280450096032465e41e183da06540fe85a50b460a7c6a982271a3e0c2c1c888291066402c7fd88c90e1a358c365866b1aba17bc0f08fd10d921b3468886110c7235a411e881a83c308a40f181e10b7e001404081a5197a09dc688439182f2142c286850f09fa063c0c5833d1aae00b46b3847103be337213ec17903fa063c0c5818d005200b42f785f90bea09f411182939952338c6da8da509ca4aba13ec2231b59096e7f4818c83db06540f68cff0722096c68282930d960a14113425b872208a467581fd0cce096c1c6829519ee33bc13e8cf9257e0e34333822904e6339c30e887684fb08a43fd870c84b70e4412d827d05270a4c677427d8d5216942d38285050209f40438059018123f6095806484b70e441148ceb03fa169c12d8cef11fa33dc659830706220e141748cf091fb07f4675839104b608a447e8ce699e7402c7fc48fd8c3a33bc0fe85a719ee32cc18388fd070a0b3c65181a284b7096c67d861d19cd32ce675866703fa078c7fd884d19ee0a2c47ec39f19e50e462d392dd196633bc67b92c3072223f2659d2dd19661b5c6824cb399ee33ac2d285a7018a42a46598d07048e4b941c38a8d061633e296ec38d053a4b0e67581fd0b4a169c67782270d9634143338231018a4afe6598081258d48fe30e81a4a15333ac2d285a7018a32cc54f824311fb33e447e8fdfa5ca0e1a67fc19503da3f7c67f4d078ace15942d388fd07120cac1b0c5a706c133fe67f8ceb0ace159428685a30b4e155c27e81572152341c19650a999ee33fc2b3850d0b46169c2ab84fd02ae4a6c1888cf11a0f0b046798d070ef21d7c9114fdf81e24b7267ec087018133ee12d826304c2339c6828cb310423f7c4df41ed832a07f410f821719ee340c677923f257e07b467d83a5043e340c67f85e9042e33bc11481fd0b4a168c1458851109e216c46f88dd19fa341437b865f0c264bba809c405098133f6114827104d632cc673804b0c32069267dc229030a4b0c673826b04ce09a43128d0519f232cc32f83910f7a0a2c685884d11ae33ec35c847b0dd633f267dc28b109e23742dc92bd2026112c3ce8d070bfe1bac67e845319f60f1c01e90a920294b0e11492c319664bc4682826f19f20e4436992c11a1616e42df879b20254bc630e92c0a58708a404585a50b4e09b41388cf91a0a0e4430e828b10a2237c0d2804501814afe10b8cef011607f42d285a725864bb468292f119ce08dc30e92c11966032402292bea583012c96052f1a5da341410b8cef25aa32cc11d85a50b462a5454c847b0cae33f454d86eb0faa342a961c217043e07f496192d519664bac67f8d050c2633bc11d8d030cbe17a42d285a3051a214442786f710b62374977c63b0d1e101422584c0a5d7169497a52c3842e07f42d285a725d6339c67f92c319dd48fe0ca821719de087c68181fd0b4a48fc97892d519664bcc67f92ef1a0a4bd633b862b0d914bbe32f823b0c264bba979d2d51966085c67792ed1a0a08ec54f52f199de339c0e692ed1a0a197c11b92f0a5db169433b86230d914bae0628cb2a47f065410b8cef043e340c0fe850d0a1e169c975923f1a0a09bc1358cf919ce0bdc67982d5170948fe2d385a5175208a467b81fd0cbe4bc4673826704d233e4659839108f60a2c5cf8cfd109a48fc37588d719fe184c35b52eb845233bc68192eb25da3412975c26f04e24baa976c65f25da339c978c61d25df1adc46b8ff8a5db099c13492eb99f2056c65952e981223742972c5670aca4b92973c77b0eee190c82952e5855e0cb2971c1a50c764b86464883ea5bf013c06052dd8ace155c0ab52db857a055a96cc081045e4b1e9638288a5af0b0c0ab52d58b4a169c048805901914b4e2a0877aa5a30b1c27282c4a59f) (ReplayFast.packedGroup 6 0x34640db8d0289c335046c6823f040a1382386c2ed05ae34b436d870c85af0bb41d982d68e4b2d1417688c517b61c945bd847b0dce1bc46d58d35041235f2392c2ed168a1c945ce8da08e4b0bb446285650ac614342d184fd181e1ddc3bd86430bfe1cbc39286e319c619f454f89db10ee1f440c089d90bc9276e4ed89dd0bc92fce5f68bf30faa2fba607c5a316e32a7c54d87d5153123162b2850d0aae13f436886db0dae1ed4653877b118a2dc25edc2ed1b3e2e7615182d6968b056c15887c1854629e2386c2471b3d138668281b71a350bb615184e102b6159c2b28557011640e40f983290e1a1bb40ab82c105d91c3615885670aca168c2d385570f6a055c07882c1108631845ce816f1689166663386b318a913860ad85a50a16143c2d3855709c2070c0db80c500ba1c34918859917a91c362708c19030a0db447c44e18b4e138460784e1030a056c2d2850b0a1a143c2d384fd0766031447c870d06321dec16281c900ba1662270c50d09fa06fc27083b30ef61c360c2815b0aca155c04588f9207207dc18c87b50b921764162912d058d13860de84e102b61f0467c82c50b330614045803903ee176c84a42b182b6169c1c6870d19e20ac45ed8c9b05320e2416b82af0b3206bc04581f7058a176c07f4c9b9936327267fc32b1957022c81c4bdb99560ac41c68cff0dce2f6a67fc2b1036e1c341c682bf05321ac267dc27503a533e6285850f0b4e017466d81af071133c62b3856519cf061c0c2832c99c7338c69482071b11338e10282111a7933760bd8fdc99b7142c28781ab00b932f61578388996b35a4685820b1b3132ce0ff8cf68e1b169c1c6870d070e0a641584cab99560e9c1d08d76995735c41d68d98995336246a9820d19ed329e6cc8d49041236e264ecd79072e35c2386c38d0a1a143c64d8d7903c2370c3864c9b87260e846ba4c9797ba0642649c08b03e530662d38255036e303e2cc838885db159428685a30aae13f43db82ec980f18e4933819097c7235c4704b8986a60d245c44bdd901a20c25edc5650aae1edc28685a309fa1fdc376877897af0d041da48b58f3622d25d4c37307690ac65d483a505612ea66a983a91ae12e66029804f04fd2e565cc83cf17291c362d3870d1752179c5cfc33b173d2ea638685a716fa30445c5c35f180d2e1e2de82aa970319940f248b58b46487c58245998a1a143c17b82f50f820b5a149c2230f6907862d381e1116a0a4c2cc4b718b4630145fe87d5180126ce4d9824d048232e24d9ccb5048e343a45ac8b503c307844d948b58b4e16645c38367185516662d38bf30b3222d45b84b7b8b4a2a525bcc65f0d1d2dc65b78b71069a2db25b7c35306ca2f5a4d9c5a713662f8c1a98b6e9367169c1a3834916f126c63ef87d317fd23162d188c517fe1f6c60148c58fa21f3c5fd48b58ace1594825487b97da1f445f948779a1633dc3cd8d029087210c6c88d990f2e3622421cdbf0f361e646da481b808e019a3fdc86b04f91f062d38319070d1c362d3870d0f7f0d4c1a6834916f51c362d3870d181e0d1c5c2470d8b4e0d0c1a58b928e0b07ac19646b18ace1594286850f0b4e0ca417a83888bcf0d941ac8b868b33169c5ee8b7106be2fca270c26925a911f6024923e86770d5c61542ed8ef21fda149c35b06ba2e7a0f6c2d5034507862d38351069e0d145c9415b83fa056c14981e103da00a40c5882b109e0654176828d0452017c142833b25d64bb40e743918092069a19ec7e10fba323219dc1fd02b60a4c0f081ed0052062c415884f067a3632176c28503fa089c14685a50b4e08a4062839083c30a4c0ad828503da06542d285a703c2089c17682290722021c19d80c9193601641158c96872308a42d283911fa211f465c822b196911f611782351a1d0e466a0822f19a10bb60fe82ed1a823634655833b19a202041d28289258e21442dd825a867716942d3839085db16942d386cb067634e465382ed07223322176c6cb1b0216944218d171fa209d41468d9b109a0c2c7fd82ec8723021c96f433b8bde063414bc82b109e0a320f0c21f0526056c0f681fd01160784415884f06760a5c19ec3a505210a5e11485a50b4e363465092eb1a2a08d4661804f019107860bc818f0316063419e802d0bde17d40f0429383da056c149829686c316942d380c485270a4c0fe8361045208dc11d82910722330c1cf8cbe87234b541d28d1486c30a4c19dc1fd05190a5e0f6829702b50c3e33381e4852f0a4c0fe829705190bce309863a852f16942d38229046208dc11d8d0f1972016404380c8852705e40fe8851109a3fa47fd818f031606340018029005a179c2dd85ef0bf217d40f0821f052608c40f242939a62336c6a2847109ca13820f0c2931b59056e0f0821702b509f6025824d247d056e0f0829703da078413e8833100620a47fd815b03fa16942d382f31a5a35e41118d9d0bea0c3c6cf89bf018a3312187c6db1f361e6c6d042f385420b5a168c65f05a10b5e2d38fdf071107860ad81ed032a07f42d285a71aaa07841138d1f072220a48058ffb05ae0bcc6b189bf197a021c0648059008a3444120923e85e716942d38fd11a22210c0628cbc85af0b5c6b1827504f234444218cbc85af08a433389bf03ca32f40028273247e34420f0c15b1aaa07b40fe821f1ac217d40c688292016)) (q (ReplayFast.packedGroup 6 0xfc629890b281c3076418b40df89ba038406f806d1172136c21c843b07e60fc438c871320114afe2cb80fd0e7241c28cac4a717270d7c93047bf813a46521a3c7bf068e2e4a952c00b001a02fa951c5370966403a382c1470f161c1293dc379123949de29682ff0ed548c6178879ea4433a0c3b48ed29f4f1d0c3a08c109e6703c48544edb828e3e9a710ce3f1c4208147154311832a072a185c30b1de63ccc1888f4886170c2c77583091db50c2e189830b1e5d487e76f875f1df9482e1e484cf0a2d425669a8535223e42528fec2b523f3042c06d50f789f6142409a4f4d8a0243da78fc10f00b93c6e0c3818305e9395672a839b07263c3478b84d91ca539567a683a51e3e395426c8f1a9e9b396c7a284d91e99433627f90cc9e0b3c141d083a91e313c1678483a51e7d2e165c283a1072e0ea47854b85970a3c141d28f34970b0e6c1c98f02868f0d1c5c250d59a6a164429a90d4a1d705140a180f1026200c487551bd8286061c15d85df1f6d461e580817114dd45f6534817115ed45e625f85b080db13142bf88ba80d701ac000806ca2bf1b1c8d95113827e46f25bdc51f16f543ae05181951f3f0b34162870b057502d605a8f9e95430d1c1a58aa0937326e44dd8024a1c3043c0388132a1ab425430591b707cd07be0f781eb014542a603d8130a12b03cc7f7445d88ba46627e8c34906663f42825c37d1f2903fe07f87f8a0731d041a98e0ea0371c5c28f874106a63f4489483a121f93fe62c881471fbf03f40ab4fdda12e00e46f44fd18e8215fc38b8e0e9f5314dc25985b09c07160c1e78d5c9bd31e2c7d4832b03de028a329c3790ca5370e3888db98b1636e26dfc4ff0b6136e629780fd09cd36b608c837f1f1936ae2a68d629b4315fc91640d3822e034c0124b8586860d245c24d9f947a36760b88a509b371d0493d48258a4a20926c6c7e922bd12462ad84909afb164c8c345e7869a179a5b7c36716dd35e608981628ed307fc3b44b5789e22d5a463c52d21a9132626488c69ad31f5c6b44b9d8af22e724edc60b13b526ce3c089b2968f19dc952418f8a5a2d1a0bcc179031d23e60c288f891db09ac4764d77821a41a25a2c52f168935d629d8fd28fcb16243f24d698f0a0d246b1c7410f890bbe24d8499080249da0ccc2af033606641774239899a08e26aec7171bd2136a240c4a507de1202248c093092124863a089211c19241621b89049ab70b34162870b0e79355e0a685a70f16164c2ba4d55829a058a6a7c3c70b2245f251aca350fbe1f6c5014a35940e1f8451a4d4b8fce352639787b09a8b1fc41de48af8a36160438b87db115e137a6a0c0f1208534f60ca80a29a7324bc806879e9a6b16446544d31878e0f2c8754d2d86e60a0a2c2c52f0b0a416a694c3c71a4b14bc2c2917c9a3f0f1c6544d1b8f2215d25bdc71716f5345e2cb80fd0e724382682c7eb1a0934460788bd49a1f16946614d078e824982682cd0701e23412681cd0312fd341e00980210b9a340c68280fd077a0a84051915f12fd34162cb80130042055c2b992330f69340e0b7894299f315cc3da4cf18fce1cbc8f083bc99df0a8c32b81d299d715cc4e04cd78ae61fe2668c31d0ae93336954822699931e2c3da4cc785460ef2662c2a10779330e2cb83cb099e32fe0a38cb98f1615d250bc4b11965283e24f8c9d1966285c25184a7141d285e50b84a5141932ce1e383cb23f932a629a92a2994f05042ba4a39994e1f843ec8a38994f280c3ea8a0a993b0f1c1e491f8993714cc2c884e8992b14cc2744c7d8a82133c1e4874f0222145a62ac725065930660ca829d03a9303e4fc83cf13f52f6e5108a15079e28a23d6c20d040e3c0c76e808b0f590bbe17781af036205447e0832897a306541634bcd888e125a5cec51b0b592dee2c0917909bd244e25a8912968b161427449db89ca0fa24d9c7d32055194639690608c8f191c32847a78c4619cc2f247a18f4215243d348e78a4a444a462c0910cee4b1245ac52d2416435243bc72507691dde3bb88771a52082c6754877840232ca3bbcd5319de081468f4725811640e41b78de48e1b002c00a80a28aaf32a42ab820b042235822abccef041e340a270c03d0c0e406a1b0c6c50d821792158c2b10b4e298415885670b46155c565816f02ae03c452342ed866a4a6a16bcd49040a36620adc29902b507860b78a5682b7159c2b282ed02b60d0419582a303c103262d285a700160034064415b85da13840ad83611971056e270815b0e1a0b5c1b08cd70e4a1ddc66385ab10ee1b4466881c919ae32fc2d2850d0b4613f4664877b0ec22fec64586b318f921de66b8cc30aca168c2ab87b5199a08243cd8bcc8eef0d8466b8cbf19861594286855709fa1ba437787b5199a33243bd82090f361d845e8472586c2335c65f8cc30a1e13f464a813902561c942d58cc719ae32fc66185650a1a155c27e86e90dde1ed46668cc90ef61e6c3b08b048e4b16942d18b0316462cbc5a982090d6633343688cd08e1b0d8466244e1968a0294176850d09fa1c94386877709c2091c4d98d251a9206dc6758877037e1dea43bc2b10b46169c0df8d390c261d842f7863911ce21b4182d22106091dde392870d168a0bb42b2850d0aae13f436886d719c61ed4653877b0eee34a445a8d3c8eef08fc3bb82091a2a06dc67b47778da2) (q (ReplayFast.packedGroup 6 0xd6a58dc13f020614b42d08b030f0a358c57b892f126a15fc320806d104648b421a843702ba2b648b98aee89cf03f406e84e706824c141ad44e78b0614b42d084e7027e1e0c5819129125e114457b4729827e1e0c8ab44e7988630f489488ad21690d6e1ad835f06ce2f7a1adcc4306b62ffa22dc45b0e52139c58b8b1b16d2425c5d64b69962e2ebc2c18b1b17aa4a0c2ae8bab0e2e3e444878911206a4034894913506820d8c5b48edb16e92c6e5c68baf020a3f841ac8e511261139e394845b09ce294458d82fd020e1d0c2258b0306ca427c3c08931229e21a4388871705ca0a941658af7213716447f890b2a0e3181439e4b1ba12e2c02273c4e714a24a6c58d8b029ca30bf43a188d910d23e4417287111ca141967788ed9041639e258dc2fd1635139e528844b20ca310c3c0914f0e221c5c61e859109cd419617e81070e860d5c3c18b03213e453c498871110d20b94728c2a505911ca622d872914d537862c885748e53116c3948a5098331fac1dc4b1b8e8214b41af87851ac624c458088d90fd6165c3b381570e224192588c13f17fe0d6c58d42398b4a0fe411c472988b61ca45888aa90a5a112c97b929b16061d041af87851ac624bc4988b010c8223643f592bf0ff22bdc2b991ad26112c465888aa896371e0c2c18bcf10e62ffa588c2a316221e0c09f858302061684581835f2252340c4978935077a0ed44bd900d08a2208c1b9919515ee057454c8a830b220294053809d0f7e055c5778c19080215c437584968e53116c39482a3077a1fac5804b1188964bdc94d4b0f9ca204946f0472988b62c3c588852d0e524a6c581874106be489a587c45b161e2c4638887171fe22bda587c45b08962c3c5548b110b22381c0ab82a3028a0ed497c80a29623160c2968b03024e4a6c1af8af709be22b48944b0f88b61ca622592f71551116e8aa8729213614949818b110af6129c2d688cb206a112c22d8b190fd64afc58a8b1b1f6646b47f0878b161d116e3a188cf11b22334225907108b61d9458586310542027460c50718e221c5c8388b14a6071494225931311964c4481a930314e23f8452f5313a522129c5315311919e23647c88bc10e2229a4838c59120e14c2e46685511136116284dc16f0a4a15ec48b85ad11964c04985909aa41f16442774917894e2922394d1550e52245c51e51db879a13648ed4917922e4c0c9888f910e22483c5375303a12e29ba48bd3031f22245c988c90f206a4a647f08a70a61b0a8437c53038e221c5c7f88a68922f0bf42928f91122e234c948849f0946299c5ea855b236629c43548d9a8e5305bc394909b2605483e3f5920ea60705bc2928a5507e24c0446592912606293a980d03525323f840f0509ba12e2952394c16f261a426c0b78743059e14942bd9301121e232c48f8765252218c424f8d0325324c0c151893f0f06293c1da879f1fe21cec1c5867f0e520d8437b530f8ab615c40ab509b82de426c986c7110e2e3fc4527509b8a4a15ec985929103c24a0c84f8781149e426c497530b91964c0681a909f03c146268c481d4a2ff049c457515788a224bc8945155a2ae45549854873a32a0cd40ec8872a2ab45fc7f887290e760fc42988d4f0b22112c52e92f714e24a648aa82a114b24c0453751cf86ba24aa8aaca6f0a4a4c044a28a59239e4a4424f84a314ce055c1fc8571092a4ac48aa51cf8e82232c81a91e9239e296a980c57b232a247c81a9300a5f319640ca82c505d207328cac78325f1455e292844b22ae4bcc97b816f14ae1d042bd8a49232a291234cc6990bc9306660c81952313462403e5157a2fe1644292857b0896381c2988ff11a9e1cec39492f325ee07843a0816f2532055c49f835f0f0a159c2b881451f6e24ac48383fd093e128c11c8a4d0ea6455a97fc143022945fe8bf92ff261729c42258a5d25ee4a64292857b14c64c042539036a5ff4bfc985844b25ee4bca67fccff0f694c2e98192fca2ff45fc97a53098ece049c91b521fa43e3be2439c873062d2e466b191290f0a2e4259fcd63225205bc3c28b3ea2ff45fc53492ff82de293a8bfc44b25ee14942bd92ff093e128c9818a71147a297c5338741260224bc498864111b245fc53787eb0b2e1fe41de85710ae646cc36887b4a2ff1c5c8bf90b4a60f0ed41dc82a10fd6296489a8a6ea6031e143a09300a60b0a6c1da53038a4a15ec2cd816f253207841af813f0f0a358c497864108a201b452a844d0fd61fe426d857323594bfe22592f70a4a15ec2d688cb206a4bf497f874125321e14980d1e91ac60d041da829b14b54bfe22592f714e24bf6292857b0b5a232c81a81e125324bee1af8fd4a5f30cd448c52f786da4be41b692f6a39f19640ca91cea5f30abc192821b05894bde1578325058a022c01d80a2a26b1c5c3449134a5eb2974979c16f14854bbe3f59060a2bf12d48af52ed807634f2975c0fd0b22493a972d1751f91034e0a080d31f193df625186b31ef9034e0b3808701a54b761b292d58f0224aa963c3f109c210b2962c3b5037a0bda84dc641201a426c26d52c381e24b0a228d00d0c82160c28f871709b611440364fb3894e0f3c7d985aca58714d486a902721c23eda273d2c309cd1146228879ea58714c4838445ba01a226c2c1868908b542ce80384eea013129c495443b83020b121f9c7112119) (ReplayFast.packedGroup 6 0x14b42d0874101bd1cee39d92bf15622b449778ac88e77112c6928db90e7614bc2c5917922f54bce32c86f6a5df11441af892f1ac54b460ff8e9ca57f1e043c18c2a9fb33f6409d5237902e038a6cec74305f61d9a5a1d237016a36745a1529d886e01b28cac583232948de0b68cfea1ef0b343028d5a9a371c5c3d1434f86a60d3c5ff4cbd865a32f41954cff816a2b2a439c7830b0621ca201c4030c5d31fe3c288bf1ad10c3645388b0816b112c18680b5185f162c85880f11a2243ac8204bc9836a0ffc315849c977f18ac0e94b558baa177c3aa920a96a7177c2ed83cb1a350a4e0e58bbd03a902d618680b5089603c43f583bd0b2e04c40ab90f70062159c2b982931f1102d605a8cc69683127436c8496816b02d45804b23810e4a62394c55108b102d618680f120f648dc2258757016a2d041a083b306de0db45918b530e512c8e03781951ab63f5c2e38cfe8e53160c394868915051ca65178b02816b48dc5a9830d01e241ec0188729059a27c491b819501692c468948b0293e30a8c1da472982b20c34078907b0062160c91b844b0eae1c4415183b5068202d404c87290cfe2bdc28f8b2307162c4432084db079e11444f989f1185e14fc870813502160092228c5a1027e1e0c2284b11a44a24443b2863116212c8e0788099076a4bfc5aa4b11832a089c3cfc26703991ca62c18159145e321462184c50a3e1e0c591879f086a10dc4938c7f1166136c1e78c710a7e43848af80bf229102d61a085a10896028c05a8689177e2f3c3948bc8816b0d042c185a1145e321462184c50a3e04fc3c18b11164611441b98437244a308c63f81070d8e02d41f68818a533013c05f4b41876a04c45a08b48a46f0c3407992830b22347c29a8d35089648dc22590d5061948de70390e1204e42ec96191bd03024b428f3c5a1157e479c579519180864642916c3e507c6401c01b860103a94746262857f23a1479e09f878523a310dc45f8d628aab22e42aa51bfa5420f8a06fc78506be358c49789310c82037a8d6c7ed0779462e4569236a307022c0fc5173a53a0b1a8abc087017d3fc62e485cb0f2124062c884ef1fe224048bd5155a31201cc0ea51139ede3c9c1058eaaa17f14bc5d9911f16890f9e210890d07cd42d60a98574a167182c8bd4fdd812e07ea7e2c20b1d5937be33881f896d32da44574dc98a02140c17a441f883e3f1269cc51f216933fe0da81cc98d7223c418819098ab0a545d44c3d8fea331260cc7090f210ff61fe8073085d28be3c08a2e972317242ec873c96d3049c0958dc896b3049c72e4b55a5da356c7eb82c5039a172c17482ba96a71c5c57b4b49a5022f525a0c031167f085c3404b3b8c16462a591c783089a46fa58dc7830f02310a517cd39225128b627e85749203181430384ee915f39640928dee861b0e340ac830d08b71fd4663444d8b42444a1adc51f0a5231aa186c45b06b629ac186844c8d0f10dc25186b309e61f22227c3fd086111364d28a6e87ef1c4491b430d861a28f43a180dd05fa484c1fb44398ce207d2186c30d14e22974292857b01ba0db407e8a69216a3fd44929306861b29c452f87810f2614942bd859b01ba0c341fbc0fd14d10c3685a88af089e22ac186903517210d6e22d844b06b60fdc0b78687089a051c21c8a54889b116c1ad83f701ba05bc292857b0b4203f452784c52602078445588cb09ba4a4494c844d027e1e1445f8fe08f73128c948468781ba05bc292857b01fa295c343909e87ef0fdc528461b8582315419443f788b60d6c30d844b07ee051c58084398fd6165c977878b12021ed41b78cab05820cb21fbc35b05fa14b422d861b020e1d0c2d080dd01fa2c0c1b28b1b098a15fc8c18a2d0e261c6494d8d030e221fac2cb87b912f225f44bd813f0f0a3f844e0892f12624394320806d10d222e4308922d086e10e4173804d07ed28b63a182fd0afe14b48c187190e2613141b281070b4228bc5168c41027e1e147f0892f1262190403688d910d222e491684370872231c173804d0c2e0fda58dcc83134b1fac663461b81ba160c30d8b5f213e24bc32080fd09e242d45aa461b8e86037417e92130c3521d631891e68c3703f457b435b86b6186c979444f8a4a15ec227461b88b60d6c43a861a9203051c3f5878b1fba33fa43cd2310ecd21d61b6844b01f20abc192907f05421a0604580a28c3705bc30d80dd03c203f452a8c1906e61d04292857b0b424a645208a4f027e1e148f492fd125e1904036844d09b9186e3c9816f0a4a15ec06e80fd0c361e043408341167e1a1e4978641216a293a340c3b52532293c15088af066a28fa30dc5250af616845a08b59027e1e0c227c4c511ce42d45bd844f1fea15521adc45b06b62cd45af80dd0c362cec0a3836d01fa0abc8e884f116aa0ca41928b5d0afe42d43bf88ab16f640d4344912916460d9c0f58b2e8c3726944d385a101ba04fc1af87851ac624bc32080fd09e22d542bf845100da48dc9168b5d086e1c445a487eb0b2e1ee45a984b507f224021adc45b06b6186c55491d11601186e22d80fd06b60c1c06e8b0315ee139e3c087410b06040c29685a1098a1c5c85a8b7b115619047fa86870d121a0481a88b71222249489487c30c361d947068367067221e443a885b11ae18ec1f786b886b7139c06e80fd25362c0458d8341217e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c221adc52506b5368628e8da09af314fc8704149829235e23bec67b1fb90fae174826706320fac3be81fa833306040cc5119820a44628b0c59722c1240e3f18902a263128489851bb8e9249ca089c11324f1458e2cf91ba912f128444b467d888219f2639c4ff22c5312e62587d918e5323e63287d9191d4cc67ec832a8f1f1e343c786471f821d343bc47a58f021e92997c72f20c14cb663387d118c943ce81f853d21e54cae299905c91871c5438d88c2a653182c23a5327803600841e480bf092d4c963258774a6471fc41db495d89462572990c03b20b14c7e0ca82c4a63b0d9c894531b9db629e28eec4cf23b94c662be87a4a3b3476416253179ede3bbc1018f16a62b15f470653138d4212ec23a443b830e10ea988c43f09314c262bc84da9e3f06ac78f51e38cb210a27a1c43f23c53b8679f8f4304123b82983c5a5087e12c49588fa10d3a1a5c83c5303814e2bca980c46d08ca125297fd2bb07a94bf631d83d525f3222c47152f791964a42977c0eb25fd4afe21f84ad236521d643a82e6a0f317947e0907884a3076412849018e7203f448087b0a36346c449750778a12043c83b52a387fe145a193c32702b91a1e2bd8686a4f703cc098524786ce2fb28d8d0a3062d0fde0c38181058a0b1c06e83f699cf051c673433b97160cec60843e18a6a46c427483e1004947ee01485f5032147e617d82ff1669276e02089daa09f164c827517983a6248c0e550fd910220fa86dc74121b52ed60718bb51f09413e3508fa2829f03a40a75039905606427d3c74121fa35a2701c2af1f4d36e60c38185064910661f784a108311d9649888d90ec921e689488ad18ad219e0958dda87bf1d043c08d5d016a114c43c434b809e00920c7c86702e201b40c79245216243ac1ef418f82e201b4433834b22f224c446c874102da292c6dc84b91686063c52787670b020e8481c4aa58a3e47ea433c34b22f224bc851878106a605b40b881591b3e25fc4bd806d15ca46640508abb10ce04fc8fc831492cf14a4701434ba48e0d2c29d927b02e243ac0368bb307bd219e199833714ed0f7e4b58aa5156a259c1ef8ae30a3e160438b8d9d05e2413a1efcd3521aa0f7c961434ba48e49ec0b8806d155225fc4bd8ae50e860bec1a5810723322aec09f83330f06219c8fcc2a5228b03c4098807500de3edc8fc9144a4f7491c8588171160536e638887171b72293a923c16d14ad491629d8bb283d3091c0f451fd95f62b741e78ae8829f053c8fe40f5850e2a7203ac07501ea04c28f3c4692355468e38b904ea333165468846538ca62332875c58b1a21406e2c58bd49f4f0de49224f8781ba484a6dfc059017d35ce25091a29a73051c8134bb38b0e2eca63fc0dd18af160469c4bb3897a16c25a1c4bd1c111f162c0904e88bb161c2578dbf22391146440883287cf15f405ac5251f0d01b65a1845d00da14ec079844b1a6a162c2d88bb30c160f9c098406d816a01b45648b4308ba14ec2c585b1089603c42288d3521aa10840984451968611742c58d11216203c422590eb016a2d0c22e853b0b1616c403690b11a22114417d8aa688a3056425b8385154e0d2c57e8afb15da2ae42c184371ae631fa036cb4308ba14ec2c585b1238a02d480d90b11a223e9c25b87e915a22e2c55885a1027e1e143e2892f08a201b421b8c5697170d945c5501ba33211745a1858b1a2214ec2d891c506a615fc26284b70fd2406c8f3519988ba2d0c858919905f62aba8ccc45d168642c49239199238943ae87587f8a333147c3f48aaf0e86466458452479e662d0a8efc3cf116146667018ade9163147c2bf84da913f0f3c60d4729915622c481a889f0e521f128c2c07b240d42ae07890aaa0b3086c3404cff83fa3e2239bc1951f110f8e30383e288bb2d0c799873719fe2d0c82c8af715b20f3c82c8af70afe147c26280f11606165c8438d110ae215cc0a28abb1ad231fc49784371136190457784db0e2246643d9845d093e48cc3668031219a125239bc0b515961cdc5808b0320362bda39bcb430896164468f87371c0e25ec96149198b060cdc48c50c18b06413a39bc44b21a91c9e39b87270bc942fe86082509f5310d445d4b43816a2d0c85f80df23be3ea452b9185218a29228c2ca4d094214a421b858b0fd2461452784c50afe0f3c63f8a450f16418438884db0f6a22c433f889f08ad31fe2d0813f18fd477e7d491d18b1646de3f49216a17f02d485f8b429f53037c7d48a54a32719ec2244fa9a20e3ea28bcc35322513ea62c190bf01be3ea40c78a4f14ae29241e7871706a644a445684daa17f037c5234fa988961cea6b2cd8f1aca083c6d9495d89ee24b2329d00d0f41037e0b680de89cf1fa492340dfa20e037a203c78b028e194c157895c81bf101c17e80df0896051c39d858b02ae0374273878b028e162c55187e90ca60abc3da895d99560cb2203c0df12ba101c06e9096880f257406f844b0e762b2456181030a5a168456887410fd2464c203495d81be112c39d858b12b934960d4927a92bb051c0ab80dd09cf2b3c1838ac909ce2b4239dc0fd0b1614bc8db90be81bf05b406f44b389660fe429b91df2545037e558873b0b16461406f813f0b422b447d48ac90f0a0d7c8e88ac681bf2b44561896112ba037c564473b82da1cec56740df879e15fc262813f0206) (ReplayFast.packedGroup 6 0x2bdc031938322f9063e359843709e64ada063c6a30fc63522031cafb0012031c55c939d15ee2bf42be87df02e229a408c897712e605cc5278fc900c62be46b4893511a64bbc07890af026214fc0278ad7255a2bb403a928a80c72bec00480c715724e7457b8afd0afa1f7c0b88a6902323f240b98a4f0666018c54b83510f0225dc4b9874f2086442c07780e7009e00940598aed256e24bc49a900d11a643cc9568ad6818f2bf40048af722fa05cc7f69385149d018e004917d00122bdc57d87df02e6293c0868dad2096063c55c400980c61f34004938714d1018e0048a690b52018c57d8f8b15f2496c0368ae280c7018c0048a69031e031c57c853902da42bc52740c780124d9c534406395720024534816d21d6293a030c5a107de029c06391308013162c9d08af9110a2a9c3a182fb12ee25c44ba8973220e2b5c294893715f61f746d58afd031e44542cf834d0f02449c55c8a4f21b624bc4988935020a18d4319889b11b2207443482e517aa1d9c38080dd01f204bc069806100c6105c206841506fa224c54b85450a96132c22c82ad15c6218443180a10012214c54086830d5a076c3344dab926e2bec4428aa7114e24cc4d98afc926f4e8457c910715ae14a42c58885154e1d0c92d85b3236e2b8c281853b15da12847c68fc9149e16741f7843706820294082848315fa229445387d7117224cc6d54885a7422be44bb8973023205046d68f8d1f923fb454b834115fa2ae43a08d690fae1e14498893711b222148588a4f05fe43ec1d8833106662a0457d80a101322b8c07f80b915da44c48838ad6a1f7293c93b8631050a0a1c5409107013a06548c440d58a76035493c43438e9e40b20c7caa727462be49ce834315fa449c499818f114e29a487d8a4f222b04349ca8fc9093e12f425b80a5220e2b8c576911515ad43ee1998aa706864e8c57c82fb224e24dc44283b1050a063c534893110d2207446c892f201a24d42cf8743273a041429688c705ce18c40cf858b028243ec5408287232a2a5c5719107176612f456b85031f1a3f2413c80bd0dee2bb433f83ef26ba151444950fb832a055c0e780dd21f54e8e9ce93a18b163f329cfc7ef2389035606a8164a73b2bdc2be8aa706861e0c183838d22fa05cc527810d221a03c409a8fc90a3214fc56b8383017a2bf457684a5090d4e6e8008af6a0774e5c04e809920754e5629d911aa70b16a49c28afb22fa4e549ccc10d272f03c4824539595ee45f40b98a4f021a3f248868aa7069a1f642be87810f260e3457c87f70a4a0bec24390db093e18c49ca838323322b8c79984a715ad4e5613082790df54e4e9028ad6890b1214465539181422b8a9c7c37b22194e1657b938502e24d54534538d82323e329c4c37d06514ca608780711f69496e35085971b1a2bdc92d87b70f6215cc3f59328a4b7363457b86a101422a0457e859701364e240ab82c324b61e2c3d4933515724e343978af8a71b1f549c58331198e2b229c5cf711d3a081c778525ba712363457b925b26534ca456453899b1a15cc0a0925b22fa2b229c3d1c502da293a9c2c173149d4e0e0a0932982e6421c5274d8d897a1a843f485890f6a1ec46c6856f26514e060368a68a6ff1fa42c485b50dd20ef29bec69d0bc91cce39985fd0ee94dee08c81648a9b128c948854d11954de6145885111be09f29bbc1f706de07e22f8c5f111e14dd630083e8a6e7114c20883d485a300b4168537188f612aa168c5f504220b447f58f84946b28d49b7c9ff14621f74515536da6da4dbc5fd87dd17d94dbe3ef87db17dd4db66008bfd0fc22fc23fdc7fb03214dae23d8a94a24b44941c453698fb60f9a9b3c7dd031d4d969b287d50fb62c229b2cb030f9e2c029b1c5ab159517e62fc802d03212f760158bdd00cd4d862f78190a67f0b4c99f4847907e211c9afc1a5000a07929aec7d30f494d6e3fa9216a4730ddc91c53599b420c3424150738a2613fc8395357809e49aa9aac141210d4d4e5628a6502e22b929a8ca3f269f05b452c534d81a2038a9a5ca7902e62a0a6cfcd9f148d4d266ff84151eb54d1e01080130145004600f801101454d16222849ca687005c00e80c297bb2f740bc534183aa073402981b4a67f402c40f83910b820aaa95cc5ed082a01ac95c83d481ab04e409a804f0066035299ec09103e53c96792875f1e554cee2f48619082e18ea81cc5fb20714ce6086907b01e23f24018926522e93f7e2c88fdea66f162c92753358cf207e28f0c72f23c14cce928810d01de4b92998c7cd0b2e1cbc3d98573210d4cb62d3814123b948d691a838a890b228481a8484a64b14b417f8766a6130dd41dc495d8e9a1d2c2f2872126491f0e81a88a10d6625743e145b78a7216da200c4950932100405f51af809608d40d241678282059a173c74905cd421633c81f48aa7165c664454d8b3a15ec8d744878e921f644954485890e121427b915c818f154c2a680c702b912263e49085091149e60868168a4e710541ea4dd18632374291ad10b0392420a90ec67b03ed47663c59330a37b47641645091827206f41da4ceb99d6421a643d091136531760a3809b0142487262dc7e3207d313662687d90fbe321a626cc5b0fa23172625cc4b0fa21f7c6264c8fa65a1f7c6474aa1828e46f21a3caa1068d12462b88490a1c3146c91a4fdd8a36)) (q (ReplayFast.packedGroup 6 0x36b40614afd8e2e1d049134afb886e4d62480c5970e7203f4277890108e21ec2240d2ad0d66232c450903522ba120257cc7352655196e32d8ab895ef1fb42da4aed8a521c5c90d4ae38fb20d44343467581fa3fba224c67508912b5e29e90f4831f15ec251818e95930d7435987850f952ae629e8430954f17b493945c18b82069a54bc61d0cce09049af48f1a0163fec41085bf11e12a067748ec1047e38f2534c1a525c218e2527cf731de2090476349cd8b021c5c85349cb960e1f4457f49af95961f44568497780f63ed2074c10b01d241224bad19b04da49624b9c10f22ed25c67f386711b8e07e249bc72f23390cbe0c38185065d231e3a18f86915f04340b1489b939627349b389ae910b298443ac06d1589024e04980c290e7303c4fb486fa1aa0f921c0c111021a0e02431c10b20ed21860a3831f1fb11da61bd902e8d7f1afc40287691d951afe73d8e97040639aa334c111215e41ec28092c481c3038484b46338582425a30dc37106ea0aea279c4f30ec21d747b444f39eea1d7c7b543258d7e46ca10cc0270bd6105426c83d725f218f20edc2370d71034e0868d54801300245648cc701a6076c10c90eb15ed086606a8af90a4a002456480d303b635dc53484f3154e1d0c3e68d11213218cc57e857725ba2bea0edc00915920c9406980091592086457d81db01aa2be42798aa7149e0bf44bb897302de29a41b8814d24a6059408b82ad02ae49949408ae30116009404e803b15021a2487b8e588433293c0698009159225dc4b987ed15ee05bc5348371055a49420edc0dd01aa2be42798aa7149e0bf40698009159225dc4b9814703b629a41b8816724a64944932816517aa021c57d8ae3022e4a04012809d00622a0434483b5043222ba0edc0d301ba293c5ea858b03b513ce0048ac901a60db48e9891d09e6044484844f3949e002456484f3064b1fd457b42e586da0abc192891d04a60ed206ac0091592034c06a8af70c36293c33482e50fe70dc41dc46ad81f22d2230dc0091592186c334907b03920ef2334c0090fe22b2230dc009159212e69cb85150fe24b4a070c1470fce1e2c2a9861b20c1035600490011591034e06a8aa701a60024564829d01c22bdc66283b50f9a1fcc1ba84b915f103560048ac901a633143e680e115ee1fcc57c80d5097329a4036939081ab038457b858b00122b240698099013a2ae457e8cc50f9a3f8449888d90fe62be40ca829d12ee25cc0a0904702ae293c07588c7004a18c48aa40d381c22bdc0048ac909722bec7e980091592038457b84b915f6162406987cd157214dc56b80d514d24c242da8afd154e127c3c291b71b1a2bb457191bb152e153e1bb90bc81ab038457b84b915f6162406987cd0b6a153c06a8ae28a9f12e492d8afa81ab038457b853712e625dc0048ac909722bec06a8af91aea034c3e68ab90a9e12dc576454f949e040c56b852d00122b2457e874106be018454b829b077912e606984b915f21f3c57e44b980122b24070939a81a7038457b80091592034c8008af881ab14e43f985891a961cbc399914681a72a040708af715720024564897712e6034c28c852d0a523f4c5278ad715f612e43c18ae3232a153c48f8a69206a043406a8afd0682358a069c0e101a62bec92d8ae32702038457b800915921fb46ba8a4f15724c2457e8aa71fc224c446c8f910e224dfc3d840d381c22bdc0048ac901a629a42a7840d15c5153e070806c881b1fd4908406386ba018c43791e881a7002456480e115ee2bf43a0859f15721e0c540897712e641f40a093390b162a9c527815706b23f8417e810501ba03e44978931126a436c06990a3201a20741bb9195025e2a5c57180630972153c56b840d112503860708afc8c6b055c156c0f901a503864bb897301c21f443ea8afb11fe2be2070c0091592038454b829b15720ab455387490a8a29a40b78a4f077a1fc43f58af915f614942be8b930c6741ec01880f112ee25cc799806f15ae465c2538ae28a8b0ddc1da40e195720ab45538fe1126221a440e88d90e920d640048ac901c2293c082852705460ef43f88af91ca20bf446380dd10ea04ba156c0091592151415645a18a46129c8ca8fb125211516088800915922ae483e80f120f629a47a6835f258a03841b98a96855b0ab452744f380120ab456442e582de29a2156c16f20fa29a20edc16f15ed03860048ac91572038457d878312ee25cc07881db15f20ab4534904720fa3f3c932924f15ee146429f8ae30aee2bf460e900915ad0ab60ed8af900122b2483d803101e2038457d8ab9045225dc4b982e5014202645718583055a009497784cb853a065422ccd5b1fae171c9a042ad80da14949948ad7094e16b4465903505590b9655c813f03b62be40708afb1502018c851892f055b4bec57e41dba0f600c407880e115f62ae44bb89730a824e5c7e7810b00a229a48cb8025027e2b8c04c8873150103860708af903b62bf43a0800915922bf40868d7515ee25dc4b9925b266649447e48ae301321a1c80c80b915d9076e0048ac90fd6002456483b915fa00245648d7515ee496c571857b1572038457c852504521e143a0838b1256129c9c940e180122b2411487e701c20ee491a83bc81c315040868135027200cc086897712e6496c9998fc901ce02641a540638f060cd407040098012) (ReplayFast.packedGroup 6 0x6c9454a0f87a2258a4d1c3d112c625543a787f12341267e3e88a0a92770f44800896287a34b8c4a1939f07a111362c184c5079e147422688991156115c3e3c79709b50f461e8897e8e8f1e143c18a3a87a30f443a2c17112910f4650992e3060e25bc2ed85df07a21e4c3c1857d0f224e644d6834902824cb42c885951346268428d84a3086e063c3dc84871256265c465899909ee0dfc450916e87a3284c2d392e307a228ec4d58c7d13d23f8449a88d3141e0f1c5ce8d3514490f4650992e312de0f1c1df92b3273224ec4d689a30f0a0d2428d8579141e2e74243892b119626643a38745206a4a043e392b70a7a1aac4cb899f0fc60dfc7bb83cf07a226842e286a111de1a2c7bc4a138fb22642507c96f094a127c5078c9d14254b8e971932b82da2522837c5390fde41ba971c5df060e176c97187930f224cb42c5932aa5c70c1c2ed85df02da4ccc4dd8791265a162c971516f890604648b753339f164cae0b9897ea37304148dc8fe0a6130f1c1e592e58b2a11d2971c17314614b86010801b023236b40618fc8a5bb1e2c8ee513f8e6a44fa8eec5a7029a4772962c5a319850f7e38b857d0fb614941ef52b59f1a3f241bb926aa27f14d489f528ba21a3f241bb80c2a5031d3c2d381192415489e2b585650a2d33e633892ce98d3157c67c46bd97fe0d1462146bb8d7616fc35e433d867a323c645433d867a31a43ed8c628d331a7c34c51db8b1216ba869c46910dd42e61f78928965f102c416c7f52422162c8e08503187a471a265c087105a49aa20cc3ef079e10dc20c90d30905102e1b88377151a49e41ba83770816050460e80f12672421c2654a8b81ee42e2205d27906ee102c5978a4106ee2a7c1bb9227153a0ddc54d837506ee0d04894874112622a2c46c82fd154a2fe69758008965f0dd41bb834117b22ffc5fd8b2f17f22ff2205d27906ee2a64940925101ba0dd41bb834125d62a2c52087490f0a166c293810500122a6c26285790faa0bf46b188251256436c4978931093e18c4320881d1172137420591db15214a061bb8a9ea4f31fc46635147a28e0f1c95952738cae1bd25fcc52d05fa1f3c57e92eb17f1451e2999146a44f489c3ea87db1809489e60187d11801486e0938878a3ef1f3c57e4e5782f618744294dc5a3ee395c0958dc4a3ef049c0928deaa263072c8fb81d48d0f0d8c3434bc79266229c6b944f9950e1fa45438bc7226243247c58a3f150a470408287430a5a140c7e480a509f146de05e838289f34a4c00484c50b1216d424f8b21236e484453f8a7d0b3a0fbc21b84f8a26344c453a4bc7950e45745438f8b26a229e43f68bc6a2632a2454391311b5a3e2c3f48bc6912f15fc44b51ff8aea11847c4515d8a7616ca898d131216228fa898ca8722ba44c49a7515d950e44c453c87ed1f162f1e2d48a5924222f1a898d13122b946b67dc86c8a02f1d3c80b51658e9e467a898ca7306a216247f68b211f161fa48db9211150a29dc53f8a7d0e821e14898515da0fa29e289fc0f709d943fe29d87f52381420607b8af880f301e429e9206a02f14e43f7919e9f3b01ec7ce4bc780c223fc53e4bc5897e3822593c10d20952c868838a7a91ef02f487f47198e0223da389c7190e2644fa47fc06d150901863e688ff00c2442453d406180c223fc3e6858b242e29fa030d01711fe1f348e2858b00c22c8459487cf0fae1d045938a7923fe46b41dc829b0dd20d0453987b50efe44c2030c8ff0b16405c29487cd21a2140c5e38a7915121d048b291ad2422486c8e383b9053629641a08a7302060182590c8ff178a2c842c384bd23fd2f1647f853b202e1f3486590810b0e2f125e3d15d202d2f165e387cf1789486e53e88ff0f9a484280bd017150944f6913913d026147fe47f87cd0b6947860c181810399405e80b88fe99d7095c99e49c794fa129c53d48ff938e2a0c47f872f243523fe4e387cd19d623fa8e6c59323fd3e4e0878138979f1d34321877a97971d343a58bca826f14547c9807b03be04da5e5c6fd239a1bea47fc8ff138f2a0c54487d1150d23fe5e791e114f227244e388ff17952f3e8f08a790fb22f3a8f0ca830f9a0ef48f0921a9fd73fac0bc4aa780562a9a92dc0f1087548d675a8e2f047e3b2a913c04107c9451e959872d0b1e4a848a340fb86ee03ea90dca850faa2a228f4c4b52365471e0a092e5237700e40ab4897879e225a8bec49f17a5459654487cf150d2f4e2c585b4979f05cc5944bcb97962f4c3f08bce97971f5c3ec8bcaa2bb1f5c5445115808e1054033924b0c7d208611f804b104202a4409883c811f057c047910b8802031220fc469083d43ee24b86c8a1eb18048bd50af8ebe105c31f50a78c32012c11f8a68a13704a40138068a0ef184c31d88e12016090466e50498c3218ec9708820a08f235c35c503da01623a440783910c7a0bf4034503981a24cfa817c61900964b8a804c42110de01f27f7d03911c53f3e30c8a689f6b00dc8e14fb18c7a492c0344f8781fa426a7a6c5d90d4d3966037907a99931a8c6644e518a7a45926d5c53d0e9e40f26c6c5fb07ae35d68e381789a9700c403e4551a256145a2a4c087246512162428b9c8a8f1f5429284a50a8e4ad445088a7119624cc2d685491ac5151e29287410aa2151c4954c1d8b2203cc9274b499f92169c00d802116aa))) (q (q (ReplayFast.packedGroup 6 0xe064a485a701a61d5c08687c30ede14ec1c0476f92921f0c6bb810d07be169c069875712de0f2c26789ff14661d043eb8fed164e382c4f38b5513b20d0417d85190a6a14fc46686b3144628444998afd114e28c46b9876e8f8725241ef828113e617540698757021a169c29d920b0bbe1d540a0810d0042006c0b2816306fe030a1efc94907be0a043e1895a92ab1d0c08288b689d3416c16184e88f870dc492f80210036264a27bc4a312d50f7e4a4828107be27b427b828112920f7c069896f021a44347e48341014a1f0c4f7854713e91f0e4a4853f01a61d5c5a443df92aa034c4b783df0f86282c3a08997140e15f46a785030a6227dc240904b13a1265e2c792dc8f870f7c1e38d3509050f7e06985a90eae0f7c96e87f71322258c4c580d30bbe1d5c2e692dd0e7a00244aa80d30e2e26640b987c31a22265a3e1cb2712850f7e2ca87c30b4e330c069896f0e8226841ef8a0715c6267c4ee43df92aa25bc069852513421ee4465903507be140c88191289343177c06987570b9a169c661873d0b521fdc2ca8955143e27e450c87171332274c4cfc37d221a120a4ccc96f0bb6175411486b30d923e0a466c6b306a21f221efc59507be1f0e5058a2112aa25bc06985250f72233c46c85a71986102c6ce8fed13d50f7e2ca85770aba255406985250b4e25bc3a08cc307be27e44fd8a0709461ee43c088cb119a24ac3e1900d0682274489a931a87bf169c66180d30e8215dc2ae89550a4a25bc1ef8a2514321e0425187b915c624ac46689d50682403476d891913890f7e06985a719863fb42d3875716aa04340b989ab1332268417d83de92ab034c3ab8a3901a61f5414089f50f9a1fca496d1330f7123462d183cb099e162465c40d381a625fc9d089848edf355c50d44f782e6266a27ac4a30af613d427b85ad11a224b2069c76f01a6261206ac53d085d034e069828112b625ac4aa89910fe225bc25185a9078e25246828d03131634d43e8878123ae03545ce89510f86232a4aac96301a61d123b7c98501a625543b7898b01a634144a4476f81a61dbc4aac74512c51dbe0698949121616a44b789910ede2554681834386da04441a1476f8fa215f484f893511a64ab43b7896481a7242c010801b01a6008400d848312c60dc492f89a30185242e140895a8edf12ec64e47478e8e1f643ef8a3a8e8f267c50343819fda2d52069c0d3164e030a140c281070115363a085250f0a1f548e743d18f9e2882140c28112de15341e887f50b1616d424f8d29141e1034004896513162bb44b543e78f9e28ca1e8c3d107ce340a2a6c3d11a0a0a02205ca290e2e28ea1f3c991050243fc1e38d3507a225bc3a08785027e0f1c1e5897f001214942bc87d5098a2e4c2a692fb1a0a127c4b5892f1316165423a900d0e2e242a1e8c94905020f44183896f099e008400d85a7028241f43b789a9136e102c14d80c31f92059c2818b2f1a9e2d4c2ca83e6881741f40a085a7060e133c5a985910b2a0f9c20583b487cf1d1c4d689b914661f6c1f349b98e821f3c564835d126224d446c88d31372279c0c789e4937313c44dc87b9134e2edc51149b99342439c7c849ad8e8e27a45188a1f14760d643ea818e87cf27ac51989ad144228a43a182fd09461c5c1f349b78502176c2ea87eb0a9e1b244db89b893773b9c767820b1ce126e665987eb00260084919930d268d26de14087eb0b2e0f1c1e589b7262633149a349b785021fac009802124661ec42a785d520fa176c3649251058626dc15186f4936f004c00d807d0dde44c24d4c28100361fd44d491c0936b2d4c7e989a98a064ad24c9d3050185226e2bc80088edf1dbc140c2811136441c4bf454b8a96468a44dc96309060a044b183d10a7e2d243a247a38e2e1e8a2a5c2f11549120e0b9894287030f444c2428192c60a044b283d107021f343f48d29090626142c585df060e176c3c8932d0b52004c01180210036152c50f806d1371152e2c585df060e176c3c8932d26ce26d44de8fd1136d120e2c585df060e176c3c8932d1a5212f405093951136120c4d589a926ce264a241c331130a05b44dd89bd19ae26da1c0d211070247144a14381a656162c1e8896f25c247042da8503093e3f2405289850a560fbc2ce83810906152c21b8a2113ca1f5c8dc4381914e24cc1c04cd7869227325a4c10d16910a064b2897f050225bc7bb896307a2148c3dc88cb206a26141c0cd6913210a064b5897f0502008400d80c312c60c1c0b9874502ce250c0a0838102c50a064b1897f05020c1c2ed85950bbe1e449968744850316544b18f770d42478c1408cd6a3c70a64782516f9de23c641018f708503028465983070bb600840fc859500361b6437887a9265a0304140827f03520e1266bc97f12c61edc0b98cd701e2250a873c711078e287438b8a191f6703f49074f7787a22d164b18b45147228aa5a2c7e10fae28ca509c71713f516165a282c30b091e8e3d1900d21cd283e1e383c90a6e12fc8f1493b84ee030a25cc51b1f650f464c883d112c624ec25c894912a2268e3f8854e927712e44d18948897324ec25c8d02934724ec4bf85db12de0d743c283070bbe331c3e687e7031e1e444b5859526591dbe0868a128973283c4d184b901e20c1c01185df059e0aec09882c50592070c3b783bc897312e45074a138042) (ReplayFast.packedGroup 6 0xbda091c4cd02450a9e19e89eb191e317a096c04900c9001e0038d0d1a4e0a9c68e839f0552070464c812b02590bde26884cf0bfa472a154c2a71a3a349c1058d370bde0634415884f073e0a42153c2a71a7e349c1548d4707461b4450c80610542351c693856b0ab234ec3da879b159d0aa615386db1a7d0a9e1538d370c2617bc0038d0d099a06f464c802926c220cc46486390c761d7c20284151a86469c69742a7800e06fc686412d993200a468e818903aa0a9c69d91fb041a20c4096880d008a0192153c029099a138469785fb032220c4406806b08221b84699412d8312062c417882b10da213c1808289059e08a48984123880a105420b8d2f23ce34ca003c4cd05520a9c418880d05ee34bc017812305a634840c3800706963264093c04911f9001e09382a705ee34bc0178cb70ff634fc0038123059e349c417886d074204b468e820b046a0fd2096c56d0a12058c2ac84fb025a43440e48d470a0e13ec69b877b0ec20c12096c26307664492093c2a705ee34bc0178cb7009620c440688fd1931048e69382a705ee34bc017882f10da20a480583a1024e0c0c1808cd90eae0474095812d024600e464c83f71a3a082c19f832b07ae34da195c793031213442618d43058e1e740c38d3b069617f41958cb6898717fc89643f787ae072469b43d79062223c414900b1922130c887875b008a0134025807d103232dc202864106960f541fb83d6824f0e84093432b89a2133c02587fb034e34fc30891ca86131e7454342f790662324418880d099a00f417b8d37255e4dd464c840500520124095806885ef133401e86190c7618e4202875f234a350a153c4cd054e13341544007899a001c154c5fb0bea34bc2708d3a800f001c41b882b099a0a9e0c8818d005e34bc2708a191a4d001e69582d5099a001c40f8829054e443c0d38d370b72064401780291a5e4abc64c42a7899a0004024819126c232642fd8d37255e34ba003cd271a560b542838509033e0bdc2b6856b09a2134c19582bb1a420c2415382a9000e17021a5c031099e134c043834a94372864680820919d1286610882051a75285e27d8a2c9423187413e90fd0d71283e81c880693ff11ec13e883d102602aa485c6130052105c48549f5899a378219ec757067927ce00d8021017d0cf619e89eb0faa1f3c63049ef8a3a42824f6c4a715fd123e2d28505091e15d24f5c33d0fb21f5c3e98c8893d3024405f49e7960a1f4c58349e582f216d47aa49e3863e33424eec40f0edd27669818a9c93ab15f429290371369274e38b91de93a32cbc886493b810e123402c893a939308ec9b549c580564ae24cfc581133d1dbe017876e937b1f8c8a349b980de3c7a4dbc02f1b19256e2f99372897315ec25c45b38bf6256a222c2030b650c962228324936b1f3c8a849ad84de37424cbc3cb132d12462b48490812f025c8c949ab812e48724d4cd3101a5163650b80d287c316341f049a1801645523d6c2110f59267e28f8d5c933b24048b0499b899e2d4a4ccc7cf145d265e99380d293271f4498a44e78b12139a4b7c3531715256e01783d8927b1d3431292d2922f0e747f1490ba4d2062a46dc12900d123462ca859120291dbe2fd925502f11d9e01e84e108e249d48e145b58bea3e122d9c22f01022e0227bc5a70aea14240b244c9922e2942099c5f5259901de29f807702650fd614488511fd2237c7c285b9235d0e0613892e8824f049c1804281832a3f5a069c3f50502132468185b3121634e4264814707020a04069896f002600844c5897f12d600243ed852509ee1ee447388cb01ba40d45ea855d014648544a8931d132116ce8cc890a89930a0406985a900260084264844b00da028c277c7cd19891326206896a87eb258c1c0828101a64d9c4c543df93921a8c2a943d38b121e2c27343bf8b1216d21c0c38105020efc0b8897e877f0a04682896287034b14485428185020efc4a483df13e6162c0a085a7099e2d4c1c085030b650e0614083bf099e25242d3814107be27cc2c58b530fd225240a0828107be0efc4f9858b099e169c5a980d30702266c1e989ed05fe27d43eb932d0efe3e341a08d631262236429687410ece1c44009802107cf48cc3d843d392920a041ef83bf13e6162c0a085a7099e006c4da43bf87020f7c4a485a701a61dbc4d38cc3146213bc83e906913ce140c3a182fd1a9e288c1df80dd07ce484a1dfc3df0ede034c4a485a7198613bc83485031a9e288c83e89e706e20e345188381134e24f4140896f077e2f5493290b714360a9451987cf0e2e0bf42968d9b0d561e042c084c50e8616745528d5d121e24441e98955201a0fd470691350992236a277c76f07be25242d38cc31462034c1c089a70a5a1d5c4ff936f05fe23444f3874312b613bc5118993154913be2d38cc314620f1c2c884ef0e2236744c9cc871465256e4d389e70e8627fc17f875726de28c406e921301fa288a468cfed12911dbe4a48fed0edd229e38b8d9a8edf229c4b780d312920e043b78503029a23442ce8bb30eae0f1c2ef85cd003647045078d4f0f9a1fd44fb873d13f6267450389e3181e352c38b91191c09229e06989490ede140c45391c10de2446a453cd291766053446880130042162c05191dd0bbe1d5c2e6873d170a0c6c5e847c38f9e282a3b7c9490042006c82580c31aa9)) (q (ReplayFast.packedGroup 6 0x1f8c49b458f8a2a270a020d2b3078e419c396858f0f5e01049394d318e9a418c7e0913a95c71acc5e392b689eb1acc27a8ae29a5f31346424d0f8cae343c3bc4d2ba552191a693c49701a5106628e84a10831348e1d58f348a7f14fc8c24d21a0c64b9a64cc74d0e961a625bac35106a62dd25b6c35116d904de2888657193204da68ec361079647bc0694afb87de128457d4d0f8e9a330e14f8cc292071f8c2b9878702c6240c28185150ee5343632a853d122530961a8834917bd2dbe6128b6e9a0b2c243ef8b02984b1f4c3ec8c2096df30943ef8c2296db0e341a68b6f16d92f460ca8bd1219e0b12519d2b7146624ba1bfc37f26f5137e91584de99d31d3c1bc8111205933867a783951e7d336654d82871509335e717905f1d953346230846b0ae90b767968eb905ba3cd20a5c14b017200921e9c79307a613e21cfc39f044d330e32b819526811a1e3a48686997315bc2b88328996f156c2b787b2996719641519284864f04fc3c2835f064d28a625891cd254228ba50cc36d1431289e5148a270049329687290309947195c8414c9d8d2e4df264cc4bb00f6196a648ccab0e3d323e24e80d2990f12ec9794af78b122bda615c09713c528de3ec87e1146d024e02d85050aea123c04945b39aea16ca614c7210f61309e76e823f1c6d300e6268c5897f72fec3f087d918052fee5ff87d717f52d4e6158c270faa30a25a5c55f065926ee4dd8b53040a2d2a5a9cb531d2531863c582bf0659010634d86a12566418c02091012385317e11a90210609303e0148c0d809218649264c0b9bc608146ec4be39ca607fc7274bb989fe14043174bb79dda08ec7134b8b8f160cb25abc02b22292d562dc85bb0d712d4e4dd82011cfd2d2e77381ff1e1d1c7e832871f25a23c6238fc71f04023a1a402c3c90796125406946bf8d7e20145a58201041e39d25a5ce830412399a402c6bf100a08449104b4981162cf66f293350f692bf624a8ac9918a1b1c4d58496954319142f24a6981164dda4f7c57f13dd28ee01785fb0ff5188e37c86230df90d8636380d306c128ce2ce929c946319148724a2f8ade4ac48724a2d846a3ac2511d19b1f7d02560f9933d012a058a510c5c72241287e14e83b49433474c088909112391f2e1628f9f02ae005c5504327892a125c35480a5064e1f2a507d2950261121e1a6848693d72cbc86c49c18b021e043e982ff0e821c5c8768aa49247165c7d14909828244ac8bb80fe91eb1c9c475d0e51381236e2838fb920c5221e25b913890db367c436817302da29aa436cacb02de2982246c271009e123441ac0910185207e36b86dd08612066032883508f91ffe01e88d08eb7080c117844524120a3238ed1d50b6113c65ab84f10a3614845ad4647844e1afc030463d9bfa37fc3cb8df88bd717a432f863917c61ada2e2c04b0c3208d453445c1910e3b1a267c23f048e3b12261c60924e10fde68780d287eb09b499e43d784d24cf21cfc2cd0f5643da0d1c23703450cfe11d828c861333846d984d91b4508ce11b830883db08cc0f6433d8c2617ac3af8638861f18ac13a81b486130b4c0d1c61d0345086616981a2834f068417c806482ff08c41874139911e23d447492bd0c75048e97c863a800f001c6748195000e33a418082c31a860af469087011a46349c0d38d1d030213341cf830909c234bc2fb8139066a048c1a581c7037232dc69b8d0d060a1d7c41b88eb0e39048e0bf800719d20c0469182c31a86326419e8d3704321d7c09180f102562d2a19ec56b0ab2001c674830105860cf43d986df06110cf60038ce906020b0c6a183091a460cf43af875d067e34da19ec17f073e349c09c83350602348c078812b16c105fe693839f02720cd40038ce906020b0c6a184cd0612138469785f707820af4690870102fe060426884cf0a0e13ec3ab87790c8e1c740dd82a90cba24246868d3f0c3a171209ccd230a1213ec19e8c99027204ac51f433d800e33a418081c703720cf2184c00719d20c041618d431a4e069c68e856b0ab234ec3db820f06110e7e1cf800719d20c041618d43057a34843808d230ad615b419681a71a3a060428385090ab20f5c0e381bb1246326468682d3194a30343ff87b710760aa417b8d3e87af001c67483011a460b0c6a1850709f60f5a1cfc00719d20c0469182c31a86141c27d839f07af34dc3bc875f000e33a41808d230ad615b415e832d1a42141c28480f1167a04ac64c81b91a1a0bd41698c0a873f001c67483010586350c693879d1a761e6419fc6df1a8d0cf669b8d0d1a46001c67485070a1213ec16182bd1a861de469082f50ebe0b4c5dc432b85ee08dc6514219899a141427d842f086211a48c841a7865632640038ce904320b0c66c8027036e07146868d231a6e012430c833d1a5e105446d88072016069c16982bf1a410cf6024800719d20b0c66c8027099a401420282bf11b6283c69042198656001c67484cd0a0a13ec6a18219036e07146868d231a6e17ac3af833d232240142348430867b34dc30c8c990092001c6748d2f082a18f4470900b034e0b4c15e8d208433348c1958c9919b2009c0038ce9099a04a40db81c51a1a34dc02486190bd61d7c10c8d2f200a10147d8432b800e070c6744007800e348a182c619235d0c0e2f786190c750c062b6918c85ef08dc23e42a98c46) (q (ReplayFast.packedGroup 6 0x158a0f2c875051a2144426885b1ff607942dd85bf0c7521d611581b91d8d218610a8257012204ea413c85b0b830bcc2a7c6cf1ee5101e20783d48677071c94341e38c0e45ea0bac41708223dac87a8f5a826f10140e481bd1ed60c0c76340b1826e162c05881471b2a36640ba8299077a0cec2a78a79080e45bc38f900303c600ec3048de90d4d101e14c8f19077a29e42e08f711b3236542c5840703e2061484591c5028e45349a388270d4e1e2c830857506521c2c04b90dd0c8a47b2413c1ef007a19347b59349158517061068e9d007607ba0f1c58b028e36546cc9003060e101c0f186090d4e318483041e39de23c641148e9d0e3e13e43c986a70c0e3d6c0bc88291ff648640f1440784da09bc61584b724050d3e0438e4482eb05d42c58d951b3221d419d85c1077a0d3c53c84b70b5e13fc20391591b3e209c353864d0c121bec94f871e904f45bc56486f8880f051c6ca8d9910c245bc38f83892006182420386a68b830cec43a8f190b1636546cc85c110c233822e0c33b10ea3c640ba858b028e36546cc8ef10b820a1c8b7871f14b62a4c801860900da1a9c9978cd88b8329cc2e08a5914fa405c0368cd88677162c845817506763314413487582ea0a8c19d9109104d078e72281e304f2199c7b948278b164a4c86891ab0a7221d47ad454f81620cec09b45378386071478f434f818a322c722433b82ea162c88490d10a723f5a0bad1c50b16051c6ca8d9923822f4c281853702ae3e546aa904b010e00e48b680a3096e0a7c0618c2b00b23b6c0ca86e1044d04de09b80b11fda04dc05887f3159604dc058817527323cfc8ce8711265e0e5c55482f916be2d345ae87490b06383a0bac1370162051c79f8175021a409c4bb913d1eb60d3c17d8c6c826f04dc058404d8c4201340d24177860a3b1a0bad1f916b60be460f413794d60cec4368175206e46748d0813721aa48b47ad8f0502ed0d3e60b889f18250cee1de8175853205d2130c64113dd05d61518175068221b40a38d951b32409c1308d2f1f1e3f445cd8baf175627345d685970f16425c664918084c30a8c1c4817482ef313c62c83cf189105d67a78175069e491c6314175869e2e6a058c33b02b2050405891c117a6162c8e291070a0614bc25b81571f1a3f248d58087007245b40518dff03fa05d4114827904c209cc7b98f191d8e33cc17b417582ae00e48b6926b00b23b1c0ba8f051bfe3d6c37786dd11f23dac7b98ef1269217b483b417583fa0a7c0bb8f1881630cec5ff8dad17fe0cec058817514a22aa417c8f3e82eb153c56540b186762ffc0a08159023a44348c7902704e602c405e80b704f209b476380d31ee63bc40bd861d0cce27444be8ae512f62aa4581800902ea15fc80c8827249e165c58088c32039274619d8bff045227445654c4383fa028a5ffc33b17fe3c147e34bff8676310c83e8a991f8e1af47a78abb1606328c5288bff03b20a7c9a54ca38282409c651800915fe27348438b009f8f310c83e8aca9887310c81c8f1907762cbc2e08ef1205e3f1c1c086f51ee62ef4816502f9c8a40bc7e450398546310a817c117047608d47b9830f1d8d40b611b8ec69e3f4d247b54c4387063d3c35e83551e3e2fb25ffc8f91de10d566218c2306aa2ffa19dccc70675322e5308a8f014e2b1a5cacc7900da322a19dc33b0b16441c9498fcd23563d6c7eb887590ea2e527ebd29323563d6c8e2902f20590cee7eb833b1a5f328c436433b9a5e0cec5cd4c8181e221b263aca93014e2b82636cc7519020f3c63650379fa22bfa19dc38506763d3a817c16d1fdd21d643a8acca05b299400483cf14c53fbe529806d14953f8e0de8ec68b8308ac11782310b813f5e5358f8f1fa301b45724fb1952e3b1a7c1c34914bd3dde1138ccd1e9b1df48114b978cf21e423d1c7410f021e8a5cacb95172d3d1e0fe8fa30f6e4cd435f444188823f9c9bb8cb89e6b00c48c445cb8b963d32796c363224d3c7e1ae836318111d463c08783188d0ae63a882b921e1355e3f58cc4847312d46ab823889131acc2444d4586ee48e405e907496eb0a846a243b387663c0a1a7c34f16ea2eba76dc195053e073a2e0cf730b8239123b5c74305f61daa767c1bb0ded3a0e7748f47047a3b0273fc5930d42473495f91a70f6d39d60cf81cc9ccf1a8c7d14e4f8cce012430e8241034a43f435b4e0b8ebe3c42702d05d200d0efe3f484bd077d37f672b883e9bc317ec0c8454b85f6152a6e8d229240a2b7a6d9c03d21a5152e2c0854a83b718740ed42ef900a0bba659c7eb196527562f48b788fb71f6c4ea4d8d8b023632550c51f23ed256e1e48aa0832700a40c945638056256a20fc03d083d0c9625a83248923158c2484da39b720ab26cfc14723b1152e3ee854a90c700b47f7450f8a1e218a612c23526f125763f1895c92ab14b44aa46bd984a1af26c6c7dd2345208604088209aeb17bc817408f8ae2023a576c4a115d925d60c289749abb29549b38a3c9aaf14443a8915a9a9f11ec6a3c24d14212f1e3598bc711990ad615a91109a6f16943a992a29a3b10dc69b4aa18b9a177c68e432f865e074c3268aa09a870f241e58c8e9a7f3cf476e82471c6d34ee94980088237046c0d782f49a6f12848a14d33a3c20d8413a90c69a5f0e141a38f4e9907414c8ce4c4d9a5e31343e98c828f5f) (ReplayFast.packedGroup 6 0x402c44682f7154e3b1c0dd8f6a819b37fc03f80cd1d3a00a4225846d08e23d8c7ad85fb08221dbc1ea81fd0e3e2244407881b00ce39140248cf91d8d033603f844b1e323dc474e85f5041a37fc01485b51066200c5bc8f731056213c347828d0cca08a477880a1253d02c6050807f816201fc06640ab83863a7203fc07f044604dc01880a3010e2cfc77880ab0da23d8c7228f7308f6199c1238a111fc502ae374807f826e03b411281c71ed606e476386190c12060478c80310b5241649a380a31de201fc043822b1c8a0c14025883d107e402c4098881109a05d47b186fb0cd62084055828f0d4e11dc2518ce111ea31d42e98d3282eb071c7b592c90d9e3d6c7b985ed1f32412423b901281db04dc0ba8f63006203b434080a30e3e021c04689c714fa128c8a48a7e81db04dc0ba8f631d3a3c6401881fd043e026477881e31ed617bc0be840503b63d6c1e384e10c0e23440f280ed1d8d079611581e481db060c0298fb701da055a0f2c5ef0c320c0c47088e3201620ac0d280011f09076e35a8f1882fb17bc0188fb524663d6c017840f02fa26dc0ed883309aa08b446491fd222e18fc4e68ade83c7087c77881fd254e3d6c0bb86cb1ee5076e14b817c82ef05f4414900b1ff62a5c30041759d3a3c6401885a902ee1a040ba41778b52087c0bacef10a9e1b847b585ef02ea101421082f31eb6238c415817c82eb08c43708f6b09823ed423b8f5b1f3211440be4137826e088c0ba81b70da21ba47b18f731d8e00ec82c80a31de2293c04386671c8a11ec50841759d3a05dc7b585ef02ea3d8c6ff8137044636546cc93470022076c216803d0c0e1d9c4688f8907f619b487286a683b7105c3688f730c2618ec474880d00d60a8c0b98ac282ef1b8c09b41758dd204de2d481370c1200ec11281811e3237fc82c934701463bc40a280871c8a08bc0bb8f6302ea3dac37d84170cd61a9c96388f50d8a2a420bacf190076416477882250146021c722822f03761b2c32c827f02ea2a420bbc22f1bfe18246ca8d990d9e1b847b98f6b02ee10140bf8f5b232223441f8901e82ff00ac2f6881b24960bca0bbd00709823d6c9a484770bda209c47d8f98826f37fc09b81d50cb217f478c8f631d3a43d40ba86cb1eb63dcc0bb81fd0e3e1a0404586711bde00e484b86a682ef17ec9668bdd14f620a4002821f1ff605fc77841379bfe3a7401486e11ed617bc09b8405032217bc41988c90b8104de74e85ef1bfe3c6401486cf1ee6078c7ad934905e6238447188e9201620ac4068179103607f438f8e4519f20bdc76340cd8162158c06681c31d3a3dc40188b3f1de2081c0bb81db00622cfc77882070bea04dc471882b0319076e7b1829f138d05de0188b3f1de2081c33286ef1ed61b747b9861300622cfc77881bd053e3b1c05185f1069d03362b180b1019a16a40bb81c70df905de78c803120b23bc48b78177080a109c5ae8f6b1c8a02040f24177806241647788f191ee2130419d8e45038e11147b5884511be06e40bb40cd9ee23c6474e820d0ac602c40ed8405019a3d8c2df8f5b254e1bf22dfc4530edd0336202820d0bea364c6cb849f0842109c7ad8f6b005e05e44db882f1066146c5ce88171006232446588cf0c7618fc46c85bf0c2a185c34688b711ce2a9409080cd01c5076e7b88f191d3a08340ed8f630dfa17d431892a71eb605e422988330ede16cc40185230af21a4c32b8ae70f462baa0edc5a909823dc40188f191d3a11dc0ed889f1eb621bc8c4489f9ee23c6474e820d0bea1ad601786b483b7083495386d51eb63dcc0bc865f1052235c0ed860183823b1a2b1c0b10c02230c6ff85a91ee2158c20281c51ed617a4110803b167e028c77880871c8a06dc8248ec68ac7401c7ad81c51ed617a4110803b167e028c77880870cca3914023889f0ac63d8a44fc4c10dba227c23b8f7311c2184c12390469187230c3004b5f8b2e154c5a44563a00e05d47ad802b2576158a5aecf711ed617a478c803b010e028c10d8ef10cca2d1c763893b0de92d1e11586190c76232442348c39e3200ec7b889ef118639124f7c08725d927462298ad292ef01246f682f691871d6c82c8ef08f2b0bdc87e81da8c0337fc05886010f29218e095806a8f2b3a747b88f19041a17d401486b59e0a445a300cf711d3a18041038ef1011607f45a38f730bea37fc35a84050f2a3d8c59f8039007a39847ad86ef1ed6218c1794795880a081c778808b03fa2d1c7b985f50052127c3ca8e45008e019c403880f2016232413e82f31d8e06fc7b5479581162d1c47282570cf646cc26546b59ee217d435a8f63167e00e401e8e611eb6218c44f4759905647ea35ac08b168e1ad47ad803d167d1ad60ba8f71093e158c44886f3101e2cfc4bb80391cc1180674e85f51bfe18047b18133118620a4419841f007a235c40188c91ed62cfc77886b5080a0bcc36e8f728d6b19947b185a9223e13047ba86dd08ee3e6c7b9857d0f2a184c1798f990c721ad429182450eb224aa4bbc1bf1d8e3cfc024909a91873d6c7b18dff0bea05e441988c9113f1bbc36e8f6b1ee6105417946019d3a227c7ad849f1bfe00a409988311066203446488c30c02182c7b58f75215e3cfa461c03d1bfe45ec80a84050a62019c02280470092391476381bf04ba403c935489f9d3a17d46ff80292392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7479f808500524b34418880d024d02ae12c86770161020e026807f1ee6020c06681c301563dac3098dff089611c47ad93490bda048c55341298bde112c23684711ec63d6c0178406819b3dcc0558f6b0c263a742f7808300fe112c23684711ec63d6c017840f25f902ae02686e301073dcc026807f1ee2020c09480cd1de2081c05540cd838607f47b8865f1b2a366474e85f50116165409d825704a6391476380cd1eb605f601787fa8253020c0fe8f731ee2013403f844b1bfe05f40cc8ef1038a3dac2f48129038a3dac23481b71ec63b1c20b907683333dc432f804d00fe112c0db8ec703323dac2f48129019b36546cc80cc83330714026417d9bfe020c0fe8f731ee2197c026807f089636546cc8e9d0bea081c778817d1d8e06647b58129019b11a40668f631a9e39120cccf731ee2020c1038ef1005217d40fe81990ff639120ccc04d00fe36646ca80cd04ae26ac37792e4819b095c04580cc82fb3dc40418e9d040e3bc404585f503fa3dcc026807f089636546cc825300ce3dac06681299bfe05f47ad40cd88de04ea041cf71009a020c7b580cd025205de0e18dfe825303347b9807f08962754479888d10b623bc805804d1b2a36645538f5b02523b1c99d8cdd04fa3d8c1148a4f0496391422f8467042a3d3c4f1933c825306dc02640cd9ee601fc22589d511e63fa44778ffb2016013474e81931bfe033477881bd1f61033603f844b13aa23cc7f48e9d032637fc42d88ef201606140668ec7060616d413e8179080a00b47228f5b0116398402783c7203245c2066ce9d032637fc0de804c8163085c8f24083809a07147b8804d010602160e48dfe81073a747b985f500fe112c966883310062de2033c1bf009b01fc2258f1900ce01340428f63010602c40948f6b019a07f40dc8ec702ee11c47ad41778c3217b4207863b11c2238c805888b060a0f547228001118a0662066c0851ec604a47b580b101060134033807f1e32112c2388f5b037217b42078ec7019a1864778863b10ea04e647088e32016222c0d2800107a902c604180851ec6013403f8e9d02523dac05881fd0e3e3804462847119563b1c7228f5b0452103c6ba40b19d3a04a47b580851ec6013403f844b016104a602686cb010702147b1804d00ce01fc40280830252071c37d41299ee6112c6ca8d991d3a1c7c2388f5b005e17ec0948f6b026f103c09c83d4825311cc2328de513c619c40c28cab006217f40e08283009e054432290788107021404186fb038e019a041c0851ec6013403f844b1d3a020c7b580b188e227747ad40839d3a3c647b980b11c8a020c9788ec681633c647b9804d00ce01fc23880b11eb605dc77840b1843e32ac1368136810b03b4026c0b10dfa02c4026806700fe3dc47b585e91e3200d46ca8d9908d61bd404281fd22de022c70088c5253e19dc7638e4503f217140a391ff0f1a060479f84f3019f18341b040858bd23c6422581b91d8e18640428ef1019b086c94f826f026d02c603381c700990216332822b2402211a026c085009a1bf2042cf711e3201fc74e820d0bea112c0418ec7010a3dcc0668e4501623bc4332822b0d1e23bc4798ffb1fd22e0400185b4816302c446240cd846a4b0414690112579021610685f516f208dc47788f320163fa491f80010b69020e0e08066809b3dc478c8e9d041a17d4033807f0896364c6cb803108d23d6c017804d1ed616d43b785b3105220bc41984052016205c40188c913aa4af4349868f1ee618e42c086650cc2198c7788d1b091a247c4938e45117a22cc1828c571d8e033c0718053023a01f2026ce9d005e3dc478c820d0bea364c6cb863103823b1c2da876f0b6620a4419851d20163fec4018b791ee60214778822b1702013400280831e7d021624f805f1b26365c045848d1c8a08d402591af009a068430f841b112a22dc17082df1e9e26b4798406780fe37fc066808501da3d8c22584711eb610440338f6b154e271444788e90c7e3cfc279812905863982033c02b03763cfc763804900ce201c404900b11160f542dc85f707223dd416982bf1e6106660d2822b1de103b6236807e810b3dc40668f19010a07f48b7808b034e37fc0ed8f6300fe112c6ca8d991ee6201432f80ed08de118c0f18f6b0bd2105c17988e111d2402c45482f726e23b1c722843307ae278c0cc41e39b2a36640dd8ec705ee08dc3ca900b08f62134722828f19c2278c1fa41db811601fc23480ed1ee6069e33b929f1c0207e41378ec71e9e42f479f891d19c20b5455140ed9eb617cc6ff807f089603b47b5817da69205d65538139a5f20bca076c65f005617cc1e0807f089606ec79f8ec702f60bdc30e8237106e20fc42988dd102a222c440868b07aa0f6435b8715082616047ba84df057e04a49a68f30810b3dc407680b10df21bf40668f19037604dc76380851de21d6c11581751c8903b67b880cd1bfe01fc22584691eb617cc05880ed1ed64d2409c8aa681db3c647b880ed1ee611a47ad802b03763cfc7638049010a3bc4332822b026e05d4722844525b223c4422880711be069a0bac27914e504de78c8ce1076e29e2042c08b0cee4a7c0fc826f23ae338453c40838cca17cc41488311066402c7fd888f100606845c088d507b21a4416d82d9010602142c087830aa903b62348f5b0be6112c5bc88ef11e6) (ReplayFast.packedGroup 6 0x38e03f80011bf6013c0268647011600c40ed8e99030a1bd420f84271eae45b432b802f02f204748e28f3d077a20bc41583ab102e213c145822901da176c01290190196038c72f40ed83f6154c1534001809a01fc323800100c21a040188dcf041a37e2000c04d00fe07f40008e971b9e03b470f823b03323a542f481271d1506660e08e65184a0eac74540ed80fe00046e78e970cbe013404e81fd0c8e1bd403384271cca45b430e8237238a3a2c26083ab08ee0a2c35c888110ad00060fe804d00fe000407686f482eb184c30e8ec0824f184c3b083ab10b903b620f80ed02ea049c71f8f5502ef09f44358178824f08dc30e841f0bea049c0bc92c11c7505d675e8e2302f208ec415884f075e0a2a076c41f038237cc6e08179047620ac427828b075637aa000c00103fa013432386f500ce107c7618f55046e05e479d882b07563772061d26702f100062fa81fd009a01fc32386f5083e019c0ba80c3045209b4076861d024e05e42da8f450002245c7ff923e824f197c41488331056235c401884f024d03b675e80ed1d7505d62cb859102aa195c14040c3883e02740fe8647011606140ba8179018620cc401825882eb37cc75e9299084e013c11b916d12a2406492740c38bea197c0fe817908aa20a4419882b2016235c401884f0d1a1e4c3cb81751a26345406141758c3a08dc0d1828b203a1ada061c09d0c8e022c0c28dd52532109c027814122da030c0ab92171eee195c6bb8a352031019e37a81fd01161894134822300b22ef406186570c9a019a03fc07f0df104ce2ca813a8247076c066c0a100c101fe03f844b08d2033473d8f131e2a3c342fa81231e2210540ba4123819a013403f846108d63c542258e7b1e26197c09981231c5e17d401481770ff63ad20bbc04d00fe118423580cd089639ec7898f150cbe04cc09181a70c4a112c73d8f131e2a197c09981fd1aa2354c323808b013e2d7c09d82671cfa1ef40cc8176834f0f2464741998bfe3c5c3cb8b0882ef04ec0c281a10aea06ac7db412383fa3c4c32f8d511aa6191c0458123034e3ad2099c5f5259604ca066c04d00fe11ac23084690896033403081db02ee066474b8e911c3e197c2f9823b04b6399430e82f7051b20dc41f900b11ba2204426868b0d6e1f4c147425b88d6013467a80610aae191c045813b04ce39f43de839d07762b420ccc04d00c20834094823b04b63b0c0cc82f684b701342348061041a3d54235804d0bf608ec030820d1b0a00a42ab8647011604ec1338e7d073a0a3c4288fe9032105de03081db0aae127c323808b02ee33d474b81230cbe39940d3c1a7027505de03081db0aae191c0458029041a36146c38d831eaa17ec0918ec305ee05dc41b888b07aa1024209813b05ee20ec43f8237014a0184045826d034e39f432e843d0d560e740fc9143060e22941b58369020e0b8c45c412387ae4b3c111814d20450336026807f089611a4230846b024607f4066412383fa191c045812319ee33d474b8e910cbe17cc34788ef1006402c42b82f7067e245c7328e1f04b63a3a091c1fd0c8e022c01489e5105220cc415900b1006213c17b833f122e048c12c8d851b123b0c7a4825b844609a44f1815f1eed09662fa8b7880ff01fc02f81d482ff10540bf422384d236fa03fc07f0df10856202841121ea3d520f2c4531e1903367b68e990bea00a406641e38196038a0edcf6d041a3a6203fc07f033e017c0e541a78c3a08a4136847d107239f20d0c1851f824cd20ccd00b109a0ebc147417780c2191c0bb8f6d05ee08dc3ca883f0cba22040fb86bb04da1ef473e4177841a3a6432f8794824f1a3435b87d3051502fe0938e6481074394826407f809a020c0bb8e65083e3a440158e991cf6191c03f8e1f1d16011c05f4177809a020c0308127009a0184323807f025205dc7898f03008e00a409580650eb220220bbc047005201841068f3b1eda02fe1d5823b017e0a3a094ce2f041a38fa03fc3d70aa601fa093ceb5041a3b0a03fc6810cae09a421984cb254a12dc03f82a6824738ec7208e3f0bf62de2076c1791bae245a042cf131e2a3c5c32f87970d19020e0fe804d01063ad47328ec3026620ac42783af0521020e0fe841f009a020c0428e7b1d223a647458e1f00560cfc02380bf90a2202c47e408583fa02fc0148f551e6e3c342fa8084817f07f40bc8831101a17ec01480bf008e0194076812b1e0503b60bc882b109e17ec014833f019b445c1d58f3c817f00a40fe8e371c5e02161d591168107193432b864503fa0134323808b04d201645de926b017e019e25b80670cf201fc82682a680ff0dd41db4067830a4aa41bd82b9076e17941538a3907bd01360268067010601fc0e18dff089611c40e28f5b1ed606dc29b85ed00562a9c7638f3f1112223c44880490c3240f2041c067009a01fc0418dff1d3a11c47ad85fb005e07247b58c6b0251020e74e806700fe021476380831ec60124014844b08e23d6c2fd841125fd021674e802900ce013403f81bf1ed604a4447883126c1020e07680678106013403f8f7100ce3dac0428e9d02ee021474e81b71d8e1b747b18f3f0092186499d841711c223a4805880d0722426c1698e61057a3cc2042c44b01563bc410386650bd21a3c12d88f280cf020c02680671d8e3dc40e28e9d01563bc410385f5038a)) (q (ReplayFast.packedGroup 6 0x15c03f804d03be00020f2c4151ae9077e16d86fd097a16243da82db1e2243143c581df238a10220efc1df0835069e02b858b1f9a069c02641df8452471478985e90c8e39ec1358271252646ac75a8e2f1e1a18640258d75005e069420a88371bc620ac8a681fd1f09069e1de808385be279c3ee87d71611015e02b804d0002020c36380d30d8210b41ea4057877a0134000807f010607946a48056832f312c6374057819a069c1b5803b1e263c442f486fd0eae35446a9842d00ae165425880a107b209e431581b90d9219cc83d83f080af0dac7898f110bd21bf43ab8d511aa60bd429e84b503be09e4856926b09220e74265814100ae15740cb88da83bf1d5c78884050c7e23a44068dab0c5606e40da8de31e064674728804503be426c72942f59e263c442f486fd0eae4a248038e2f1e1a09e40dc82e196ae378a13cce2f1d6a48d4117c04b1f9d079632b8082834f191c0d3826b1d6a09c4717804b04de08a47898e7b0bea19dc3ab842d0d8a1b1c0698c291f9e3c441dd86c701a61b14137808b0cee192c36a86550bca3c3c0f2822f014207e2117c1471f820adc19441e5818243d40f241a78cae0b846d58302810701fc000804d034e104c04182f5045e3ad47898f110bd210f47658f030ec20edc85382791c5d10f6209826f249108be0dc822e810710b436380d30d8a1934041828a88271b1c06986c5085a0a9c63487b10aa6165c04191f10c1a1bf4323826f04d609c40458b49039e0274050816b0825069e1de804d0002069c153442d83020614323441b8c8e19dc695407f8002013420d807e884f080c76e441b8b2e1ed43c387b1034e106c067c181019d106e0d386c701a61b142cb87b50ce61ec432381850e4d104e260807b10d910263d8860d0302165c3da8787032a4d1c8a680830f4e2efa0d3c7b10b2e1ed433985531a5631a40d3440797f62fca1fec79118321c3c16442d98c1e0b621f8d1ff028221b21efca9f153a1f4454c43d9a6ae42b45df814123590f563628c82875f29543ef8a50852f0a5c1e78c0280ff0ef403f439da15a49ac0a083fd13ea46421c8c5a70aa101fe03f93a106d201321c0d12b1f910dae10d929e82d744ac0b54369875e0cee4d78ace85c30b8c841830280ff01fc02682e1081a0a2a17ac33b0c8d0b8690882a684b70a2c02640bf817e389c1158e22845f33ec1db407f877a01fa05fc22f145901fe17a804d054e162c845800126420da437e84b706d60a9c8e2858b21164c841b489ef00fe0e040e9407f84ea01fc05f825b0ec231941708c6686d701341539293238a00041c0803b054e162c2d1836b0ada15cc39b4381832a45321b5c2a70b46074c315893b0d9202fc7dc8b91075613cc6c28d8f0f2e31921b4c2db054d0b7e56882df159d0d3e1c086770efa43ea17ac001009a191c04582f5051619dc2d1858b238213ec9ad83bb089209bc9bb89e319990cee13783ba86070734315934085eb0a9c2c5908b238a0b6c171cf3503a90b6e36a8bd2852341ec436428d920e0bd2000d27300010306148828c80030ef437a86f9009a000406084bd0962034c30181810c8a329415340c18002030402686f905b612fc25b80d31e061bd43018f13030219140e381bb0106378c78a8eb50c3a05ec02490071e1a17cc1e0865f007641647658e4f0482069441b88dd11821bfc1708f9b03fa1614051873d010e3c5c13f875d18010b863e982df8f9e2b3216dc6f50c06060432282a7168a020a16cc04309d60fa2060c6f9018212c406980010dea12f41de81810c061914041865705730a9c02642238122088a14bcc4b18910a461488c790fa631da148c7df0fb231ea146cc5118a61f44627428ba6ca272c582425b873a348a12cc77b09fe18ba0edc7611e75069e16187f88333195c15340c18182000402686f50c0627bc6a181810c8a020c01d90590df2107c32b865913de02fc1d5808504fe066425b83bd17d22f9c5f28bef17e22bb42c28bea8333195c1de936c82ef363c6bd84d919bd04a67fd8a96824721ec5f840cd8e8e25fa060c00103761bd205fce371e761d6c76e4085976e08c41178e4080ff3ba47b2875b1c79019e80c91968003013403f80011bc6019c37c81fd010a3c4c78a8e7b0bea35446a98647011611a40998f0d005e00c404586f50382030405f408580621a0432340678df201fc0008de31e263c5432f8e7b010a019c71786f5083e070478681771d6902162fa844b08d21a3c7f58f0c80cf01fc0008de3009e013403080311e263c5473d85f50cbe402478681791066200c042868d0f26000403f8de3009a00c4027864720123c341e08e7b1e2617d478a865f0dea019c21385ff1d6a45b432b8e57212a1bfc39e40018df201340008123009a0004234844b00fe191c04580cd03fa155c0948cf51d2e373c74885f3026608a40cc81a70382099c74a8e7d0c261ef474587610bd5069e70f82290cbe399430e828d04f90666323808b0aae07f467a8198825311a41068df91eaa00bc2fd81a7017e070437a40bf82521fec05f41a78c8e022c2ab81fd041a36140ccc1330062030613680c081db17ec01783d525f20c0a060c04f096212ec060910d22d9033602680cd0001038e11b923e800301fc0008e9903b637ec0718e4101da1bd2093c7611e7903b620f81c11eae3b140bc8235052d) (ReplayFast.packedGroup 6 0x1d5c0d3865b032e481c02d926a81830284030807f036218640f2863b11d222a4470900b034e1e24984844b080e0744181876101824d5c23b8a2f095228dc50040c180fe096c060804b07060b3c887415b8dae06c4202822904ca098c1b0825b05b6061c6ba8e891cd60c4c4ab40978002015c09386dd261202ac36b804d0142018404d8299012e060c0db862b037a069c0d88249082e092c054d0310f1228a4364409780ae0a6400081270dba1b5c04b81c3133a06040c4930900ae02ac04d809f0b2a0134153812304961dd430682c315f2056c15f83e908ea15bc2b8832d11b60a341c18e8301523d4420a81dc815302a4110409780ae049c055804d0002028403086d703621b740d382992612026c04f859505720a9c091824b082e103c124809708c61dd48d289db0c16138c5e7916504a631cc2ca80c1092e0e241c186c9028217741d642b980ae049c36e80010b2a40c43d88c690ade11d44ed815684a7493c94c41278002049c25d86590de5049e02680010142018404d85950896015c12986f30962118423480d305320ae40c181b7037a09240938b5f03ee324c7d685c9028e285c1d682a6824f06c404b81e5082a2a9c44788e90c7618fc30981268573015c14c800104a61bcc23084b1057216541f8818101a6165402683ff054e03143ba840982824b5a1f8c7b118d24b5a15cc0570532000412986f30962034c230804d01420184204935707e20ae40c283fe8573096c0d8807f04e2012c15c43f1809a02840308b5f07e2096c025807e8813094c0e842b983ca0ae21ffc09b0142165402682a7024609c40fb8c931f5a17240a38a17075b1dec1d6850d1a610fc602680a100c240c48198b5f0f120c0c0d8807f04e21d840f28fce87b3169c43643ad8a0e1dea129c04d0cae0a9c02b80010dde2672124cca1193e04cc14b42439d32081c77641df80b249aa04bc1df1ea9000600082a3012d08be0548f530443105c6f940c18486094a054c40f082237da04bc0c1000206dc02680c10002088401d8097015602a414c80a3010e048c19d83ad184e3ae2060c001054603020cbc07f0362079412d8249045d03060268001012e02a436b80ab053e0a64030870d018206f431581b5054e45946d58533032d0ae69b687571f9d07962f485ef1d2d06c615c8f6481830a7c03080ab00fe1b740d380110e1a4d1c14c80a90dae0a9c060812303ca00c40518fb70eea021c12d81b1047e338c775845303be42cc305903f11a2236a0f2c123054e01840d38249010e132c0518493007200f432d81e4849301fc12d8a81036208fc2f78ddb082e303a054cc690f62165c96b80a88487090c711823d1c4d090e12482431d6102a615180a8852f373c6fc82071bb502a62cb87b50ce61ec414f9347002202a4315872681530a7c14c80ab0b2e1ed43398c690dae1b7414b806100fe069c00893470aa61ec412d804b07b2101c395872d20c630a459d91a10c222a4c43681a502b220f440980a901023bac2298ee487b301fc12d804b150206c411f82490c3217bc77582db07060e1c167918f221e20fc464863b267610148a68dda84a738e475d823f1dc506c67358e65047e387a04bc001009a025c0d882a3038a1bcc11081b70532094a0d8c001054606c2127c03924a1069e0d38f5c8363025c2cb87b50f12154c3d88c690002013414f8299210a4d1c008839d0de6094c397829f00c200449a382990b2e06c414b825a8363101c12782db070606c4393424f849e090c776425380224d1c2cb87b50aa642143c48c6907b2101c61482530e9a18bc1ff84ca87b309c414bc087052d0e768f88a3084a71ec43958d4304e2094c1b5c9df13ae1f644e743299ece3ba41238e3c86073a2c3d68f3a85eb32040ab42db9dc63a3c1038f4884a70c0c614409780020a8c04b803b000208840518087167e01340db829904a5025e0008299012d01fe03f8ec285733a541038ee8832f46ac0cb409780020a8c04b4297a376028a12dc2df1c7d025e026800105b6096c3868011268e018404b82b9052e048c13882f50a7a36ac5e781b485eb048c138919d037a1bcc85982f5032e14cc39890630ef50a5e16d86f300c2021c26580a3096a00e4018803d03cb326c0cbc0c103ca3d946fc8f55082a0a5c62581970fa631c20f2c1df0d12079216fce1f040e389a12dc29f0001094e13881228497312c56c42459bb637ec1238dc08247048c4d88bfd0fb230120f2c329032d05a60f281691d8a08f477641e59dc63d2c1208eba82d3092c1228eb0812f013400082db0de6085c59f8031007a025c14d89ab1926096c38687f322ae31cc06ac49d01aa130204bc2db0de62cfc01e80310072085c16f822904ae095412980971eca3a5c6fc8f551c7e0794761409781820a9c03086850d1205a42ad8097192a398c06084c108ee065c1948e3b1eae284475e4329852e0f3c62641698652130429e842f24ba05a2194c49d0a2605a60b490cd10d90c0e831862f07f60ffc26042df85b61bcc05882170e1a2cfc01882a7007a0b7c0e882f58ba206d47289165098213fc9a242df842e324c59f80310e1a455c15381d10ed210ca16dc2a3033109e62ad815684e309c47628eb1048e388a138c271099e090472042719dda093471341df9d22081c77241a79dce081c749407f9cca081c7584001834e))) (q (q (ReplayFast.packedGroup 6 0x40cb83bd047a101a0cbc0010d36024c00681b9030618ac367824b21ca1a8c35081cb0062065a0adc00d0126014c02081c1024f049c0dc81e505c636ac0da41238b8e0b52049c0930352048c15182a6824706a415180010dd200340df8c7303ba024c020812302b632ac3b382450652105414641dd83521b4400041a98082000465581a9010a024c1ef41a981260666132800d0c56000433581830d9e092c64140938f5e010400680011956024c0df86d1036e0a8c203824506520ae469f85ef00521d840cc8611180d066600086a10d464d1c34a869b001a060c47a40938002010465587af001a024c0428b7081271a8435193470c561b2c0494041853201020cbc6a32466018404680890eee088442c41698c120894353404182d201041454169801a06b402081830002065c0dc869b0d421a8c0308199076e2d1486e90e509a200c40e5877702d1066635180610d36060c13a82671a861ddc11090e5006205a20cbc00d05c2000435186a1035a4d1c049c24903a90106170800d0306000402081b90e6631cc1de80931a861bec23680d50a2a418c9a284c11f923e7443640d5a3420772049c7750356060c367824b1796468481f8d4a808300340d681ab05c20ef40cc80010df611b400681830082350c3ab80d506d2354c6a88f1104e23c34303803d11a2024c35340d5801a060c00081fd0d3e089434c8c99013a09641b49015032d010637d8d430d361a8434a804105ba437c27f853d07c603520ccc3bd001a06b40d4818300021b3c13a824b03320cec1b48b6f1e160d3468242e185c2195c02b430395b627b457342e1801a06fc1de42dd8e4232da16ac5d10d4d0ae674c8e1f048e39aa146cf571c76091c772427185c238ba132c3bd054d065e7178de3008e065a11eccab010905a63508168843f087c0e540ed882a3d42006c0ed0002003436883bc81db0004076822504c903b61388001001a1b3c36586d10cd6231414680ed0302182401a823d054e033469085410a7a45b211ec001001a1b4436586cf04e22314146823d01db018474089bb010e00c491980a306d2112c2388eb51cf63c3420780ec851b000400686d10d96074a138c001001a1b4413882b9051a048a15cc271001a00041538265030219ac367824b07a909c61388001001a1b2c36890d7080e0a3665580be84e30994000800d0d9e092c362824900010996000800d0d961b440e64263941227f43e88a0484b314cc391877284a7058c436424b87920f2c69341998d3619ac125408f8b2a2f52006c199077a023c006800104a61824338818504c60a9c066906304b1098e129800d00021a84990425984b2320a12dc01523e9094e0cc808f039908762cb8cbe8333000400680c98ce202ae14c80b0811f003404780010d42379465591d70331023e0068001011e1b8440286710bfa087435381850191015e05580570fae1f84581408f811e00340008725077107d61b6837303e9092e39088ea811f195c0478001054e1a8c350800d0397022c84e408f83961b8c0004057960e1f6457f400d801a023c0e183bd00ad023e02b8cef011d015e006824b04a6015c047800104b600d432b86fb04bf089404391688497015c12581d284b702fc13f812284a7023c86b824b8cae023a02bc00d0002070c04781c50eea0b0c12586e90532048c02b8dc526c646a41d7424b811e00340e290d6811f023c12583bc849318240c0869511e9023e000800d054e092c047823d807615220b4c5971f11023e05f827f080d003604781690002023c14586a10d4608f40308011268e00343bb82210b2e3e241ce81cc847b48cc01881ca82d3195c0e640c98c8a23d2049cfb72005023e125823d010e000437486e305320a7c151809302d2015c04785ab04924d8c58187d31601024e043880502460dac35086950d3648cc83184cb01924a942cb8a2f02821ecc049862f0e41092e11e808700021ba414c82a3080e05a404782a7049348cc01c87f8847b0a641518271080e09c43d78122844333d46a881ff000d019e04d8066810b021466b41e58c4a18b449e81dda07e0b8a0edc8ed06da4a5a0cbce7b1bc63c345ee8f0d082a3c420adc2a71572092a093d083127a06d2067c23720420bda05fc0bf24690306299853d200902ae5668ad10faa2b2a054c16f14b5025e76e8f3b040e3a2a02bcebf1dce09047af404d80b220d2000c057054601340008057024e1b5c36e9309012e02ac0c1862b04be06f405480cf054d02ae04b8057024e1b7436b804d018202ac15381c3019f31cc32d40ab809a0004050806100ae049c055807f0dae06c430c81e50dba069c0608097080a165422582a70eae14f431b88e911520a640cb807b207e2f3c43685070a1a05047dc86c908ee16ac25440c1812e10140008057024e1b7498480ab0dae013405080610136027c81890330f6231a43c48787018206040e182c3057e033c393864f0c2218a43138407103e0a34281838301b63a0c01280450442056c0ed81dd1eba17a431d42219d723ac475d839903b22d4a0edc15b03ba4cec0ed863e83bb2384474900b101a443c16e82d52136396a0adcddb047a37c2060c001012e165402b81270dba40c42b7847507ba1e1c3c49033080a4c2405586d7009a0284030807f02b603046d5838305b6316c181895d05aa0e644f041978a7a) (ReplayFast.packedGroup 6 0x6745ba8afe8473067411c804120fa2c14265829e84732dd40b7819d008241f45298b0721761e0462a8a1f00122a6c1a0836d157a04fc15083bd01422b9c5198af101e241ec8398b23261e2d020cec4ef008241f462a80a1033a1554150907f0a9e42ec1cf889b153a2ba45848add052a2afa0cec0a1008241f42b7819d0142010462a907d143e0d041b68239217615f419c816f14ca298c5388a5b052a297a19cca491496290452b8a45052b129c2a642398afa14940048717052a1e043a091290b322664495892f0c82136c20789d0833b0284020907d0ade010483e80a1143e0db462a82a1077a16ac1a0839f067213347038531013208e40b78a6514e2296c4a28781120e063c0ce8a66847314c42668a4b127e29045228a57120e1e0c0c78a4d033b067469b82388673002419c816f053a29c219cc33914810e7e9028041987a01021aac54b204d01065ba8040853f29544c3898b20750a5657584b915bd0106020859101fa0274140c195087901062778041050228ac22c829508850a06020839f099e13b414a82811812308460d8c23166a0d5414ed21b15410a0614a84ed09e20a7c2a08281191a31047ea829d11690a5614a854485030bf42a082810f0244a486d829d926218c4434829d0516065473a42818a820bf49128c85171e2a9406e890f10ca0a2c0cf829d032a0a040e644ed86e2287a14fc09d08aa269c14f44cf80822aa40208b0100820e7c26782fd160629ac1b2800915422c0a267c0a109d9010622a8041099e02744c2829e899f010422cc39f24450a7e14f8443899e0a742218cc480830a740208545076a0ef41b88443833a06542218d5b225a45ca19cc89b14ae11642a68a4480830e342df81fd099605bc19c800914e20bf438b920d008116fe1cf8a55166e13c452b82a117ae15f43c0892b014215f422cd129125e19040048a4b0e2e22c42298998873f027492d80a1073e164468f92c2873f0a7407883b5077a06541cf845883f73d340fd439f832a0e7c140879e8b7336f46d484d919c916d638b8998889f01cc22745b380de3e4a2d5c3c90796034c4f98b408b430b3406b82c686ab0d541ac835d17b115061aa854106b22f7a2ccc7410e2e1d948944585972a2eba2b7cfd114d5152e0798e070a95158e61f8b8d00da30da2aacbad00da31da2a8ca5509962c022a7c4cb14a9152e6bc8fb68a931e6c708454186c60d5229bc51f114d14ce0368b2a89e71d043e7921289db2d6c58b806d1699137e5d68c7700da3222267c09d20d2144c284850320d60dc46dc80990721132e0b78a6e867305bc52e40418e82149c2be80410e2e119c4cf83391b364da432f84530be6480443e44678e821e043e7871724622a9207bc0f70e6a119c2c790a489530af470284ec892732ac23a449185364c8a246c34101ba21e2233c0f70e6a44fc840906c88bf061c400445781ba46f214fc377053d11560c385cf0302178439e82c6833b17240ce869f1999110e2e985d926821b7c666422584e20892220c4430881114601b90088227092c08943ad89420eb2145c2fd051507763e781dc84bb17a4179404d84d201320efc25d03bd11362f1895a8893157448144458a0e34c221ecbd50f9510b605e80d3233500060008f1888371f340004413894e2b0a204c741178d101e5cb857487ff1b1c6a243f182e229621f1c5a115cd0f7e35990bf256d0f7652a8173159d0f5654e80bd15e501063c087d122fe01021ddc54b00110eb61e7857f07590ee621b83ef094222dc44c8456876f147444b43afa196291a1d6c3ef12090e7621b84a108990d1e1a38b630fba2d921a3c7d70fa62d82178c7170b022a94178926c851b0d1c146439981fa00221b4c36916c1096e0b68b4e8033028c7c480870a123f22005c00b0036352a005cd4b04b6002c00c804f07010dae2cf91b886d32c640368b50865344ac7c642e384ce09a40b342e1910a2b3216ec78523610b567f287a4851b0a345cf8c1085732b44112c22514c10a364b7828c853f4964511428d8bce2df2145c74321f109de38b800884eb370c004427396861cea138c3531f05052e08c8f1b0296058a132cd5d14a5097e53e88ff14b109661248a56849f17442e98790849305b45384245897a26a411ec6cd100908961af8ab08443167c3a49057136507960b68a6e83bb147c38b858109bd06a67f281968333162c7c685030b61065e2c08d1a82b7162c89185b0824f294c06ac16d14d9033624d849909fe156c2d840938b322fba042cfef147901062c087170a3e2482006ce09001100060668093054e021414f800d0002033402081bf0e6631cc37486d104ba077c98091590d4d03360008085001a010412e80cc81270a8c042c00d008200040428093077a0a9c066c05922ae021c127923281270214006804100b2195c0938657008200040ea8093126e467432b81d5001a010402c8085000219ac0b491570b2a1022042c041001a060c000827704e606b404281c103720edc0188087019a48cc15340cd81aa1bec919874b08da033434c80a2810b00340d6808502b60a9c006818300021a6c34a8b4511e9056e0ad865703a9056e020800d04ee00040dd80938df600ec12f4085801a010413983ba8083003404981bd032e01040cc815b077a4db40428cab000106660cc8197801a024c0de815b0082)) (q (ReplayFast.packedGroup 6 0xf2c25a880523d2127c2d688cb206a13844bf8281091a028c51a80130046008400d8a27081612e450a44e186a244a225ac5230146123414086a90fee09dc116c4db12fe0a0424680a3146a177c2e6873d01a60f1c7bd822d1efe1f6c25a8bda845b0f1c140848d014628d42ef85cd0e7a3dec114897f09f2114c7c08cab09c23c0411689991321148e140898489b70a044c284db12a2028c05080610a460a1c4b1452381a612c440293090d961b44051848d05021fdc51a85df0b9a1cf47928f0889f312342bc857d14491386140848d014628d42ef85cd0e7a138429f8f2a89c30a043fb424b8ebe3c9a051c48d0082004c01080a301a6169425884db0b2a092c402930913e614d436684f8895f262c246c48d12c6152c27085230b520a04069898500da25ac257816d272a250a2a5c54b12911386246896309c2152e069858d0906258c9aa894302e647444bf454588860b0c3d845238f9a034c2cb9217091a0a045a244838026008402080a28753120c1d283a91e75120e78983a11e0d11e6291928e85030a04069888712fd0a061408478818f031c030447988f2258a140c281090515061088e868a7f1ba4368880488f3010423c93470b2a14d606983c707923e84368930088f3010400980210146123480082810bb6177c2ca84790f224cb4298cd03129111e623c8371076911e623c836f076913e60a09263133512361e380d3008247349a34281891a0a0426dc0d309621b1c402445988b245bc76c82091e510a0606985a518fa004c01080a309b6162c078828089b7008400980a30082258c24684db09c31d144bf43a7874e106a26dc0130046178c216918e891b034c2d28c7d002600842ea939908f2330c051447981a612c44cb406180c22a221f8c597079a137426d80dd0e22055c27090e281f7050491c80d301f5097e3f1865080c30184004825f07e205bc9758a5887e30fc451f43ff8a4a341a1f8c061001234d41e380f30a6a16444a58a8b20f6055c087890d1f6d018623c83f107fe051c0308a7921b20d042469099150e13b64e683a1154112369cc8a8487ff0ffc54283f108f229dc0308a791ad224bc8068d8d0a890fc60308a7907e2097a1ffc3ff08f24e6452c447984be018453c8173147d0ffe0308a7902e2097a030c4ed14f60ffc902806087ff0ffc2468a3e87ff018483e8a5880c30ffc465903514ea11e40a3825f00c213e40b7909f0a8228fa27cca5908f213e454383f787ee152a27cc4791aee0ffc465903514ea01847968531163a268c14d84f9164914c653a806107fe232c81a8f2d119e236412f8bc114e6268c54243ff88f2097c298816f07fe027c04d894b129a490452c43ff84be0184298816f173a127c23c851b1296253452c8a7d20d2494c1b881670f72144c53f915907fe02cc94681f70d5914c62768a7b147e11e48cc8a7d147e018412f851b0f7214fc53f43278f0a1d24193447994ee29d43a4825f0a3615e4262859b00c23f841ac8931126a498446c854d094629f40ae8a5908f213b453d825f24f232cc2988a8488f34ce451f415d9046041c09f815d08f2224a2a6c25f0af2146c3a4806106b2498424f8fe1125e1e1427684c50b3629fc53d83f90a9a2964193c107027e3ea4193454d80c23f8449888d9071a097c99c8a3f0f8249e41de8a850fd614c65e08a8689df13bc45544f9919613be81a84ee89db097c27684f90a9913b62768a3f0a9e0504822838d14ea0bf43e083bd076a1fac1a085308a9f49e4542454d89da28fa27cc16f14b113be5eb912889db13b453f894d129603c483d803100be0edc53e806f232d13b62768159080a097c28d857900c203c493c8a8509f21d040888a190cd229dc1b98b93093e13bc4e344f9880a41ec078803124f22a144a6894b09da097c2bc806114ea0d943a482a300de0ef48cb87eb14fa271c54383cf0e52274a277c43f026a04c427f8b23092d13b699c8a58891b05bc12fc4ed068213bc541848d14f240042c580611296253412f81410c6913be541848d081a29e2276c4ef1506162c52c814102ae0374541848d14f2400427c8a89150a21e427644ef9506123453c900100c20564206825e891b2a0c2c5848d1f9a2a12267d259085a059a246c48d05fe133c2778bc302da051c54184ed0b1613e40308b6b1fda055c4638bba89df133c2468a8309da162c27c816d1b1a2dac4938141116631fc0ab44cf891a0bfc54184f909da27041c98aa0891b2a0c27c84cf09de43ac9b38995028e13b42c584f91616055c2468da289df133c0a38a8309f22ca429d904126ce2ecc0778b6b22ea463a267ca8309f213b438b8061099e2c842a6853b176613bc5758bc313a643bc86044ef8b1613bc8498b6689df13bc27c454d950613e45948b1f09df0d2419984ee899f133c541454b86e2368c9284545828215068438a868a632a8454342dd86be0b747ea45178fc61a846a444f18afa4b52277c4f9139a13b60048b21080a09ca267d36709f1132e10782031dd212a6777875f1db911668b78201041e3bfa20ec41d0846145a221d38b08863ab41048e78888708141088efe873f05c44a2433984123872150c37326090a7e64986be852b02444d58fad0ae908e615f84a8833b31146238c3917c230c461d875115c501066ab8c3d16ea08e40ce804120fa29b211cc4ef0472) (q (ReplayFast.packedGroup 6 0x9b404881850c8a19340d0845d091e12548ac86250e0a32e222ec58b0ae21c7205dc4b70d8e095c29a845d04d202ec04886f723da19a40e787e90ce212dc9ca854f22e2181c95f86148a9f051c2c581850a9e072a29ac0bb0b1614d2390c0eb01f2008a29ac185013a14d407580228e1b156c90b445d8d8e11749904705856e120a35cc6090d7107a624d849909fe47aa040c667010207a237fc08700b2009209bc02b026d05460a8832c8df71c3c3c846d780122b0c1e78ac48dab2ac4568835d151d1b2e2d38ca68d9310b41c0441995c21294569441388262b2a1d6c5811c1909866b983ad11461e5c130430d8a4215fc20c83cf1a3a049418684dc8cef128c97b43278e92041c49783271261036e06d802487e70fcc004422d8a2a08b47c643978afa1d04707839721d107e633b81f88bbf1b242ef8f1d04023bca2efc20f0bbd1b267a48ee304063c2a0b5c1f9029a05aa360c14d06fa490a15ac2b5022a0e0a35fc6f70df2195c3fb46b98c061bda35ac62f090516662cc87b68d5b106c6ca46ab9ade08046a641378bda04da20ac5ed082a3032244c749091117ce49888690be50fb61b88244864f22e41f683268bc7050486c918f249e0e0c05b84b283fb07f42f146a783fa2cf22eac1fd2305172e0fe85d4803307f400c429583fa172a030c1fd052901060208060824707f409146a583fa45d2351c1fd0e1907d60fe81f4839707f40e541db83fa076a220c1fd088104ce0fe8132834307f40d0469f9cce018234cd31f00c11a4e66180608d23343c030468f83fa3362346c1fd15911a160fe8afc812b07f404a468183fa25c2339c1fd192519ae0fe8cea87eb07f41fa43d783fa0f5a334c1fd1bdd19960fe91fe8cc707f499a466183fa421232dc1fd267919460fe89aa802307f4008464f9c060182273c4e700c1192e0fe8fd8887307f421c464983fa1a02323c70500c10c4618880608a6b14d4030463783fa4a7a31ac1fd118910ce0fe84328c5b07f4472462583fa3f9a30fc1fd1f59086e10d8060813b02740304217842e01820cac19500c107ce0fe81f28c2f1a94030461583fa1a9a0fcc1fd03f104ee0fe813a83d707ac030461197a20182306c741023f12841e7857f098a0edc7d78899113a423c7fa811f1b41143e2c581570ae614ec92d850f02691516020806124a2471c5a4846d0a89180601880391bf2049472e45ff855a49422fec41b1de117d61608b8a8be70d3492b45f180824ce2033c09f00cd17ae2d687788bcf001c2f3820103fe33d22f3cd51040a33b22f2cf470116034a2f1c03902a621047c445e19e761d7c7b245df84123b32125c24b0bbe082498b8e0b1e05177e76b8ec90ebe3b422edc2091bb104a680581288bab022c099870c8b9f106c7b8435582aa42d216ec13f05b901a664b80688027004c1aa45cd80264a320a5c0130295019e00980668343004c0d0439180260e421c0c013070105ae009816a865f004c197444980261122222c013088917060098c9c8b7f004c48445b5802623d22d6c01320c516ae0098a0e8b4b004c86e459980261c9a2c6c0132255155600989748a1f004c287454f80264c1a2a6c0130f1d152e009907887c3004c1f0453f80264512156c013055903fe00980fe8a6b004c3df45318026241a291c01322d50546009815089f3004c7df44e18026192226dc013232d12d600990e48967004c80c44af80263eda249c0131f8112360098fc28907004c2f2402580260092226c22f1be9102e2c085b487a3080490f424b9e46092c78343cb87963a9c1028ef8879708441048e72879308046e543c7808229a21d2ce9b1d56083c74243299fe2285a14fc041053e0182140c3190769091604d809f047b004c194422d8e9e0e0a113c6a300c10286050806083ef07641988ef081a7089c35f806081471e2c673409981320182011c013030a47ca010c41b1e9d006e009908701e2496c0a28143141d004e00d80131a5225fa00dc01b00260f1c69a85a90a61006e975801381a6004c25b8bd30026034c00d84b70479006e00989a90036177c14085cd091a1cf406983c7096e201436d86d30966008c2578021001225944b583cf074a3c82011c0d3002612dc40286d3091a008c010898a8047173400989a901a612cc2ef8281091a1cf41e38f611ed23d642078a0d08a63dba010c28104ee261200dc01b0042004a00dc01b091a120c503401b8146006c1408a131405008612292108037004c2ef82810b9a123439e80d3078e0f2c00d8023096e201436380210b0e09144d484931eea3c0435286d100c20804795402181a6004c25b88050d8e177c14085cd091a1cf42ed802113f2010403087f503ee1a9c7ba8f0104123e02011c01b0026008c206828107a2287200dc0130bbe0a042e6848d0e7a034c1e585db0792112c00d84b70046010403086a715fa1a2477e8f6f04020a8c793402385021f0c501401b80260a0406984b7100a1aa400d80230fea280c4fd8a0b13ee26d445689d28047006c0698013096e112c2ef82810b9a123439e83c70bb63dec7bf84531f021a9c02088728037441c009c48d0502034c1e580a3146a25fc26d8013140e280c4fd89f90e2e12e44fb915f23d225443fb86a90459004e009895112fe11343a24013891a262c26d896b12fe148c29284f9050212340518a3501a6) (ReplayFast.packedGroup 6 0x249446c82650e8216a48758085138209d4992406d82ca02ec3f781990f9a16a4112806d15e21fbc2d487cd033208940368a9b0b521f340cc822500da0d4c0f7878115c6056a112c1e9003e296c1a890eb049107be0b280bb0fde1fa40f4801f03321f340069107028e162c2d48157007207bc1128bb116ee2e9c2048ba0844b01b4582416583d243ac2d487cd0332096c03687e9003e29bc00f824904b605940cc85a90f9a01b411281e9003e0d3413980fd203509ce1a78b8282cb096c0f481470b1642240b24265a1d6049a112c1e9003e43ac112801f0491096e0f490eb04b5029e5788a6d014e2a6a12dc7ef003e049a112c34120a22db20f4c01f03d20e3411282498fd216a43e681990fde049c0368a6f220e092413982ff0742273458a424983321fa43f787cd0b52049c883806d04e629bc550800883d30e349ca86f1003e42c41c28b8483bb15745a54199801a30bc00f800d03ba00243f487ef03d22e8c5d28b1305fe2704550833706a20d345c481990c9e2dfa0f4c00d03ba00243f487ef0f9a16a40f482650492096c1a9816d139a0ccc59c426586a6096c0b68aa105f62cca124c3530b520abc124825b82da0da2124c165139a037419b869883d300343f7825a83bb2f1413941998b520d1c0b68b7282b7441c00f858b02b647147e6812682b71fbc56d401f803e162c7e6910715b6056c00f92eb01ea1f3441680d5220e002499b80dd0e2e315c28f86411fea24444928d9d0f8a05946198fed1829059643c81dd071e13ca0adc01f01ea1fa48838adc803f4bac07a87e90f9a4cdc01c80dd0b163f34883800d003e00244c391fd15d22c1458482ad0afe36843a083410e52127c25080eb0652056a00fcbf901ea20b406a933701ba162c7e6800d02ca007c04c8087055a056c1a084b70dca1bc40f48ae70d120ea20b2cbf9001a4cdc06e858b1f9a05949ca815b033202941a08249017211744c08879131909260f48ae714a60c3457841e990f22bac5768af482cb03d499b8039001a1bac25b86e50de205940698185070215540269357039d059699b80391a7903d6949800901ea05042c590d10a0605941a0933701ba441c0f4824915ba21e456f4249801a441c0f4882d01aa4cdc01c858b21a2140c7e486a501ea2b4c0a081650682146406e8adf0fae089c27387b10efe1c448c58d6283d303d400693370072162c86885031f921a9428c90cb105a03540f48a4b05fe0924574822707a61ec45758ab50e221f5c7d342498b160504868850302ca0d0499b80dd10f22baa0f4c0f50b1643442818fc9014a441c865800d266e00e494983e5242e20b406a80dd1b420f3c45588a1206a347452682ff03d22bcc3ee8f4083d303d400693370072162c86885031f921a9490b882d01aa0f4c57a8d69156d03d600691070b163f3490b92930b1643442818fc9014a002499b80dd15b62b9c57d8af081ab162c7e69107001a2b145668ac30a52035456787e9219247449498a47158e2b44306800881ab4cdc4af82ad0682162c7e68acd01ba050406a80ed9fbe002206ac87915a100361df84bd20de03542068acf159a2b4400693370332382406e834110f20022006c4bd001a103406a906f159a0efc567826501ea03b405040f595a20ae414e40ed84ca103406a8ad120de2b341df8083159e1e045308717229e2a8c26a8147055e34940f48a8f197a0d9c3c6845710f103561c6906f077e020c0508265097a09240768b0513021e0406a933702b606648838e09176600e4052834115b6002428c84c501d610b42e68a9b0d1e2bc41ef83ef03b2088455e837b1555035683780ed01aa0992076c24904ca0efc05084bd01da03d40b68a6f1382003207ac33703c903b6124874104ca14b42cf838d20de0efc04180a10b0e12f499b815b0332441c7048bb301ba00e40b083410012131443c898715ba03b41988abf06f6412c0758aad153a17340828af321722332076c34101ba002443c8add130e13140b08039023a002c0a087410a5a0bfc1c6808301da0dec8258aad01ea04141d8888301d6423c194c5cd15e503b656e8abf06521e1486d8631089a08bc0764249871a41bc1df80830142099425e8b0716120bfc19b8249266e382406e80090e2e315c9098ff5245224947f6837884930924132c0a1248a41bc1df840d092e12f452b8a5514a60cdc13293371c1203740ee8008892f4914523432988c60ca41f44495800e125410082091abd12566a882031b09017602e8024812f025c24a8e6904223b7a24ac20504123a32247c323172d0de600483ad0f8a2b021a7c37920a10c461888ced1a02083c67a43118622082c1088d5e862336141068d50840f286c0038d85040e33d20f4c5a3011604cc27d8bb2819b18f406685491c2903363cc879d1c2502ee0f48091019a02ec25b85a30b160d3c94c8223062207a42d184b7017602442c58217069f194409d85050d0907a60f484ff096e446a0f4c4b7092e156c2d884b70936123c3e6853b0a5e125c2ad91370d523f2c0f480cd069d037e06f8b06869f16a4093808502da0bfc1a7448f896e1c3424b4347961a2cc41a38532869f0024538853714dd07a605d84b70fd2476c0f484ff0d860d3c34683d2819b12dc0ad933701721c8205dc4b70d8e02ec066445d81f203ac01240bb8d8e14d42c580bb096e))))) (q (q (q (ReplayFast.packedGroup 6 0x12244a7420b841625044c780fb12c2251c17493991305082e07d820b12c1040607d896102d206749aa894681f7251c07d8983020233c44c44101820225644a3898f02d241f44a984c707861f442f889410a4e0daa080c94702d241f44a981ff12da166c49c84c7078635dc1fb83ed20d2263c4a0898912d204043a485270fa222dc33b40fb852a05a483e89530282166c49c84c70786253c4f58b2f01f625042ff800912aa26244878bc0852b05a4292898f0faa0a520ffc98f02d207fc4c18525128e050426383c30faa0aa44a780bd231e44144a0895306d623dc4ac42a983fe260c3a081690faa14944a3814112720f0414a896104162504886918f12e602cc25982e912b20dec84b895313120bec4cf82a885d305046b4892f201a4d544c48d8d0553409c004429582d2131c1e1907d12a617c44a0810506d60a544ac83f7131107fe4a38141127207fc4b09239129e263c15489411fee463c07780e70b990aa60b4907d12a6131c1e18527020a33c44c482958b361d241b187d11252449a105c17302d107fe4a38169273206760b9894082d3263c4be816900da25820b4c45b12f9010e2d8886c807f196401f8043099a46440c084d309f6026c234844f004900fe0ca8169007e06749908494833b141427d819c807f141427d803f033b07140e1842e807f0c0415e82c3030213440ce8d7b1b1e35446b583c10bee1c0401f81c7055213840dd8c9f1b1619746898dfd05ed00fe180819d1ade0b0c6c78507138600fc0b481810ad615a42b085050ab213ec21784291afe0d2c0dc86cf0ebe0064660849d264209fc053419d860205a402f803f030215ac2b485610a0a156427d8659085e10a41a581b90d9e006424e9321000e09fc10086ab0742322c65d4199813200920b4c4bb0a0a13ec21581c7085104966848d0b0ae9048e0cc8169024604941e48dcc833306640ce812517c5067660581ff1bb5066672581251b9d05a610582051c99048e72482011c8d017e151887700821a8c66387eb052a048c3fa86e50fe21b3436f82a30f9a0e3c33f83b506820c6c0b48f87077a00ec337857702aa310c3528499237a007430d82e904fe074c02f840d1e66111483f8fbb0a3200240cc819d15b62c141f18afe833315bc220841908720edc0cc4419956a2bac20c829c888b0024216835b0ade48a4220843915a62bac2408a9288832bd42058af288730edc2518add04e62b7a216ca9b15562c1c57f8af10d0e2b9a206c551244600242b7840b03c10ef666387eb071e0a8c1da831b02d219b402086a3081a055c15e832d07790c6e02087770bce0c6a206c45f0ada159c257803b06350ef602086a3198e1b9436f87eb05460e3c0ab8039188602341de81cd03a605a47c39191205219b46a58a170852141428581fc877b01040ab80dd085a331c35187eb02461fd43f887cd071e19fc0da907d081a3e1c81483bc885b331c15183b500821a8c3fa87f10fd61f341c7845f0cfe0dbc1bb840d00763e1c2578157205203741dec5512536488c3c183fe85d30ba40da836f05750e3e4d2860500820a5430a866f0cda10b401c815302aa44b450b87f1071e33fc1de850d0dc61dea216c60500821854336867124f22e442668591198e075401d81570ace33fa20ac18303a50e3e27d8507233d07a62cb82f483ab0104204840d0f5607a40ea812308e611c465481e903aa1024151840d0f56010409187f10bae174c36f8605225a027c4d084da83d310243f8840d0c0a1eac15180410bce1ddc39e838f0e1211cc0fe90f683ab0a8c0208409081a1eac2f3877703aa181402081e90c2a164480141e981fa07a20eac2a30082102436f840d0bce1ddc2af857303fa07540f4c6050d2e07a416241d581120104621803103a910363f582a30082179c3bb8409076a0c6e02082cd058e05540a981fd20060c6c37d44098546034a1ffcb7b00110f9692d806683c3078453842ed85da15421e9d2590b9a13e21e7c9d914dd0f2e50b81650ef10da607882cc8673198c2ba405d8a121414269805c85b70da416d42df9c420b7c1088338834f069c1e58209042239c21e5cef7040a3a921dfcdcb0412374a19cc3391c410ee677d8f6d040a3aa21d8c673028e0d1a1d1c2ad266d096e03a825a83e719444f181f283630f2c0d8438f852a41c20f9c6510cc2371c0f94379803a003c621436986d208241028e9e86d339b41088ef2853f010421c829e86a32f542778c7e82bb0d5c2cd87491fc22e4c0ae8934869f1f6427a434782ae00e432443298746106a186c45f0a99047e295811e855f117c2f5429d8faa0ffa139c7d109e10996015841484b703c428742498b02119a112c441008107d6387848e8307060c37f41ef83ea01020edc1db008107a60c3870b090507962ce83b883331d046e841658a1a1112093c53920aa1ec486187870b4901b604287d700da47149d08126810b02ec03680f5010a079403680850b16422c07a8fdb00da34ec036808502da01b42c5908b001a13548df93a1010a03d45328a6d079e0bfc7a040858b1603d48e2800d0b523f3404240bb8b163f3405d415b86a60d4452d412781ea049a05dc06d01ea471409387d300da162c84580f5238a00342d48741010a0bfc0b68a6514c6259c69d406d801a1f343f7819903d2007c0b281ef0f0201b40f58919066e) (ReplayFast.packedGroup 6 0x38fc8538f6481bf022c06f82a680433a8401082111ef1049e0b98050823f090c1dc41078c4a101a081c2a70885040637786f10ee903d6919809681bf165c2a986a6816b1d042bc87d5016902ee03d81d0812b037c575406382da006652b8063012a291c020801914aa02ec19a80f5148902ee04a8a4700c603d400c8a55012a291c02080bb0d12292c0318229127e040451e8b2f0489040600c8a55012a291c02080bb0d12292c0068a51148a040c497900d13261c448518063053619fc3c0808306be04fc18b831503ae0a9422c87f114a604040a982c8820702545238083020e018a05dc095148e020c03180bb123e40d40818a45020f3f841508a42820702ec0818a4d00c60254523891f206a006452a878101060b9447b8a43204a28f2081c063012a291c05d892711a6020c00c8a550206294c14d845b14a214943dc8a4b1ff216541a880088207018c04a8a4706de124205dc01914aa1e0404193190f4a1e84528858104e90256041801914aa014404a40638032295452b8063148e014405d8a5080c7018c22d8a5080c7018c93c8a530082295c520801914aa051c7ef8009020628f41b38879081603743448bd50b2a292a081c06306e227c2080c01914aa1e04041819701d9018e52b927914a61d0400c8a5500821e040418a41148a0d7419a914b00c624bc09e8fdf201a065c004401994ae006408040f586de4c1200cc019147a05c407a4019820629141fb8a47003203d2081c083060e040c52880f50b12291c7e987ed15ee140c2a24103803204064d28a4681f3026404e85be81eb020c04ac08514a1006604a801902821fe407c872f0fc60f9a00cc1410ff224fc07c872f0b2e169c04c809b010e112400c4095828203b40288a550b2e05040ab80dd14a6025438880f51486040c49786410201040e52985970282055c01c85a7010635a48158a450efe413c00c869e820315e40288a550b2e05040ab80dd0a4a137426a83f101ea290c04a871101d624fc01c8083126224d446c88d30ed62e74207849f149235f452587b9149a16fc1fc85cd179903d60288a550b2e05040ab80dd012a1c442bc80eb09aa149449f82ad068200e408c8fed1b5a3f245228a41014a17346b48a4d125e0d3c2a38641149629241f88d7c812b438441288ab05f640d45218d691fda2912028c17100a228f40a0809514a63f7c00484ed0e2e0e4c1cb409582e2014451e857d0f0216a404a8337066602845228a4b1fda3fe404e8a430012146c24384c9094614f432a8a4d12263e9480a85c70d2502560b88051147a050449f857d0106025452189b3203a24bc49a87110c82234c7ef80090a362e7407a809f24ca026c06e845d0702137402783cd0cae246c1178a4881eb014404a8a43136624d4469808302e228f40a08fdf00122e7428d8781125e40342be901d0e2216a452589190f721324526853d1f4a1a4204ac05102e228f46d68a4102323f2449f92ef012a028404e8a4b0b9a0d3c52640958b520404977805102e228f46d68a411fda291408c8fc90e9e24fc04a828703b203d47658007149a1bc456b85cd013e3b9c2648a4a82034bbc0288171147a36b45208fed148a04647e4893f01063c1414280f5149a173404e809503ed03d60b88051147a04647c683411f9202946d68a411fda29143c08083069e0f7c52581d90141014602880f5221a463c60e8341001213b49cc898101e24bbc07dc08700ea04c407bc04f004903d602881711a8229b407a90bb09da0022028c171071a16a404180f7073e29743a489b3125e24c480688d901f63e3c3c0838d01064e5c074907b00a201d4033802526a6246404c40fb8a4a0bec6ce8aa507e503de2be8781028244348c78c1d0682002428d939901e240a4932855b09da04341c685a9155626045738487093e128c1818af100ee0fe491782b50b9903d6138815b06a642ac3278ce90e220cdc1cb8a6c81c30d04063c4cf151d020e3e680e10106015c07a87d90fa62c0420d932f15760cc406340f581c2020c19d87af00ad020e3e6929301061f342db800900da038407b8acf001a2b1404187cd096e12fc5638ac30dae09843dd86b3151e040407d80f514c103ee0048acf073a03ec55841018a3a13142c1908f03ca22ac3e340fb820e040c5518ce9148d03de03680e1001a2b144af80830f9a1f948628127137a127c25b8ac30e22002436b8ac70a3a44ba041c0e10f9a020c2c4806d075e038404187cd00da00348628acd158a2b0c3a08901001203dc25b811f158d03de3e68bd281c31f34663401b82d204044c7801b130603843e893311311038600d89830202038407b800881c3006c4c1898f020203ec0b4859b0782131c1e285790a3603844ac813f0f0a22f445d88ab125e13747f080dd2086254a070c19d12c204040b4851b0036260c4c780fb098e0f0c070898922c60d0c4a9401b833a25844c780fb02d2166c26383c50faa07fc00485790036082c4ac82a320fd082e09f8785117e4bea00dc169131e1f54292810101f6131c1e1895322c6006c4c441ff931e1d040b487d50a4a040407d859b098e0f0c85d8953020e224c49a8d391fc225620cec0fb02e205a2080c0fb02d205bc4a040fb82d203ec4b0819d041625644c780fb12c205a408089890fbe07fc4b6894707860f14886918f271e2c9c1a080a512a6)) (q (ReplayFast.packedGroup 6 0x74a0a4c0ef0546050c1da80d9030e022402f803b004a052415981af05d61b7c36684030b8105261518143076a05040a3838a828703bc02f847325b5035634b850709a6134406a802503661702089c1130286080413041439c6a38c426c8e18822738a471684d91c2d03be15181d502860ed41518041011603bc385831907d60fd44d6829f1a5a044a0a2c0410abe0364190813b17520aea0a1c2a3008203bc0ea81230622155c0458595013e04cc1608ba90879048e151887681df075407786710546379415b83b5063207bc8b941178ae6159c2b6855f06421a02079c0f32225044e1bc82ba81ff165c2f240f3874a08441068f1681df0a8c06982810546034c020829f0baa17645d4917281c304ac00c40d58a0a134435a40c795b62b9c25c8afe817b168c1ec40b5809e014c13d81f9050501e63e6932e802b06040c280d2801f05b400785a9002a00342c58fcd05c1005600f800f802a0074007401592be21b400a8009204e004c079814502860f8200ac86d1596005406a8acd00f2048c35091990b2e2b443a0851b0af213542628a610b3e05b455882b91faa2e4c105892f093e10d432083f108e901e6566816d15a22b3c13a8781024616540508bd515620ae47ea833503510056565851b0af213144368a6115a22a8c00a874906ca05445678ab104e6051c03c80ff159901e613a80ee801f003c60e939900122b3400a827524ca048a007caa302da2b444af80b5017a045c03c837d1562003c7f086c9125e026480684eb001203845679195029101e605e811715a22a8c0638acb0032149c05a874912be0e0c03c811302c217340b38acf01c2097c004416789a62b4405e80c71596006429380b50e92257c1398167158a104c1928d0d15ae16b4305860f0b41059e07592648227169c4af83811f92111c2848113043a127c1398ace80f32a3c5658aa302da2b444af8ac700f21a1c1c0814981362b1208bc95f02ce133c1e98078818f257c1a08363018d03fe9d0886d022e2a8c5688a6106ca4e845658749098a03842bc851b159e05441398ab1028e03c4077cacb02ae156c2ca8ac50946104c5638d7922be455c8a440d581aa4e846a0886c81ab035400e40b581de05040768acd02da02d40a48014816b2b3407f8019159a05b40428acf02da2b445658275003a499455180b51589048e0b785a9158a2b340b6895f002600240918acf04ea1c5c25c90a91585048e4af80130012048c00a416f959603540cb4013a11a34d400990b282472b340b7915d15961494562857b02462984568874102da42645588b93240a104a0b7cacd02da052607f8085003b3fb400e4123a71e007208bc4eb001103fe3ab80ef82da02144364015829203842cb816d12be05bc530814102ae00e40778117002a005c0b185bf0d92021403c40ef8b2e05bc530814102ae00e4566895f031e03fc04d8099010e03bc091418f82da02120b7c01902da05bc0428aca82930384566851f154605b426a84c512be426472c8ab126aa298403382e111360542070c59701c205246888ab0829303847c58acb0a3615e4262859712be0c1c0a48aa302a229848c780870bc50546568878502da0d643a4892b093e3f842cd815d064e2b1a0a4cd4101c300642cb8f8b15961f8c0b78a610282055c0708d488247165c5628acb0a4a05b41a38c430d46023409187b908f22b1c8a48ac28247165c565895f119640d40918ab10f1605441608fa2824705b4568895f25f6452c53083410bfd03be13a8039159614940b6895f0cfe089c3508ac506f21a942bd80e10d9a1b94177812281c3165c11386a1068e00e435283790d361a540b68acb12be038438f9087033a0af443685d30c8a2e2c2ff8fc9003a0e0c289851506c249f2070cac502da2b444af82990da21ba454782ef1efa2b1a03cc0a5151e2b1c551814115962b440b68687158a1654932935700f240a400c4079951e0d8c35987490f9224d4469892f0c8203745658527073215e424292ad09ba127c56183cd1f2d00760078ab102822b2c4af8dad02322b440b686d5151e058c3c280a5003a1734563818f158a028493281d903064d5c1ef828501fa45e400481d30e7e15e432c8481158500765688119159601e404f8019158a03bc82180770af6104c14e8acc801f4bbc00e80170282257c07f814101d6055c5678aa3001e2b2c2ca8591158a002428d814901c22b1a0a4d259236e052205ec01910da01e65658141013e2b142bd803b02da149c01c809d0062055c2cb8acf0d1202f4551807902472b1c2518437125902f60a081570b2e2b3c7f68dad156219cc54781d9066a048c2fe86e71dd501e656887811596027c562857b02da149c3a480bd00f224aa05ec34106c6059c05e8a8e80f305b45688acb0826381c00480b500f22b32070cad10e9205b44af84a30d0e038413940b58e920bf438b8249133e114c05a4275873203743ab82a7159e1c5c62b8641122203c400c886d1f222a8c7f68dad15a21b5443c42718fd21ec2130ce431c76136470d424580761a92121c4a5094e30d208fc3b9023e08241088e76845f1e2c33141ff834e06c420b8095949205cc56c4085803e00342d48019032e021404a8a7083cb0a5c1df8211040a377a0cec5b50c29065e170816d81062b420b4cd1110d9056e3568d09042236da09fcec31dd6) (q (ReplayFast.packedGroup 6 0xc404581cb030a08f40098017801a21b2002c0ad000a02ba009c01305460ed401d836f04de0dcc1bb801700ba0d0499080890082004c9908595002e071c0eb805f05461f343fa929b008a1fc437b83350f06488c24f846903523f7c274813d0a320c5c43890a311a624bc9558b10811301bc1f240458fea1fac2a8403b85460ed402e803b008a004c18e80410586005c0ab8595039501160208673002500ee00980410ce602a402080130ca2005c02e81b9006a071c15183b500be005418c8371063e0c74491819b1fbe0b24075808b078e18dc0aa80250cba0ec4022807307960fa40448d6506aa364401d820f1acd02a600b8041002601bc1f281ca80bb004c15183b500be0f1c33d867900ba010200bc01300be0a8c00b808b00820c442ab80ef015200e4324813302aa054c11285750cf20f1c98240a9802e03bc162405d8622155c077805986aa0b1201dcd191b4a36d46b08d6d1b6205ec071861d078217dc38c40178546004c02f804100b2180c00b86510da600ec33986491ff216543758148802f0a8c1da836f06ee004c136801700be0054020808b078e00ec324805d0bb2165483d87f5003202a41768dc502a6117466d810681530104009907b05460ed41b9837706de022c331803b0c9216543fa801900be1f9c3db9223058603546e28b69041e2c3a02cc0170546074a00bc1bb0082004c15183b504ce19441f5808b078e19cc30f85d9063a005c27d84fd142e08740aa81670ee20b2200bc04100260a8c1da82670ce60db41e385d10bb20fac00b85070a1a1d540f9876d02aa0b2200bc04105460ed400983c704ce19cc18e8fdf03b60dc41b684330ba206d42d980170076017c324859508d2055c16189230ef20164044c7f5032d01666b285cb19a632b46d38daf02fe36ea00bc05f05461bda009c2a300be005402080d300761fd41da801302820ddc1ba8b2f01520164044918f0702058c351808d002e0c3c0dd8bc925d6464492e84c10ded022602082a300be016412280d280b302a415183b50026017c069803b002a026c93283810be2050c5978059002f0a8c0208017018e0064044820104563b0a063c18f0031005e06380170031031e020820f040606cc43380188153004c0a0805f0546034c00a8041015222bc05fc245009e019a054c0130546017c06981b90016010402f82a301a6071c1da8013165e050401d801501520e040b180bf0136140c28980c7041e08247128eaf049a3b5436c84291fbe4642063c2a3076a004c59780bf00be010406382011c5608d475940c780260a8c02f8015076a2cbc06980411da63adc11f8e3301530914027814324c9022676f812b1bbd005e1518041002e04ac2ed8de2802f0a8c02081b304123b22009c0410546017c069801320fe1fd43f887eb002e02241da836f028e1f34814907b20e646642ad81c716462d04091842c8113051c15f81dd2051005e0a380d3002a066c7fc8197002e0afc510848c802f046c06c40138fd61fc415183b50fea017c069803b002a010400b83730026026c04482ed25de00940d780c703a61bac36980a9018a016c88e40c785462c8c054c0bf01520062044c595076a0dcc0698015008242ec0339329026240140638fa1018a029c078811280271fc43fa8089244603c4151805f01a6005c3f887f50112488c00a80130262464408880410076310c0468245076a0dcc09a84ff1682029c089c113001104c615f82c302b90226151805f0082034c01d8c430112005c3f587f1076a0d043fa87cd1fbe031c38882bf0586055c2bb813102bb05bc0dc907a82634a6c176855124da1e0c48f90351ac607842c240c78082034c09181c720f60bb40cb9316802f1fac3f882a30fea017c069803b00821f3400b8c430112031c911929b05da15447ef81a8818f03c402082a300be034c3f887eb002e0054009803b1886022412283b507160d043fa838d0f9a055c0988577038e06e403d827f0d521b1c0ae8711018e0d6c0ea816d15822afc3a0899924761a241218c2c82db1f340b68b091faa24bc004864123fa3f720b6c7cd066a1e0c936891f206a358c0b6868915d5075626f8563244a161419a8e0d1fca459a063c0c7001105763e6812300122aac5838aff157a29b457884c50a36057200bc2a300be005404d81d500ce005c07885aa83ab0a8c02f83b50fd61fc43fa804124460bb406a81b380823cec21383b28353002491480d505e1065e2a882772445063e6f3812b1e0d05be6e48fba82db3c4c7b28e3f02a3317c76141238496046c26583d10bc1036698b80d91e4d046e98b820f04023bf206cc2091dad035600c82fd25ea2aa202fc0d900be048c06a81d5030214fa06ac0d50fe205042d3805f0246036415180410fd61b7c34b811b0bce21049758455058e0fb460c411b80be4994075809f013606041c0845d009e105206ac05f013e026c3fa812308e60364151804103aa060430483b50fe21fac36f86cd01aa488c2a8816d02de051c257815302a20b241c5811b0e0e1d4c2e0416f88e619fc3e681571fbe210406e877f07fd05460d5815082db15942b3832d02ae0bb41618d711b221d7c6c040a981522a620b3c319250646f20a4c475190e0fa20a1c09b08b9045e02c915681b30104077814301b2061c04482a30076009408b814903561b7c36681519732) (ReplayFast.packedGroup 6 0x1947618807101a204446b8855000a1aec147815906a63d2413389c90ca21002029ce3f010a005c6fc8e970052011c0698055023a0194404882b00a602a46f08f5480ab005c0638df880a7064c0bc8f65083e3d5200bc0851e2638fc02e80531d86187402a92c10062034c0458c43001a005c2e740559d2e01740298ec300aa38fc0388db3014d017602a8031010a034c0458e3f1e26005474b802500ba3d9406180ab00f9030e2f784050976108417981cb01863d52055c01500623a5c069808b004a032c08e84b31cba00b49b0802d246e20ba02ec6eb0382173c7b88ec31e7601741d58c2480ab02140698f13002a38fc74b86a90dee038c02a80670155015671f80851e263d743548e97002a034c37b80e32622272437c805300aa3b0c30e92c11372005a071c08b03964a9c071805325e23b0a071cf550bf600bc0188025019602ac08e84b3176a3972055c0310cb201f2053ca3b1ea9021671f80851bf202ac10b8eeb137e211446f81bd014d02ae0428df91c7e038c0de8f5d1d86353c32e866701563baa071c0851bf238fc74b81c91eca06f42f78ec301ce1a8c22880e281cf38fc7618e9708d2038e0be8f5481bf37e4042ce970d52037c37886ed0109037e2e7825b018f0064062c12b1e7502d600685ce8163012c12689fe814f09f4761408f809208dc40c40859eda017e7ae8f65082e184c2f7863b11d220344318f3a80b70e6c7a440218eee179c0fe401d9a1208146ca40118c3204e431d400b811e002c042802100be0a6400880a70ce50046010805f0de2069c37681b10022165404f809b0db60a64042808f0016031416f80b1014e016c21f911d23d2144405a8383018e007205ac2db221a02d491e841703c9031e0a0838302ae031c073814a818f48f40ff81e480b7023c042802100be1b6c37686f10532031416f935724d6069c0d881e5082e003c02d80c7023e037c54686b31581037e005808f010a008402f86ed0de2004406282df05324d5c935805b034e06c40f2841703be031c6ac801b0db6047c309833101be2b6454c8aff07b61abc0ec80090e263bba06fc0c505be017c14c80210de21b6c008809b016216540b990930031031e5778ac715aa3fcc06340c58042017c37881a70dda06c436d811f0022023c14c80850016029423d8f4315e22a545638247014e2adc19884a88023008402f86f10db60214047801106f2031459f86a5023e069c16f82ef08f62bbc563817114ce463c063c173149902d65488ab3068a2b0a053c9230fed017e0108085011e002c07f87f68043008405380d301160c442ab80150f62037c07180c703ea00c40e5859501de02d4257805e81df029c06981cb0b2a00c4010808b0622155c00a8085011e051c0f88cd10df218d40b5816881bf008405380d301160c442ab826f0df2037c0a3831f0632334416580391885037e04586630c4a03ba063c0a701a6022c188855701e61ec4042808f0016038c0fa80df0baa18940fc85d906aa1bd437c841f1f66031c9c692590575038e0538015010a023c16582ad1901037e0a380a7002a021404780df0ab6038c15682f481c7051c13c80df814e034c191802103e2051c04583110aae03cc3d88085011e002c1aa857513ea1654621803d018e0b8c15b832e818f3e3c00487171caa2b3a010c0a701a6022c18885570f620214047800b0ce61944099861f06aa072c16580df0632008483d80d9001e0cdc06340a7810a023c14c80a7030a022c33986510c3e051c0718031039616841638595004a0c6427b806f10d9038e0538085011e002c06f80e310860a64053808b0c3e1944042815b01df0d5416640e3811e1ec4042907b01b1029e04787b1010a002c0814085810a45f4006858b010a422c94991ab0d46007c13885a3011e002c071829901de455c00480f7034e12dc05340f78116192409d803902ee16e43cd830881df162c2d1829901de069c2d7808b09f604ea077c01f001a1a8c14c91570b16168c25b86dd079e0b7c0458649027600e46578cc11996333c65882d119a9029e16f844319161f7405340e3801a034c0628648810b023c12d800b0f9a021206ac08b0275023e204808b00260a8c2ab8311018a19242ca8133011e054c8eb805e811f1024062864905461654188855701160b2c04785d500be17640a2408f881203140478648818b00e416640b1a21610fc062400b8016034c06a86570dee18dc13581cc80170a64166865708be16848ce80390fde1fc41b4800b011619cc05886510c3e2cfc0a385c902aa0f2a005c09710da002c07081e48017117c057800b0b1e3f2206cc3dd1601035608080d30aae0c4404582cd0072054c0aa866500be0c8c16340c78736000205ec58d1aa902be018808701ed02b628091b4815311a401e864880bb00341bc40438f6200ee1538458802f072c01d801324ca005a01dc08b0062061400981530076010c11e805d10d9017e312833880bb00340e54043837a072c2ca818511f2095418c831f0d62192c006805e807700c404581cb030a004c01d8043017a0174022826d0702005a02ec1c7002600ec0218153039600340e581850026017402fc5090696094a02ec595011604cc137805d08c21bda02ec9e30671010e0a981cb0b2a11942368de519560c6418f9389008501162ab83110265010e50b80428077)))) (q (q (ReplayFast.packedGroup 6 0xa64202899d234a1b6c37691cd023e06c420b840f03ca001400e802b9dea0814751401d842208247374007803a001a014c09b013e1b22013c6a10de2034a011c56705ae049200fc71f0ce206140458c91003e008c0d681ab033a181422e82cc8047008c9378671030a087c261819c80471b840e581ce803f185c38f8de508e611b42328c910d3a1a5c38f8185196a49bc0a3854a8023116c0084017896a1fda002c0030cbe06f49ab82df1a9e01fa001c003000a000c22d800e8023003c002c06d04b6007c12c40038b9e004c00783a900063db436d85ce8007000c00b81b70006004400b86a91d9d000e76180271e2600a46fc80cf00b6000c0088ec3004e3c4c0148df9019e0e3401180170d5236146c480051dd6393c12280831ee216541c681810dee1ae432b864500da1fdc25a867d0b310016048826d07ea194409d821d0dee195c37c858b0fed000e0148df91d86009c0088f5d004638fc6a780b10cce000c0028eea80533b0c0138011002e1aa40e386f6804f00a46fc80111eba005c0e28f65082e009c71f8d4f016216ec0018c0c804f005c0148df9038a3d941328f550c1e3cec6c28d890ffe21840958eeb0032015407880271cb9008e0ca8016802300446fc8f3b025641ec00c401180563c4c00b8011071a071c7b280231c7e06e40a840238d52005c0088041006a06040578087048a008c95f92df26860ddc11e4023811245b2008c017032a005c0c0802d006a004405f916c802300ac00b81c71eca00bc761802d1e26008c77582310cce10142108f550bda00445a3844b048900be0dc8016805b00ac0118017005a06e4761402d9c7e3c4c77582310cce005c3548d831b0e067c30e91af009609fc41b883b107e071c7fe885f119222047b280811f323cec35b830708fe0cf47b782c3057e3974797830b05a603441898387055605642de8703005a412409f85290ec224a47ea4023802e086c0eb801700563c4c0e38f650c2606e479d8ec3005e38fc0118f6f067a238480581ed04663d24797831907e9008e00b803503ae071c7b28f3b03723b0c0178e3f0122013c01182370c260b0c72e82bf1e5e444410c82d313d24b7c41b883f04da11dc7fe88811e92245435d81e7072a0d7c5be402f846e184c00b81891b06361c182804b106e20ec41f8ffd1192220419e8f6f0586397415f8f2f05a603440f382ab0b7a170c38185c505e6351c35b87610ec60fbc16e802d116e2124109402d82420422015c01700564c8437880b480573bac00b80291bf207140db8f3b02ea3b0c09580490482069441e880d00320194035927b005610148028f548053070c00bc02d01a600a400b8d851b1200bc01880331d8600dc04e8182806f0134245811724b20fac01b8155222100ce016802f0062005c00a8f1300663d241d48f13046e010400b80d30052127c6c28d89065637e40278b2326ae122c01b846b08a22f9c2c585970b2205547aa841b17da2fc45f58e5d09b2135c329929080670d041cd832b1bf202bc92c8b22806300bc01680d31e26005400b822904d209b40f58ec31e920e6c1958df9015e4964789839b00820a245308ab110a20d5c46f81a2805f005c01680d31e260054014802f04d209b47618f49073600c40678df88063013c05781cb006249640338cfd095a45b2017ce97002e00a40198f55005e021c0698f131b0a362432d861f0b96455c0a68fed19a210cc35281cb1d8618040478df8806f02440af89e303f500b601680de806711a401e86a4805b0a6400b804f005249ac37884b70b9d00a600b80291bf23cec0278e970066397421d802d008e014c02e85f903223dbc2fd8f55084a4abc01b917109c6008c085813480bb00a46fc80171d2e3974016882f102e2d6405781e31cb9014e0238e97006639740168017005237e40278f5d1eca17bc3099361105e20cc1668817119218ec202840f1eaa00dc30583e922e2008c26a811d01960392023ce9700663974016843b002e00a46fc8f5d006202bc065805f1eca17bc3099361105e20cc1668817119218ec202840f22da3d5408e860b07d2135407240339e7600a46fc80471eca0174414805f005237e40198017009e1aa40e080231d86032c06b8f2f05a6072478981a3106e014c7fe8b8680bb011c7b280291bf2402c0e08ec31e76005c02e82c11e5e08cc0e48f1280bf0724069405d88be16840574047802e00a46fc8f5d1d2e1aa431885ef0c26014c41988c90c7218ec2f080471edd014e019804f1d2e06340c8802f1eaa021c62180f10e42118c91e80d323660a649ab4047880a103c4ed8f5480533a5c02980291eba3d942f7890a8053014c0238f131d2e06fc7618029042e3baa014c029025220a40c540539eba011c789805300ba362400b82571b0a19ac35480910ca2442c0a680610c5a17240df8ec300923a5c01487ff1eaa17ec2088f3b025601a202ece97037e3b0c0148eeb018a0156120847d107a2034096405380be3a5a023c6a9050a1bdc0238017050a034c0298ec304460f5c7f6843280a7011c00b8285010e034c74b8f5d005236146c48977019e104410a8f5508de04ec136805a808f010414283a9001d005e74b8e3f010a3c4c069823b002e37e401480531eba11ec002833f10a221347f488d716aa4b32002cf131c7e022c0628f5d08f6011c11d86a9011e) (ReplayFast.packedGroup 6 0x50400b801f000a05cc09380190026013c5754013a7323074004910d021a463c4c682cf0282008c17d9229171e00b4017896701ba2b0457a804100ee2c9c00985cc800b007c0018141002e00140088fdf136624c4434834d0012131427680232732006417c81050a4208841738621004e008c2c08979136624bc806801b066e0eb4015871b0e2a1a0c32b91411e71009e004834d09da008c9cc8019006a26cc152892f0c824e6400c85210b02184200fc0170fa61f7c002c0111605000e00b804d003e003c0018173024e00644c68032800704647e480a5001e4e341a08dad0282005c022802300220e9c58d8abb15322c0c19980270cb60764143803d03ee0f7c3738aef00061a245728595000a3e82013c00f157636b454c8b0316360e9c08c80271e364e341a08fc9006e247c81a92b715de02e401d4037801e0ccc0508ae50b062c0c6d68a9902323c6c9c683411f924bbc04e90f30b9a01045718aee803f007c029801902e600da029c01f002e096c0298aa8809b005c7f6801f009a014e0938aae809b3fb401bc0111551005e02b80171fda01345564017802e29bc01b9186809b015c5848987002e013454e805504b6463c0868b0100a62ba41a78af312e602cc259805900ee053c2e6405980aa015c584801704b62c040298ae9028e409c004851b0af2020c02091fd094e11e4985848680a701548cc8056809b2c9c026805280af2c244c38017157e1e1402b801904b62c048c38c1d221a463c00485790a3601645568015090e08a405b83d500ce128c574405980ae006412d8017230e261c0194057823a01560088052809b0df41d1404580222c049b38a6b02823fb41bf8abb16061af419989cd01d9010e0b88a70807f36b400e403784b6018a011c01115fe008c01b8b05024e2c1a01bc02315fe00dc2a1403d866207641438eca80774bbc018401380260ad2013c0130459009600980568047004c566401f80262a8a00bc013159d00560098382801b004c1c2400b8026002c00285730ae215b42af800d0d960124436400b8302061c00285730ae2159c2b68058800b00fc2388469007a11bc00680050302183c0058015002e12d4249801f038a070c012802705860afc39a91a7089e10c4289809b0045009e3bc80ad05b1009600985650ad61fdc15386f31dc23ee460c802507f9007e00985650ad61afc7dc8c19003e1fdc021401f8cae0aba00bc00d08de11a4238803f000a183c00a800b08c600f400b86290d8a189c00f86230026489c0c085650ad6026c1c88531009a0e2410e8c5d0fee0afc186401f8026189c31492270d8a11a40c0856b007a070c36d881f200a08e404d899d072214c4127838918b9005e0028645001a11a4238803f0c1e002c0c086f70de606dc0e187fd200a19d439c801308de093c3fb816509d60c3431783fb234d005600985650ad6022c0d0813b045e0a6436286be801700143078181007e15942b5846f0016022c33181a102761e3432281ad06c22ee2005c013000a03043078181007e11c4234800d0016007c37e86f7002a18ac00b401f8026191425a801700750056009800b000a03042388469001a1bf43fb81d30846345c802400b80260014060860f030200fc2b2856b08e2118c234846f001a07140db81c30016005400f86db054e3b840ab8025802603c406c80e10199007e0098bb9002e1bca00ac7b10a461b6c5dc400b800a11bc96b4005802600fc2b2856b08e211a4237800b0c161c2400a8299003e03542718005234e14f439e401580161c24006801501a6022c33180450342009c1b086430ded007e238800b08de007c2728156803f026c00984710016469c32c846f007a00fc2b58565053203540d884050c161c24002873d0eae18fc47488a908d2113c0d3800d0896009403d80550bba30646dc886d00b6110c3b686db083a058400f84aa80b7004c1d3826280ab11740ab4025889e3eac21881d1004a117408a8fbc807f11c42318469007a11bc50b80550a0a134c266803f040e0614045800b004a469c039927e807f133401f900480ab118c237857500260ac2029c01301b1013e2ca9028809b004c14683850bbd012e00981e8809340a483d8075009101060208ade809301bc257404782e60062020c04700da0102023c0131585010604a8ad902e2049c531935515b900de0b99355003100d64d982f9020a17ca019d2ef231e03c407d4031813a0662017c74305f644341a087dd0e2e2e3c550936901ba128c9328aea805b1d0c1dd402b85aa26ca013c0130f160a9c3fb8000804712bc06d401f85be069c23d811e801f004c007401d802621b2000c01f000200740138e9c803b00747e24001800200747944007800e008c2ba4027841a000a00ec20f0a81004e0098cc6800b028400686a10a2e034c04d809f000a069c01386dd0dde12c4221811f0362007419480f4803b034c14c80930ec203d2002c6a10142034c28b800d093e00740d88005023e1b6c02b8442803b1bb432c899c800b1aa405086a101a6001424f800b0e720a6428b800d0b26112c3c986310de61ea473f801d0bd2197c345915304b90076318844b000600740f28137005a118c015402d840e1b2c148401d81a64d5c0de809705be11ec00e8bf717ea2fa417f80bb16590076123824d1d65001624f86a10142002c39c809f01a6)) (q (ReplayFast.packedGroup 4 0x51c2cb8157058600e43c586f10aae0c4433240078006003400281470b2e17d40ab4001801e004400281470006165c0ab800d058600e43c58553000248cc064808d000d003e0018005002201e4012400d800a051c001859702ae00e43c5906112461a84373864900420af45c540098b2e1a7a002c00500461ebc0014005800a003c001859702e205cc00c804926aa2512002c01112f6000c2cb800500920062002c0050106003c0088abb06923f54499884b126221a440e88d9125e19044bd87410006165c08e852d05fe49dc00e86310282055c06e80fd01d60024006803f00522aa45728105051615fc097826509b9003600185970282055c0758039002225ec2ff8005001e2aec1a48015153204647e480a50b9a060c0578aef03a2074c3598195050a0942002c011001e2c0c023800514e24d54001400580222c0c0b8800e8007000c002811d002500160078003002e009c0068019029e001412d8aa9002e003c58189b3125e40343c0801f004625ec00d93972332043c57289190061003600c8005001e000c006802b003e008c83d80e901e23e7c0e18b848057003c0018017004f0144021401f8006096c535800f26ce005a00dc01f001d001600280031a82004e008801c800b003c0118045001e005c9b38003024e29c2001c00f0006) (q (ReplayFast.packedGroup 2 0x1400180090016000c0008099000a051c00385970c8e02845c59321042e055c01c80a3210e007405e80f926ae0a4a005c003000a051c7f6804a800f00143198002800300140a380030b2e003400880010f56001c1a3800b001e11d432880130d82012a009c003001a18cc002400f8006003400087ab000a) (ReplayFast.packedGroup 0 0x110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33112 : (runProg 6 (evenMask 217) (s33112,get4 s33112 0) p33112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h84 h90 h92 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1097,Z4578,Z1097,Z1097⟩,⟨(R u107 Z1828 107),Z5584,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3613,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R (R Z4807 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2017,Z5854,Z2017,Z2017⟩,⟨Z2742,Z7429,Z2742,Z2742⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z4896 u8 8) u72 72),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2229 107),Z6334,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),Z7632,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4038 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1619,Z5251,Z1619,Z1619⟩,⟨(R u45 Z2335 45),(R Z6584 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),Z7851,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1133 70),(R Z4648 u127 127),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1876,Z5700,Z1876,Z1876⟩,⟨(R u49 Z2591 49),Z7078,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3680,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u120 Z1242 120),(R (R Z4838 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2050,(R Z5996 u94 94),Z2050,Z2050⟩,⟨(R u120 Z2774 120),Z7467,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z568,Z3874,Z568,Z568⟩,⟨Z1509,Z4958,Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z6406,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2973,Z7671,Z2973,Z2973⟩⟩,⟨⟨(R Z957 u20 20),Z4092,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1637 16),Z5283,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6628,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z4737 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u109 Z1924 109),Z5745,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z7142 u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z3733,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1343 90),(R (R (R Z4858 u8 8) u72 72) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2097 u72 72),(R Z6134 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u120 Z2817 120),(R Z7534 u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z3975 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,(R Z5011 u127 127),Z1572,Z1572⟩,⟨(R u107 Z2278 107),Z6440,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3005 43),(R Z7753 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u84 Z1025 84),Z4328,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5461,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6739 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3229⟩⟩,⟨⟨⟨Z150,Z3560,Z150,Z150⟩,⟨Z1182,(R (R Z4774 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u70 Z1973 70),Z5781,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2686 49),(R Z7264 u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z474,Z3793,Z474,Z474⟩,⟨Z1377,(R (R Z4876 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2179,Z6218,Z2179,Z2179⟩,⟨(R u120 Z2878 120),(R Z7596 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z767,(R (R Z4011 u8 8) u72 72),Z767,Z767⟩,⟨Z1589,Z5054,Z1589,Z1589⟩,⟨(R u109 Z2318 109),Z6480,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3070,(R Z7785 u94 94),Z3070,Z3070⟩⟩,⟨⟨Z1063,Z4474,Z1063,Z1063⟩,⟨Z1775,Z5539,Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z6819 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,(R Z4586 u127 127),Z1104,Z1104⟩,⟨Z1841,Z5658,Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z6870,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3632,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R (R Z4812 u8 8) u72 72) u127 127),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2022,Z5866,Z2022,Z2022⟩,⟨Z2754,(R Z7435 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z533,Z3842,Z533,Z533⟩,⟨Z1467,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z6346,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),(R Z7651 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z883,(R (R Z4043 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1623 u127 127),Z5260,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 Z2358 109),(R Z6588 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R Z4692 u127 127),Z1148,Z1148⟩,⟨Z1884,Z5714,Z1884,Z1884⟩,⟨(R u113 Z2613 113),Z7100,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3694,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1276 u26 26),(R (R Z4844 u8 8) u72 72),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2070 u56 56),Z6016,(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨Z2787,Z7483,Z2787,Z2787⟩⟩,⟨⟨Z579,Z3879,Z579,Z579⟩,⟨(R Z1515 u94 94),(R Z4965 u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2250 43),(R Z6416 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u90 Z2982 90),Z7684,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u84 Z967 84),Z4112,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1642 16),(R Z5297 u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2435,Z6650,Z2435,Z2435⟩,Z3185⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3527,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R (R Z4742 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1939,Z5756,Z1939,Z1939⟩,⟨(R u84 Z2664 84),Z7190,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z352,Z3756,Z352,Z352⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z4862 u8 8) u72 72),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6152,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2839 u127 127),(R Z7568 u92 92),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z3984 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1576,Z5024,Z1576,Z1576⟩,⟨(R u45 Z2300 45),Z6448,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),(R Z7772 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u84 Z1034 84),Z4352,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5494,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6760,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3236⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3575,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1186,(R (R Z4778 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u70 Z1982 70),(R Z5788 u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2705,(R Z7413 u92 92),Z2705,Z2705⟩⟩,⟨⟨(R u90 Z488 90),Z3799,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1397,(R (R Z4881 u8 8) u72 72),Z1397,Z1397⟩,⟨Z2203,Z6298,Z2203,Z2203⟩,⟨(R u120 Z2882 120),(R Z7600 u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4019 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1594,Z5217,Z1594,Z1594⟩,⟨(R u109 Z2322 109),Z6492,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3076,(R Z7789 u94 94),Z3076,Z3076⟩⟩,⟨⟨Z1068,Z4508,Z1068,Z1068⟩,⟨Z1781,Z5544,Z1781,Z1781⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z4604,Z1113,Z1113⟩,⟨Z1850,(R Z5671 u127 127),Z1850,Z1850⟩,⟨Z2575,Z6879,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4817 u8 8) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2038,Z5903,Z2038,Z2038⟩,⟨Z2759,(R Z7454 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z548 107),Z3859,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,Z4928,Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z6356,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z7655 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R (R Z4048 u8 8) u72 72) u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1627,Z5266,Z1627,Z1627⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6596 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3153 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3495,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1152,Z4704,Z1152,Z1152⟩,⟨Z1888,Z5722,Z1888,Z1888⟩,⟨Z2628,Z7111,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3712,Z340,Z340⟩,⟨(R u90 Z1283 90),(R (R Z4849 u8 8) u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u120 Z2078 120),Z6110,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2804,(R Z7492 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3883,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1521,Z4976,Z1521,Z1521⟩,⟨(R u107 Z2270 107),Z6424,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,(R Z7704 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u84 Z971 84),Z4207,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1647,Z5310,Z1647,Z1647⟩,⟨(R Z2483 u80 80),Z6692,(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1172,(R (R Z4746 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1949,Z5766,Z1949,Z1949⟩,⟨(R u84 Z2669 84),(R Z7228 u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3761,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6160,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 Z2870 120),Z7573,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z3996 u8 8) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1581,Z5034,Z1581,Z1581⟩,⟨(R u45 Z2309 45),(R Z6458 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),(R Z7776 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z4384,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1745,Z5506,Z1745,Z1745⟩,⟨(R u113 Z2511 113),Z6787,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3267⟩⟩,⟨⟨⟨Z176,Z3595,Z176,Z176⟩,⟨Z1190,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1190,Z1190⟩,⟨(R u70 Z1988 70),(R Z5810 u127 127),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2714 113),Z7417,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3811,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1408 u92 92),(R (R Z4886 u8 8) u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2211 43),Z6308,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u120 Z2886 120),(R Z7604 u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4025 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1601,Z5225,Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R (R Z6536 u92 92) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3090,(R Z7793 u94 94),Z3090,Z3090⟩⟩,⟨⟨Z1083,Z4534,Z1083,Z1083⟩,⟨(R u43 Z1792 43),Z5549,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2527 49),(R Z6848 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1125,Z4628,Z1125,Z1125⟩,⟨Z1859,(R Z5692 u127 127),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7041,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3671,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z4821 u8 8) u72 72),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2046,Z5978,Z2046,Z2046⟩,⟨(R u120 Z2764 120),(R Z7458 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z557 107),Z3864,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z4935,Z1503,Z1503⟩,⟨Z2242,Z6388,Z2242,Z2242⟩,⟨Z2960,(R Z7659 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4076,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1632,Z5271,Z1632,Z1632⟩,⟨Z2382,(R Z6600 u94 94),Z2382,Z2382⟩,Z3171⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3501,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1157,(R Z4728 u127 127),Z1157,Z1157⟩,⟨(R u45 Z1898 45),Z5729,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7137 u94 94),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z344,Z3718,Z344,Z344⟩,⟨Z1293,(R (R Z4853 u8 8) u72 72),Z1293,Z1293⟩,⟨Z2086,Z6120,Z2086,Z2086⟩,⟨(R Z2810 u56 56),(R (R Z7522 u92 92) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z3895 u8 8) u72 72),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5004,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2274 107),Z6432,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2991 90),(R (R Z7736 u92 92) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u84 Z1018 84),Z4246,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5451,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2490 49),Z6700,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1178,(R (R Z4769 u8 8) u72 72),Z1178,Z1178⟩,⟨(R Z1965 u6 6),Z5774,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z7253 u92 92),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3767,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1368,(R (R Z4871 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2175,Z6182,Z2175,Z2175⟩,⟨(R u120 Z2874 120),Z7577,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z724,(R (R Z4007 u8 8) u72 72),Z724,Z724⟩,⟨Z1585,(R Z5046 u127 127),Z1585,Z1585⟩,⟨(R u109 Z2314 109),Z6468,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,(R Z7780 u94 94),Z3054,Z3054⟩⟩,⟨⟨Z1044,Z4404,Z1044,Z1044⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6806,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3274⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3601,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1194,(R (R Z4803 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2003,(R Z5831 u127 127),Z2003,Z2003⟩,⟨(R u113 Z2725 113),Z7422,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3818,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1419,(R (R Z4891 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z6320,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u120 Z2890 120),Z7623,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4029 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1609,(R Z5234 u127 127),Z1609,Z1609⟩,⟨(R u45 Z2330 45),(R Z6572 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u92 92),Z7814,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1093,Z4560,Z1093,Z1093⟩,⟨(R u107 Z1815 107),Z5572,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z6852 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1099,Z4580,Z1099,Z1099⟩,⟨(R u107 Z1830 107),(R Z5585 u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3614,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1199,(R (R Z4808 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2018,Z5855,Z2018,Z2018⟩,⟨Z2743,Z7430,Z2743,Z2743⟩⟩,⟨⟨(R u43 Z519 43),Z3833,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R (R Z4897 u8 8) u72 72) u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2230 107),Z6336,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2908 49),(R (R Z7643 u92 92) u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4039 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1620 u127 127),Z5252,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u45 Z2337 45),(R Z6585 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3115 45),Z7852,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1137 70),Z4676,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1878,(R Z5701 u127 127),Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R Z7086 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3682,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z4839 u8 8) u72 72),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2051,Z6006,Z2051,Z2051⟩,⟨(R u120 Z2775 120),Z7470,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z571 16),Z3875,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1510,Z4961,Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R Z6410 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2975,Z7678,Z2975,Z2975⟩⟩,⟨⟨(R Z958 u20 20),Z4100,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1638,Z5289,Z1638,Z1638⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6638,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1162,(R (R Z4739 u8 8) u72 72),Z1162,Z1162⟩,⟨(R u109 Z1925 109),(R Z5746 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2659 120),(R Z7143 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3735,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1353 90),(R (R Z4859 u8 8) u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2102,(R Z6136 u94 94),Z2102,Z2102⟩,⟨(R u120 Z2819 120),(R Z7535 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z3976 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,Z5016,Z1573,Z1573⟩,⟨(R u45 Z2297 45),Z6442,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u43 Z3009 43),(R Z7765 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u84 Z1027 84),Z4332,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5463 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2499 49),Z6742,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3232⟩⟩,⟨⟨⟨Z156,Z3561,Z156,Z156⟩,⟨Z1183,(R (R Z4775 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u70 Z1976 70),(R Z5782 u127 127),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u49 Z2687 49),Z7398,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3794,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1378,(R (R Z4877 u8 8) u72 72),Z1378,Z1378⟩,⟨Z2195,Z6220,Z2195,Z2195⟩,⟨(R u120 Z2879 120),(R Z7597 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4012 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R Z5055 u127 127),Z1590,Z1590⟩,⟨(R u109 Z2319 109),Z6484,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3072,(R Z7786 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z1064,Z4476,Z1064,Z1064⟩,⟨Z1778,(R Z5541 u127 127),Z1778,Z1778⟩,⟨(R u113 Z2520 113),(R Z6820 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,(R Z4588 u127 127),Z1106,Z1106⟩,⟨Z1843,Z5660,Z1843,Z1843⟩,⟨(R u113 Z2556 113),Z6871,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3633,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4814 u8 8) u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2026,(R Z5867 u127 127),Z2026,Z2026⟩,⟨(R Z2755 u56 56),(R (R Z7444 u92 92) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3843,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1468,Z4922,Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z6348,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),(R Z7652 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z4044 u8 8) u72 72),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1624 u127 127),Z5261,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6590 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1149,Z4700,Z1149,Z1149⟩,⟨Z1885,(R Z5716 u127 127),Z1885,Z1885⟩,⟨(R u113 Z2614 113),Z7103,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3707,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1278 u26 26),(R (R Z4846 u8 8) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R Z2072 u8 8) u56 56),Z6020,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2801,Z7484,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z582 16),Z3880,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1516 u94 94),Z4971,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2251 43),Z6418,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2983,Z7687,Z2983,Z2983⟩⟩,⟨⟨(R u84 Z968 84),Z4116,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1643,Z5298,Z1643,Z1643⟩,⟨(R u16 Z2455 16),Z6660,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1166,(R (R Z4743 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨(R u120 Z2665 120),(R Z7193 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z406,Z3758,Z406,Z406⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4863 u8 8) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6154,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u120 Z2867 120),(R Z7569 u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z3990 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1578,Z5026,Z1578,Z1578⟩,⟨(R u45 Z2306 45),Z6452,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R Z7773 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z4360,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5500,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6780,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3237⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3581,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1187,(R (R Z4779 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u70 Z1984 70),Z5802,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2708 113),(R Z7414 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3800,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1399,(R (R (R Z4882 u8 8) u72 72) u127 127),Z1399,Z1399⟩,⟨Z2204,Z6300,Z2204,Z2204⟩,⟨(R u120 Z2883 120),(R Z7601 u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z776,(R (R Z4020 u8 8) u72 72),Z776,Z776⟩,⟨Z1596,(R Z5221 u127 127),Z1596,Z1596⟩,⟨(R u109 Z2323 109),(R Z6498 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3077,(R Z7790 u94 94),Z3077,Z3077⟩⟩,⟨⟨Z1070,(R Z4512 u127 127),Z1070,Z1070⟩,⟨Z1782,Z5545,Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1120 u6 6),Z4616,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1852,Z5675,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6880,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1228 84),(R (R Z4818 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2041,Z5906,Z2041,Z2041⟩,⟨(R Z2760 u56 56),(R Z7455 u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z3860,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z4929,Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z6366 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,(R Z7656 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z908 u26 26),Z4056,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1628 16),(R Z5267 u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2363 109),(R Z6597 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1153,(R Z4708 u127 127),Z1153,Z1153⟩,⟨Z1889,(R Z5724 u127 127),Z1889,Z1889⟩,⟨Z2636,Z7114,Z2636,Z2636⟩⟩,⟨⟨Z341,Z3713,Z341,Z341⟩,⟨(R u90 Z1284 90),(R (R Z4850 u8 8) u72 72),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2080,Z6112,Z2080,Z2080⟩,⟨Z2807,Z7497,Z2807,Z2807⟩⟩,⟨⟨(R Z613 u80 80),Z3884,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1523,Z4994,Z1523,Z1523⟩,⟨(R u107 Z2271 107),Z6426,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2987 90),Z7708,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u84 Z972 84),Z4211,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1660,Z5419,Z1660,Z1660⟩,⟨(R Z2484 u80 80),Z6694,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3548,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1175,(R (R Z4748 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1955,(R Z5767 u127 127),Z1955,Z1955⟩,⟨(R u84 Z2670 84),(R Z7229 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R (R Z4868 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6164,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u120 Z2871 120),Z7574,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4003 u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1582,Z5037,Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z6460 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),(R Z7777 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z4392,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1748,(R Z5507 u127 127),Z1748,Z1748⟩,⟨(R u113 Z2512 113),Z6789,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3268⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3596,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1191,(R (R Z4799 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u70 Z1989 70),(R Z5816 u127 127),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2718 113),Z7418,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3813,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1409 u92 92),(R (R Z4887 u8 8) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2212 43),(R Z6312 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u120 Z2887 120),Z7608,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4026 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1603,Z5227,Z1603,Z1603⟩,⟨(R u109 Z2327 109),(R Z6537 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3099,(R Z7795 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z1089,Z4536,Z1089,Z1089⟩,⟨(R u43 Z1793 43),(R Z5550 u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2528 49),(R Z6849 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1127 70),Z4632,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1862,Z5693,Z1862,Z1862⟩,⟨(R u49 Z2587 49),(R Z7044 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3672,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u120 Z1236 120),(R (R Z4823 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨(R u120 Z2771 120),(R Z7459 u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u107 Z558 107),Z3866,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1505,(R Z4936 u127 127),Z1505,Z1505⟩,⟨(R u43 Z2243 43),Z6392,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,Z7660,Z2963,Z2963⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4080,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u16 Z1633 16),Z5272,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6612,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3173⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3503,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1158,(R Z4732 u127 127),Z1158,Z1158⟩,⟨(R u45 Z1899 45),Z5735,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7138 u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z345,Z3719,Z345,Z345⟩,⟨Z1306,(R (R Z4854 u8 8) u72 72),Z1306,Z1306⟩,⟨(R u120 Z2087 120),Z6122,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2811 u56 56),(R Z7531 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3898,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1541 u26 26),Z5007,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2275 107),Z6434,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2992 90),(R (R Z7737 u92 92) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u84 Z1019 84),Z4248,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5453 u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2491 49),Z6704,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1179,(R (R Z4770 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1967 u6 6),Z5777,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u84 Z2674 84),(R Z7257 u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨Z1369,(R (R Z4873 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2176,Z6184,Z2176,Z2176⟩,⟨(R u120 Z2875 120),Z7584,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4008 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,Z5048,Z1586,Z1586⟩,⟨(R u109 Z2315 109),Z6472,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3061,(R Z7781 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z1052,Z4414,Z1052,Z1052⟩,⟨Z1768,(R Z5531 u127 127),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R Z6809 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3276⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3602,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1195,(R (R Z4804 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2006,(R Z5837 u127 127),Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z7425 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3821,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1420,(R (R Z4892 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u107 Z2226 107),Z6324,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u120 Z2891 120),Z7627,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4030 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,Z5247,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6574 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3103 u92 92),Z7832,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z1094,Z4568,Z1094,Z1094⟩,⟨(R u107 Z1818 107),Z5578,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z6853 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,Z4582,Z1100,Z1100⟩,⟨Z1837,(R Z5586 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6867,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3619,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1201,(R (R Z4810 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2020,(R Z5856 u127 127),Z2020,Z2020⟩,⟨Z2744,Z7432,Z2744,Z2744⟩⟩,⟨⟨(R u43 Z522 43),Z3835,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z4901 u8 8) u72 72),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2232 107),Z6340,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2916,(R Z7644 u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4040 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1621 u127 127),(R Z5257 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2356 109),(R Z6586 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1140 70),Z4688,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,(R Z5707 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z7095,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨Z1254,(R (R Z4841 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2054,Z6008,Z2054,Z2054⟩,⟨(R u120 Z2776 120),Z7475,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3876,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1513 u94 94),Z4963,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2248 43),(R Z6412 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2976 90),Z7681,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z959 u20 20),Z4102,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1639 16),Z5290,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6640,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3182⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z1163,(R (R Z4740 u8 8) u72 72),Z1163,Z1163⟩,⟨(R u109 Z1930 109),Z5750,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7144 u94 94),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R Z350 u72 72),Z3737,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z4860 u8 8) u72 72),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6140,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 Z2820 120),(R Z7536 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z3982 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1574,Z5019,Z1574,Z1574⟩,⟨(R u45 Z2298 45),Z6444,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3011 43),(R Z7769 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u84 Z1028 84),Z4348,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5486,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6755 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3234⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3572,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1184,(R (R Z4776 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u70 Z1979 70),Z5786,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u49 Z2688 49),(R Z7402 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3795,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1383,(R (R Z4878 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2201,Z6230,Z2201,Z2201⟩,⟨(R u120 Z2880 120),(R Z7598 u94 94),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4016 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(R Z5056 u127 127),Z1591,Z1591⟩,⟨(R u109 Z2320 109),Z6486,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3073,(R Z7787 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z1065,Z4484,Z1065,Z1065⟩,⟨Z1779,Z5542,Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z6823,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,Z4592,Z1108,Z1108⟩,⟨Z1847,Z5661,Z1847,Z1847⟩,⟨(R u113 Z2557 113),Z6872,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3635,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4815 u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2032,(R Z5868 u127 127),Z2032,Z2032⟩,⟨(R Z2756 u56 56),(R Z7449 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z545 107),Z3854,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1469,Z4923,Z1469,Z1469⟩,⟨(R u107 Z2236 107),Z6350,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2934 113),(R Z7653 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R (R Z4046 u8 8) u72 72) u127 127),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1625,Z5263,Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z6592 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1150,Z4701,Z1150,Z1150⟩,⟨Z1886,Z5717,Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z7105,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3708,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1279 u26 26),(R (R Z4847 u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2076,Z6024,Z2076,Z2076⟩,⟨Z2802,Z7485,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z584 16),Z3881,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1517 u94 94),Z4972,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2252 43),Z6420,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2984,(R (R Z7688 u92 92) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z969 84),(R Z4120 u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1644 16),Z5305,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2456,Z6676,Z2456,Z2456⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z4744 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1944,(R Z5760 u127 127),Z1944,Z1944⟩,⟨(R u120 (R u84 Z2667 84) 120),Z7215,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3759,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R Z4865 u8 8) u72 72),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6156,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 Z2868 120),Z7570,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z3992 u8 8) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1579,Z5031,Z1579,Z1579⟩,⟨(R u45 Z2307 45),(R Z6454 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3033 107),(R Z7774 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z4364,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1731,Z5501,Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6781,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3585,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1188,(R (R Z4781 u8 8) u72 72),Z1188,Z1188⟩,⟨(R u70 Z1985 70),Z5808,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2712 113),Z7415,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3803,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1404,(R (R Z4883 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2205,Z6302,Z2205,Z2205⟩,⟨(R u120 Z2884 120),(R Z7602 u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4023 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1599,Z5223,Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6520,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3079,(R Z7791 u94 94),Z3079,Z3079⟩⟩,⟨⟨Z1072,Z4516,Z1072,Z1072⟩,⟨Z1784,Z5546,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z6842 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,(R Z4620 u127 127),Z1122,Z1122⟩,⟨Z1853,(R Z5679 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2577 49),Z6883,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3652,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1229,(R (R Z4819 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2043,Z5960,Z2043,Z2043⟩,⟨(R u120 Z2762 120),(R Z7456 u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3861,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1489,Z4931,Z1489,Z1489⟩,⟨(R u107 Z2240 107),(R Z6368 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R Z7657 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4064,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1630,Z5268,Z1630,Z1630⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6598 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3163⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z4724,Z1154,Z1154⟩,⟨Z1890,Z5725,Z1890,Z1890⟩,⟨Z2642,Z7116,Z2642,Z2642⟩⟩,⟨⟨Z342,Z3715,Z342,Z342⟩,⟨(R u90 Z1286 90),(R (R Z4851 u8 8) u72 72),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u120 Z2081 120),Z6116,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2808 u56 56),(R Z7503 u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3885,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1528,Z4997,Z1528,Z1528⟩,⟨(R u107 Z2272 107),Z6428,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2988 90),(R (R Z7733 u92 92) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z988,Z4224,Z988,Z988⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5421,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R Z2485 u80 80),Z6696,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1176,(R (R Z4749 u8 8) u72 72),Z1176,Z1176⟩,⟨Z1960,Z5771,Z1960,Z1960⟩,⟨(R u120 Z2671 120),Z7230,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R (R Z4869 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2155,Z6166,Z2155,Z2155⟩,⟨(R u120 Z2872 120),Z7575,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4004 u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1583,Z5042,Z1583,Z1583⟩,⟨(R u45 Z2312 45),Z6464,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u127 127),(R Z7778 u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z4400,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1754,Z5521,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z6797 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3270⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3598,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1192,(R (R Z4801 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1990,Z5829,Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z7419,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3816,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1410 u92 92),(R (R (R Z4888 u8 8) u72 72) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2213 43),(R Z6314 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u120 Z2888 120),Z7614,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z4027 u8 8) u72 72),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1604,Z5230,Z1604,Z1604⟩,⟨(R u109 Z2328 109),(R Z6540 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3100 u92 92),(R Z7796 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1090,(R Z4552 u127 127),Z1090,Z1090⟩,⟨(R u43 Z1801 43),Z5552,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),(R Z6850 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z4640,Z1128,Z1128⟩,⟨Z1867,(R Z5697 u127 127),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z7069,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3674,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u84 Z1238 84),(R (R Z4824 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2048,Z5984,Z2048,Z2048⟩,⟨(R u120 Z2772 120),(R Z7460 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨Z1506,Z4952,Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z6402,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2968 u26 26),Z7663,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u90 Z927 90),Z4084,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1634,Z5275,Z1634,Z1634⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6616,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3505,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1159,(R (R Z4734 u8 8) u72 72),Z1159,Z1159⟩,⟨(R u45 Z1904 45),Z5738,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2652 u20 20),(R Z7140 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z346,Z3721,Z346,Z346⟩,⟨(R u90 Z1341 90),(R (R Z4856 u8 8) u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u120 Z2089 120),Z6124,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2812 u56 56),(R Z7532 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z618,Z3954,Z618,Z618⟩,⟨(R (R Z1542 u14 14) u26 26),Z5009,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),Z6436,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2993,(R (R Z7738 u92 92) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4252 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5454,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2492 49),Z6710,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3220⟩⟩,⟨⟨⟨Z139,Z3557,Z139,Z139⟩,⟨Z1180,(R (R Z4772 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1969 u6 6),(R Z5778 u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2681,(R Z7261 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z459,Z3773,Z459,Z459⟩,⟨Z1371,(R (R Z4874 u8 8) u72 72),Z1371,Z1371⟩,⟨Z2177,Z6188,Z2177,Z2177⟩,⟨(R u120 Z2876 120),(R (R Z7588 u92 92) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z750,(R (R Z4009 u8 8) u72 72),Z750,Z750⟩,⟨Z1587,Z5049,Z1587,Z1587⟩,⟨(R u109 Z2316 109),Z6476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3065,(R Z7783 u94 94),Z3065,Z3065⟩⟩,⟨⟨Z1057,Z4416,Z1057,Z1057⟩,⟨Z1769,Z5532,Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3277⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3604,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1196,(R (R Z4805 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2012,Z5844,Z2012,Z2012⟩,⟨Z2731,Z7426,Z2731,Z2731⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3823,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1423,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1423,Z1423⟩,⟨(R u107 Z2227 107),Z6328,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u120 Z2892 120),Z7628,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4031 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1612,Z5248,Z1612,Z1612⟩,⟨(R u45 Z2332 45),(R Z6580 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3104 u92 92),Z7841,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z1095,Z4570,Z1095,Z1095⟩,⟨(R u107 Z1819 107),Z5579,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6854 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,Z4584,Z1102,Z1102⟩,⟨Z1840,Z5653,Z1840,Z1840⟩,⟨(R u113 Z2554 113),Z6869,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3620,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1203,(R (R Z4811 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2021,(R Z5862 u127 127),Z2021,Z2021⟩,⟨Z2751,Z7433,Z2751,Z2751⟩⟩,⟨⟨(R u43 Z531 43),Z3837,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1466,(R (R (R Z4902 u8 8) u72 72) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2233 107),Z6344,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),(R Z7648 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4042 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1622 u127 127),Z5258,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 Z2357 109),(R Z6587 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3473,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u94 94),(R Z4690 u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1882,Z5712,Z1882,Z1882⟩,⟨(R u113 Z2612 113),(R Z7098 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z3684,Z320,Z320⟩,⟨(R Z1275 u26 26),(R (R Z4843 u8 8) u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,Z6012,Z2060,Z2060⟩,⟨Z2785,Z7479,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z577 16),Z3878,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1514 u94 94),Z4964,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),(R Z6414 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2979 90),Z7683,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z960 u20 20),Z4104,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1641 16),Z5296,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6648,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3184⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,(R (R Z4741 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R Z5751 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2663 84),Z7189,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z351 u72 72),Z3739,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z4861 u8 8) u72 72),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6148,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u120 Z2823 120),(R Z7538 u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z3983 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1575,Z5023,Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z6446,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3016 43),(R Z7771 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u84 Z1031 84),Z4350,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5487 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6758,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3235⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3574,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1185,(R (R Z4777 u8 8) u72 72),Z1185,Z1185⟩,⟨Z1980,(R Z5787 u127 127),Z1980,Z1980⟩,⟨(R u49 Z2694 49),Z7411,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3797,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1385,(R (R Z4880 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2202,Z6296,Z2202,Z2202⟩,⟨(R u120 Z2881 120),(R Z7599 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4018 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,Z5211,Z1592,Z1592⟩,⟨(R u109 Z2321 109),Z6488,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3075,(R Z7788 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z1067,Z4496,Z1067,Z1067⟩,⟨Z1780,Z5543,Z1780,Z1780⟩,⟨Z2522,Z6825,Z2522,Z2522⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z4596,Z1110,Z1110⟩,⟨Z1849,(R Z5662 u127 127),Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z6873,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3639,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4816 u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2035,(R Z5872 u127 127),Z2035,Z2035⟩,⟨(R Z2757 u56 56),(R Z7453 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),Z3858,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1470,Z4926,Z1470,Z1470⟩,⟨(R u107 Z2237 107),Z6352,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),(R Z7654 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1626,Z5265,Z1626,Z1626⟩,⟨(R u109 Z2361 109),(R Z6594 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,Z4703,Z1151,Z1151⟩,⟨Z1887,Z5720,Z1887,Z1887⟩,⟨Z2626,(R Z7109 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z325 u8 8),Z3710,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u90 Z1281 90),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2077,Z6102,Z2077,Z2077⟩,⟨Z2803,Z7489,Z2803,Z2803⟩⟩,⟨⟨Z589,Z3882,Z589,Z589⟩,⟨Z1518,Z4974,Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z6422,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2985 90),(R Z7701 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u84 Z970 84),Z4196,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1645 16),(R Z5306 u127 127),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2482,Z6684,Z2482,Z2482⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R (R Z4745 u8 8) u72 72),Z1168,Z1168⟩,⟨Z1946,Z5763,Z1946,Z1946⟩,⟨Z2668,(R Z7218 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z411 1),Z3760,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1360,(R (R Z4866 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6158,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 Z2869 120),Z7572,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z3995 u8 8) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1580,Z5033,Z1580,Z1580⟩,⟨(R u45 Z2308 45),(R Z6456 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3035 107),(R Z7775 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u84 Z1038 84),Z4382,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1742,(R Z5502 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R Z6784 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3265⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3591,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1189,(R (R Z4782 u8 8) u72 72),Z1189,Z1189⟩,⟨(R u70 Z1987 70),Z5809,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2713 113),Z7416,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3810,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1407 u92 92),(R (R Z4884 u8 8) u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,Z6304,Z2206,Z2206⟩,⟨(R u120 Z2885 120),(R Z7603 u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4024 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1600,Z5224,Z1600,Z1600⟩,⟨(R u109 Z2325 109),(R (R Z6534 u92 92) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3089,(R Z7792 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z1082,Z4520,Z1082,Z1082⟩,⟨(R u43 Z1789 43),Z5548,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z6844 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1124 70),Z4624,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1856,Z5682,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z7040,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u120 Z1231 120),(R (R Z4820 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R u120 Z2763 120),(R Z7457 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z556 107),Z3863,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,Z4932,Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z6384,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,(R Z7658 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z922 84),Z4068,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u16 Z1631 16),Z5269,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6599 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3169⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R Z4726 u127 127),Z1155,Z1155⟩,⟨(R u45 Z1892 45),Z5727,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2649 u56 56),(R (R Z7128 u92 92) u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z343,Z3716,Z343,Z343⟩,⟨(R u90 Z1287 90),(R (R Z4852 u8 8) u72 72),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u120 Z2083 120),Z6118,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2809 u56 56),Z7508,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z615 u92 92),Z3886,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1534,(R Z5001 u127 127),Z1534,Z1534⟩,⟨(R u107 Z2273 107),Z6430,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2990 90),(R (R Z7734 u92 92) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u84 Z1016 84),Z4232,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5428,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R Z2486 u80 80),Z6698,(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3551,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1177,(R (R (R Z4750 u8 8) u72 72) u127 127),Z1177,Z1177⟩,⟨Z1964,Z5772,Z1964,Z1964⟩,⟨(R u120 (R u84 Z2672 84) 120),(R (R Z7248 u92 92) u94 94),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z4870 u8 8) u72 72),Z1366,Z1366⟩,⟨Z2170,Z6168,Z2170,Z2170⟩,⟨(R u120 Z2873 120),Z7576,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4006 u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1584,Z5044,Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z6466,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,(R Z7779 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z1042,Z4402,Z1042,Z1042⟩,⟨Z1755,Z5522,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6800,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3271⟩⟩,⟨⟨⟨Z182,Z3599,Z182,Z182⟩,⟨Z1193,(R (R Z4802 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1996,Z5830,Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z7420,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3817,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1411 u92 92),(R (R Z4889 u8 8) u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2222 43),(R Z6316 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u120 Z2889 120),Z7619,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z4028 u8 8) u72 72),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1606,Z5233,Z1606,Z1606⟩,⟨Z2329,(R Z6568 u92 92),Z2329,Z2329⟩,⟨(R Z3101 u92 92),Z7802,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z1091,Z4556,Z1091,Z1091⟩,⟨Z1807,Z5569,Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R Z6851 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1131 70),Z4644,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1875,Z5699,Z1875,Z1875⟩,⟨(R u49 Z2590 49),(R Z7073 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3675,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R (R Z4825 u8 8) u72 72) u127 127),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2049,(R Z5994 u94 94),Z2049,Z2049⟩,⟨(R u120 Z2773 120),Z7464,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z567,Z3873,Z567,Z567⟩,⟨Z1507,Z4955,Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z6404,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2972 u26 26),Z7665,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z936,Z4088,Z936,Z936⟩,⟨Z1636,(R Z5276 u127 127),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6620,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,(R (R Z4736 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u109 Z1918 109),Z5744,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7141 u94 94),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3722,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u90 Z1342 90),(R (R Z4857 u8 8) u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u120 Z2092 120),(R Z6132 u92 92),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2816 120),(R Z7533 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z3974 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5010,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2277 107),Z6438,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R (R Z7740 u92 92) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1022 84),Z4324,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1678,Z5459,Z1678,Z1678⟩,⟨(R u49 Z2495 49),Z6712,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3226⟩⟩,⟨⟨⟨Z141,Z3559,Z141,Z141⟩,⟨Z1181,(R (R Z4773 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1970,Z5780,Z1970,Z1970⟩,⟨(R u49 Z2682 49),(R Z7262 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3774,Z463,Z463⟩,⟨Z1374,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1374,Z1374⟩,⟨Z2178,(R Z6198 u94 94),Z2178,Z2178⟩,⟨(R u120 Z2877 120),(R Z7593 u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z764,(R (R Z4010 u8 8) u72 72),Z764,Z764⟩,⟨Z1588,(R Z5050 u127 127),Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z6478,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,(R Z7784 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z1058,(R Z4418 u127 127),Z1058,Z1058⟩,⟨Z1772,Z5537,Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z6814,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3280⟩⟩,⟨⟨⟨Z194,Z3610,Z194,Z194⟩,⟨Z1197,(R (R Z4806 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2015,(R Z5846 u127 127),Z2015,Z2015⟩,⟨Z2734,Z7428,Z2734,Z2734⟩⟩,⟨⟨(R u90 Z505 90),Z3825,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1432,(R (R Z4895 u8 8) u72 72),Z1432,Z1432⟩,⟨(R u107 Z2228 107),Z6332,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,Z7629,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4032 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1615,Z5250,Z1615,Z1615⟩,⟨(R u45 Z2334 45),(R Z6582 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7842,Z3105,Z3105⟩⟩,⟨⟨Z1096,Z4572,Z1096,Z1096⟩,⟨(R u107 Z1827 107),(R Z5580 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6855 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33112 ok33112)
