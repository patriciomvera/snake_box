import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27532 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213321) (lf 3589) (lf 3589)) (node (lf 16105366963338) (lf 16513104904216) (lf 16105366963338) (lf 16105366963338)) (node (lf 54367883) (lf 17486992433216) (lf 54367883) (lf 54367883)) (node (lf 28628523) (lf 6274934884556836) (lf 28628523) (lf 28628523))) (node (node (lf 13766483841670) (lf 221565) (lf 13766483841670) (lf 13766483841670)) (node (lf 16654588003474) (lf 8949633572697118) (lf 16654588003474) (lf 16654588003474)) (node (lf 32405562063) (lf 17620549042212) (lf 32405562063) (lf 32405562063)) (node (lf 17343765097) (lf 6626916315456550) (lf 17343765097) (lf 17343765097))) (node (node (lf 40185479) (lf 27691621428) (lf 40185479) (lf 40185479)) (node (lf 25684698795) (lf 30089963566) (lf 25684698795) (lf 25684698795)) (node (lf 56988313) (lf 8174200038640648) (lf 56988313) (lf 56988313)) (node (lf 66973427) (lf 8315767530480688) (lf 66973427) (lf 66973427))) (node (node (lf 85667) (lf 34134097020) (lf 85667) (lf 85667)) (node (lf 35395) (lf 13768341880886) (lf 35395) (lf 35395)) (node (lf 118435) (lf 6274108103346196) (lf 118435) (lf 118435)) (node (lf 17346912833) (lf 8598068753628220) (lf 17346912833) (lf 17346912833)))) (node (node (node (lf 99987) (lf 214357) (lf 99987) (lf 99987)) (node (lf 14911036971) (lf 8951007156935704) (lf 14911036971) (lf 14911036971)) (node (lf 58038981) (lf 8951426453121100) (lf 58038981) (lf 58038981)) (node (lf 16805841485) (lf 8386134664569892) (lf 16805841485) (lf 16805841485))) (node (node (lf 20717063) (lf 14182424550424) (lf 20717063) (lf 20717063)) (node (lf 7664323093) (lf 14177451154462) (lf 7664323093) (lf 7664323093)) (node (lf 15725791765) (lf 16383600024618) (lf 15725791765) (lf 15725791765)) (node (lf 34557255405) (lf 9023164487094310) (lf 34557255405) (lf 34557255405))) (node (node (lf 29031214228) (lf 15419383005238) (lf 29031214228) (lf 29031214228)) (node (lf 16793237045) (lf 32538670) (lf 16793237045) (lf 16793237045)) (node (lf 128735) (lf 9019312169836552) (lf 128735) (lf 128735)) (node (lf 34424344792) (lf 8316592164207664) (lf 34424344792) (lf 34424344792))) (node (node (lf 5299825683971458054) (lf 6415121007530008) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 7473132551373956) (lf 15417622970422) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722597) (lf 8385582761268244) (lf 30722597) (lf 30722597)) (node (lf 216337) (lf 9023442317793340) (lf 216337) (lf 216337)))) (node (node (node (lf 43330181) (lf 207203) (lf 43330181) (lf 43330181)) (node (lf 90673) (lf 21220056094) (lf 90673) (lf 90673)) (node (lf 32132402831) (lf 8953353282838624) (lf 32132402831) (lf 32132402831)) (node (lf 17074804303) (lf 8386821859342372) (lf 17074804303) (lf 17074804303))) (node (node (lf 25103) (lf 14594742986782) (lf 25103) (lf 25103)) (node (lf 5588619561984085014) (lf 22581107752) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 36375) (lf 14527776202812) (lf 36375) (lf 36375)) (node (lf 34557239985) (lf 12942094397482) (lf 34557239985) (lf 34557239985))) (node (node (lf 79509) (lf 28505319488) (lf 79509) (lf 79509)) (node (lf 17062723119) (lf 15417615608884) (lf 17062723119) (lf 17062723119)) (node (lf 59095757) (lf 8316999112361992) (lf 59095757) (lf 59095757)) (node (lf 16807942717) (lf 9023578146135088) (lf 16807942717) (lf 16807942717))) (node (node (lf 14107824679) (lf 20433624088) (lf 14107824679) (lf 14107824679)) (node (lf 14112034373) (lf 7895480549809210) (lf 14112034373) (lf 14112034373)) (node (lf 62771943) (lf 14313536385044) (lf 62771943) (lf 62771943)) (node (lf 197927) (lf 9023582441102416) (lf 197927) (lf 197927)))) (node (node (node (lf 43855495) (lf 219505) (lf 43855495) (lf 43855495)) (node (lf 29647401) (lf 16513910204446) (lf 29647401) (lf 29647401)) (node (lf 13040392777) (lf 14521860114452) (lf 13040392777) (lf 13040392777)) (node (lf 17487022118118) (lf 8319476771639332) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 4974933052512019460) (lf 51150894) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8739115545) (lf 7191378370007080) (lf 8739115545) (lf 8739115545)) (node (lf 126615) (lf 8313700577454088) (lf 126615) (lf 126615)) (node (lf 8813030826419378) (lf 7331841249937450) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15281266961550) (lf 14596229081166) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684438174) (lf 26876088372) (lf 25684438174) (lf 25684438174)) (node (lf 34553049809) (lf 6626363338413070) (lf 34553049809) (lf 34553049809)) (node (lf 34560925375) (lf 9023990731434034) (lf 34560925375) (lf 34560925375))) (node (node (lf 31319216807) (lf 7893826718952472) (lf 31319216807) (lf 31319216807)) (node (lf 29180138121) (lf 16520084232256) (lf 29180138121) (lf 29180138121)) (node (lf 12674084652486696) (lf 6626091413294116) (lf 12674084652486696) (lf 12674084652486696)) (lf 201017)))) (node (node (node (node (lf 71301) (lf 212301) (lf 71301) (lf 71301)) (node (lf 28598827) (lf 7895063669542936) (lf 28598827) (lf 28598827)) (node (lf 14651005509) (lf 8458294947518536) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 6908253586874404) (lf 62248651) (lf 62248651))) (node (node (lf 79499) (lf 215423) (lf 79499) (lf 79499)) (node (lf 7664330277) (lf 14589757521950) (lf 7664330277) (lf 7664330277)) (node (lf 32405562057) (lf 14523476500522) (lf 32405562057) (lf 32405562057)) (node (lf 17343765041) (lf 15965226037286) (lf 17343765041) (lf 17343765041))) (node (node (lf 41758343) (lf 30107549748) (lf 41758343) (lf 41758343)) (node (lf 33738815147) (lf 24444431406) (lf 33738815147) (lf 33738815147)) (node (lf 47643) (lf 6907837511914504) (lf 47643) (lf 47643)) (node (lf 64868023) (lf 15966568214576) (lf 64868023) (lf 64868023))) (node (node (lf 13914661) (lf 6555171302161432) (lf 13914661) (lf 13914661)) (node (lf 100933) (lf 15417615614006) (lf 100933) (lf 100933)) (node (lf 124611) (lf 7329639273875476) (lf 124611) (lf 124611)) (node (lf 67501793) (lf 8317006091683900) (lf 67501793) (lf 67501793)))) (node (node (node (lf 9703941) (lf 214359) (lf 9703941) (lf 9703941)) (node (lf 14911036943) (lf 8459662894612504) (lf 14911036943) (lf 14911036943)) (node (lf 106063) (lf 16520087396428) (lf 106063) (lf 106063)) (node (lf 16524545476812) (lf 13078728568868) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 10615537167) (lf 16518886776856) (lf 10615537167) (lf 10615537167)) (node (lf 15719492133) (lf 8951420279105566) (lf 15719492133) (lf 15719492133)) (node (lf 6128983214008076308) (lf 14525088692272) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 34557255377) (lf 6697148158074922) (lf 34557255377) (lf 34557255377))) (node (node (lf 8140307) (lf 26221248570) (lf 8140307) (lf 8140307)) (node (lf 32801341) (lf 14595931543598) (lf 32801341) (lf 32801341)) (node (lf 108187) (lf 14311925772296) (lf 108187) (lf 108187)) (node (lf 32831035) (lf 8317004481071152) (lf 32831035) (lf 32831035))) (node (node (lf 15828072088710) (lf 7259545943953432) (lf 15828072088710) (lf 15828072088710)) (node (lf 101959) (lf 17479207811126) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 6626776460582932) (lf 61196997) (lf 61196997)) (node (lf 205077) (lf 8317830993846334) (lf 205077) (lf 205077)))) (node (node (node (lf 3936775) (lf 204137) (lf 3936775) (lf 3936775)) (node (lf 12869161) (lf 13765120646174) (lf 12869161) (lf 12869161)) (node (lf 8389164252630158) (lf 14523467587592) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6597710796861000782) (lf 8175853064191012) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 41481) (lf 21918971934) (lf 41481) (lf 41481)) (node (lf 16929599868054) (lf 12529510149160) (lf 16929599868054) (lf 16929599868054)) (node (lf 114393) (lf 17617452574268) (lf 114393) (lf 114393)) (node (lf 9023792654426288) (lf 6697972791801898) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 113301) (lf 30115938368) (lf 113301) (lf 113301)) (node (lf 17062196791) (lf 14593515615284) (lf 17062196791) (lf 17062196791)) (node (lf 113357) (lf 8317823746088968) (lf 113357) (lf 113357)) (node (lf 6849983639568037948) (lf 14317562916914) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 14105727525) (lf 20417898520) (lf 14105727525) (lf 14105727525)) (node (lf 14112033289) (lf 8952248670928954) (lf 14112033289) (lf 14112033289)) (node (lf 62770887) (lf 6697969839011860) (lf 62770887) (lf 62770887)) (node (lf 212269) (lf 9023585662327912) (lf 212269) (lf 212269)))) (node (node (node (lf 19149321) (lf 200053) (lf 19149321) (lf 19149321)) (node (lf 63005352) (lf 12528167971870) (lf 63005352) (lf 63005352)) (node (lf 25469517) (lf 17622155460628) (lf 25469517) (lf 25469517)) (node (lf 17486886587598) (lf 8601226628356132) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 55913107) (lf 30107549742) (lf 55913107) (lf 55913107)) (node (lf 5658706694147429402) (lf 8458290652551208) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 23374361) (lf 6203737748031496) (lf 23374361) (lf 23374361)) (node (lf 13096641922902068) (lf 8177090820087850) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 33311) (lf 17482447125582) (lf 33311) (lf 33311)) (node (lf 34141465758) (lf 27681397812) (lf 34141465758) (lf 34141465758)) (node (lf 17622443339984) (lf 8315625528123406) (lf 17622443339984) (lf 17622443339984)) (node (lf 9024756340341950) (lf 15968178829368) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 31317117577) (lf 12802240574488) (lf 31317117577) (lf 31317117577)) (node (lf 7614145052117128) (lf 15420836846656) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61197993) (lf 8174203796737060) (lf 61197993) (lf 61197993)) (lf 220475)))) (node (node (node (node (lf 71303) (lf 213327) (lf 71303) (lf 71303)) (node (lf 16015909) (lf 7473126079240216) (lf 16015909) (lf 16015909)) (node (lf 11688645606021700) (lf 15420038889544) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 62772907) (lf 8385997225615396) (lf 62772907) (lf 62772907))) (node (node (lf 44899979) (lf 11222520970264) (lf 44899979) (lf 44899979)) (node (lf 8201201173) (lf 17475986554910) (lf 8201201173) (lf 8201201173)) (node (lf 16522794080456) (lf 14525087119402) (lf 16522794080456) (lf 16522794080456)) (node (lf 15194169905) (lf 7331290957248550) (lf 15194169905) (lf 15194169905))) (node (node (lf 6564361) (lf 42793012) (lf 6564361) (lf 6564361)) (node (lf 8809175004828826) (lf 15418152481838) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 63003) (lf 8596687384761352) (lf 63003) (lf 63003)) (node (lf 67496681) (lf 6697973597108272) (lf 67496681) (lf 67496681))) (node (node (lf 15690632610948) (lf 7258858749180952) (lf 15690632610948) (lf 15690632610948)) (node (lf 5840189336398889988) (lf 7895067696074806) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117349) (lf 5992770563492884) (lf 117349) (lf 117349)) (node (lf 201607) (lf 8317830725410876) (lf 201607) (lf 201607)))) (node (node (node (lf 18106885) (lf 211297) (lf 18106885) (lf 18106885)) (node (lf 8468059663) (lf 8953343619162136) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732878) (lf 15420844195918) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31871060172) (lf 16377276035108) (lf 31871060172) (lf 31871060172))) (node (node (lf 14177456166022) (lf 21918935070) (lf 14177456166022) (lf 14177456166022)) (node (lf 93751) (lf 16513913380894) (lf 93751) (lf 93751)) (node (lf 7755433910044820) (lf 15352406777904) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32408720081) (lf 8315629286219818) (lf 32408720081) (lf 32408720081))) (node (node (lf 79507) (lf 17480968371258) (lf 79507) (lf 79507)) (node (lf 8740697655) (lf 15421642156078) (lf 8740697655) (lf 8740697655)) (node (lf 8811378329097370) (lf 6909074462504968) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 66975467) (lf 8388197859500080) (lf 66975467) (lf 66975467))) (node (node (lf 6587436581) (lf 12527360039960) (lf 6587436581) (lf 6587436581)) (node (lf 54366919) (lf 14593515618362) (lf 54366919) (lf 54366919)) (node (lf 62245541) (lf 6626913899537428) (lf 62245541) (lf 62245541)) (node (lf 217375) (lf 8319481066606660) (lf 217375) (lf 217375)))) (node (node (node (lf 10231303) (lf 203119) (lf 10231303) (lf 10231303)) (node (lf 29647407) (lf 17475986545694) (lf 29647407) (lf 29647407)) (node (lf 13040393805) (lf 14527762571272) (lf 13040393805) (lf 13040393805)) (node (lf 34288819947) (lf 9020278000614436) (lf 34288819947) (lf 34288819947))) (node (node (lf 75283) (lf 22591334440) (lf 75283) (lf 75283)) (node (lf 7664855593) (lf 7894103744345128) (lf 7664855593) (lf 7664855593)) (node (lf 108231) (lf 16246166313022) (lf 108231) (lf 108231)) (node (lf 32303731) (lf 8316453919946794) (lf 32303731) (lf 32303731))) (node (node (lf 16530959) (lf 51181632) (lf 16530959) (lf 16530959)) (node (lf 8470158879) (lf 27400372276) (lf 8470158879) (lf 8470158879)) (node (lf 48671) (lf 8319473013542920) (lf 48671) (lf 48671)) (node (lf 17347436095) (lf 17616110383154) (lf 17347436095) (lf 17347436095))) (node (node (lf 7663276553) (lf 14588952209432) (lf 7663276553) (lf 7663276553)) (node (lf 28104298181) (lf 14595394670656) (lf 28104298181) (lf 28104298181)) (node (lf 8671741968485542) (lf 9020138414176276) (lf 8671741968485542) (lf 8671741968485542)) (lf 216367))) (node (node (node (lf 27017941639) (lf 199555) (lf 27017941639) (lf 27017941639)) (node (lf 91699) (lf 7471615056047134) (lf 91699) (lf 91699)) (node (lf 29663817) (lf 15348108648484) (lf 29663817) (lf 29663817)) (node (lf 15195757137) (lf 6626366559638566) (lf 15195757137) (lf 15195757137))) (node (node (lf 55913093) (lf 51181614) (lf 55913093) (lf 55913093)) (node (lf 25685227187) (lf 8459665042096168) (lf 25685227187) (lf 25685227187)) (node (lf 59093717) (lf 7329637663262728) (lf 59093717) (lf 59093717)) (node (lf 32946899156) (lf 8319477576945706) (lf 32946899156) (lf 32946899156))) (node (node (lf 49689) (lf 16522790363232) (lf 49689) (lf 49689)) (node (lf 17071665) (lf 30097326132) (lf 17071665) (lf 17071665)) (node (lf 118501) (lf 7331287736023054) (lf 118501) (lf 118501)) (node (lf 131713) (lf 17617452562488) (lf 131713) (lf 131713))) (node (node (lf 8174891678910600) (lf 8457051554477080) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8177645701662856) (lf 15421642156096) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61196969) (lf 6626366291203108) (lf 61196969) (lf 61196969)) (lf 220481)))) (node (node (node (node (lf 75403) (lf 221519) (lf 75403) (lf 75403)) (node (lf 20623908688932) (lf 8950869717981208) (lf 20623908688932) (lf 20623908688932)) (node (lf 62233291) (lf 7895482965728332) (lf 62233291) (lf 62233291)) (node (lf 121453) (lf 6626916047021092) (lf 121453) (lf 121453))) (node (node (lf 105099) (lf 13424765463576) (lf 105099) (lf 105099)) (node (lf 15717393941) (lf 7895339352758302) (lf 15717393941) (lf 15717393941)) (node (lf 108227) (lf 14527771484202) (lf 108227) (lf 108227)) (node (lf 6633810031209914416) (lf 8597928361883686) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 5047131659050690568) (lf 24470388790) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8740173365) (lf 27669332014) (lf 8740173365) (lf 8740173365)) (node (lf 113355) (lf 6908249828777992) (lf 113355) (lf 113355)) (node (lf 17625267687640) (lf 8316454725253168) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 7394316839) (lf 10878110940184) (lf 7394316839) (lf 7394316839)) (node (lf 30791799493) (lf 8458429970553910) (lf 30791799493) (lf 30791799493)) (node (lf 27576869) (lf 11702189970452) (lf 27576869) (lf 27576869)) (node (lf 220075) (lf 8389848737566780) (lf 220075) (lf 220075)))) (node (node (node (lf 51712645) (lf 220075) (lf 51712645) (lf 51712645)) (node (lf 14914706983) (lf 7259546749259806) (lf 14914706983) (lf 14914706983)) (node (lf 28105870991) (lf 15421649502292) (lf 28105870991) (lf 28105870991)) (node (lf 15195756079) (lf 6909078220601380) (lf 15195756079) (lf 15195756079))) (node (node (lf 14177456166022) (lf 13425303909406) (lf 14177456166022) (lf 14177456166022)) (node (lf 15986880039) (lf 14041341778984) (lf 15986880039) (lf 15986880039)) (node (lf 61017) (lf 16247773255728) (lf 61017) (lf 61017)) (node (lf 32408707761) (lf 12254898578474) (lf 32408707761) (lf 32408707761))) (node (node (lf 41760395) (lf 27691621440) (lf 41760395) (lf 41760395)) (node (lf 8740695599) (lf 32244817966) (lf 8740695599) (lf 8740695599)) (node (lf 24422989) (lf 8386818101245960) (lf 24422989) (lf 24422989)) (node (lf 17488499299514) (lf 9023165829271600) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 7663276583) (lf 14039194295320) (lf 7663276583) (lf 7663276583)) (node (lf 54365831) (lf 17479744651322) (lf 54365831) (lf 54365831)) (node (lf 8601235784829092) (lf 8597238751192084) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 199973) (lf 8389851421921360) (lf 199973) (lf 199973)))) (node (node (node (lf 52236935) (lf 213361) (lf 52236935) (lf 52236935)) (node (lf 29655601) (lf 14039999604766) (lf 29655601) (lf 29655601)) (node (lf 15187877449) (lf 15346492262414) (lf 15187877449) (lf 15187877449)) (node (lf 34288819919) (lf 8177090014781476) (lf 34288819919) (lf 34288819919))) (node (node (lf 7400970914441363) (lf 15415754145832) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664849433) (lf 15415736565800) (lf 7664849433) (lf 7664849433)) (node (lf 126687) (lf 17623919951980) (lf 126687) (lf 126687)) (node (lf 65923827) (lf 7331428933073962) (lf 65923827) (lf 65923827))) (node (node (lf 25677344399) (lf 14595952257100) (lf 25677344399) (lf 25677344399)) (node (lf 25684700831) (lf 32241647668) (lf 25684700831) (lf 25684700831)) (node (lf 114335) (lf 6625951021549582) (lf 114335) (lf 114335)) (node (lf 6886012573489609790) (lf 8597929972496434) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 23800925861) (lf 17475181242392) (lf 23800925861) (lf 23800925861)) (node (lf 31327621829) (lf 17481623703616) (lf 31327621829) (lf 31327621829)) (node (lf 12674084653025320) (lf 9023986704902164) (lf 12674084653025320) (lf 12674084653025320)) (lf 210231))) (node (node (node (lf 27022144137) (lf 213919) (lf 27022144137) (lf 27022144137)) (node (lf 5516420955310679586) (lf 8949358694788126) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253883085) (lf 15352403632164) (lf 30253883085) (lf 30253883085)) (node (lf 15195755057) (lf 6626778876502054) (lf 15195755057) (lf 15195755057))) (node (node (lf 14433815) (lf 42762292) (lf 14433815) (lf 14433815)) (node (lf 25416263339) (lf 8953345766645800) (lf 25416263339) (lf 25416263339)) (node (lf 59093705) (lf 6203875186985992) (lf 59093705) (lf 59093705)) (node (lf 126707) (lf 9023439901874218) (lf 126707) (lf 126707))) (node (node (lf 20003) (lf 17484863044704) (lf 20003) (lf 20003)) (node (lf 33849917) (lf 12806267106358) (lf 33849917) (lf 33849917)) (node (lf 117411) (lf 9020137608869902) (lf 117411) (lf 117411)) (node (lf 17347437153) (lf 17623895038008) (lf 17347437153) (lf 17347437153))) (node (node (lf 15490603) (lf 14039194304536) (lf 15490603) (lf 15490603)) (node (lf 54368971) (lf 16522768597056) (lf 54368971) (lf 54368971)) (node (lf 61182633) (lf 8315216164049956) (lf 61182633) (lf 61182633)) (lf 204101))))) (node (node (node (node (node (lf 9735) (lf 214345) (lf 9735) (lf 9735)) (node (lf 16105366963338) (lf 20433633304) (lf 16105366963338) (lf 16105366963338)) (node (lf 8247326714725514) (lf 34124396608) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29152811) (lf 12116654317604) (lf 29152811) (lf 29152811))) (node (node (lf 13766483841668) (lf 210303) (lf 13766483841668) (lf 13766483841668)) (node (lf 16655124874386) (lf 13765120655390) (lf 16655124874386) (lf 16655124874386)) (node (lf 30253882057) (lf 17622159654948) (lf 30253882057) (lf 30253882057)) (node (lf 15195230801) (lf 8597241167111206) (lf 15195230801) (lf 15195230801))) (node (node (lf 48050839) (lf 27700010036) (lf 48050839) (lf 48050839)) (node (lf 25684698779) (lf 32532526) (lf 25684698779) (lf 25684698779)) (node (lf 111257) (lf 9018624975064072) (lf 111257) (lf 111257)) (node (lf 64874167) (lf 9019454977500208) (lf 64874167) (lf 64874167))) (node (node (lf 87715) (lf 5921852599843864) (lf 87715) (lf 87715)) (node (lf 101059) (lf 14043220836406) (lf 101059) (lf 101059)) (node (lf 124651) (lf 11289873106964) (lf 124651) (lf 124651)) (node (lf 17346904641) (lf 9020281221839932) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 6836920372497540) (lf 217429) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8468586023) (lf 7895888303269912) (lf 8468586023) (lf 8468586023)) (node (lf 62233285) (lf 8459669873934412) (lf 62233285) (lf 62233285)) (node (lf 32823885) (lf 8597240898675748) (lf 32823885) (lf 32823885))) (node (node (lf 12336655) (lf 15415080173592) (lf 12336655) (lf 12336655)) (node (lf 15718443557) (lf 8951007962242078) (lf 15718443557) (lf 15718443557)) (node (lf 6128983214411523140) (lf 16795916888106) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32409246417) (lf 6274935689863210) (lf 32409246417) (lf 32409246417))) (node (node (lf 14863981684872) (lf 17479217511478) (lf 14863981684872) (lf 14863981684872)) (node (lf 32799291) (lf 34124365870) (lf 32799291) (lf 32799291)) (node (lf 114331) (lf 7330599735944200) (lf 114331) (lf 114331)) (node (lf 34423820504) (lf 9020279611227184) (lf 34423820504) (lf 34423820504))) (node (node (lf 31052354215) (lf 11565289984024) (lf 31052354215) (lf 31052354215)) (node (lf 8036082504795268) (lf 8952248134058038) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 9018901463585812) (lf 26511909) (lf 26511909)) (node (lf 218385) (lf 9023579756747836) (lf 218385) (lf 218385)))) (node (node (node (lf 51718789) (lf 199017) (lf 51718789) (lf 51718789)) (node (lf 17064495) (lf 12528165346334) (lf 17064495) (lf 17064495)) (node (lf 8389164252632262) (lf 17484844955744) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17074802255) (lf 8597928093448228) (lf 17074802255) (lf 17074802255))) (node (node (lf 41487) (lf 15415081746462) (lf 41487) (lf 41487)) (node (lf 25683650215) (lf 17477328722984) (lf 25683650215) (lf 25683650215)) (node (lf 60951) (lf 16246165788732) (lf 60951) (lf 60951)) (node (lf 9023792654438608) (lf 16240641863722) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 49624725) (lf 30089969699) (lf 49624725) (lf 49624725)) (node (lf 17062723103) (lf 16517131430964) (lf 17062723103) (lf 17062723103)) (node (lf 115421) (lf 8387367857063944) (lf 115421) (lf 115421)) (node (lf 6849983639570143324) (lf 9023990462998576) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 14103629321) (lf 17475181239320) (lf 14103629321) (lf 14103629321)) (node (lf 14114132549) (lf 7895892866672698) (lf 14114132549) (lf 14114132549)) (node (lf 64869095) (lf 16237689073684) (lf 64869095) (lf 64869095)) (node (lf 200999) (lf 9023994757965904) (lf 200999) (lf 200999)))) (node (node (node (lf 52252295) (lf 212339) (lf 52252295) (lf 52252295)) (node (lf 29655601) (lf 21238933534) (lf 29655601) (lf 29655601)) (node (lf 15187876425) (lf 14522665423892) (lf 15187876425) (lf 15187876425)) (node (lf 16524813913294) (lf 8389845516341284) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 9716666117399556) (lf 26894700590) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 10981448363298840) (lf 7895065817026600) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 8670640303869078) (lf 8595175556261896) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 125557) (lf 8176266186360874) (lf 125557) (lf 125557))) (node (node (lf 7824008685366414) (lf 15420862808142) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34141467830) (lf 14595931543604) (lf 34141467830) (lf 34141467830)) (node (lf 9022690991124688) (lf 8315213211259918) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34291441343) (lf 13081949796408) (lf 34291441343) (lf 34291441343))) (node (node (lf 31317118601) (lf 8456776676568088) (lf 31317118601) (lf 31317118601)) (node (lf 31327621769) (lf 27412961344) (lf 31327621769) (lf 31327621769)) (node (lf 63296231) (lf 6696460157996068) (lf 63296231) (lf 63296231)) (lf 205113)))) (node (node (node (node (lf 75397) (lf 216397) (lf 75397) (lf 75397)) (node (lf 16012837) (lf 13764328984600) (lf 16012837) (lf 16012837)) (node (lf 5984586550283113540) (lf 7895482428857416) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248619) (lf 7330466055086116) (lf 62248619) (lf 62248619))) (node (node (lf 87691) (lf 217471) (lf 87691) (lf 87691)) (node (lf 7664330261) (lf 15414394388510) (lf 7664330261) (lf 7664330261)) (node (lf 15421268400328) (lf 15348110221354) (lf 15421268400328) (lf 15421268400328)) (node (lf 15195218481) (lf 17614499770406) (lf 15195218481) (lf 15195218481))) (node (node (lf 48053911) (lf 30115938356) (lf 48053911) (lf 48053911)) (node (lf 25145726619) (lf 15417615608878) (lf 25145726619) (lf 25145726619)) (node (lf 63059) (lf 7330049980126216) (lf 63059) (lf 63059)) (node (lf 67497717) (lf 16241447170096) (lf 67497717) (lf 67497717))) (node (node (lf 5263726380768838660) (lf 10878095211544) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 11428729413) (lf 16517131436086) (lf 11428729413) (lf 11428729413)) (node (lf 124579) (lf 8314801699702804) (lf 124579) (lf 124579)) (node (lf 67494625) (lf 8387374836385852) (lf 67494625) (lf 67494625)))) (node (node (node (lf 18092549) (lf 212315) (lf 18092549) (lf 18092549)) (node (lf 8468059687) (lf 15413596438552) (lf 8468059687) (lf 8468059687)) (node (lf 14919441935) (lf 17482160601164) (lf 14919441935) (lf 14919441935)) (node (lf 32274502884) (lf 14315683868708) (lf 32274502884) (lf 32274502884))) (node (node (lf 27824823947) (lf 26212366360) (lf 27824823947) (lf 27824823947)) (node (lf 15719492117) (lf 8459663699918878) (lf 15719492117) (lf 15719492117)) (node (lf 32940337861) (lf 15349722413104) (lf 32940337861) (lf 32940337861)) (node (lf 34557255345) (lf 6908254392180778) (lf 34557255345) (lf 34557255345))) (node (node (lf 8140299) (lf 15418170064954) (lf 8140299) (lf 8140299)) (node (lf 32799285) (lf 15420568410158) (lf 32799285) (lf 32799285)) (node (lf 128715) (lf 15961199505416) (lf 128715) (lf 128715)) (node (lf 33355379) (lf 9020691928090672) (lf 33355379) (lf 33355379))) (node (node (lf 8104935117636742) (lf 7470652178059288) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 20746823) (lf 13768878751802) (lf 20746823) (lf 20746823)) (node (lf 61196965) (lf 8315626333429780) (lf 61196965) (lf 61196965)) (node (lf 214297) (lf 9023442586228798) (lf 214297) (lf 214297)))) (node (node (node (lf 6033927) (lf 207209) (lf 6033927) (lf 6033927)) (node (lf 15179472425) (lf 14589757512734) (lf 15179472425) (lf 15179472425)) (node (lf 8389164117101710) (lf 14525078206472) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6597710796861000750) (lf 8316590553594916) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 21258761) (lf 26213939230) (lf 21258761) (lf 21258761)) (node (lf 16930540702870) (lf 7893828866436136) (lf 16930540702870) (lf 16930540702870)) (node (lf 111303) (lf 17620555333692) (lf 111303) (lf 111303)) (node (lf 9023792653377712) (lf 6909079025907754) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 113341) (lf 32255041600) (lf 113341) (lf 113341)) (node (lf 8471207455) (lf 15418152481844) (lf 8471207455) (lf 8471207455)) (node (lf 49759) (lf 8388192490790920) (lf 49759) (lf 49759)) (node (lf 6849877879488034876) (lf 16241715605554) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 7661177353) (lf 13764315342872) (lf 7661177353) (lf 7661177353)) (node (lf 14114132489) (lf 16517671477306) (lf 14114132489) (lf 14114132489)) (node (lf 62770855) (lf 7331288541329428) (lf 62770855) (lf 62770855)) (node (lf 210223) (lf 9023586199198828) (lf 210223) (lf 210223)))) (node (node (node (lf 19157513) (lf 205173) (lf 19157513) (lf 19157513)) (node (lf 123057) (lf 7049402587835422) (lf 123057) (lf 123057)) (node (lf 29663821) (lf 14522669618212) (lf 29663821) (lf 29663821)) (node (lf 123505) (lf 9023439096567844) (lf 123505) (lf 123505))) (node (node (lf 40184453) (lf 30115938350) (lf 40184453) (lf 40184453)) (node (lf 5660817894048293930) (lf 8458428091505704) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 25473609) (lf 6625950216243208) (lf 25473609) (lf 25473609)) (node (lf 13097123361892404) (lf 8317828309491754) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 49695) (lf 15421659725908) (lf 49695) (lf 49695)) (node (lf 17071677) (lf 15421642156084) (lf 17071677) (lf 17071677)) (node (lf 52837) (lf 9019312975142926) (lf 52837) (lf 52837)) (node (lf 9024756338244798) (lf 16243057784888) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 31319216777) (lf 7190414149841944) (lf 31319216777) (lf 31319216777)) (node (lf 8177095005538440) (lf 16520352668736) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 63296229) (lf 6204153822991396) (lf 63296229) (lf 63296229)) (lf 209815)))) (node (node (node (node (lf 75399) (lf 215375) (lf 75399) (lf 75399)) (node (lf 28598821) (lf 7895338547451928) (lf 28598821) (lf 28598821)) (node (lf 54893259) (lf 8952250549977160) (lf 54893259) (lf 54893259)) (node (lf 65918635) (lf 8597103459721252) (lf 65918635) (lf 65918635))) (node (node (lf 53288587) (lf 13421544225816) (lf 53288587) (lf 53288587)) (node (lf 15719492147) (lf 7895064474849310) (lf 15719492147) (lf 15719492147)) (node (lf 43603) (lf 15349720840234) (lf 43603) (lf 43603)) (node (lf 17343750705) (lf 8175715893671974) (lf 17343750705) (lf 17343750705))) (node (node (lf 14955029) (lf 51181620) (lf 14955029) (lf 14955029)) (node (lf 8809037429298330) (lf 17479744648238) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 6237280849675981850) (lf 9018899852973064) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 67496665) (lf 6909079831214128) (lf 67496665) (lf 67496665))) (node (node (lf 15690632610948) (lf 7469964983286808) (lf 15690632610948) (lf 15690632610948)) (node (lf 5840189336935760900) (lf 8458017653690422) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28627557) (lf 6203876797598740) (lf 28627557) (lf 28627557)) (node (lf 205711) (lf 8388199470112828) (lf 205711) (lf 205711)))) (node (node (node (lf 70277) (lf 213345) (lf 70277) (lf 70277)) (node (lf 14914706987) (lf 17475181279256) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853485730830) (lf 8952251355283534) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32274499788) (lf 16789594468388) (lf 32274499788) (lf 32274499788))) (node (node (lf 27686409350) (lf 26213902366) (lf 27686409350) (lf 27686409350)) (node (lf 7664854567) (lf 8953344424468510) (lf 7664854567) (lf 7664854567)) (node (lf 8600134121530516) (lf 15971284734000) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32408720049) (lf 8385998030921770) (lf 32408720049) (lf 32408720049))) (node (node (lf 79499) (lf 26886312000) (lf 79499) (lf 79499)) (node (lf 8740697647) (lf 16522768597038) (lf 8740697647) (lf 8740697647)) (node (lf 25475669) (lf 7331286930716680) (lf 25475669) (lf 25475669)) (node (lf 66975419) (lf 9021516561817648) (lf 66975419) (lf 66975419))) (node (node (lf 7661178405) (lf 12802238995480) (lf 7661178405) (lf 7661178405)) (node (lf 60658375) (lf 15418152484922) (lf 60658375) (lf 60658375)) (node (lf 64342725) (lf 6697282644239380) (lf 64342725) (lf 64342725)) (node (lf 218399) (lf 9023443391535172) (lf 218399) (lf 218399)))) (node (node (node (lf 37556871) (lf 205711) (lf 37556871) (lf 37556871)) (node (lf 17064489) (lf 12528165349406) (lf 17064489) (lf 17064489)) (node (lf 15187877453) (lf 14311929716744) (lf 15187877453) (lf 15187877453)) (node (lf 32409245391) (lf 7331840444631076) (lf 32409245391) (lf 32409245391))) (node (node (lf 13380115) (lf 12529536101416) (lf 13380115) (lf 13380115)) (node (lf 7664855577) (lf 14041341788200) (lf 7664855577) (lf 7664855577)) (node (lf 126675) (lf 17622168043588) (lf 126675) (lf 126675)) (node (lf 30729779) (lf 8386822664648746) (lf 30729779) (lf 30729779))) (node (node (lf 5155429569463331854) (lf 34134096960) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062194735) (lf 27669332020) (lf 17062194735) (lf 17062194735)) (node (lf 115423) (lf 9023435338471432) (lf 115423) (lf 115423)) (node (lf 6886012574028586078) (lf 6697973865543730) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14107828777) (lf 15413589075992) (lf 14107828777) (lf 14107828777)) (node (lf 27030030985) (lf 15420031537216) (lf 27030030985) (lf 27030030985)) (node (lf 119401) (lf 8386957150813204) (lf 119401) (lf 119401)) (lf 220463))) (node (node (node (lf 27022135943) (lf 201607) (lf 27022135943) (lf 27022135943)) (node (lf 7933291059) (lf 7893827524258846) (lf 7933291059) (lf 7933291059)) (node (lf 29672017) (lf 14523743364132) (lf 29672017) (lf 29672017)) (node (lf 15195757105) (lf 8596691411293222) (lf 15195757105) (lf 15195757105))) (node (node (lf 14588969297028) (lf 34142485550) (lf 14588969297028) (lf 14588969297028)) (node (lf 25685227179) (lf 15415743922216) (lf 25685227179) (lf 25685227179)) (node (lf 56994505) (lf 8174062599686152) (lf 56994505) (lf 56994505)) (node (lf 126583) (lf 9023165023965226) (lf 126583) (lf 126583))) (node (node (lf 25461273) (lf 30107564128) (lf 25461273) (lf 25461273)) (node (lf 17070649) (lf 17484844941364) (lf 17070649) (lf 17070649)) (node (lf 120549) (lf 8175712672446478) (lf 120549) (lf 120549)) (node (lf 17347443313) (lf 16243326221368) (lf 17347443313) (lf 17347443313))) (node (node (lf 15965644998792) (lf 12802256303128) (lf 15965644998792) (lf 15965644998792)) (node (lf 104011) (lf 16521157978176) (lf 104011) (lf 104011)) (node (lf 63296201) (lf 6696735035905060) (lf 63296201) (lf 63296201)) (lf 222127)))) (node (node (node (node (lf 83595) (lf 206161) (lf 83595) (lf 83595)) (node (lf 6589011495) (lf 7895475986406424) (lf 6589011495) (lf 6589011495)) (node (lf 54893253) (lf 7895895282591820) (lf 54893253) (lf 54893253)) (node (lf 16806894157) (lf 6697284791723044) (lf 16806894157) (lf 16806894157))) (node (node (lf 105093) (lf 13425302336536) (lf 105093) (lf 105093)) (node (lf 8202250789) (lf 14040012199966) (lf 8202250789) (lf 8202250789)) (node (lf 124627) (lf 15971283161130) (lf 124627) (lf 124627)) (node (lf 6633810031208865840) (lf 9020140830095398) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 20574972553) (lf 26220199990) (lf 20574972553) (lf 20574972553)) (node (lf 17070651) (lf 28476211246) (lf 17070651) (lf 17070651)) (node (lf 128733) (lf 7330462296989704) (lf 128733) (lf 128733)) (node (lf 34424350952) (lf 8386823469955120) (lf 34424350952) (lf 34424350952))) (node (node (lf 5298136284355380230) (lf 8947708622027800) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 28641168005) (lf 7895892329801782) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 6626364143719444) (lf 28625477) (lf 28625477)) (node (lf 206089) (lf 9023167439884348) (lf 206089) (lf 206089)))) (node (node (node (lf 76421) (lf 221537) (lf 76421) (lf 76421)) (node (lf 14910508559) (lf 7892865451577374) (lf 14910508559) (lf 14910508559)) (node (lf 32132931215) (lf 8952252160589908) (lf 32132931215) (lf 32132931215)) (node (lf 17075330639) (lf 7331290688813092) (lf 17075330639) (lf 17075330639))) (node (node (lf 7689) (lf 21918941214) (lf 7689) (lf 7689)) (node (lf 5586648824694721558) (lf 14178781256744) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 45591) (lf 17622163324978) (lf 45591) (lf 45591)) (node (lf 34557252305) (lf 6626916852327466) (lf 34557252305) (lf 34557252305))) (node (node (lf 49102491) (lf 27669333568) (lf 49102491) (lf 49102491)) (node (lf 8740695583) (lf 17486992433198) (lf 8740695583) (lf 8740695583)) (node (lf 32815701) (lf 9020136803563528) (lf 32815701) (lf 32815701)) (node (lf 17346914925) (lf 8390122004863024) (lf 17346914925) (lf 17346914925))) (node (node (lf 6587436553) (lf 14176633773080) (lf 6587436553) (lf 6587436553)) (node (lf 60657287) (lf 7895068232945722) (lf 60657287) (lf 60657287)) (node (lf 29151847) (lf 9019451219403796) (lf 29151847) (lf 29151847)) (node (lf 204069) (lf 9023170124238928) (lf 204069) (lf 204069)))) (node (node (node (lf 39657095) (lf 215409) (lf 39657095) (lf 39657095)) (node (lf 57905) (lf 14177439082526) (lf 57905) (lf 57905)) (node (lf 21274185) (lf 14522663851022) (lf 21274185) (lf 21274185)) (node (lf 34288293583) (lf 8317827504185380) (lf 34288293583) (lf 34288293583))) (node (node (lf 76309) (lf 25007256622) (lf 76309) (lf 76309)) (node (lf 8739121705) (lf 16515252387880) (lf 8739121705) (lf 8739121705)) (node (lf 114327) (lf 6624438387743752) (lf 114327) (lf 114327)) (node (lf 64349875) (lf 8316591358901290) (lf 64349875) (lf 64349875))) (node (node (lf 15277104901262) (lf 14595960645708) (lf 15277104901262) (lf 15277104901262)) (node (lf 34275686071) (lf 32538676) (lf 34275686071) (lf 34275686071)) (node (lf 115297) (lf 8314800894396430) (lf 115297) (lf 115297)) (node (lf 6885977045520137278) (lf 9020142440708146) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 22726658697) (lf 12527362665496) (lf 22726658697) (lf 22726658697)) (node (lf 28104297097) (lf 14183613110336) (lf 28104297097) (lf 28104297097)) (node (lf 6489131342348980264) (lf 5992772710976548) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 214327))) (node (node (node (lf 11565309168772) (lf 215421) (lf 11565309168772) (lf 11565309168772)) (node (lf 5516420680164066322) (lf 12803045880862) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32401366733) (lf 16246159497252) (lf 32401366733) (lf 32401366733)) (node (lf 17343766097) (lf 8174891259944998) (lf 17343766097) (lf 17343766097))) (node (node (lf 14429703) (lf 51150900) (lf 14429703) (lf 14429703)) (node (lf 33738290867) (lf 17477328762920) (lf 33738290867) (lf 33738290867)) (node (lf 115417) (lf 11425701448712) (lf 115417) (lf 115417)) (node (lf 130807) (lf 8601364872617002) (lf 130807) (lf 130807))) (node (node (lf 22051) (lf 32255047792) (lf 22051) (lf 22051)) (node (lf 17068593) (lf 7894105623393334) (lf 17068593) (lf 17068593)) (node (lf 120551) (lf 8386956345506830) (lf 120551) (lf 120551)) (node (lf 17347437121) (lf 17624968783928) (lf 17347437121) (lf 17347437121))) (node (node (lf 5372024291182003210) (lf 14176633782296) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 61709003) (lf 30097326144) (lf 61709003) (lf 61709003)) (node (lf 8460291869348008) (lf 8385584908751908) (lf 8460291869348008) (lf 8460291869348008)) (lf 206149))))) (node (node (node (node (node (lf 4650039322884967428) (lf 218441) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 12867109) (lf 17475181248536) (lf 12867109) (lf 12867109)) (node (lf 105037) (lf 7473132521691208) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 6626778608066596) (lf 62773995) (lf 62773995))) (node (node (lf 11279883) (lf 211867) (lf 11279883) (lf 11279883)) (node (lf 8527424342803602) (lf 14039999610910) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32401365705) (lf 14522670142502) (lf 32401365705) (lf 32401365705)) (node (lf 15195230769) (lf 9019453635322918) (lf 15195230769) (lf 15195230769))) (node (node (lf 41758355) (lf 28496930868) (lf 41758355) (lf 41758355)) (node (lf 33738815155) (lf 34124359726) (lf 33738815155) (lf 33738815155)) (node (lf 47691) (lf 6204150064894984) (lf 47691) (lf 47691)) (node (lf 66973415) (lf 12942899703856) (lf 66973415) (lf 66973415))) (node (node (lf 91811) (lf 10878092065816) (lf 91811) (lf 91811)) (node (lf 102083) (lf 14180660314166) (lf 102083) (lf 102083)) (node (lf 120515) (lf 6625951826855956) (lf 120515) (lf 120515)) (node (lf 17343758913) (lf 7331843665856572) (lf 17343758913) (lf 17343758913)))) (node (node (node (lf 68101) (lf 218453) (lf 68101) (lf 68101)) (node (lf 6589009423) (lf 8458838260885528) (lf 6589009423) (lf 6589009423)) (node (lf 62241485) (lf 15420575760460) (lf 62241485) (lf 62241485)) (node (lf 32408721101) (lf 9019453366887460) (lf 32408721101) (lf 32408721101))) (node (node (lf 20725263) (lf 15419375140888) (lf 20725263) (lf 20725263)) (node (lf 15718443541) (lf 7895889108576286) (lf 15718443541) (lf 15718443541)) (node (lf 6128138514200037396) (lf 17620550615082) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409246385) (lf 12117459623978) (lf 32409246385) (lf 32409246385))) (node (node (lf 29031214216) (lf 17480967322678) (lf 29031214216) (lf 29031214216)) (node (lf 17070645) (lf 15420031537198) (lf 17070645) (lf 17070645)) (node (lf 108235) (lf 8597237140579336) (lf 108235) (lf 108235)) (node (lf 128635) (lf 7331842055243824) (lf 128635) (lf 128635))) (node (node (lf 12529537205382) (lf 7048439709847576) (lf 12529537205382) (lf 12529537205382)) (node (lf 8036632260609156) (lf 16517134606390) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 6274932737073172) (lf 62247653) (lf 62247653)) (node (lf 220433) (lf 9023992073611324) (lf 220433) (lf 220433)))) (node (node (node (lf 51726981) (lf 201065) (lf 51726981) (lf 51726981)) (node (lf 25135) (lf 12803044301854) (lf 25135) (lf 25135)) (node (lf 7825252091006094) (lf 17486992439408) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 14925209135) (lf 9020140561659940) (lf 14925209135) (lf 14925209135))) (node (node (lf 21258767) (lf 15419376713758) (lf 21258767) (lf 21258767)) (node (lf 25683644055) (lf 22565382184) (lf 25683644055) (lf 25683644055)) (node (lf 6165082517612825622) (lf 16247776401468) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 9023792654438576) (lf 16790399774762) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 96923) (lf 30107549760) (lf 96923) (lf 96923)) (node (lf 8471211567) (lf 24460160052) (lf 8471211567) (lf 8471211567)) (node (lf 58043085) (lf 9020686559381512) (lf 58043085) (lf 58043085)) (node (lf 6849983639570143292) (lf 12943168139314) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 7663276581) (lf 12527360043032) (lf 7663276581) (lf 7663276581)) (node (lf 10890807817) (lf 8459667458015290) (lf 10890807817) (lf 10890807817)) (node (lf 61198023) (lf 16787446984724) (lf 61198023) (lf 61198023)) (node (lf 208167) (lf 8390129521055848) (lf 208167) (lf 208167)))) (node (node (node (lf 70153) (lf 214387) (lf 70153) (lf 70153)) (node (lf 90792) (lf 17475986548766) (lf 90792) (lf 90792)) (node (lf 21273161) (lf 15352399437844) (lf 21273161) (lf 21273161)) (node (lf 17487022118094) (lf 9023164218658852) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 9716666118187524) (lf 27431573550) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 95803) (lf 7473128226723880) (lf 95803) (lf 95803)) (node (lf 25473621) (lf 5851894024521736) (lf 25473621) (lf 25473621)) (node (lf 16807945813) (lf 8317003675764778) (lf 16807945813) (lf 16807945813))) (node (node (lf 15897) (lf 27700033614) (lf 15897) (lf 15897)) (node (lf 17480431529118) (lf 27412961332) (lf 17480431529118) (lf 17480431529118)) (node (lf 15491736383696) (lf 6626775655276558) (lf 15491736383696) (lf 15491736383696)) (node (lf 34290392767) (lf 13494268229688) (lf 34290392767) (lf 34290392767))) (node (node (lf 23800924809) (lf 12527378394136) (lf 23800924809) (lf 23800924809)) (node (lf 31329718921) (lf 17482160576576) (lf 31329718921) (lf 31329718921)) (node (lf 32407670473) (lf 6907566392101924) (lf 32407670473) (lf 32407670473)) (lf 210235)))) (node (node (node (node (lf 83589) (lf 218445) (lf 83589) (lf 83589)) (node (lf 28595749) (lf 8950594840072216) (lf 28595749) (lf 28595749)) (node (lf 11688643994620996) (lf 7895894745720904) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 65920747) (lf 8174890991509540) (lf 65920747) (lf 65920747))) (node (node (lf 104075) (lf 219519) (lf 104075) (lf 104075)) (node (lf 15718443571) (lf 16513910210590) (lf 15718443571) (lf 15718443571)) (node (lf 16520780028104) (lf 14523744937002) (lf 16520780028104) (lf 16520780028104)) (node (lf 17343763025) (lf 6697972254930982) (lf 17343763025) (lf 17343763025))) (node (node (lf 48049799) (lf 32255041588) (lf 48049799) (lf 48049799)) (node (lf 6697975103968410) (lf 16517131430958) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 42523) (lf 8174474916549640) (lf 42523) (lf 42523)) (node (lf 64875241) (lf 16791205081136) (lf 64875241) (lf 64875241))) (node (node (lf 22591915140) (lf 7047752515075096) (lf 22591915140) (lf 22591915140)) (node (lf 11428727301) (lf 24460165174) (lf 11428727301) (lf 11428727301)) (node (lf 100003) (lf 8596276678510612) (lf 100003) (lf 100003)) (node (lf 34560663776) (lf 9020693538703420) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 9710085) (lf 218459) (lf 9710085) (lf 9710085)) (node (lf 6319525391) (lf 8952244107526168) (lf 6319525391) (lf 6319525391)) (node (lf 6020685853485732934) (lf 7895895551027278) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16524545476812) (lf 15964957601828) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 27824823943) (lf 17476664491032) (lf 27824823943) (lf 27824823943)) (node (lf 15717386773) (lf 15414401744926) (lf 15717386773) (lf 15717386773)) (node (lf 32939281045) (lf 14526162438192) (lf 32939281045) (lf 32939281045)) (node (lf 32409232049) (lf 7330466860392490) (lf 32409232049) (lf 32409232049))) (node (node (lf 15482395) (lf 15419384053818) (lf 15482395) (lf 15482395)) (node (lf 96954) (lf 15420836846638) (lf 96954) (lf 96954)) (node (lf 104091) (lf 16236078460936) (lf 104091) (lf 104091)) (node (lf 33355323) (lf 8177091625394224) (lf 33355323) (lf 33355323))) (node (node (lf 15829951136902) (lf 7892864646271000) (lf 15829951136902) (lf 15829951136902)) (node (lf 27041351) (lf 14043757707322) (lf 27041351) (lf 27041351)) (node (lf 64346853) (lf 9019313780449300) (lf 64346853) (lf 64346853)) (node (lf 213279) (lf 8317831799152708) (lf 213279) (lf 213279)))) (node (node (node (lf 10228231) (lf 209257) (lf 10228231) (lf 10228231)) (node (lf 17064495) (lf 15414394379294) (lf 17064495) (lf 17064495)) (node (lf 107089) (lf 15349711927304) (lf 107089) (lf 107089)) (node (lf 6597218146260130862) (lf 8386959298296868) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 41521) (lf 17476666063902) (lf 41521) (lf 41521)) (node (lf 8668436843023510) (lf 8456778824051752) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126681) (lf 17617452580412) (lf 126681) (lf 126681)) (node (lf 9023792384942256) (lf 7331291494119466) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 29577262228) (lf 32263430208) (lf 29577262228) (lf 29577262228)) (node (lf 17062196783) (lf 24997033012) (lf 17062196783) (lf 17062196783)) (node (lf 48719) (lf 8599298724896776) (lf 48719) (lf 48719)) (node (lf 6849983638762731580) (lf 16379155083314) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 14107824677) (lf 14039194298392) (lf 14107824677) (lf 14107824677)) (node (lf 5911824443228325896) (lf 14045636759616) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64868007) (lf 8316450967156756) (lf 64868007) (lf 64868007)) (lf 213295))) (node (node (node (lf 4758337233296296964) (lf 203659) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 63005352) (lf 7190140077239326) (lf 63005352) (lf 63005352)) (node (lf 15192072777) (lf 15347303339044) (lf 15192072777) (lf 15192072777)) (node (lf 15195757161) (lf 9023988852385828) (lf 15195757161) (lf 15195757161))) (node (node (lf 55915157) (lf 32263430190) (lf 55915157) (lf 55915157)) (node (lf 5660817894048293914) (lf 8951009304419368) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 25473561) (lf 6696318960945160) (lf 25473561) (lf 25473561)) (node (lf 64349909) (lf 8388197054193706) (lf 64349909) (lf 64349909))) (node (node (lf 25461279) (lf 15421668114516) (lf 25461279) (lf 25461279)) (node (lf 17331158589) (lf 28486707252) (lf 17331158589) (lf 17331158589)) (node (lf 58983) (lf 6697969033705486) (lf 58983) (lf 58983)) (node (lf 9024755801373886) (lf 16380497262648) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 12117354301576) (lf 7260782894543896) (lf 12117354301576) (lf 12117354301576)) (node (lf 8177644761352328) (lf 27681397824) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407669449) (lf 6274522567693348) (lf 32407669449) (lf 32407669449)) (lf 211265)))) (node (node (node (node (lf 83591) (lf 216399) (lf 83591) (lf 83591)) (node (lf 28604977) (lf 8458288505067544) (lf 28604977) (lf 28604977)) (node (lf 31863445189) (lf 17481623730248) (lf 31863445189) (lf 31863445189)) (node (lf 61707947) (lf 9019315927932964) (lf 61707947) (lf 61707947))) (node (node (lf 44906123) (lf 26212326424) (lf 44906123) (lf 44906123)) (node (lf 7126927893) (lf 8950595645378590) (lf 7126927893) (lf 7126927893)) (node (lf 58963) (lf 14525355555882) (lf 58963) (lf 58963)) (node (lf 6633810031209926736) (lf 8316453383075878) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 7656974857) (lf 34134096948) (lf 7656974857) (lf 7656974857)) (node (lf 8809174868251802) (lf 26862452782) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114397) (lf 12112896221192) (lf 114397) (lf 114397)) (node (lf 64344793) (lf 7331292299425840) (lf 64344793) (lf 64344793))) (node (node (lf 30644978820) (lf 7892177451498520) (lf 30644978820) (lf 30644978820)) (node (lf 28642218693) (lf 7895342573983798) (lf 28642218693) (lf 28642218693)) (node (lf 30724709) (lf 6204151675507732) (lf 30724709) (lf 30724709)) (node (lf 206083) (lf 9021518172430396) (lf 206083) (lf 206083)))) (node (node (node (lf 39129733) (lf 217441) (lf 39129733) (lf 39129733)) (node (lf 14910510607) (lf 11566090571806) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853350202382) (lf 17482429036622) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122479) (lf 17614231334948) (lf 122479) (lf 122479))) (node (node (lf 27690344074) (lf 12528863702046) (lf 27690344074) (lf 27690344074)) (node (lf 8470687271) (lf 17475986585630) (lf 8470687271) (lf 8470687271)) (node (lf 8600133718083732) (lf 15972895346736) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557254353) (lf 8597104265027626) (lf 34557254353) (lf 34557254353))) (node (node (lf 95899) (lf 27423184960) (lf 95899) (lf 95899)) (node (lf 8740697631) (lf 30097326126) (lf 8740697631) (lf 8740697631)) (node (lf 25475661) (lf 8175711867140104) (lf 25475661) (lf 25475661)) (node (lf 65922747) (lf 8319478382252080) (lf 65922747) (lf 65922747))) (node (node (lf 5513169417) (lf 20417895448) (lf 5513169417) (lf 5513169417)) (node (lf 52792967) (lf 16517668307002) (lf 52792967) (lf 52792967)) (node (lf 64342693) (lf 7330601346556948) (lf 64342693) (lf 64342693)) (node (lf 220447) (lf 9023580830489668) (lf 220447) (lf 220447)))) (node (node (node (lf 39654023) (lf 209263) (lf 39654023) (lf 39654023)) (node (lf 25129) (lf 21223204894) (lf 25129) (lf 25129)) (node (lf 21274189) (lf 16246152157192) (lf 21274189) (lf 21274189)) (node (lf 34288819943) (lf 8176265381054500) (lf 34288819943) (lf 34288819943))) (node (node (lf 39660179) (lf 22591340584) (lf 39660179) (lf 39660179)) (node (lf 8739122729) (lf 14178781265960) (lf 8739122729) (lf 8739122729)) (node (lf 108183) (lf 17623383081064) (lf 108183) (lf 108183)) (node (lf 6669628066400871474) (lf 8597928898754602) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 21381328527) (lf 34142485568) (lf 21381328527) (lf 21381328527)) (node (lf 17062194719) (lf 28476211252) (lf 17062194719) (lf 17062194719)) (node (lf 114383) (lf 9023572777425928) (lf 114383) (lf 114383)) (node (lf 6886012574028577854) (lf 8316454993688626) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 14105727497) (lf 16513104898072) (lf 14105727497) (lf 14105727497)) (node (lf 28104298121) (lf 16519547359296) (lf 28104298121) (lf 28104298121)) (node (lf 15194165801) (lf 9021512803721236) (lf 15194165801) (lf 15194165801)) (lf 197939))) (node (node (node (lf 22722974341) (lf 211325) (lf 22722974341) (lf 22722974341)) (node (lf 15450533427) (lf 8456777481874462) (lf 15450533427) (lf 15450533427)) (node (lf 6056785156821784648) (lf 14525085546532) (lf 6056785156821784648) (lf 6056785156821784648)) (node (lf 17343766121) (lf 6274935152992294) (lf 17343766121) (lf 17343766121))) (node (node (lf 77335) (lf 24470383668) (lf 77335) (lf 77335)) (node (lf 25685227163) (lf 8952246255009832) (lf 25685227163) (lf 25685227163)) (node (lf 111317) (lf 8314800089090056) (lf 111317) (lf 111317)) (node (lf 33353331) (lf 8390121199556650) (lf 33353331) (lf 33353331))) (node (node (lf 49729) (lf 30115952736) (lf 49729) (lf 49729)) (node (lf 17331157561) (lf 32244817972) (lf 17331157561) (lf 17331157561)) (node (lf 124645) (lf 8316450161850382) (lf 124645) (lf 124645)) (node (lf 17347443297) (lf 17620136927288) (lf 17347443297) (lf 17347443297))) (node (node (lf 15966585309320) (lf 8949632767390744) (lf 15966585309320) (lf 15966585309320)) (node (lf 20748875) (lf 28486707264) (lf 20748875) (lf 20748875)) (node (lf 63296169) (lf 7330053738222628) (lf 63296169) (lf 63296169)) (lf 198981)))) (node (node (node (node (lf 99979) (lf 211285) (lf 99979) (lf 99979)) (node (lf 8468586027) (lf 8458425944022040) (lf 8468586027) (lf 8468586027)) (node (lf 58041037) (lf 8458845240207436) (lf 58041037) (lf 58041037)) (node (lf 32825965) (lf 7330603494040612) (lf 32825965) (lf 32825965))) (node (node (lf 53548164) (lf 21917368344) (lf 53548164) (lf 53548164)) (node (lf 8202250773) (lf 8950870523287582) (lf 8202250773) (lf 8202250773)) (node (lf 108179) (lf 16246161070122) (lf 108179) (lf 108179)) (node (lf 6633810030940430384) (lf 8316590822030374) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 20574709896) (lf 14182432414774) (lf 20574709896) (lf 20574709896)) (node (lf 16794286651) (lf 30089969710) (lf 16794286651) (lf 16794286651)) (node (lf 113307) (lf 8174887233413128) (lf 113307) (lf 113307)) (node (lf 34424350936) (lf 8597929704060976) (lf 34424350936) (lf 34424350936))) (node (node (lf 5299825684777029154) (lf 11565285265432) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 30791801541) (lf 8458842287417398) (lf 30791801541) (lf 30791801541)) (node (lf 28625445) (lf 6696732888421396) (lf 28625445) (lf 28625445)) (node (lf 208137) (lf 8390123615475772) (lf 208137) (lf 208137)))) (node (node (node (lf 84613) (lf 197987) (lf 84613) (lf 84613)) (node (lf 5442533085787212814) (lf 8455815409192990) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 27836386959) (lf 17483234342996) (lf 27836386959) (lf 27836386959)) (node (lf 17075330607) (lf 8175715625236516) (lf 17075330607) (lf 17075330607))) (node (node (lf 12852745) (lf 26213908510) (lf 12852745) (lf 12852745)) (node (lf 5588619561984091174) (lf 15415736556584) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 42567) (lf 28369254456) (lf 42567) (lf 42567)) (node (lf 34557252273) (lf 8315766725174314) (lf 34557252273) (lf 34557252273))) (node (node (lf 49100435) (lf 27700010048) (lf 49100435) (lf 49100435)) (node (lf 17062723127) (lf 34124396590) (lf 17062723127) (lf 17062723127)) (node (lf 32815693) (lf 7331424369671176) (lf 32815693) (lf 32815693)) (node (lf 17346914877) (lf 8601228238968880) (lf 17346914877) (lf 17346914877))) (node (node (lf 14105727527) (lf 15413589072920) (lf 14105727527) (lf 14105727527)) (node (lf 8106588688450694) (lf 7473130642643002) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 12939141607444) (lf 27577895) (lf 27577895)) (node (lf 207141) (lf 8390126299830352) (lf 207141) (lf 207141)))) (node (node (node (lf 43851399) (lf 216433) (lf 43851399) (lf 43851399)) (node (lf 17064489) (lf 14589757515806) (lf 17064489) (lf 17064489)) (node (lf 25469519) (lf 14523469160462) (lf 25469519) (lf 25469519)) (node (lf 34288291535) (lf 8388196248887332) (lf 34288291535) (lf 34288291535))) (node (node (lf 11422413333) (lf 42762286) (lf 11422413333) (lf 11422413333)) (node (lf 8739121689) (lf 22581116968) (lf 8739121689) (lf 8739121689)) (node (lf 126663) (lf 5991532002289672) (lf 126663) (lf 126663)) (node (lf 64874163) (lf 8598066337709098) (lf 64874163) (lf 64874163))) (node (node (lf 15281266963606) (lf 15420585984076) (lf 15281266963606) (lf 15281266963606)) (node (lf 34275686047) (lf 34124365876) (lf 34275686047) (lf 34275686047)) (node (lf 33866321) (lf 6626088460504078) (lf 33866321) (lf 33866321)) (node (lf 34560931567) (lf 8316592432643122) (lf 34560931567) (lf 34560931567))) (node (node (lf 31317118629) (lf 7190139271932952) (lf 31317118629) (lf 31317118629)) (node (lf 29178038921) (lf 14595931543616) (lf 29178038921) (lf 29178038921)) (node (lf 12673603213496360) (lf 6203878945082404) (lf 12673603213496360) (lf 12673603213496360)) (lf 220471))) (node (node (node (lf 13764332424324) (lf 217469) (lf 13764332424324) (lf 13764332424324)) (node (lf 12806297306258) (lf 7894102402167838) (lf 12806297306258) (lf 12806297306258)) (node (lf 30253883081) (lf 16247770109988) (lf 30253883081) (lf 30253883081)) (node (lf 17343766065) (lf 8315628749348902) (lf 17343766065) (lf 17343766065))) (node (node (lf 40185491) (lf 26886311988) (lf 40185491) (lf 40185491)) (node (lf 25416259227) (lf 24441808942) (lf 25416259227) (lf 25416259227)) (node (lf 59093657) (lf 6626087655197704) (lf 59093657) (lf 59093657)) (node (lf 126695) (lf 12255703884848) (lf 126695) (lf 126695))) (node (node (lf 26147) (lf 32263436400) (lf 26147) (lf 26147)) (node (lf 33849913) (lf 8457055581008950) (lf 33849913) (lf 33849913)) (node (lf 124647) (lf 5992633124538388) (lf 124647) (lf 124647)) (node (lf 17347428929) (lf 8316593774820412) (lf 17347428929) (lf 17347428929))) (node (node (lf 25009407114) (lf 14588952215576) (lf 25009407114) (lf 25009407114)) (node (lf 53843595) (lf 17484844941376) (lf 53843595) (lf 53843595)) (node (lf 120427) (lf 8596691142857764) (lf 120427) (lf 120427)) (lf 209221))))) (node (node (node (node (node (lf 69253) (lf 211277) (lf 69253) (lf 69253)) (node (lf 16015915) (lf 7261744967225368) (lf 16015915) (lf 16015915)) (node (lf 14649955909) (lf 7895344989902920) (lf 14649955909) (lf 14649955909)) (node (lf 65919723) (lf 6697147352768548) (lf 65919723) (lf 65919723))) (node (node (lf 73355) (lf 213375) (lf 73355) (lf 73355)) (node (lf 8202250803) (lf 14177439088670) (lf 8202250803) (lf 8202250803)) (node (lf 32405562061) (lf 15349719791654) (lf 32405562061) (lf 32405562061)) (node (lf 17343765073) (lf 12941557526566) (lf 17343765073) (lf 17343765073))) (node (node (lf 48049811) (lf 30089963555) (lf 48049811) (lf 48049811)) (node (lf 25684694683) (lf 12806265531438) (lf 25684694683) (lf 25684694683)) (node (lf 63069) (lf 6626362533106696) (lf 63069) (lf 63069)) (node (lf 66973367) (lf 13080339181616) (lf 66973367) (lf 66973367))) (node (node (lf 84517) (lf 6414433812757528) (lf 84517) (lf 84517)) (node (lf 104131) (lf 14592978747446) (lf 104131) (lf 104131)) (node (lf 120483) (lf 6696320571557908) (lf 120483) (lf 120483)) (node (lf 67501809) (lf 8176268602279996) (lf 67501809) (lf 67501809)))) (node (node (node (lf 5509637) (lf 213335) (lf 5509637) (lf 5509637)) (node (lf 14911036967) (lf 8951419473799192) (lf 14911036967) (lf 14911036967)) (node (lf 8318658068976836) (lf 8952251086848076) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408718029) (lf 12941289091108) (lf 32408718029) (lf 32408718029))) (node (node (lf 20733455) (lf 16514591809560) (lf 20733455) (lf 20733455)) (node (lf 8201194005) (lf 8458839066191902) (lf 8201194005) (lf 8201194005)) (node (lf 6128983214411523092) (lf 28366106672) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409244337) (lf 6626779413372970) (lf 32409244337) (lf 32409244337))) (node (node (lf 29031213192) (lf 25007259706) (lf 29031213192) (lf 29031213192)) (node (lf 16794286645) (lf 17481623703598) (lf 16794286645) (lf 16794286645)) (node (lf 128723) (lf 12937530994696) (lf 128723) (lf 128723)) (node (lf 33356411) (lf 8176266991667248) (lf 33356411) (lf 33356411))) (node (node (lf 15829951401634) (lf 7189177199251480) (lf 15829951401634) (lf 15829951401634)) (node (lf 8036632797480068) (lf 8953347645694006) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 12114506833940) (lf 64344805) (lf 64344805)) (node (lf 199957) (lf 8387375104821310) (lf 199957) (lf 199957)))) (node (node (node (lf 69127) (lf 202089) (lf 69127) (lf 69127)) (node (lf 8737021481) (lf 21223201822) (lf 8737021481) (lf 8737021481)) (node (lf 8389164252632206) (lf 14522662278152) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17074789935) (lf 7331428127767588) (lf 17074789935) (lf 17074789935))) (node (node (lf 25097) (lf 16518888349726) (lf 25097) (lf 25097)) (node (lf 16930540709014) (lf 15415736559656) (lf 16930540709014) (lf 16930540709014)) (node (lf 111315) (lf 16383604743228) (lf 111315) (lf 111315)) (node (lf 8495820645179568) (lf 17615036641322) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 96917) (lf 30089971264) (lf 96917) (lf 96917)) (node (lf 8471211551) (lf 24981304372) (lf 8471211551) (lf 8471211551)) (node (lf 113365) (lf 8177086256685064) (lf 113365) (lf 113365)) (node (lf 6849983639570135100) (lf 13080607617074) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 6587435529) (lf 12802238998552) (lf 6587435529) (lf 6587435529)) (node (lf 14116229701) (lf 15418159841338) (lf 14116229701) (lf 14116229701)) (node (lf 61197991) (lf 17612083851284) (lf 61197991) (lf 61197991)) (node (lf 199979) (lf 9023448223373416) (lf 199979) (lf 199979)))) (node (node (node (lf 10760713) (lf 199029) (lf 10760713) (lf 10760713)) (node (lf 63005352) (lf 6556821374921758) (lf 63005352) (lf 63005352)) (node (lf 15192072781) (lf 17620544847892) (lf 15192072781) (lf 15192072781)) (node (lf 17487022116046) (lf 8390120394250276) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 40184467) (lf 28505319470) (lf 40184467) (lf 40184467)) (node (lf 8471737899) (lf 7895340694935592) (lf 8471737899) (lf 8471737899)) (node (lf 23374409) (lf 5992631513925640) (lf 23374409) (lf 23374409)) (node (lf 16807930421) (lf 9020691122784298) (lf 16807930421) (lf 16807930421))) (node (node (lf 25443865) (lf 17482438736974) (lf 25443865) (lf 25443865)) (node (lf 34141467806) (lf 15420836846644) (lf 34141467806) (lf 34141467806)) (node (lf 17622443342040) (lf 7330463102296078) (lf 17622443342040) (lf 17622443342040)) (node (lf 9024756340350174) (lf 14318905096248) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 31319216805) (lf 8949357889481752) (lf 31319216805) (lf 31319216805)) (node (lf 8177645701663940) (lf 14596199980096) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61198025) (lf 7329778860313636) (lf 61198025) (lf 61198025)) (lf 212283)))) (node (node (node (node (lf 99973) (lf 210255) (lf 99973) (lf 99973)) (node (lf 28604971) (lf 7262019845134360) (lf 28604971) (lf 28604971)) (node (lf 11688645606021706) (lf 8459669337063496) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 62772939) (lf 8315628480913444) (lf 62772939) (lf 62772939))) (node (node (lf 40705675) (lf 221567) (lf 40705675) (lf 40705675)) (node (lf 8201201189) (lf 21238939678) (lf 8201201189) (lf 8201201189)) (node (lf 16522794081484) (lf 28364533802) (lf 16522794081484) (lf 16522794081484)) (node (lf 17343762993) (lf 6909078489036838) (lf 17343762993) (lf 17343762993))) (node (node (lf 78361) (lf 32263430196) (lf 78361) (lf 78361)) (node (lf 8809175004832938) (lf 24981304366) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 63051) (lf 8315212405953544) (lf 63051) (lf 63051)) (node (lf 67497705) (lf 17615841947696) (lf 67497705) (lf 67497705))) (node (node (lf 30645766818) (lf 7188490004479000) (lf 30645766818) (lf 30645766818)) (node (lf 5840188786643076100) (lf 17479207780406) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8530729332999330) (lf 9018489146722324) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 199555) (lf 8177093236006972) (lf 199555) (lf 199555)))) (node (node (node (lf 18098693) (lf 207763) (lf 18098693) (lf 18098693)) (node (lf 14910510631) (lf 16513108074520) (lf 14910510631) (lf 14910510631)) (node (lf 6020121941324106766) (lf 8459670142369870) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32274502860) (lf 16239836557348) (lf 32274502860) (lf 32274502860))) (node (node (lf 21243958406) (lf 17480959458328) (lf 21243958406) (lf 21243958406)) (node (lf 5552520258781471764) (lf 8952244912832542) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 8600134121530564) (lf 14527773057072) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557254377) (lf 8174891796815914) (lf 34557254377) (lf 34557254377))) (node (node (lf 81563) (lf 17479754382394) (lf 81563) (lf 81563)) (node (lf 97855) (lf 27681397806) (lf 97855) (lf 97855)) (node (lf 128667) (lf 16785836371976) (lf 128667) (lf 128667)) (node (lf 66975475) (lf 8317829114798128) (lf 66975475) (lf 66975475))) (node (node (lf 86569) (lf 11565305712664) (lf 86569) (lf 86569)) (node (lf 20745735) (lf 14181197185082) (lf 20745735) (lf 20745735)) (node (lf 62245573) (lf 12251945788436) (lf 62245573) (lf 62245573)) (node (lf 215327) (lf 9021519246172228) (lf 215327) (lf 215327)))) (node (node (node (lf 18616839) (lf 197999) (lf 18616839) (lf 18616839)) (node (lf 15183667759) (lf 16513910201374) (lf 15183667759) (lf 15183667759)) (node (lf 10892384841) (lf 14311926571016) (lf 10892384841) (lf 10892384841)) (node (lf 6597710727469374510) (lf 8598065532402724) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 18702447680520) (lf 17480961031198) (lf 18702447680520) (lf 18702447680520)) (node (lf 8739122741) (lf 12804388058152) (lf 8739122741) (lf 8739122741)) (node (lf 111255) (lf 17622165946428) (lf 111255) (lf 111255)) (node (lf 124531) (lf 8175716430542890) (lf 124531) (lf 124531))) (node (node (lf 81439) (lf 42793024) (lf 81439) (lf 81439)) (node (lf 17062196767) (lf 26862452788) (lf 17062196767) (lf 17062196767)) (node (lf 65119) (lf 9021511193108488) (lf 65119) (lf 65119)) (node (lf 130687) (lf 16791473516594) (lf 130687) (lf 130687))) (node (node (lf 14103628297) (lf 14176633776152) (lf 14103628297) (lf 14103628297)) (node (lf 5912387943877872648) (lf 14183076237376) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 60657319) (lf 8597925945964564) (lf 60657319) (lf 60657319)) (lf 215343))) (node (node (node (lf 22722974343) (lf 215971) (lf 22722974343) (lf 22722974343)) (node (lf 63005352) (lf 7260508821941278) (lf 63005352) (lf 63005352)) (node (lf 25469513) (lf 14523474927652) (lf 25469513) (lf 25469513)) (node (lf 17343766125) (lf 6204154091426854) (lf 17343766125) (lf 17343766125))) (node (node (lf 28628560517) (lf 42793006) (lf 28628560517) (lf 28628560517)) (node (lf 5660817894048289818) (lf 7895890450753576) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23368217) (lf 6907425195051016) (lf 23368217) (lf 23368217)) (node (lf 64342741) (lf 9021515756511274) (lf 64342741) (lf 64342741))) (node (node (lf 33305) (lf 16522781974624) (lf 33305) (lf 33305)) (node (lf 17071673) (lf 16522768597044) (lf 17071673) (lf 17071673)) (node (lf 6381115388755739682) (lf 6909075267811342) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 8989227831901374) (lf 16792815695928) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 15966585310372) (lf 7894101596861464) (lf 15966585310372) (lf 15966585310372)) (node (lf 8177645701663880) (lf 17482429013056) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61197001) (lf 11704337454116) (lf 61197001) (lf 61197001)) (lf 213313)))) (node (node (node (node (lf 99975) (lf 218447) (lf 99975) (lf 99975)) (node (lf 28604965) (lf 14039206893592) (lf 28604965) (lf 28604965)) (node (lf 53843653) (lf 7473270497516620) (lf 53843653) (lf 53843653)) (node (lf 8812479994762410) (lf 12254093272100) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 53302923) (lf 21917362200) (lf 53302923) (lf 53302923)) (node (lf 15717393957) (lf 7473126884546590) (lf 15717393957) (lf 15717393957)) (node (lf 109267) (lf 14526160865322) (lf 109267) (lf 109267)) (node (lf 6633810031209926704) (lf 8386822127777830) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 14955017) (lf 34142485556) (lf 14955017) (lf 14955017)) (node (lf 96829) (lf 27400372270) (lf 96829) (lf 96829)) (node (lf 113363) (lf 6626774849970184) (lf 113363) (lf 113363)) (node (lf 67490521) (lf 8175717235849264) (lf 67490521) (lf 67490521))) (node (node (lf 85543) (lf 8455127409114136) (lf 85543) (lf 85543)) (node (lf 30789702341) (lf 8458292531599414) (lf 30789702341) (lf 30789702341)) (node (lf 27576901) (lf 6274520420209684) (lf 27576901) (lf 27576901)) (node (lf 215971) (lf 8319479992864828) (lf 215971) (lf 215971)))) (node (node (node (lf 43324037) (lf 218465) (lf 43324037) (lf 43324037)) (node (lf 8468057615) (lf 11566095290398) (lf 8468057615) (lf 8468057615)) (node (lf 28105873039) (lf 8459670947676244) (lf 28105873039) (lf 28105873039)) (node (lf 15195756111) (lf 6697971986495524) (lf 15195756111) (lf 15195756111))) (node (node (lf 27690344070) (lf 13424767036446) (lf 27690344070) (lf 27690344070)) (node (lf 7664848407) (lf 22565379112) (lf 7664848407) (lf 7664848407)) (node (lf 45639) (lf 16246162642992) (lf 45639) (lf 45639)) (node (lf 34557254321) (lf 9019316733239338) (lf 34557254321) (lf 34557254321))) (node (node (lf 41760403) (lf 27431573568) (lf 41760403) (lf 41760403)) (node (lf 17062723131) (lf 17484844941358) (lf 17062723131) (lf 17062723131)) (node (lf 32817757) (lf 8316449356544008) (lf 32817757) (lf 32817757)) (node (lf 65918651) (lf 8389847126954032) (lf 65918651) (lf 65918651))) (node (node (lf 14103629349) (lf 13764315339800) (lf 14103629349) (lf 14103629349)) (node (lf 60661447) (lf 24997036090) (lf 60661447) (lf 60661447)) (node (lf 60132005) (lf 8315763772384276) (lf 60132005) (lf 60132005)) (node (lf 198949) (lf 8319482677219408) (lf 198949) (lf 198949)))) (node (node (node (lf 43848327) (lf 211313) (lf 43848327) (lf 43848327)) (node (lf 33329) (lf 13765120649246) (lf 33329) (lf 33329)) (node (lf 13040393801) (lf 17622152314888) (lf 13040393801) (lf 13040393801)) (node (lf 32409243343) (lf 8387371615160356) (lf 32409243343) (lf 32409243343))) (node (node (lf 47000211) (lf 13766486691880) (lf 47000211) (lf 47000211)) (node (lf 8739122713) (lf 14591099699240) (lf 8739122713) (lf 8739122713)) (node (lf 114375) (lf 17623916806252) (lf 114375) (lf 114375)) (node (lf 64875251) (lf 9020141366966314) (lf 64875251) (lf 64875251))) (node (node (lf 25677346447) (lf 15420049113160) (lf 25677346447) (lf 25677346447)) (node (lf 17062190623) (lf 30089969716) (lf 17062190623) (lf 17062190623)) (node (lf 130783) (lf 5992632319232014) (lf 130783) (lf 130783)) (node (lf 6886012574026480702) (lf 8386823738390578) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 14107824649) (lf 20433627160) (lf 14107824649) (lf 14107824649)) (node (lf 31325523593) (lf 26876088384) (lf 31325523593) (lf 31325523593)) (node (lf 12674084653025352) (lf 9023436949084180) (lf 12674084653025352) (lf 12674084653025352)) (lf 219445))) (node (node (node (lf 27017941637) (lf 212349) (lf 27017941637) (lf 27017941637)) (node (lf 5514450355327091730) (lf 12528183700510) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105874121) (lf 15349719267364) (lf 28105874121) (lf 28105874121)) (node (lf 15195755089) (lf 12116922753062) (lf 15195755089) (lf 15195755089))) (node (node (lf 14430743) (lf 26220194868) (lf 14430743) (lf 14430743)) (node (lf 33738816187) (lf 16515255558184) (lf 33738816187) (lf 33738816187)) (node (lf 56994457) (lf 8385168833792008) (lf 56994457) (lf 56994457)) (node (lf 33353271) (lf 8601227433662506) (lf 33353271) (lf 33353271))) (node (node (lf 18979) (lf 17484854656096) (lf 18979) (lf 18979)) (node (lf 17070641) (lf 34124396596) (lf 17070641) (lf 17070641)) (node (lf 117443) (lf 8386818906552334) (lf 117443) (lf 117443)) (node (lf 17347443265) (lf 16799258171448) (lf 17347443265) (lf 17347443265))) (node (node (lf 87595) (lf 13764315349016) (lf 87595) (lf 87595)) (node (lf 28089931) (lf 17483234322496) (lf 28089931) (lf 28089931)) (node (lf 32407655081) (lf 8174478674646052) (lf 32407655081) (lf 32407655081)) (lf 200005)))) (node (node (node (node (lf 83603) (lf 212309) (lf 83603) (lf 83603)) (node (lf 6589011471) (lf 14176645848088) (lf 6589011471) (lf 6589011471)) (node (lf 62235341) (lf 14595942033484) (lf 62235341) (lf 62235341)) (node (lf 29678157) (lf 8315765919867940) (lf 29678157) (lf 29678157))) (node (node (lf 73231) (lf 26212335640) (lf 73231) (lf 73231)) (node (lf 15719494197) (lf 7895476791712798) (lf 15719494197) (lf 15719494197)) (node (lf 109141) (lf 16247771682858) (lf 109141) (lf 109141)) (node (lf 32409246441) (lf 9020690585913382) (lf 32409246441) (lf 32409246441))) (node (node (lf 14863981684872) (lf 15417633194038) (lf 14863981684872) (lf 14863981684872)) (node (lf 16021045) (lf 32241647662) (lf 16021045) (lf 16021045)) (node (lf 114379) (lf 8315624722817032) (lf 114379) (lf 114379)) (node (lf 33081643224) (lf 9020142172272688) (lf 33081643224) (lf 33081643224))) (node (node (lf 5299825134215644166) (lf 11565286838296) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 28642216581) (lf 8459666921144374) (lf 28642216581) (lf 28642216581)) (node (lf 30722629) (lf 8315214016566292) (lf 30722629) (lf 30722629)) (node (lf 211217) (lf 8601229849581628) (lf 211217) (lf 211217)))) (node (node (node (lf 100997) (lf 200035) (lf 100997) (lf 100997)) (node (lf 5444222897855679502) (lf 8948396622106654) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32132404879) (lf 16522771751008) (lf 32132404879) (lf 32132404879)) (node (lf 15195741743) (lf 8316453114640420) (lf 15195741743) (lf 15195741743))) (node (node (lf 21241353) (lf 14182426123294) (lf 21241353) (lf 21241353)) (node (lf 5588619561984091158) (lf 16515252378664) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 60999) (lf 29985120312) (lf 60999) (lf 60999)) (node (lf 32407659185) (lf 9019454172193834) (lf 32407659185) (lf 32407659185))) (node (node (lf 49100427) (lf 28496930880) (lf 49100427) (lf 49100427)) (node (lf 8740691487) (lf 24444431412) (lf 8740691487) (lf 8740691487)) (node (lf 59095765) (lf 7331836686534664) (lf 59095765) (lf 59095765)) (node (lf 17346902589) (lf 9023440707180592) (lf 17346902589) (lf 17346902589))) (node (node (lf 7661178377) (lf 16513104895000) (lf 7661178377) (lf 7661178377)) (node (lf 102985) (lf 7895343110854714) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 13076581085204) (lf 29150759) (lf 29150759)) (node (lf 208165) (lf 9023445002147920) (lf 208165) (lf 208165)))) (node (node (node (lf 52240007) (lf 218023) (lf 52240007) (lf 52240007)) (node (lf 15183667753) (lf 15414394382366) (lf 15183667753) (lf 15183667753)) (node (lf 29663823) (lf 16247764342798) (lf 29663823) (lf 29663823)) (node (lf 8953355324476622) (lf 9021514951204900) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 9714463336047620) (lf 17596462) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 7664325145) (lf 17477328732200) (lf 7664325145) (lf 7664325145)) (node (lf 102039) (lf 7328538151626760) (lf 102039) (lf 102039)) (node (lf 65922739) (lf 9020278805920810) (lf 65922739) (lf 65922739))) (node (node (lf 15281266963598) (lf 15420594372684) (lf 15281266963598) (lf 15281266963598)) (node (lf 34275683999) (lf 15420031537204) (lf 34275683999) (lf 34275683999)) (node (lf 6345578553394901072) (lf 6204150870201358) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34560931519) (lf 9023440975616050) (lf 34560931519) (lf 34560931519))) (node (node (lf 23800925833) (lf 7260508016634904) (lf 23800925833) (lf 23800925833)) (node (lf 31325522569) (lf 15420568410176) (lf 31325522569) (lf 31325522569)) (node (lf 12674084653010984) (lf 11429459545124) (lf 12674084653010984) (lf 12674084653010984)) (lf 198969))) (node (node (node (lf 13766479907972) (lf 219517) (lf 13766479907972) (lf 13766479907972)) (node (lf 16655125669538) (lf 8457052359783454) (lf 16655125669538) (lf 16655125669538)) (node (lf 32401366729) (lf 16795915315236) (lf 32401366729) (lf 32401366729)) (node (lf 15195742769) (lf 8597103728156710) (lf 15195742769) (lf 15195742769))) (node (node (lf 41759383) (lf 27423184948) (lf 41759383) (lf 41759383)) (node (lf 33738290859) (lf 16803886) (lf 33738290859) (lf 33738290859)) (node (lf 111305) (lf 7329775102217224) (lf 111305) (lf 111305)) (node (lf 126647) (lf 6626917657633840) (lf 126647) (lf 126647))) (node (node (lf 84643) (lf 17487010528368) (lf 84643) (lf 84643)) (node (lf 5769115597764849712) (lf 8949636793922614) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 118467) (lf 6203739358644244) (lf 118467) (lf 118467)) (node (lf 17346912865) (lf 8386962519522364) (lf 17346912865) (lf 17346912865))) (node (node (lf 31451858058) (lf 15413589082136) (lf 31451858058) (lf 31451858058)) (node (lf 61710027) (lf 32244817984) (lf 61710027) (lf 61710027)) (node (lf 29153899) (lf 9018903611069476) (lf 29153899) (lf 29153899)) (lf 211273))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bba0463aaa05f43b90f2443605b07f824140bd02e43b605737d8aae2f18b1e3988ca23b3605308182413d9d0723d9604f4428fd9811ceee810ce4e3a3603f07f9fb1319caa6319601f27a8e397f6c9e62a389617e8c1168075a533999a473838ed12e7cdfa2e744071019a460179a526785f9f0c19f9d694c5126945f9f04584016a5cb8e6a55a7b2d68c6166fccea2ec412b04a8a61101c30a66f84067f64fc70c28fc566fd9be01799e218085e2685841669959bf69e805e67899be69984167e79a1566fda5201799e20a39fa208e99be1b785424e45f9f7e7830a01799e217c8116699842e6a4a01b30583fd7f8c9fe2715f9f7e79fdb1969a657e7c30a1015a9b2c18c556a5c0ba0d6440701784066785a8f081861d6a1ca0637d8e3d369c30a3695a7f2e383c237459ff02d89c513ec1ae0c284f9629ca7e25958a327f8bf238f589f0458139436c30a36d85013fdd05e3fd50d73688f6d434caea2c18c61433c8322128a61424c82e2984407105842e6859a920458405423c76a0114ff30c28af62c1835a00985093f1c02200c835a2be85093f0c9e62714b9f2e789c53eac0867f84e47043815d38dce362668e453e3d0da423427f3028c5509ec27e09e80453e0c0ba0ff8af60d64f5f3058c5513cc2f215984f13d3cb623154f2f04883fd3c9c2b2057405f0179a360718b626a484126858ae60bfa0413c8ccf22ec474f1c188461d34f1f4388fa93a0cb620c9c2fe0c94e7b1c1874d375cb822fd4dd302e83510c7c2fe0c74da706ba02d368d0e23e04bfb0bf8b6a01e8325070c1c23e04b931c280be2208b921de4bbb3038c1229841c33c790862ec405f0bf9a527e799be017854a07047e34398f8d017c05e1e3c3b20c643230ec82fe1e083222b88ae680f478300380120d48af60ff431b0bf807a0c641c36a68b6a070432b0bf8329017c05e6a685c72da81c70bf81c301e8329017d9fe0bf81c20179a8e0f38dd1017cda66918562694856a69e8782699805e3a08e7a6a49a9e35b84d5017da520e08b7a2ca9f9e66f81c62ee877e1718dd64338f1e3e0805d1e0c2fe806405f6948b2a7e799be0e08b7a0718bba1df85c637590d63c98ff22ec857215b856a37198a662787e23279a7e1c0805e1e387821c9898a4148f2e40991122fe8c3e6a44c9f1c1808a2db87452fed09e41e8cd62de8b2a0bc98a62d88c5a2fe8c0a3058ade6a59a166a18da233a8f5e3aa8c9e1fa885d1f8df9e66f880a1f89a7e1c0805e1c947e37e798a21c1808a2db874a2a289ea25945c724f894269f84cf1c1808a2db8749071cb2a7e799be0bf908a3c890d2375894213341c367f9f9e66f81c20d783ce6a38b2a2de81c624f894269f87060228b6e1d2877e2ee90923c98fc617141c767f82fe07184cf69f808a7f641c707083ce6a38b7a2ca835e0bc9f9e66f805e1338cd62ec90864228f1e3c88f823d387e200181c5133df9e66f805e1c4870207083ce6a38b7a2ca835e0bc84ce3c78f820ce85c63f08fc63c88f263fb90d24248722375a0462ec45c71719a51811e04630e9a91811cb623158c0a3059a85133c7022ca8fea42190ce1c98bb2375880a13341c37e799be694a02669f87022cf805e2508fbe6a38b7a0e0a04637581c23e08f1e3fa90861c98bb22028cd6133cc363179a91070da520e08b7a0bc99be1f880061338cd62ec908a3c88f4e7e881c1811c3822de90d23c8908a2ec8cd61334fbf0bf8dd32d5831d369c2f27e799be69481a6369856613d8faa3c790ce3efa02669f8b3e2508dd13efda5215982f23699f9e66f81a613d8faa3c78fbe0d785c77e885c57e7c2fe0209f9e6a48b620ca5f9f7e7a046685604b27b8249811c28e1079a657e7c2fe7e7a04304583fd80fc35200883fd80ec99e1656037279a0332a3896580bcdb6141602b0bf8319809c2fe0228b6e0c8602330a812e100601f30883fd806c5e213e84fe0058aea0ca4c6729f89e22b24c5f3178ae63194f5f0bd80a2116833d05bc98a3d790de414416b05a802205b60170268b7a0cf601304b8a61101cc161015a87804845e6a587866a160136858786684600f36084d9802c4c6126937d801caa624b89e227160032a989f63c58acd7ffcaa623c87f22225ffb09782b5224caaa2245ff7180850a2c184057fccc260ff5fef1899feb39b8e6a2c75fe709c80451f8cb7a0d047d71f889961f55fe31c1895a2d9874d7f7c2fe7f6cb6e0ca4c1f3078c1a2985fd728082457f4c26209980457f3ca020925fcb4198bc343c903d2efcbc22b58bbd40bd0f24194f333cc902d7f1caaa1d887f223b8889224c7622245fc33998ed57efc7f221359f367c9a2a0e09a39333cc221014ccb3338af6332461f2818249093c3fa0ff826a3098c2a298423b093899e08e461b1878a5e1865fbb2dd8c063265fb7082826e0b15fb309d82b97ebc9ba26680f21f65fab33b8ce27cb5fa709782b97e8d9be0899a51046c1120468a617e7cb0e2b980820ca5f9b06b8501) (ReplayFast.packedGroup 6 0x23fa1b187fca8627c8ac987ec2167fe61f72078a1e3a161f329d81ba373894d87bc9e6377873282e61eb38386be3b761e72fc8be21d161e302980f9877c6ba876ce663b4410702d8105875cc7a3ab61d31f6a1cf26e8e41872ca1e3a961c7046813942ac9e242a61c32c7a1bf1ff8ca622161bb40a886186dc06a03e487f019813a00880f9201cc1e21f880586cc76222261af04c804586ac0721d061a72d68e3d868cb5a315619f1fd8a61086c9f63c58ad1083c21a083619b7f28945405d0164116197219a0e63ab4f333cc90c1864c20a011618f3938ea9862c2b609d86c5861cc3634c61832d9874585fc7f2221614b27da10b2a18ac9833c20a06c60b73078cc5002c00a41660572d48745805c7ea2165ff737f83597f7cc7a1a98eb1442cbf21f550f337f8e3d439c7621f350e301a807225850df08690cb02c89c5431c73a82e50bf26e87cd42aca7e2b1420f0838045093c30609350a737ba109427cf0e815509b01e9fdd420c30a7fd5073155a1493f9c8fe8334f832aca0b52afc3063e047833038c5513dc38680544ef0c187810cdc2f20cd42fb0be84f50fdc2fa13b433f0bc833d0cec2f20ce42f70bd83f51c7c7021c747231c087211c9c7021c9485f2a6885d253c92625349472498945254c9262544a972a58abd3aaca9e3aa42a72a882a53abca9e3ab4ea72a78ea53adca9e3ad486b2a68869219ca9a219485b2a68859218ca9a21843170bb83153f4cfe63f44a2741c8a253d1d0723d1500b41c9009415d0e64154fef4398fed3dcd0e63dc501742f90153d0d0be3d04dab4378da9262d0de262507b43c9079414d0f2414501343c90113e4d0f23e44fcb4428fc93e5d10a3e54fd73f590a9417cfd64264ffb3f58ff940dd05e40d4f374178f353d4d0a63d44adf4388add41fd0e24274dab4328da941ed0c636a4adf41e8add416d0822b7505741f8add289d05a28950534158a25262d052262504f413898985ecb7a0d0c2f20d048db2a588d985dc6027e78b060fe8032141495f2798a8a2576173097a16f07f82b93acca9e3ac6127281a1257f6c92e7f65a970c09a953cbc3063cb4dd30c08dd17e8c3067e85ffb2ac9ff980bc30a80b5ff30c19ff17f0caae7f04ccf0c18ccd1d2c7061d241b324e81b10d5c3020d5435b0c083590fec3060fe4acb2a98ac92b1caa62b143530c083510d3c3020d3434b0c0834925ac92e25a496324b8961201c70e20147431c187411d1c7061d1488b2aa88892b4caa62b4477b1c28779100c30610043ff0c183fd223caaa22348872aa8885225caaa2254edf2ab8edd3b3caae3b34ed72ab8ed5678c05e67845070c28505142c30a14245030c2850113fc30a13f5f9b0c29f990b0cab20b042b72ac82b50aecab20ae4ed32ab8ed13b6caae3b6613727ca13569fc30269f60230c1a0217edcab27ed616b011a07607e823d2b3caa627d8acd0b1cab20b15fa72ac9fa5859ca360a6616300981e50afcab20af615b2aba159857c06603d615b08586be7e9615738fa1532708241853caaa1d889c5852c54a1569c4d84ec7ae27161372a9a13542dcaa627f8f1684e500742d9005851d0fe406d072406614341290fd84fc33274d613b2448ad184dca822418ac984cca8223c884d80fcaa680f612f81386fd441d10a2a791063aa612b3968a9e1a48dee3aa612737f8e41691cab21af9a453ffd01e3ff494b2498949848caa62b3479f1d5879d42dd0de42d4f2b37d8e39002c00a4178f29694caae69460cf1d8a0cd412d0724124f4b3f98f49407d10a407601b0c1a019842c6a6842611f82290ad370ce32370a055846c97625c8581257c92e25750bb42f90b9845c99e2708e39844c6ba2aba03d843cab280f5fb32ac9fb167cdcf60eb99f13e9cfe63e9610b0cc8581224c8fe2244fa342f8fa1841d0ee3f761031fc8a6183fc6423a360fb076820627b8241819cab28195a531ad9a5180dc92e80d4fcf43c8fcd83dc9261c5894583cce4e81f60ef01981393ecd10a3ec60832a3a08183ace023828b1d80cc92e80c4fe33f98fe1839d11640ad0be40a60e32ac86ba7ec60a72a786ae82948db27588da2af60df24d8a61836c11a01160732a989f681c58a724b98a53dacfe63da60d715f8fb74378fb53d5d0de3d560d337e8df22c7604f8139105833ccb222160cb3988e5e2c74dc324d8e5e37060c711a9e35830caae39986ba3b7496724b8965257c72a25760bf2d28c5582ec92e257506f41c906d82dc212041c76a2714103040800e04160572f5a05582cce5218e8e8d82bc4e67a960ab3288caa2c760a731e8ead828c10e029a075827ca06814609b2818241825ca860a64fbb3f98fb9811c64e811609327f8be6390608f418a08b4429105821ca9e37b867a3aa6083076829981fca9e37b86aa3aa607b37b867a818607707581ce01160732a18acd43bd0f243b50434108e8e43790f5157c4e6157503f40f90f2400606f281a05981ad0de41060671ac82167ec60632a78e4e)) (q (ReplayFast.packedGroup 6 0x2838e99926cc3a34c59270b494c9638c1228bc58db638a49a6498422636649b103a499638d9566388416645649700398fb0088139478e496478842210b9971478d8e210a98f91d3c07e2d7874d05ccaaa2ac800e0048171477d1de4788b1d0b3d7f654782ce50159b366c999e10b9905929c11680664a30c28306189593f64f9926106998964fc41610b993d13dc2f213d649f02b80f58dae36a2ec649b10298ed925d98a655842663b64839208315924c1160fe648f2e3834d922cbea3c664872d583d201b832591bc3c691b64833cd8f7991fc3d635f84dd622d88a3be987d91ecb8e0d56477905952191cc69e5bc646f2e3a46b02b8355919d6426018c8e5f664635fd82d6547565f31d965d917cb960d3645b02e8349915c6ae5dc645359d8eea3b99665913c14a58c644b1a186aa5845fbb2159fb9911cf063bb966d910d63a3ba9645643d8ee6558362643643f01a80fd90ec0ae0d4643702b834990cc0ae90bcb8e0d4642b31e8c7655d557f55f8c8e57550d7435a3f9909c9d65e864231a1867a19b94cd907c6aa1a494f5906c09a8fd64171a39771904cb960d4640f15a8339902cf0a3bd8f02621640702683418f8caaa2ac810e8f8640333ca3ff2dd8bb58fec0a211da3f541ec0ae011504f41e904d8fdcb7e0cf63f351b82d656c63ef04381618fac12233363e72ed905e3e263e302981618f7cb9637449872818e4115ec53a1509c8515dc57a26185758f6cc163cb5b5f8f69b5e1539c2d8f6c5221479b057a4cc8e3ab5c3b1d588ae21752b70b382da4fe52b34ad92b2011458b2708ece3b48b9616283596dadb6a6e09c5614a9e91700c5421459c016dae3da6da854270e63db14485166c45e977a585421459c3d7a5dc5e14a9e9532bccae1db88858f5c7be2d480721d2501727390158f4cb4a2d68e318f3c9d622b8a958f2c9d68f1ca6e2a5495f4fb895e4fc62cf396a2cd8f0d116446902a41b885a25b8a958efc1da258506b42e90698d5e3567679c7a1029e2d8d5e35610384226fb63577068416757631708880d9732dde61059cc97d5c36e0de9c09703dc0e7d59c9610a9c6d7d5c4221099ef9703dc0e790842e7885e8723c8ac5781e3160b8a355709de06787851a14585127a19b5a8cb9c296fedbfa73484127095dbf14b9bb1728ddbe791840a1049ca28dc9f5575ec3ca80a5d477519d7a780840a70f5d7b104841a7005d4775e9d461099bd98eee3ba8ef9c461529b018efc5461509b718eede9e6d7855a70b63b72d8831d89acb9689a63b329f89e284863af23488e650a63ab2fba3018e9ca6a2338a958e8c15a05580458e7c08202289618e6cafe2c28cc58e5ca8e82e639330e8c3e5b2638f279a3018e2ca1e21663872fb87dd8e0c9e61f7637f01d807e258637b19196e1884c62288486197f9cb4a0f842c38d482c20af82127f960eb83a8ed98ddca8e7e9a352097899e08482be258810e01f80458dcc07a8c6636f04381658dad05e3df63670978a920a66363295884d8d7c2760af635b26789be1f663570b593118d4c26e08282b98d3c52615f60cf09ba0cd8d2c25e0a6634721d891d8d0c7ea2186193084a1918cfc066878633b3948c363a4501729c87164054faf3118e91157cfae157633710284261089da18ccc4161069e31858c00e858632f020a08f2da83292e2ceb28238a952e1cb8a2e189c58caca66253632727289d227394118c8c4161089d6d8c7cdee441d1062a5631b2d883298c5d4fa0b293dd8c4c716252630f850a0418c2cdb67e6630701d81e53eecfba4474faf4128fad08cc0d208c455f190855d835cdee83591118c0c76223f87dd7f6c0f20819fcd1cdc7360789fd9441d10641862ff00480f98bec4a231e8d352afc1222af62f72fc89218bccc220ff62ef396869a3aa62eb04583fd8b9c8f622362e302ba15d8b7c03200581398b6c70e29862d732c88858b4cdce83f62cf1a6a1d58b2e0ca3b360ff394a0fd416d05a3fd871d8b1cbf239062c32a48a618afc9fa8aa62bb32e8cb62c762b72d787458acc27205582b58abcc76393a08a88c8eae04f865e0b0621b319a21a1ed82398aaca868485017251901620862a707ca0f237b898a4444fd31768fd24405ad70519ad58a8c20203f629f3998edd8a6c762221629708182498a4c0de080823d8a3c0de080a2518a2c07e1d06287281a15289d628301fa27f2d9874989ec7568056277281a2732fa8e4189bcbea38d626b02e8359899ca927f482997efc8f67ef62633c38df6390625f37d8ecd896cdee86362572f88b1d894ca060914b6f2db8e79893c1fe7fe624b2708249891c1fe09262432f987dd88fc156056a07588eca1e207616b080a16988dc7622476233822901e3938c763a9897e2194c5b3028c5988bc0ae0f7622b1af82b9889c92e298896201f882e871622340a91163ac621f07b85a608c621b258a21701f8745884cdbe7e6620f251a1423a1620b404882186ee1ba44562070569ff9880c10e04e61b3) (ReplayFast.packedGroup 6 0x83762d71fc88f68b560db26a820283666731db89c58f0ca6a8f0666f0768239892c99a892666b1ab9639380ce023b464a309aa4a1905e472905971d92ac0522ce8315583ca0a2164087021a4a919dc67658366673f58f89860c96286089655bfc6865bf53530dda4194ced33a0549351998c082941665f1d5889e1e6435702e8355996cb5e2d6a0b9995c69659166532bd8c55993ca76410664b2c38c5598ec65698e66471918e9197fca7697f59ff02f99fd990c0a601142f711a82f598fc8368a2458f1b3858d583c67e583473b1ce896993cd01243ba4f1243ca822438ac998ecc3a3a2660302e815d205c8169808e8589ec89e89e663709aa08198cc72a8ef6163858a1b598bc6325e3662b2688a61989c49e1bf662323c8ac9987c4b2926661b42e90f991cc6aa91c66071faa605985d66632c9659984c7165cd660f43882453ebca7a1948fad982c9f223e8ac5981c8aa21758a727898a5423c70a42365c3278a37e970481f2358c3e20766031c48dc693865ff06e904197ec40a72265f73938e525dc6013804824d945c7ea94565f31a186765d165ef12c848659944bf97b966612f957997bc48e12795e197ac68619f966d979c67e19d96151ddc7762e842670998a61978dede1539c656d7db5e7139e8a14a9b793f4cfd283f65df0d6876e2e58895937cb122c2870e93765db1c3880281d65d70f69a960fa64d72bf870a2c2870e93565d30038139973c8963548889972c10e65d654728080fd65dc0a6057590764198d214a99752dbc4b6951408b0228b6d39ccae62ba8e71971c1ae141434b0d2834e030c0c22e765c327898a6860a38996fc7b6438874596ec28229865b71089cd5208cc16100481b2068a0a2085a5b6709a59815c99a26785911ecc7b281565b309a8e6618865af21b8a614ddcb5e3048c514dbd36e940937596ace5241065a7266899e16365a31da80e61f6659f1faa59b052885d965c0a603d59c3089822e67065937a59b866c59b6f1449b6d963c992298658b2d68b5e25a5a5b6e18222696658719193dd8f0c7ea2288c8e8f08eb1960c76a1f7657f279a3a995ecc461958e89941cb6a0c960372a3a036941657776b9d6e1089bfd95cca8e298656f75e9c8995acaaa1d88fc188be22e0fa65670fc9dad80ec99a80e622f88b80f9958cc4620741ab0979fa60af810e06a62371f6a2361f5655f3939105955c0ae03f619b23087168668a9587dd0ee4048a7a311a1f5941cc9e25a64fb27ba505177c3f217756ff19d866a5bf6423908a4fa54061071bfa1063a24f3331fa5563cc8d31956c8d631fa5563cca185955cc7e8d065530038012057654f42b90b282290123aaa23b283a239952c1d20788045951c8d630f882234e90c340690c1950e3060a65ac77078daa7585ab76ba9ab61059ac594fc70a24c89c594ecc3e34c65378ef89ee860a50585ac99e85a5bfb6fea536109840a77b653779e841a75a41b307e81b194cc98e94bc9aa0906153266a151783c30a0c085911bdc9a624d850616446ef7899e3a2509b511b8c6e21b986f678f46e378786ee7b846df1b886e61b786f678846e31b89e0e1bb9ec51b8c6e21b59e0993ec66a93e650b2a389ee942652b0ba96d5949c0a6948c06603f651f0b482ea55254bf0b482ea52f651b4438fce17665172498a72414524b492924681d60e731d916f3aca0e68d0516b45a916e01165134649196011650f08080e208f650b8efa5062d9a37e1d16507076a031940c9f223e8ac98c4c2d24cc421329ca31106ac21206a804593ec66219b94f14cac2d20ba93298ceca7a8ce62333b9a231201ca32201641f19ea41d912c6ae9125fdf37b9fdd8ccc20a0ad457b152857936ac40a8cc492b24a8da992ccaae93e64af299a4b192acb6692a45d739385d58b8c3be8b85e872a09e85162c0c21625d7b01b9d7988ac21688a61f3274a1f13f9caae3f94dbb36e8b062be8cc636f8edd8e2c9e292b4ed731da38a3ab4e033828e02832a0aa3b54fc324b8fc1201c12620164ff09d82b593ec9321c28a0637d89c593dc63a8ce5eef7759e5e1039f21734dcd27bb853e1549c5d7bbded67cf854671f5cd37bb9cd214d9f3d410cdce410894d93cca7a87d64ef27aa3958efca8e8ef64eb443a4e743ba04184cc7061c3a131938c9e229fa0b9937ce722985f737db9e5a3399f71936e3ba6e285126c664d73308895934c3ca0c9639b8e6a25d183c60e29864cf9329d861099d49932c40a1069e158efc9ee8ef64c70978a61930c3ce3ef5c637188f0a3bf92a22c764bf27aa4bb2a389617b6c9ea2585eaf28189321c28dfe08189c57a6c9fe8b15c632c792923c092e9710cdfe3b6500731e90067109c621479ed9710c5121439c81401dc427a685367ab48b31069f9e760479f22c879e4018d3992dcf0e8974c5b3168c523038ecd92cc9ca2a56187235a185439c8fe43964af29f896192ac95a1d245d73bba085174c5d628885d1895cbd28954e9b12da4993a2ce8a))) (q (q (ReplayFast.packedGroup 6 0x533ca7a958467719da842533866652168431988672522683f08090c919dc66a19d683b2b8a6511a3d61e523868e584683708181fe1b0683320f8c5d836c1fa836682f36084d596bc2ae96b682b3c5a2bd7f8cbf637f9fe17eae82a7ea9f1e3369f21a0adf267cc8d067ce4daba0aa33636a9d4da0adc0a71f84126f86827353a7f109cc2720ad65e30e5837e6f05b7b3b9966941cdb7a41ca5e1a08c55270b45271499e9d7a2de8a146854670c5e8b713852e7a24ca7329a299a07ca068b1681b09a85fe80464ff07fa4fd86ecc8e053a1ba3a9681731d88be393a18642ba017407a08a805897e3a941ab01d81a9988ca8298868132b88b8ea03cde238f680b00ca541946c4e6946a1299ffc10e81d61d7393a1d53f3d10e444911e3f38fb63f885d29ff8575a01da46297a22921ac97e21a68032a1a0019ffc4361bf67fb8678b1d9fdc0c60d467f34278e5e92d4fd339484e61908fd19fbcf128af67eb27ea1099f9ca1a41867e3193a7df16786fd9f6c6b285c67d70859fa59f4c2020389fcd9f3df42722a7cb1069dad9f1cc4e2c767c32d28e359efce4e3b98ea59eec2160ae505b1c09059962ce661964edb37d8ed9259e58a25a896621189e688567b73b08cc99eccb8e37466bf9af97f25fe8ee65fd618b204878a1c750d743583157ace18a1b45c875e988b65f45c47008801203f5b737119eb29ec85521479b71711e7b67119c8614c9c31711c5221559c459eddb026c285266c667b37ac9b6214b9b9d7acc55a153852a7ac40f7008801203d67af2d0855a01683159eacb320c567a70d983150b1ca5e0b167a33bba6c996aca7696a679f280a79b81da0598c7ceea8c76797822901e31d8a1a0a88ed53cccc361278f319e4c0a68db678f029a43d8a8c2428a88239886e4fa8ef8b660768a8e27ba219839c8a6839678b9e2854214a9ea19e2db8e1449b75069c1a606f678752f94aa0b596ad9e0d3a60ba939188de76688d89214cad32a4c582d64ff677f9dfa7826c785227126783153851e6dd677f7229ba214a9eb59deda761e49f199ddc7661f6677300e801e04e676f00d801a04e676b2d9a2159d9c9fe27d89219d8c7fe225403300980320595f9733c8d0a7e5675f31d8a199b7c6429b7675b80983262d587d99d5c12210067530fa83de02b83599d3c6ba09da1da7f089c263882c59d2d0fe41ba4ad9d1d6825808332563674304883f913fcdb613f42a709681f21a382a59cfcb262de87963418bb59cecb2e13da7371c78fee3e167172d18f723fba7160c5426f02980fa004816506cc10e03d804665d826e06c640f0dca40d7b7cc261005e9f7b79c467ac85367a75edf9cd9c861449edd9cdc50e1479c659a8c23a09281d626a89b6080a6a19cccab2097a2d9286d01e8228a199cbc33211f672b27d8ad1223c886223877205767272818e397b6deda3786723028844a0cf5c5b7019c5a0de9bbd9c7db0614c9c650afc25e0af671b37b8581872cc267e74e7336c8e723785cff37b8efa4414f676ec9ef61509cd9288c92e24d8de1286c866218897e8724a176948e0e1008c263b3416f05b8eaa444911a2628f6628682a505bca22285816e0a95ceb3998ecd6c9c54e154851e6c99cfe8c29ce99c5c1ba1c867131008b06141670f1e4871d6e2e69a5e988e25fc5b7b6de9b8a1549b059c2c9f63c4a1219c1cdf63c3a2759c0ca76818cdce410897281866ff30a83fd9bec9f63c4a2a99bdd6423bf963d48cd2329bcc206991cdfe783650f3ba971993dcbde2f3a0c9908d77231d976961ee4223be8f0661e64235fa8eea5fb582b60a8eea3c197b1431cdde27a90c55bfd6fe90863333c0a4f5201ca5a201632b272a3294ddc9ca991482b20a9375084c9ce0844ff3280a50d3f1c26e8cc458716186023f18ff2100620b29ca209889ca8e88962af3b9a2ad8a9ca9e8a964f729ea4f53adc97e3ad66ef36d8de1873c996873623b32ca2391d2e3d601c874a2d98e3d60ad7ae3be98299bac5ba16997199b9cb6a37866b7195a6b59b8cdce98e66df29b89ca41064e793990659b6e2560fa66d717885959b4cb5a378473b823873a0ca4e6f39a8e6e8959fea37e8e3d9b3ce8614f8e919b2ce4e3a466c724e893614066c301ba08d582c67e1a196093b5ceb225f8ed53cacf0e3ca66bf9af98063bf98019afcef23ba97fd9aeceea50145b316c90a5054d56e05495a99adcc3a3a466b31ab9e9198ac02e00e870a057888988ecaaa1fc88f698aa17d2f6c8ce88e4bcb2f68bc99abc07a62766ab1a596f12f2cbca2c762db24ca2d99a9ca6e3a450df29490dd9a8dfd2298669f22e979d9a6c8de23997a99a5df3e76a841278e669318f976d9a3ca6e810668b40b8e91991ca6625162e73948c3a99161031fca2e5258caaa840473f1cf89619a1caaa1fc88f632b9fbe3138c4a837668320f8832221667f2ed871e99ecfee422653b12da53999dc7f223ba2991cbc8f61fc8cae2aa876286fa0de313872e7ef60df2c79fea) (ReplayFast.packedGroup 6 0x3238e4e286a1ba3cf903a1fa87ee252894e2cf8dca41680560674583218a06e07684965b58a7625f896e260856e5af81fe580849a06da172197a11285696965a0863a39488ae1bf8fda3f78fb22f090ee37d969237198a29d1858122bc5aa7f380f25634573125886215b96be81b81fe7fe960212681da5b591f65b3813e85c865e22b969615c8866408903243b8fa611f96e229d8e5282c904637196e637da15a628a74515cc862125a17219781fe7fe813e47d96ce81b960222b969615b96be12681da31a8c8e31f96e65b7a15a5a096e228096d6484921629d863a15c90ee5b2a0b115ccfde1bf85aa8988bf2563456f125886281b81fe7fe960212681da5b5892647d96ce06d813e85c865e1d589ce22d88ae5a596e218e8e5241196e6856968215b8c6a31f96de15c8fde1bf85aa9c1958d15cd69639496d629d92124858bc243b96ca5a4456f2a6886640990323f88fa61bf847e15b85722625047323a19522be11281996e65a08c8e37ba222219449722b84960ba969d125d72e41191f607f9ffa52e8495411d1ee3e5c1fe92c449781b81da218849694a96a9125d1ee0ba8496124a852562a7065ac449747ba15a07fa1721979ffa04f921a41188ba92b82ea59fa06e06d90662f0a32a3718df612598a256244974188f960cc84965bb96b147bd20247b522f1faa561486e06e076921a5aa8f065b6521b0ba921a31a92023b888ae47d81fe7fe8ab25ae969e2808df68978a4e041c1068db521b5cb82ea3b8920222ba06e06d81fe7fe813e85c865e5ae969e856967e2808df6a07958a9cb8f9a2f0a32a3718e39480d04681b81da07f9ffa04f82ea22e96aa57f8c8e48ba7e692b486b2878869411d1f65b048af47d96c222b89d681b81da06d81fe7fe813e48695fa3b89606844a15a13e8a0692c96ea3c18efe47c96aa57f96b29c1958a03584923708dc625392024114dc337d8dc15bbd0624198f962f0847e8ca8c6a5b2cdc65b256eb0ba96b5581d6065ad8efa5bb56073ba8f065ae55fb275a06e076921a8f390662f090ee07f9ffa04f9062407875622b886670e8a1e581877e06d95fa5ba8dc625396925b655fb07f9ffa85c865e81b89d622b81da486813e8f390624079c3a28790662f090ee1d58866581a08a81995fa5ad96ee73f968957ee06685c865e47ba25a7a495f95bae06e075886207f9ffa85c86c62818dfe6a38e3a38f80a692280fd581e06e076921a06d91f607f9ffa844a4b2581969237194ba07fa4b25ba56932538e8e5aa863a5a456eb5ba972f0ba95fd5bacc6a31f96ea5b2ca065b256eb0ba96b15b2cdf65b2560731a960648896da31f8a0637da32a5ba8dc65b2cf0e9fc8e31486ca6648656c30ba96a548bceea5ad5227196a365486ca6e5b651ff07689ee81651f747d886247f92120ba91f147dc86248582ea47d51ef0ba96b9218e7ee47b96ee47ba7ea226a2be3b88a8607f9ffa04fa1721978f1648892265ba88625b091fe5b48c761d5886640a91163ab8eb23968dee5a6a0665a251ff07f9ffa881815681da099218e13694096ca5b487ea31da0e62188dee40a968a445a0663ab8e5a5a651ef2a1a0029fb91ee48a91fe5cb920947bc1fe7fe8ab247ba09e6a39eae82851ef27e81fe7fea05a09280a648691ee9ff521b07f9ffa27e824a029a7ea032a05a226a2be3b8a7ee04fa172197810e81d922e48791f689684c644592033d0819d06cc0a601981b147fe2be3b8a7ea07f9ffa04fa172197921a99191ea47f81b682651ff2268dee896910e4458bc240a9732480a0e631d91fe219a1361d591f95ccc8f223e91fe08491f95cbe3be9fa8836886572740e901e89e571737da1d95becdf687756872fca889586cdf63c4a1dd566c8de44154eb2e18bf54f1d74a5c593c60ba973d4f1d61aa2894ea56697160b793c627ea7ee07f974e5a18e4e193a05a09281b607680f25ce9726410ca762739041586e8ae5c554eba28971612ea8a65be82de0ba82d24f1973e53aa7ea9fba10e5d396861978e4e19385b6a23961a1bf8fda3f7a08a43b9e92811973229e88f25cb688f3718dcea2368a7a2aa8a65cf68ab0ba9715a29e8aaa2993c5a2ac5ca5c5a8aaa2bc2d253a68ab2a1a70a1b1a171a29c2de5c568a35c58f063bb973e9be974da27c9fe390689b27fa14da25c1fa826689385a8249a23e4fa5ce688b27f87dda21c876332688311c8ea2561670f2cba70d7dac27639986ba18847af26b899626f89a22e183d61eb8bf5070c1c20cf5dc36aa9f921e49f69685ddc21e49a15729c792729687f7d19dae1179d35a1ee01e9228e3da1dcdfe281a12638e8b4e9bb687303c9fcd9cbc4929cb44971258c7e11f686f92c92a9881c202881686b273a84d52ec02a00d816552bd4ae1c594b9a19c936141686395ea146958685f0f58239a16c206165824a09080ae90f685707f82b5a14c4a257f684f06da64da12d4c253f84e653a4fd30968dce3f4684712ba84312a84b656d41270498165)) (q (ReplayFast.packedGroup 6 0x31d88be4548652465918e2c28aee3158c3a0a39f39454d1963bd87068e2918229d865230ea61e986a7a144cc97a0b49132454927a4aa515325e8a860b4897a45091523b88f164a8929a31d814a22f92d9454cace25e51330b482a64944cc725e8b0a2bf8df63c48cc673a505329d913125ec97a4a4897a449905144cc64e7d3512725e82a6449925a44c92ea45251330b7917d449d17e0a9912644c8cd645492624ba915d454cf129c28a368e6513344989f6485a2a9449d12627da22245092ea45491320b7915544ccef631d88be0b7913219e8ed642ba61d454ca8680082de454517f890a80227da2220a9914249492364a688be4a8917e8aa8e4a3998ee24aa913631d911642e8e99890c97a4a4619b37d8f0e73a497b0b582e20ba897a44f52db88c90ae3a6497b25e803a00b92da45e513731d8dee3a9497b0a9897a0b8913525ec2a625e82d645c5ba737d8f0e87752ff3998aae1c3893209aa2c14bcc9426e652eb00e802e4b6c16693f52d38178e914a0dda675984226fd526f7669d5a1089be9490c2de452515f0b7915d462ddae78f84127d045df19985dd414c2d24624f6b197a171219c2e24a442c71af9a4608582c50a9d05221982a60b8913d3d8c9ca86642a70a990524a44f5b8b1a3ba146852e9c7497b07f89793adde9e2a0a8227a24a837a7853e7a2497b00e802e89e48670a9905245087064a488ba25e917a8ef928227288664a8497b0b59291219ca6e3948a0688881fe48da86e1a4a31d0a9d0524508eb61728f6a4a88aa67ab923605282a63d8902a3d6825a394886649b87ea22a8a7a25e48673948aa67ab923605282a62a0890e4a688be219a70a4aa4eb74148eb61728f6b44991793add0520b2913d219cf6a4478f6240a8c761a78eb621952173c48f164bf505348582d241452170ba82de4b48ab26e985ca3e5893209792164af8a9293752176e98ab27ab8f96490921618c87068ef92da4bc8a724ba9f4f373a0796e9c5ca44952d3172914a449c9f62ac89322a1825e8aa8f1293750530ba918a0b79126a0a8042007802e00e8aa67ab916a19885ca944863a890918200b803a00780429448a76463916a2a991421c18b0a24c8afe2a1a7ee4678cbe1b2a4de31da07a7d39efe25082866e9497b2a6905225ea599243c9f624352cb3968c763ab52c71c1870e4b0ca92213527b399917f2a98a8609aa2d9450d27a45f82de4505207274864e97f517f49e92060b4917d48ec26a1b252078d992c627e8aa607fa53e4818dfe48e52078d992c62a989fa07fa53e1c192064b0a4e2385a3b1481e39e4b4927a19ea3664b189fa07f8aa64b28eee94f8de6863910e43ba3c237392058f0ca768e792d249ea046481639f8d9a7ee4b163670ba92798b1e3ba936851614a9c6589ec1667fe62431c1a3bd888cdfe2ac821694f61db06da09d290ca4e29089c5874d66e199979186ecbba82f61977bc850e7af60e72daa6ed82bca6e9d2a2d1828e50638c603368b9fd706099b53ffc10e974a36d217c7561c587ea9978ffe2175fcf373a3297ebc28e81b5cff67583766f05b877a59b8536ecdba1405c4331da01570ec6a68f0574f0d99e115cfcdfe5cf574b37fa2715cfc9f63c5a2713b5e08a4078c7622f8ed55cec9ea80c57332298c36393a7a231d972f80590e95c9c6be71056ef8e7a08d5bac7c624856e737ca725580ca7658056db08082495b5cdfa2f18e415b3c9c27eb80f23ea9fd516cc1ee16c56cb015a70d157cdce06ea1f2169855d5b0c9ea390569337d89fe93d8e41581dd120e49ced580c9ce25355ff97899f957edcf26b2845a75354bb293a25d486c1fe7fea52608f520f05a9ac9480c66282b42133238211223cb4a34f8c5517ac5ea17b90cd0abe67a2eb411f0ab811e223816947dd63e5998f0659c51ef560956e3c195791ecc8361ec4b532d4a215424cb7a0e080a211681c1013c22a01380d913dcb762ed9086368845e13d505b01f9092871503b854898540cc3862de87920158b369ce84f630fa3e5409cb560714b3f1ed8b3e03e502342290969c58f360364fb32de81c13e9c06e9344dcb2c18b5a1968de22a3826a2ee4bbf99e8bbd370c77e03e45df18d85dd2cfe5361d04a1b27fa1d1260c9fe37fa2c5252c06603e48afa0fa43d084d72608448630b7856e4e947ef86489c5160cc46206456f218849615b96ad15cc75622d886515bc496218a06e485921207f9ffa07696d647d96ce06d813e85c865e15b8ee215ca11285684fa5a096e229d8f025b78a069c18dc2563a74637185aa16087ee5af875622d886631aa7f289847ef218849615c96e215b8f025b78ee237da091160d0224098bc23eda11a253457315b886212596e63bb96e115bc496218a06e07f9ffa07381d647d96ce15b96be15c889a22f96de04385811d6e05e3ab45832809212059908e029a24115cc49621896e221891f612596ce15c875a25f896e15ba06e07f9ffa580849a07696d648381b604f8a7616096e6) (ReplayFast.packedGroup 6 0x142c4f20be990a0d783be0f0988e64d80522cc8b769ea8f7e417850a66f9949142c2fa64283c264d835e13c83be62380529ea8f7e4178f6e2dd8b321ba830e64882ee3c784eb1b98b7631a8a4e24d893a2698ada3b78b4258c91be5238c6e2b786be7da961214284ea5874b4331a89a62938ede24d893a31c8c7e49d950e2b786be7da970a142975e13ac4ea6464adb2dd96465f78c7e6008bb6360879664c46eb31a830e64882fa6428a4a26889aa26386ea6528ada2218d8280386e60ef988e092822e4da8c7a5004adb1ba994a0c399220be990a2d099360e68b762b6933e31d93a20ef86e655b53a30e68f1f2cc84f23c7533f0c399221b996312b6cb4264d8b760e68b3213c82fa6428c8e31e8ada0ef8f1f62380528daa7a92b6c39a0c399222b695d52d0c2fa6428b8e0f08d7a90e988e0e5a42a55f46eb0c399220be990a1ba8b423c78b8e0f0a43a623839655b8c8e56a4f1f3b88c2f269898e3904b433b88c6a0be990a29289a2269898e2259a7e3904adb35b9e112b5c10e98043f71f1a5210cdc77e1e4879664ba63e64c430f0a398c6089828e94c82fa642830e623828e63184f224b93a20cd83be4cf839a64da3d664b89420fd99450cdc4f20be990a0c3988e644838a4cf83c61a59bbe10999390c3c28e63184f20be990a24b89aa26380ca0e5822a091933e4e8830e651894264b86960f0991201f87b20cd4697269898e38f430f13c898e0a389aa0328246631822a0e5933e01682fa642830e6ef993a92a8f7a3fd869605d98b51a5d93a03283022938a4a24c893a268898e02e810e011807e64b99c664c9a5630b869669f99361f687924e5469724d89329b644f314d85422d099210fdcb4e28842fb0cb84f20be853614486961bd992217899190bec2fa159991a24d85627e142fb2b58f6e3c78da213c83660c383f60be988e9018b7e6508ada64491a735384d52b6c18e623433706599310bed1a6644992a0ce83362b6800602882fa62d991a0c29f4d64ac44a11398b665080a68db88760669931469c3d613243f70cb8a5229389a626a8a2e64d8b7a85ea4060238006028988e62d810e7d381660c29e0e64691a60fd83de17286c69dba23a1354b430a398c52b5c92e2b58b222d08a2265144f324b84f22d18b3a64b874e64e44f313c8f863dc89a626a832e165869624b8ad79e98062016992e631874e784828e64844f326989aa0cb85961a5992a15a836624b84f23c78f6e7e5a17a0d099362b5a7a6018805264ba3d66235f970d9892e000809a9e9a7aa6238b4664da3d664b4697144a6c664644f364a856a0d98a522938a4a28b84f20cea40611b988e62d917e97244f364a856a26989aa0cb85960d98ada7e5991a0be84f20018336199869629489aa0ae94d17e5c9a626a832e165a6c57e1c93a1405f4f019893224e810e9905e9f15991e97a2de1263d841e6355e1310b841664e5d13263a58d73dcb7e8fe9c5b9998c99706cd822485bbf2d68a216e7cae22b98cc16c6c8de2399811479c92e95c51db00b803a05751d715e85e23d651cf273a0f5472ce4e99351c723588e6603487b2aa89a221e8a6141cdeea7ca853e7e14eb7048815d15ed072471857a6c285466e745271499e8a7a745271498eb5471d07215e853614f9b19184cdfe37d86d1183c612183519f0ef919d470d1c279b8d0279d51c33378cea79a512b47582a644a821b240821944ad12a9be91d544ad1c20a991d61c2870e2c28afe330888623e91c623c91ca226802e00e974e05791e647687062c48aee3bd82de44aa3be6ef91ce44387168828c364775bbf0a98aaa07f89fa94f8de62a1a1729cc865e3928ea96a4c7926a451d747582ea4705a5f3598c5d695c10e21d80ba0595a4b356a345680cee6a05468f19d868d67dc0569ce59f3016a7154bac4a24ba514329e9141671cb368624f633479f95329ca6a3d846f724e86f51c9cb461c9488f302888d1ffc7fe32952a31c392a15d3e4d60a94807292880504bc12e9bf50c72a290c55b0e1320a956073748af63cb52eb053a55922cc42e22c473b2a287394b6cf0298752ab235a5391bdc9aa1bd52a398a82a549eceea9a3526329da2d129fca7e970525b1a1a4711c9c0621c952532e383c690e523737e8b8e261522f2b88afa37e8bd2485d6c23784e7b2a48a8e39e519f02ba411465c07e1d388468e0a2b5463c52a14c9cd91cfca8a1cf43770dd918e67c83a60e89a01463c37667d9cee0ea9d110ddd18e46583760de9a55465d18e68a8386784518f0dc83820df9a39460d18e4609c5a0dc8382706518f46396060e2839a73d518f6ef9bba0e99bd1460c3620db974d45fcab229889aa0ae517b2c18ae637851738eb94522359425457da5e6718516692515723488ca50451537809c1e14a9b55450c8aa48b477b1df877944ccf021a0a1d5449ca068914eb324ca4dd331cc8e1a08eb125ee0c2270a0e10a9d13244982a645c897a4508b0aa008cc62bf8cbe4679196463917a)))) (q (q (q (ReplayFast.packedGroup 6 0x968e5a4d5507341c9f2a7ba853614e9cbe9989ba94acd2b20ba98354ace6fa5ee983e4ac9841508cdc682c5357190a5194acd6520b794220ba9836a00983a31e92b20b4952d4ace7ea3bb8e4e5728eae445902a4ac935623e982d4acd80a89392b204f890215c982d572c65e19ba10e5de52b3893891a81b815605681ce07592b14d5ceee84da1fe22689120b7983a50884c60b4952e07fa2ae3f693567e9a87219796c657285b61bf535719396c54d2d3564d2500f3938dee07c86aa81f910e44490ee3ed8e863a4a6ce8d3481731d8e4e29e8c361faa01640390ea205586b1a792c9597d65e61a8c7e59e565f31e965d21ec9fa576412702f89a2298887a0495e9f1449e9d46bc01a00a8a0627f80f93a0d1ae23791b10ddd1820dd806e3a05b730c282fe6dc5d4769d9c8a0e79f354d0dd4616e859e4d05d4756485a64d15c6b502a6ba4ff5bf361e97e16dfd5be3ba95b163fc67a1679b7e714852a7a358e716d85aa47a58c32fa83dd49bd26e63084166fc58c37a99c751a8c6a27a89c4a1519ec114cd8c2639853263f59436509d451a8c6a271a852e7bd594364d85166505f031059d557bcc9962668ba17b1dda61149ac17a9d26e1039c156fcdd9a1029e296f5e5766f5a5fa78f5bd78c8840e70a48871c2870e22182a56b1cdaa6b19bd6103842a6fc5bd7707841e6f55ac736aa33610b9ac5786c886784d8e204b8889473ca724735d4b7529c4e760840a7825d4b7849d4a1089bdd784c4161039c052a6ca9a945594364c99426c5db166bf444b1129ce177ec40a7865cdb75b842677c5b3f6ff9b4a70a59376cf9935700c06e8c6593764d9c056e4c07601e8f596e1c8c61c5881932bc7f232b5b6f01ba4868238e356d9c06e0eda0295bbd6ee82e5b4b10284127355b3f9339bde1049c5d6c5d9321049b156cadb6e6e152779e292766c75b0f03c8bf20fa5afb7b78a6167dd9f66be9b4e14a9df96bec5421449b4967ddc067009afd650c3ee102994166fc55a6d3840a6cc4f673d999be151854a6c759bf6e3855a71a4f7f66f8f7e6d959bf14485166c3594b7099d8e102841271aa3727bc594701ba029650d9361509b2a64ec41a6d559379329d4964cdb3e6ca84266be592f104a3726eb592b37da89d648cb9e90e591f3bfa0ad646e3b28af81e5644c526642caf22c58de1635d0ae34c55d323988d257458c77b19c6e63185461509f023699b91631dec671b85127a94ed337d8ed162de11e86153574d387164d54ec72958ec6225588f2a289ea82e564f053904557cc9f62b255db07f823d1a8c5121469cd91a3d32a1a382e20b295151a3c2de4ca467719d868e576868a1a894f5576e6aa534448f16d848e1bf55d72698c1e83455ab8958e353a2cc363c08e8955fc122059549355f86821a1949155fd64e19f952951ed84e3bb984951cca2238c546b4e5963a5998f0259a53a381d82393c9c9ea27140b702d8f254e5e6f63c18f0a59c535315ea5c6149533f3978e6282aa0e94cee6f248f527771a851671241c32de8b3207052539a28a9546fc026005824295182393dfc54270d4f2300580fd3c7cb6a8324c8b89a9d3531cc45a11a9d2d31bcb627f94c533f28fd930bc93aa194b4384ba2592b1c7b686a430f113830d142c37a1424447111a40d1a5c876354a7b50cecb762ca83a63c8430f0dc85662df8339054c152635830e9218152635830e01ba08e1a5430f0c3991d28be67a2ed430f623815263589aa2638a2e631824608a8b4264d807a2b1830e823939615299452d0c15240998d52b6c9aa26382492b1c92e268898e1f687de20d808928bc92e24e89aa263808209281e51bacb6a38f4153054991d1b9cd6a314450b2dea72113ccb320db8b7a2ed44eb1df81010cdc44e4d4430f24b83350bec79267d415305499120c3842264841530be990a05499422e5830224d8932269898e13a8c0a2c78b4a86944eb0c39e12648415329289a231a84ea0a784f21428152803888605a415314284ea31a830e64882fa6428a4a26898b622586e664d8b8e90e988e0e581511b9c9a22928c6a22598b614284ea0c399220e681531b98151142c4f20be990a0d783be0f099362dd8f1e33ba82e64c44f313a8c6a0be990a29289a226a898e30b83c269f925262d8896623824a0e5822e4ce44eb31a82fa6428a4a26889a626384ea2259a7e3908c6a13a89a2292a82e22144eb1ba850a28b8ac6623839613a95da5618c8a31f95f23c78d7a64d44eb2b1988e0e586ea1428a2e31a82fa6428a4e13a993635ea48e87a946a51c8c7e51e44eb2b1988e0e580521ba850a28b830e64884f20bb8b322dd8f1e9ea8f6e3df905e13a4ac71ba850a28b8c6a0c399220be990a29380ae90ea4362e399360e68ac687a86e651b4ac7576958631f95f23609932215a36e62d4a2f0be990a269898e28ba43a2e38e4128bc30e6488c6a29389a63b389a228b898e623839610b95da561993a31f95f235c8d6664c8ac61f788b622e95c5) (ReplayFast.packedGroup 6 0x8c7835a0ef8afe4e84e0b595964a1c5966128cce0a474912a6c581fe28c4c8b6bca24e7fe82be6c589be2708c8a32c8ec63b34c8b0b7814e50d444f58e92ba78f8c8a063818276b9a766bca7568fa80a62bd9f460d6844e74d52bb58e97664aea74290d4fe75c4963a916a13e56c4e0b32c815a3f98a568088ecea1f8e0a0d64a338ac815a3f9a07628ca3494aedaf2893814e05d97d269d8cb2924a2e2a1f51730a680768804cc79de9f35162e0721624c27309a755162d74661e858a33197f2611868a97b9e3e13691727ca88ca260981d45cccc65fc858a1a2a5ee78f84da2608921331ccc67ca92ba5b7917297b9e3e26084d94aed2ba60356df16286894afc1866bc52bb23191c545cc8d65ef4cc7162825e1a2821633182b66c5a3467d18c7a5fe82de5164cc7162868a0858922665a24e8818a02055a3467f68e121368dd260c86e258e468b1b19f06331868a8d39639162c58a5fc978a59986667c186be4f19ee216796dd162d2ba1629f2a45c92be913458b37d8922665a76685392ba6c5858a0afa3463b6458b0ac8589913c2de5ef458b24887620979af20ad8ec61629d36116a49276b5b1758e82de4de52bb66581fe881a2b24ae8a0637da14e24892bf2359f294aed2ba4afa79e6035833893a87e0c1a7562c2a7995d1c91e7ca974661188aa61757472479f2a23598311a2d7925d1868a59b587b61e9b1590fe43e051a44d90fd50e053948d90de43e76b587ba009879908c2de902587b908987a905d99666788ae1a3587b61ea41654548af2818dfe849a09e6a3974a2f988ad908d996667a42290d868d90fc3f258e643737da706281982e081a09e369a1d5571c0d2571642b0359411905c6ca9059f05322c43610f8442322642319d86c27c164133739f49903ca066ea584337da7666105833247983222f9f29603c92260388e27ca640b4c793261c593198f9ca7a9b263d75428c365475b1781c9a9b3179f4264ee3d661f8c3e61259332ba9a9961adb1664c840a64e4a9b3968a9a443986988bc06688b63d730e8c4661163d3996a2418f3ce4e8ad4083651a02a0208239817e05e89663c31a9a2598eee3ba5178c4650a63bb30e8c3e50b63af71f85127aa639b8e6a39f30e8c3e5f1639b5ff8c465f063834fc88164fd636b1159d4d7a9cc767a9563331e8c7658c6367908975d8d3c69a1a996f5205c8a620561c323fa1c295a516f32388aa053916d582d6b237397e5532e4ea896548358294ca1a094815b3e5ea5b3955d322df463229af18cdc146052a6158c8cc060268b7e117833e9998c958c7e45e0d3a45a38282b62978ecd8b6c68219b948959dc4c612696758b4d77a2134f332298f315ccca7a5cc61d3396a1d17eeccee7ee588b622a6bd862c3869cf59c7399a189015c056671473f27b873d8b1c07e1ec47ff23f87fd201ca3e20150232bea8113f3c68a3f34a9f29ea86105bca9e05b4f333c08f31016c05a40857333bb973113dc38613d60db26da0d98b0caaa96b61d31a4a519331ccc68745fbb11a9fb9047ca5a04762b7274a5fd423d08e1f761c326e8e068705cf7215847673d45733238571384caaa384a67187ac872271552f1c2870e54b604f19c8eee81385d55a0c5ba5a05487521a1ea52854c753b859e531610f3be8f0655a45c3170a10d61ec6ca5bf9f051cfc1de1cf5853614987a3bb98717edc0327ed58a327098a18abcd5a7ca4a8b24b90c62a2a27b7faa7f9867cdfa8349fea867626b37f89eaa1e585361e9875573d5ce3c28f0661455cf6118f026125597595972a0cc95cd170c5ae17095957e5cc367e556e33c096e1890cbba315623b26782b5217c9ce227885d888ceee5564b9f1648a222e756cf1a0868652654871a09485594c9ba2fa96525b3558f563959616d9681585c68219e961587fc4ba12695797a4d74657a833259b4e3326789c238c4cc71a0866e588486b1a08c8e331886a7a457535d48eee3be97415d4d7523c197457f7d4663c1945973bc332653834a73b449f1a08ef61279fde84bc59e84b61eb19f867253c548719ea44a52161d72e7859152bd4ae52c58d722f8c763b598d52e7c9c62e7a7f5813e04e12361ab0c082fe0f661a78c3894d622e40a6228f063bb9881831daca8319d4d7f0c6ba7f0618b1ae827618a6133209883a29853a74e9859e4f0610f4f085aa4d660f7832a25d563c5aa167958d82eca520ad45db16785d9165cb9616560ab82a8f0a3c1956182ad55a3c095557f9cf0a3c197957e5c8ce34c4d2f30d8d2d7e1e2b2056804515cc14e15c5eeb1aea35d430d2aa430881d7a9c8a68d05ea3953a18570ee05e8b35bab37d98438f48c5960fcdee70e583b38d8df237858377b58426713533f33b9e2d380d33e38052539868e99314ca6e394864249445db198863213986fe31485d960bcdfe9c9580b1af933e69157bb0329a8d5decc4a9f156c71069e7d594c90a03c96851bacb561ba55cb9299bd554bc8960a952b34ac97b94d5c69e)) (q (ReplayFast.packedGroup 6 0x2dd9c8a2cc8096016804e20285c276b883e2119f2a7c68cee01887861c78fea3fd907e4259fba2ed9af20cf9d45170e4a602544ef72280967d1805a013880a35985c274d84eea1f883e2119f2a7c686e269d878f0f584d11b8cb46018836a026878a9cda3f5170cb4a35999966679a7e0f08b8e6bc883e7ca817e69d87ae91ba2e20819fe113bc05a0258d66305a0bd025c05a0139f4202584ee76b841a95b44ef665999e031c116027ca9209340977d19f42016804e2029a7602780c676b807a9309f362c98cda13b8ade02544ef9309f3680988360ec9f2a74d83231e584f5031da767d0805a013880a0c89d360319f362c98386025999666784ed031e4c2016409f69d9f467d0804e20299966679c8a2ce841a76b80c674d836a0279f3613b8095027df421069dae016804e667999613b812e02792c113bc11617040c77d09c8a1069dae0458b3a69d9f46013880a665999e0319f3675185c2025da760259f19031df421069dae045805a0ff8b0a2bd8ae60c199966679a7e0f0a48e6bc84ee0d4820e0319fe235f86e1170c842093433f0ef80a68dba6769494003421908a3688fee0cf80021c7405b170805a70095c9170c04e2a485c110ec0a603f40932ef96c9016c0927d0805a78f918a7e89f464269f1a2cd9a76013880a4099f360ea80979de96ca99e8f8d016da76013878e78f883e016404f10e804e025806604e810e32492be7ca4c93324a3720259c8a78f8066627840a76b4deb35896e9025e3727228e567cd8b327518dea7ca9a76024999666780961f5807e2d78e7a8718c0e31840971e58ab602588924718d4a7c69f462dd8bb64228fee23496c9395da5e0244deb0248c9335c8c5d30ad06a8e940938dc9a7678f817a6f5a3da6bc404f013809275e9c8a7d08066627a7c9024c04e01980911e3df4278f842672240972349b19013c04e1e380952b7c35e80a478f69d9f429309f3601e989e04e9dae0439af21e39d3611690321c8d09a7c646e305f9f29025c04e01e80936279189013da7610e804e1b8405b0659f29013dc8a69d8ece7d09c8a1069dae045a2f27d18b3a69d804e1df80967ca989e01d807e6e89f1a0279f368d68f8e422805a3dc8092026a4aa6bc9d369dfa60285d9fa5027cd7e13540971069dae226809605f9af1025c1168bc8f2e30aa29a3ff404f7d081168bc9f462ff8b3a01482ee2ad9992666804e7ca989e248891601d807e3358d7e2149ba27c69f361c08f821e48b76421908a0168ade41f8f723fb80960278c9292aa7ae1c88dea395852a272904d013c1168bc804e7c6868b01f989d013c68a7d19f42338889a204805657098123fe8d863ce989e01380766e84f8f336a3fd013c3c274d9ee2026804d3e0ccd635f8d5a7cd9f461e4a3fd3b3c3967b84ecb2d88fa5322c7861c748932d7a2151a2c7961e29f362d49f1915ac56a85e45c3665999e462858b045824d10ee072162843a8199a9a162843a170971258e8c8a3f995b26bca24e0cc814e1a29d365f4a45e2244c8b58e97124a4928a5ef9ba65fe86a637b916e5f48c8a893a23e8a14c8b5c493fe7b885a65ab45c36a6858a10e826a6e98c8a87f85c285ca24e820865e916958e15b86fe74d8fda3f79e92565a08a43b8eca5d0973629e8dce8104ecb1758ec9170e1fe665999e1a285c227f834a74d9e9258586fe3f6a08a3b34ecb3b296693b3db163b38ecb0cc85d65794c8b09a8eca07fa08289ba286a1c9ee23ea856e7c6859e3224ecf0b793c1162c43a1629a993b2dee2382d3a616b9681322d72a9849721309c2d256c458b665999e1a3858a30986d20818612281a276824a1d6942a875309cc2678f8eca3229af238281693b2d49a1269515382ccb28664c8b335a3368664c27905868e16286d29c184c912fc4be5fc84c256c48af97c97fa1aa9711162df0616288ae69496ce99a97f922be5e691297165fe458b52695165b3867269494e510ec58a61e825e10ea2aa9ca8a868af899e2788902a029ff91b8c18e78f468b3b3810269d80ce571444f03da0ed10ed87a162843a1b88c26113868a0b788ae3824c27113868a5fe97be5d9869a39688ae4ff8c8a30997a6034887e69d4c8b04f97d23b2916e25f9045309d76605587fe100a43528cc06696548af665999e22b46e361e843a87e8689113c68a665999e22b9b1510ec58a335987a11386be0b197267c18cb28fa9dae10e86e27ca9a4a35191891b8c6e2199977e22a97811b8d65622aa61510ed63a5ef97d210e88aa8ab9e3d113d87a162844e1b8844e3228a3230989167ca8ecb064a79269d4c271138c8a3099b160b78e0b4f7a7429594c271df8a321138c8a3a7999685c81fe2808e0a3b2a872916a87e309a4b53b2ceca3e0a36d382ccd6595965a22a9f2a6928d7235f9f467d09f362c98bfe2dd8c964288f8e2eb4a331138c8a32c81560568a3238282de50991567ca8d725158c467d04ecf040935a90a9a75382c25e07fa0828a29f1a382a492a1f8302) (ReplayFast.packedGroup 6 0x459ff204b989e05c91e6378a26d324cbea1324c7331c9d2e738846a6ae4c733248c721179aed324dda611d9ac12e4dc721069d951bedd9a1069c75162dbc21069ce1126e32e0a6444b81c805502dcf3a3b98ef65014057015844a02d8319051ccb68ae9c6232440b70138056126844a398988a78c8df602d9e2e34091f67e89d4e37d99521628a920fc86fa09a9f6a3998d26258814648346fb5e29fe65da458b78b8d02a278c9e2489e261629e2902ddfa201e83ba0f49e0a68b9cf22fc9d4e654995634381324ae845657e9e222e480b62718a0638a9e3a39d822e1be94054aed1f64e58c3a59a51c760a98213e0df563ec4d0f2fca1e62489e2678a8d0e162c58a20495cd10fc43e2608f81455c36a68b507f0649a2d413c0a23ec4ddb376a01d2b3cace0d8837a71e4acf6f08392749449b0138e622b38499349e0aa5464acf2a48ace170c4b612291f5126c5c29be804e0158e62170849a12f939612884923b3449b9be844a349904e47d849a5fc97c223491560ed907d455c2f28d190a37668436748507f4288df6390a76641f50a32fc83d2248907d413e6ae1124d273448d26413a2f67c8508b0b2940141fc18e066805d170c04e39885c1413cd123479f2d398c0567e89ac6398904d41ac4ae12284aa55b504f7e88b366b1504748b8e353fec5c689b4ff72ba95a93facc961c59bf13f9d7de3ba97d93f5e7061a34fab834a0911fbcab21fb4fa72b981c536ae1927fe444b7e88da910fcf728498f810bcc2f26b084366ae42f310f8449062c2f20624f830f78b969d44f7388b83e93ced4023bb945d3cbc06e9274ecf56d95e23c195ed324d29a4be8f064b8420f0838591322cc923224e632fa8fbd015c0564098b350d1ce66398a0ca83a83461b04ecb91496713a8e25e37d8e5e3908e3627aa6e5395c9962668ba28b24c9b048a601325d82a5e94c9351e8f063be9855322d7c65f28eea5ef4bbf38da25e37d8e5e4854b4703f8102281a83d2cdc5c638d4adf2ff9cf528bc07a88048572c9809a3ec43ab91096410e8c3aa69a83a27b443ab0ea83a6693460f0639fd5162d7c2234a72a5fc438b7b1844210f9aed016d3c61699401015c05a70280560e29cf20d99e090e2c05a0e29c0a015858a78b839a782438b0169a2e0169c0a015836a73c839e78b835e9ec84ed0dce076899405b015805a0e2860e6f08372713460f016838a015858a71e83a6713438b015838a0d89d0e015838a0e49ed2162c0560d7a431062d9b60629a650e3c38e67583aa71e438f0e4838e69a405b162860e01699d5183c58a015838e7f5458b01583da0d7960636a43db73f838e0d899f9015cdaa04580560f699566549a2e02780666278da913cc77e24644d30669f210f6c3da1348daa04591e263a809d134d1e236a8116109998602744532d180621c7a67a13c43db0158daa6278066675842669b40970609ae9015c056025995265580c636a41970f69e29025c0962b78196025c05620e818e0254337183a491025d952655858a36a405736a80962cd833678a9c0a78c9e3678b87962ce8f8e4228fee015868a78943377ea80ca28b819671f9c7a71d8bfe2c98b761e5a4024218da241f83361348bbe6ac84522158c99065c4260654b373628daa2cd9c0a78d9e322ce9e2e032989e01d807e6d49e261e48f8e42299f28eea2be88d4b3736a8a2e2cd8c8a01647471df8745322dc7e71e8b26032989e01f9c721e4a4024218da20cd84d22efc3ea5814b3736a84267cb8b321098052627807601f9b9a7c48792900908a3dca7aa1509ed5025c04e36a81160258d924788b3678a9e32654824e2a18aba64e4b370258b36065c1967c84b371098adf0659c750f6c17e6b242f3065817a6b840970138daa8b180960bc83da0639c0a7899e3278d80522ce87022ff8cde2df8ade6b2a3fa11d90d63e18f8a4158fd63678c963a89e2278285421449b5277f86029714adf78d9952655a2c67898daa04580ca627a49209380769549fc22a38a866d4a882088988a7888be602da2524d24a2f7ce842672043db025832e03283d9285cb7e716a4191c8c3067fa9edd134c4d26f04097025818e13bc1766b2409713b809636a81166a58a1601385c381c988913bcdaa13b9c0a71f9c826f08bea5819ab21149572311958113bcdaa1348bea58181766b284266ba44d373c842674a40970639cf1016c17a6ac404f01380960168d4a135404f025805a0139f421709f3613b9c8a1349d7a69d44d313b9c8a20284d274d87ae7caa18a4228fee5b287211ebcd5a13544d30eca3de6bc817e8ab84d1170c0960169f429309c8a13bdfa29f2433f35383c21344097016804e7d180960cf8eca69d84ee7cd85c274d83862dd9a76202883e2119f2a7c6a77a33b8b2e1b8ca2e5b245c301680960cf83b28ed44ef016a4c20cfc0967d1804e72284ee7cd833e74d883e21185c27ca9f1a3fd8cee1e1909613c45c32cc880a20f88467ca9f1a0188c890cfdf4613b9f36))) (q (q (ReplayFast.packedGroup 6 0x1181fa2e1a0f5116c0a60f6c2f251a43af13283da47b846e0bc845a0eb826e340818e31c43db01584ca0e88d622218b4a0f68492116dcf2753845e78d43db0ea8bc6116a7f10ebe4b6397889a36588862f98e8242743a32b39cf27d59e2d023c08e0f69cf10e2c38a831439f2e38b9a48d9e9a3dc438f0e89e2e78283ae68b41970e39c0a68b839e78b418b062819668b46e31b8982d265e88a2c8495784992360d6460f6ba84126b044ef80c860e13b48eb1df892122cc1927c8488302a90c90bcc2f257e476f01ba5051b8ce1a38aa13a2d1408f0f691567024087021808d0dbc36e3b3446355e95823ba9585116cb162c391de46e8f06474436f0db8f023c295e50dbd5b23bf95b90dace4227f81010d9d89e2b98b0601da4be37842c77609ed61069c4d09bdd22766845e7c940870218f023c292e5021d28a3bf929d015c05602184d505cc17257f9d0d05cc1720daa5e271341736758366693408f4bd92de3c19295021c05609b8d4e3568086023919e0db84c9023c08605c805609b8d5a353813602382c60f2836f87396850b1c9fe80990be828408f021805609b8d4e02389fe898408f0138172015826e7e8858a353887e2de888235686fa021877e2a4880a33589fe2eb909640d836e02380f282496d61a389a626c825e3078cd22148aba23a408f27f835e1be8cd65a182c68ea80be8db408705c805609b8d5a7e88d4e01381322e480860ec919e1be887e39e87962c88cb22458995021c05609b8d4e2cd80562e4835e05c826e7e88d4e04d8cd621f858a2208b7a0218cb2328a70637d8bb21a3a1de4218da20f9a79203e8e3622c876e009808e80b909285e856675d4087015826e7e8804e05c8d4e21f8d5a1be8b924b1813204d8a920ea8b221e5878639e846220b8e3689f80862d989565b5974a1b8a1ce2a4845a22286d21b18cd20978b0e32d4b233ce8c951b8e34a65d426f05c826e2428be6361426f05c81322a4880a33580563bd8d8623d882620d82a62e4835e09b83020ec83be39e8fea21f8462024c792024426f05c8ef6361882623d826e0a98b221b84c736838e6269c4b230bf8b211b8c2fe0a98a923fe816a38d825e126426f2e4835e05c8ef636188f60a9882604c81362a48cd609b86e29e480de31c83060ffa4927f480463fe8ae62bd8b0624e8aae89e4c731db887e1628c720288fb11b8cb923bd83e509bcb920d781723bd8d8623d82a6209813204d8cd61b880fa09b802a0238ffa2ab94ba027887e1628c723ec4ffb04c8a9201383aa31c8feb0ffa4927fc8ae609a9d1232dce4232d89b28674fb32208fb11b8cb920d781723bd8d8620d882604c8a922028cd639e86e29249ff209a9d1204c83fe2b98cb60278fd72ac868d32dc9a651c46e321f858a11888822de87921b8436f11b8cb60db9ed20d99c793bdcbea2e44e7b626989602791f52e4c4ca015499705f876d260dc821069da5245c0ba8db44632e49f11112c44a7c38796698445b1189171112c7861e29a6905cc1723fe831a05c42c7162887e220876e3bd904d05cc04e11281723539fa2132a496116919e2e5835a2458cb23ff82c63f549175d2898227a8915116dfa235686fa1168cb23ff81861db48832c98b3271f487f2659f2d116c4ca7e8858a35686fa9dba4969dc8d4e32283aa21f806604e9fd238d810e1db8fea116993e76888122e4a76a2d9a09239e95d521fc3aa1be8ef60438ffe04e888201d807e5a1887d3bdc58a1db845a05f9a0d11bcef66df8f063bb95e9118c4626ae84566b0446311b846273851f76759a6e1069a0d145d1c670c85166c251c714485426d851736b69d1a1169d913fadbe26f0845a6ac436f0db8cb51bec6fa7c84f1f45c8c713b1df32767846a6b948b371388b27b54d277649c6e1069ef90dbc3820db9c4d2e8d8526fc417305c807a112813a043a772627804e2e8831a0ec8c9331c83a92e8c44a93082fe13283b22c8cdf68978e368738ba23c7458b1629d29265dc7a1069d9d245e28a349487f92f8d251dbcf266ba4173013844a324a4969dba77205c84ca3fa89969c1a25e3b6868e1af876e5a4887d1dbcdf63b6a25e0d78d86335876e82489151dbca563a78ec6977876e8328b224719f3a7689a6e8c89d29471cc723c9858a0288fb27cc9a6a8c89d9d265c3aa31c899627f89825b58359265c3aa31ca26e0ef8d869da899634989ea377a0d23904feb3248d86925810e3ff8e4604e88fe0978076019807e92f8d26859a25d349cc8a3499f2e69b9f121e48fea3ced82a4718eee6094d272e48c463494f276ac841a6b04ef757995f63be95b939dda0e69c846a66d4e6311799f9349ca1a4714d0f24b8f250eac3aa91182ea59a4467343846674b84567694d0f7649efe1179d19340e52623fa79132ddd266f0839a743446711c8466738417305c8449286cfea1c5985105ccc92361a2ea925989e01984ca01f81720f989972bd835a286974a24589969d84173924826a8ba8b062b984ca) (ReplayFast.packedGroup 6 0x27d8ee22e69a8e25586e20b48a8657c889a393862e0b78c724c88a1e31d8d0284d90ae42c931a40790ee1d5960e9ad4c730b78c3a2a1a6229408c724c790fe406881a0f0a421351cc769e590ae9264d0331d88be3a64cb330da3e531ccfae988931d2e6c44a3c58ee218b8b9a31c8cb299b8cba12c8c8d32ee7ea2268cba23e88f20b494e25358a7e5364ceb373901532ec2d253794e231d92529b84cb318b8f161128c723b88ca312c8c8e324c2d20b7930d323c5d619ea12d31ccee231bd3c6175867a1678c1f4478fe212b86fd2e6c44a3c589f62a18b9a57ca502988889a255a66e30785d644382d240494b252b8581307c2d25294b9b3b889220b494a652d84b230e867a6354b9327da2452d1ce4e4ac92064989c3a4dc4b374db941e70ea3312c1d7320b793b92aec2de4e74a7f3738c364054a1f4c897324c74a1b4f697324f549974e797324e649570b482de4c249230b494c1230cc8e50e47330b793a91b8cf16127c2d20b7932d112c44a127828e21e449f1128f163b8846a127a7ee0b49569127da8e18b847f11f82d2531447f12ca7ea0b494ee19e86fe3f68fde8228ed6404a0865508a0e28788f2207953511ac2d2558446722fa75d118c5ba16b9689112c2de3c58ee218b945e3c4946610f93ae8c4a0664f2849e4e0443f5198a8657c945e4f9862e27da312112911e3f891163e8902a226843e50b866e2a984c61bf93e619b93ae16793ca37f82164e09ffa31e813e7a9847e50f832e21c86f6271444b8b3938110fc9f6396866e84da622505943e1d5964e4e044034f2859e4eb43eb0978e661ae897a45f88060af43db1cca1c10f1c7ea2a743c30a38a7d0ebca7a81e438b29e92b10dbca76869436b0b794650d5c2de8c4414750282ca54841430b782d24c1411f5439522323948d013c04e015c1460d5811e015814269f845a8738d7235289169a0a1be31843570478142051805664c9a7e02e8e36116a1a22bd835a37f9215051c36a04781420518a320c09f4e019a3e20d582061b8a1250d5ca3248d83550dac11e050814602e8302374a45a90b8ae22bf836a065846e0db980a391436b0478142051a3de02ea42e3a8811e050814602ea42e0e3846d051c11e05080ba0518bea0da83b60e2439f2868c890dac1462fa83da0fa43471128c71051c11e05080ba05183c60ed8956622992a3dc4147047814202e80561168346975988a8db8e465c99a4639781450d1c11e05080ba0ee8e36622904637d835a39089ea839a5a61af8e45050c14204783460ef83690d1c11e05083460dae43a2e680ae90b89560da434704781420d183b60f180ae0e2c39e7fd8ab90d1c05604781420d183c602b8956622946a37da25e64a838a73a8c0e2b384010d1c3b60f1843d050c14213283450e8cae211a43470d1952e050811e0c0805623083a29fc8b46929838a47b43a3062a4a6358838a2d184610d1c142015834635284d90d1c05624888c1050cb3654b811e13b83c20c0805611681420e8a25e8988a5e88e83450e8c4ee050805635c811e0f0a1ce2cd83aa265a4a64658e763b187920e8414304780561168b3654b83020eba65205043af2cd811e13b83c20d780562c18c5e2e48e763b1883e0eb84652cdc05630284ee3528b352ebc45a3ea4b478ed81952aee2768248f71286ca1a2c849233518189230c0566228aba06240ff01980fd228c83e24842f30bc97bd11acaf63184467202884602483a10ebc46633a9f250e8df166b7846a76542f30eb88c2228979d050c45a83d411f2eb811e32e8cb2050a7920158d4634f8c9235283da0e8a4a647b8b463284143047805632e8d3e35283da0e88bae9298cb23518cd60bc8c6e55e957622e9ae27c79c7674881423074c6f0158cba0478d4a0f68c6d33dc8aa23497d1324cd3e3528c9132ec0560478c0a2cd41470218cba0514cb71509ecd328d0a278a49437659b362509da9325c83e37a4baf2eb80560479b9e09f4c938dc83e131cdf1e69987927c24c6f34f83dd2ebc0568dc8bad316ceea4a74c1f2cc8f812ebc0560478d4a34f83de2eb4bb309792392ebc11e0158d3e35283a211b4b933058b371168c552b3c0228bf489f045a0ed047c11e929805503fcbea2f980fd0f6e372015411f015a37204743af5e9889e5f4411f2cda25e39780563038ace04783ae0f680862e4883e221a2560f74b9337d9baa9038c5a27fa33e31b4b8702c88952d1c19a41f4b376228acf04798c20eb411f2b3811e015a25e11687812c1ceca2c18ef26de4b0759b8efe59e4acf0479889119cd1a33d9f3109bc01a00f81e5047c05635c888635983ae2b38b06043805635c8d660eb83aa119811e09b83e6873a6829e4426f09b8c8a04e8f1e01f80662a3910a31c8b2228687967c34b070158d722218d660eb8c922b3cdf60f9845a39091ae3954abb20f9841116cb5a9f0437304c83710ebc3ae0db84ca0eb83da0438056643808e0e88b4a019845a0fd8886949a5961f280866229f4e)) (q (ReplayFast.packedGroup 6 0x34d885a2e98a0a5088e3d118c4022a1805a3b8862e2b389f284da5022b287aa11882de1cc8a1a2658a86940a1361df8aa61318c8e1b88b065cc8dfe0858fc22d147332a189f22b287aa1eda50284d90b62a993aa50a8a7a1cc944a9388dc6385a07a3958fc11ccd0524f182169e49ff91b8ca862cd44630168ace3a790b6100843f3b882de10f44030b486e21188f161008a860168ee218b849e2558ca237f8ece252a13694082de28746e30b48f163a78a8657c889a11884023b8862e12789560b793269b890fa42e8d024c88c721b8931d118c2de8c48403016862e2b389f242da136100a0663b88b9a1cca39212c8ab9100c05a2a18ace42da0663b8862e422904e1188401413c4b2940904e1bf8fda3b582de50f508b0b7945d413c67a0b793c93ecc6868b64ecf02a80b28014acf2b3802e2524acf2528ace003802a0298da916ac5aa1bf4ecb3c594012a6e23242b425b0968a99112d7ee39384493a2d7ca5a8a3ce4ac4e7b5fb904e5aa4b935a7908a5ec487b5dc975a8d9a0165d7444b5fb92b23b297cd0f0ce9a22f8fb107ac1ea22f93f5016cf1201641475a885a65c1405b11281462e4805a3c583c2500a39a3178ecd0f0c44a21e81462e4805a2a18f163b88aa6196a0668e68c5e57c8d463a9889a2b08e8a39e8a8694083c140dc25a8744ef74d59705051c44a0168f163b8862e8e681465ff97c25468f126008e4e8f990ea822a07e40d41473c48ee23c5844a21e8a8601695f23bda5023a08c5e8e6814639e94061128f168e68ee20f0c62e0f093ee4fc93fa32ca1466e1508b4039701413d2b25c38a7a40395113bdc89a317a39a3a08e7a07a4ecb31d972e32c416f4d5929d016c87a1128f1618b865a05b96b23b2951a2e4a0660164ecb3c498025ff8ee2413a66e422416f3b88f16112887a3c4865a2a195f222689f69888aa605b8b928198d463a28ea75ada6ea5014d4735194093a2cc3a196a06609a862e3a68e8a39e8e4e4fd93b6340a11e44d416f3b8844a3c489f69888a8657c889a18b816e07a8f1e3b8844a3c489f69888a8657c889a18b816e07a8c3a3a98e9a0514ea73c5887a196826a27d8a862a98e8a39e4e9b3938c3a3bd8e9a42b90b2407a08a43b8ea69b2897e2828a7621697cd351d6ba169971d07ad40a50193164fd84b6351416f9888a8684d824a07aa29699b909260197ae5fa951e5f6971a3b289ce1d5814a37b816d424c23a07581b68a5824a99b82a642492a65ae97b25fba16a27387fa9938e4a9a85093393907e5a997ce410979d41fce4e34090ae822846644d814a5344f1f0b2951d39ec28e670487b3c48f1e097844a3c58e7a60092964a68ee22a9862e19697fe5ac89f60a3887a500a3ce5f9a37617ba2253c7cf1639e844a5468a8657ca8320a389f65ff98023b8862e413a66e92e940220d8f1d413d6b25f9960a29da3ce810940243a9a8e822a0f24f150374f19a8e4224ffb8f396b13fae1927e94ef731d8ef53ecd6a68f397cd1a7c69e1a6948d3ead8065ae97ee5f28cea5ec4f7331d96a65ed950e5c28f725f64fa351b95ba564959e562935656f4f8352aa3ce5444f7329e900d3cec6ea0714f3351b82ca4d14f1f8e69a593bdd3f65f396a68f397d9398ce6291d971d3b3c28e6964e7b39e8f161354ecb54786aa5c64ec729d900d3a8e61a9b24e7b1128f1639e4e8b24ba3d139eca8657c8e7a3a0c28e08e4e634968e6139ec4b668a828ea0c9b4e785822230e940539dd8e28d74e6390794d1395c2164f14e1b23880d21359a351b8c2d24cd8a1e32ca50243fa422160d01a160444b11286e23c48e1a15b82de4ec4e1b11286e23c49925112ce5627da2461124d3b09782160ad813e3cc938531fc2167839f860ad444b2a18e561128f1257c889a27d8e1a1b88ee234ea6223988e7a373a63a43f90fa41290ba87c92da5108c7e4e14e633958ee211286e23868f1234e865a18b8e6212c8c3a8198e76167a10619c82de4e14e632a195f2371883693b4d3b2a1862e34e8e623a0a50239ea6e243f901a412a1f245094413a0ce7a3738e828508e893a0cdce87c91ce5064e7b0b7944d34ec65a2a195f222689f60978aa618b83c2940a1ee12c8c3a3988e7a3a290fe43e901a42e8d3a2e982a62a7858245087e61c492ce479a7767fa4e7b371828e6294e770b793cd398c2de50c4e57395a7ea112a66e9fb8e1a1b88ee239889060b4955254aa6e237390fe412960206d8239398e7ea226a7ee2a182d254e955230e8dce2a790161fa952a9409545395cf121b88e2b0b782d24cd4e1b1b88f1638689fa9fb82d28919565386c6e23c58d4f3c48d4d37ac3ea353c2de5184c732a188f257c46e3196844a3c589f63b8862e1b8a06631c856e1cc84b230e8abb0b7938a175867a44398d643b8aba32ca6224e64c7327da2462e6c9f63b88b9a81984c60b78c8e30e8d4e4ef98d6340865e42b8c728d74d4f819a6224eea3e643aa08a44c936131cc13e1194b9b8198c6d1b8c44a) (ReplayFast.packedGroup 6 0x2a1805a3b88aa618b811e3c5825a246840210f8e62112838a119828611f846230d8cb239e8b9243aa08a405a0f2373967d11fd4aa541951229f9519119d76e5ad971a40d951d100c91a097a2063ac8401096cf1604780fa07a836a2a1805a3b8862e03ca50212c846a3e88e62096844b60197ee5ae971e54897720a18fd1096c38a398825a97d844a1188c3632c8f721d644635da96b24d593c5112d50e54684c2680425b5db97fe5fa97da096951d0e2d7c65f296a25428ef65d6411f03ea7ea07a889a27e836a3b88f1604788fa0e2846218ba39a2269fae11284660a1846a2e48e7a1c590168828dce4438faa83c967d119c2865f2979a4ac96a2393900e410a1da5c144638e697ea5eb97c629c87162db90162e9828e371a155112d50a52a95065448cea547438b8e697fe5f097aa5f9960a405411f0da81ea3c5a39a31780fa9fa8a860168aa624680f203ba842137994665b828e871813a17b85f6043a03e4549ad25a9814a52a40fb07a811e0da8a860168ee218b93f250289f63b2940632c90fe43e901a42e838a8e08a7a43881ea047836a4fc8a860168ee220780fa4aa438b0da811e50294063b2811e0da81ea4fc93fa18b8ee232c90fe412939237391ce4fb88d62a1a5023a641eb3c4838a07a87329fa43c702c9ffd0e2c62e3b8836a3c5838a07aa7ea24188f20f1889a01680ca11a844a60197ee5ae97de12da6e205290fe3d1819d112e7ea23c844a30e829e41f97ce5a98ec65c2444b9fa88f222680ca5f684b605284663cf819d0f1d7fe60097aa5ac97e65f58e4e2739042249875606da2a682793c507ac11e0da8eca0e2829e3b88c7207a438b047836a016838a9fa873218b8ee20da8f16016811e0e2a7ea23c847e1bd951d0f0c1b681b438b1639315047c2ca3c4862e3b8836a0e283c20f195221b8811e542a3d68f990fa42e90fe406881654388d62a189e201690e208784b6533a49a03ee5021f98c6a03ea1e22e143c72a189e2016821e2b395f21ed84610f0c6e23c5838a047821e0da8a860168ee254696b25f08ace57ca50222687b65f5a4e21fa8dc62a7438b3c486e20478f16087836a2a1805a3b8862e1e78e8a2b395f2940889a0e2844a08783c25ae83c65f7438b6008ffa5f9428729d8389047c21e0da8a860168aa61638f1227d87aa24b90e2431a13603ea1e200a802e02c8ece7ff8e1637f98a60a195d68678e621b2a43e6bd82ca04747ab3c4805a087858e1b8836a3b8862e0b2879f3e095211bdd51a54895125438c3a29d8ea234046e30da86e25f18f165ff821e3c7836a3c498062358a860168ee22b386f69408a0e5f68c7680590ae4aa46f70da98062a1805a3b88ace94097da1fa8c7643046e3016821e163836a3c7458f84d8acd083de0e41e820d0dacf120da440385c84029bc86c512ce792893440307f891a81ba2b281d436b196836a3c5840201684b216386f61b88c5e9fa889a0b484c655a953a30e879e03ca21a54a8cea554479f137994651f831270746f716384b23c5836a9fa84020168ee231c87321b882a684d80ca0b484c655a9552466954654aa6e237389ce30e90fe1e7904a2ea960251f81b603a80de82681fa86b46e30b49565163c4b2100992512ccf160daa7ea1008a86016a17207fa24e15ba06617b80a659da82e9e4a2b28b0a06e492859e653447f893805a31ca7910dac40238a836a1008a860168ee218b8ace84da50211f84b20b793ea4ec943251084c68cc8d3a44093ce3f886629f744b33c58402353447f2a1805a2b3a50284d836a3c584023b88dea0b7943251092ea4e144630a3a4b90dac4020da43c737383c510fcdfe081a6f282786f697682861638c2e216440318b8ee2016840210f8f1611f828e27ea6229fa8a86940a50a2268aa6827806604e8802043a532090a1c626f8e4a2258c6a11887aa1b892da8478ead11fc28e12c84029fa805a3c5847e24687b68ef87c603b82a63a789fa090a15238f8e726428a8683644b30a38f16100805a9fa847e24680f212b84de31787b68ef80ee10f8a863b88aa618ba09e11887aa1b88c3a12c996e17ba1c511fc47e19649230b491611bdc0ae1bda83d216ca6236fa5c511fc28e18b8ee2100843e3c5a13611fa7ea1cc89220a98f16100a09e10f8ee218b885a1ea49233938e9e1a1868252086e25249496a1aa09d216c26a9fa89fa2a18aa6209a83221685ee94b8a61216e7ea09a8a86209805a0198c3a27e8aa612c99a21379d7a0ef8a6203782427259d3a7b985f607e9eba7a7a1ad1eacc6e24844b312c8c3a790473320da3bd1b8c68619e94a632e93c511fc4023c5843e3b8862e118846b0a3a09d118c47e11a443f7eb84033a7805a3b8862e10084623c5849e10f82de25582d239389f62a18aca22680ca4c4866e1318c8e3248dfe1b8931e287a33294090ea43f931a822900a3aa897225f879a1c4a40a92e8ece86d46e337f84c619b89f6988a1364c8931a4b28c763b5875644590ae43a902a))))) (ReplayFast.packedGroup 1 0xdacdfe0818591096d7b23b997ad07acf02519411f5bf8e6103ec0b6502405b3c481ea03ea21a03ea7ea22689fa07a836a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,1705716888382521411653671),(2,276136600307031751799606276),(12,54077071),(19,34418554940),(21,17622300164668),(22,67486397),(23,14315832778760),(32,44124825),(33,32271058561),(34,28507736741),(35,3392910798750775337),(36,3947875437662217),(37,8316450161850417),(39,15283963385482),(45,16513109392920),(48,8142874722520711),(49,29851490987),(61,22588495497),(62,8953343619923992),(63,32407622278),(64,26887663753),(65,4439367835583091343),(70,17209723298955),(71,17479759379519),(73,8811378326189199),(74,4511425704497862283),(75,104107),(80,11566118371880),(81,7190129068241433),(84,55399466),(90,54082703),(91,1505719957837777234463),(92,6626091433228329),(98,7331292315717692),(101,4185967232827815977),(105,9714466960714244),(106,13357122403989),(108,3501067695725551241),(112,2021310158606191110),(113,116901),(122,4581014127719514648),(131,1163494791869155569635972),(132,2290824721524350484),(134,63292111),(140,5047132831443332116),(142,40183944),(147,15285306873482),(150,8950591749656640),(153,8811378329097355),(155,28496965781),(156,21380013195),(158,6838640511356036),(159,32275028708),(161,28507699805),(169,105667),(171,11442631629916232),(173,21381065870),(174,25543128214),(175,49888910),(176,6838846670838916),(177,8316453934626872),(179,15414409099328),(188,4042487292416270912),(189,5372203513187933706),(190,3699591022661129),(195,10351840919839271),(197,10280715587439108),(198,86181),(199,59855013),(200,1035020967604187319817),(201,30645766788),(202,59853444),(205,7826077127376555),(206,12674429056479793),(207,32139207335),(208,10351222039006726),(209,4186672297880359484),(210,7825802244214951),(211,30917873831),(212,30914203270),(213,21246310465),(214,30917873286),(217,16867866544299),(218,24608591001),(219,1182883855357919393812),(220,3699790403674115204),(221,8354662770101289),(227,8175717244237865),(231,4583553116718301765),(232,62246604),(234,34150089262),(235,2292234639026452535),(240,41759253),(241,7930736203600519),(246,583790357659621244750611606),(250,17553048041119),(253,16039733695110),(254,48846474),(255,61429386),(257,14311925770760),(270,13766481482372),(273,10351223251427879),(275,27424534665),(276,2021312224493325861),(278,67230437),(280,1135086786220442372833311),(282,49639065),(283,17484855968296),(291,2953787186055602265641),(293,21380776500),(294,16865849068186),(295,16513920720961),(300,27690611337),(303,16522783277105),(307,28506688165),(308,8317830725400625),(314,22588494409),(315,12942921240636),(316,16520780027977),(317,1035020967602979360265),(318,25012299413),(319,32932195507),(320,32528492178),(321,32529540754),(322,20217631886863),(325,3392981027888591413),(329,16792832002101),(332,4402949392941738532),(343,4403895599917593),(346,5299931857844981254),(347,41759284),(348,22969371628079),(349,10911423485731878),(350,16792828323893),(352,29497453746756),(353,25682597543),(354,4258024414824658982),(357,8671810542988950),(362,2953787186055602790441),(364,10915890115400217),(368,32271041073),(369,125605),(372,11052161512006698),(373,26267918565943),(374,1182791668381598900250),(375,11056285351697946),(378,4277237836005866171),(387,4258024411576164878),(388,64847518),(390,13081982624938),(391,40184968),(413,25012288575),(418,53578411),(419,58801304),(421,17693038444175),(423,10874739785275),(424,9023990740877365),(439,25550741569),(441,9058701609640652),(442,33077702821),(443,2254040225876890908720),(446,4258729339753898044),(455,11406618723912196),(456,8847113526531722),(457,22276404709925),(459,1140123200426818990326938),(461,55939717),(462,14664806508676),(463,28642194053),(464,14595962014340),(465,15695472822345),(466,8670227447515785),(467,62236869),(475,32927468169),(477,8671741968469127),(478,15833180736585),(480,33751685860),(483,32273425033),(491,62759601),(492,31327619716),(501,15970888681608),(504,201515),(507,1163698193149439382459524),(511,32408182473),(513,32131618447),(518,22829382801988),(520,31858448010),(522,32274486981),(533,2021454951349243401),(535,2996110820121608),(536,15414528606772),(537,30115921945),(538,3529349439518312521230),(542,511884505812878303862655582266),(543,4259573764684042300),(544,8670640303837831),(545,62496963),(546,14321487285390),(547,62773993),(548,31863181509),(549,16383071587470),(551,53565065),(552,16524542845640),(555,8952248126176799),(556,8317830725400585),(560,2217325611705092038168),(566,12393710260369481),(570,16522794080329),(579,63292109),(581,54087311),(584,21918941748),(586,14821020293719602),(592,2254040225464574048298),(593,11970670340647492),(594,26883461766),(595,11970670340647444),(596,11970670339852308),(599,4403017963148443672),(600,8811239547181722),(601,16799419706004),(602,16797136160916),(606,34288006815),(608,4294053211561056828),(609,34424344729),(610,7588219999861902358),(645,1035021001272032513545),(648,64342227),(649,7732475925962986522),(651,53561999),(652,22588497545),(656,17281662946454),(672,8597929985077813),(674,1144938071127784680146074),(677,12393708111573072),(678,6651790070376341006),(687,24472538767),(689,14596634151561),(690,30256771280),(691,26885304457),(692,34418831568),(693,43859087),(694,55390856),(695,2021525599668948495),(712,17484864356936),(719,7367579016694916),(720,605636532147061690232368),(724,31326310597),(738,605636407631978352910398),(743,1163965996043620923822230),(744,17484867502676),(747,4620181770076521634),(748,34141465755),(750,8354875116201114),(751,17626474074340),(752,213845),(754,4367979984651125922),(758,11689679224095309),(766,64311461),(775,13484419343480888),(777,15415736553503),(778,12991844585877581),(788,1182847227120903550517),(790,11218622136896),(791,63036108),(793,59091664),(799,2272685339922968159364),(802,17484865405516),(805,16317847544457),(806,22995090575),(807,27432946341),(809,4511584128113225),(811,16592452820685),(812,6849983777410947644),(813,3753615057550068245),(817,2365369490963500667452),(818,34154340046),(819,32126883466),(829,15420832913984),(832,12956662100189775),(835,16934843550870),(841,4258096021056289852),(843,3396511158398374418992),(849,8949357889486905),(872,199463),(873,32932193941),(874,6836922118378628),(878,4602130050980603538),(880,10463783487561),(882,8636489277220029),(884,30914203279),(885,8460704588861608),(886,34424350421),(896,4620674625356528802),(898,7893826718958137),(900,8142461599575702),(902,4330783352704753689),(908,34423820439),(909,67234024),(913,41492102),(923,2319469931393192907426),(925,16449505416863),(928,49623688),(937,12527378399289),(938,13449243308649534),(939,13449243308645438),(941,22992723590),(948,34426713278),(950,34426707134),(951,17557085609150),(967,21238939673),(968,13766482530950),(969,3392699552119420942),(970,34289607384),(971,11567329783945),(972,11566118371368),(973,207625),(974,64598181),(976,217873),(978,221969),(979,32274502821),(980,204565),(981,215833),(982,16791486146613),(983,32274499755),(984,9023586195264049),(985,9023988857634869),(986,41759295),(991,3429009824908079669),(995,6489096433257451560),(996,213805),(997,34276720281),(1001,120485),(1003,13378874296015425),(1004,12803062399551),(1005,215863),(1006,196407),(1007,61165733),(1009,41756302),(1010,211771),(1011,1809848127610818949571631),(1013,58834584),(1016,222017),(1017,8951004062325824),(1018,6838846670836868),(1019,201541),(1020,27017947271),(1021,4620287116361421474),(1023,54106255),(1025,2198555525796520553007),(1027,1182883854808692582943),(1028,213837),(1030,219981),(1031,211791),(1032,16936052304039),(1033,119461),(1034,217935),(1035,195425),(1036,3842321375841801),(1038,34420634260),(1039,174921),(1040,1182847718875460561428),(1041,34420674217),(1042,219989),(1044,4477016615448117),(1045,7083676930625537058),(1046,8811378329094810),(1047,208745),(1050,86065),(1051,220001),(1052,4619017309665665077),(1056,6732746083607690),(1059,1097585026463819270525060),(1062,101029),(1065,5588935808879710742),(1066,34418830032),(1070,217969),(1075,8812409389685402),(1076,63822540),(1077,1025597568283200200196),(1078,32931145362),(1079,4439367831945810567),(1080,15147331818117),(1081,8495405637407428),(1083,213885),(1084,32810053815),(1089,605636479971047367548990),(1097,41759368),(1098,99886),(1100,13449174318350895),(1104,44593094221),(1111,4401786243312019976),(1114,1681505132091699915806),(1115,2310319543990647855),(1118,64345812),(1119,8811238468959898),(1120,15966584522793),(1122,4620002473168928828),(1123,4620282292405036565),(1125,8354667072948872),(1129,62771889),(1135,11565446801555),(1136,4295746323644473904),(1137,3392979916565015077),(1138,1182883853433364834836),(1139,23380213668425),(1141,8598137351514165),(1142,51199119),(1144,16247776436388),(1145,17209721459866),(1149,4258024414548883464),(1151,55918233),(1152,1755833661215256374837),(1155,3717592870756048910),(1158,7613590856872596),(1161,27563474580),(1163,34424082089),(1164,21917630518),(1168,15419375140929),(1176,13378874286306869),(1179,7331292323072080),(1181,9019453372170293),(1182,13378805574976060),(1184,4294053624697379882),(1192,54625950),(1196,28507678796),(1197,14588955633695),(1201,31730014915),(1204,6904026835096483900),(1210,4512204749314607),(1212,2180107722959275461180),(1215,34279360187),(1226,30106267672),(1230,15415080435766),(1231,2143215219699798538288),(1232,6415121008323112),(1236,8601642184820789),(1245,23380216818244),(1265,32260022326),(1308,9024135444410579),(1313,8949358678801950),(1327,30106223156),(1330,1182883855358450235447),(1338,1135521116681964424876182),(1375,27693751942),(1382,605636479971047367545406),(1386,4620287666788324002),(1394,9023511049881728),(1396,8458290648621608),(1398,14864787777672),(1404,59095248),(1408,11971292036370964),(1409,22995357327),(1414,34284598943),(1420,14173287538240),(1427,1182883747329690074159),(1428,8707408576991897),(1431,17482428506735),(1456,31734471363),(1457,4620001642060731941),(1458,22279223282185),(1459,8952244904952383),(1461,34423033560),(1462,29031207047),(1464,7890179352199732),(1465,34423826073),(1467,15147331848357),(1470,34426680991),(1477,34426682555),(1486,64072340),(1487,32405548713),(1491,34154317454),(1492,8952248134828598),(1502,4367980190407951522),(1518,48050697),(1547,34423795353),(1549,8316453102055473),(1550,17625398757588),(1551,2310318100881632815),(1562,8315629300951060),(1570,34154332289),(1571,32805067460),(1575,53565060),(1576,32801903255),(1581,6904026833889040944),(1584,16585060600996),(1585,3429363182604941365),(1589,2310319204286102576),(1590,15349722469540),(1592,62740111),(1593,12528839324201),(1598,53546628),(1599,1755653030361663041077),(1601,4619544387520626741),(1602,64333987),(1604,7472030078289461),(1606,17622424167556),(1607,2255782324950038069),(1608,4006810747158736009),(1611,4617501627497338388),(1612,63824109),(1613,16241463478328),(1614,16522792720992),(1615,16247776433189),(1616,4257672983957547061),(1617,44124809),(1618,4617960954137702453),(1644,9023447031171200),(1647,3176525667124668965),(1649,17548612031647),(1656,14311925762056),(1661,6274934910249520),(1663,8670640303840903),(1664,4477020377225776),(1669,1921998196476869644842),(1684,34426681015),(1685,32132910735),(1694,32945591500),(1697,34289602713),(1699,48050824),(1700,2180467588098120782405),(1709,4258024414550480910),(1713,16243075667108),(1717,4617888243273195039),(1726,2051559162478328624266),(1731,13836281530521),(1733,30104666158),(1737,1681830089650018995237),(1738,2179928144054429436436),(1743,4620001647728328740),(1746,9023439096537643),(1751,6626916070092853),(1753,43862665),(1754,7330603511881781),(1755,67193481),(1756,16792828061749),(1761,11688991352199753),(1762,16522791658048),(1764,32795855413),(1767,34154340069),(1769,34288793247),(1775,64346835),(1781,9020142183336064),(1790,8601228253153396),(1792,62212745),(1795,8316593792698430),(1798,9057804894703793),(1801,9019454977501744),(1808,3811562971044455161421),(1809,26887657097),(1816,2236279510273802961521),(1818,8952244108296216),(1825,7895482428858944),(1832,9020279622271038),(1833,1921997983236976035849),(1842,4619860497108357181),(1844,8601229862164533),(1846,4620001647718847525),(1851,537784776899354872369929769),(1860,17209454072986),(1874,12942928595000),(1886,46484105),(1903,2365583970761425308180),(1904,2365478844541708590153),(1918,8597097001539109),(1921,15418168782906),(1924,16451926592683),(1926,14321487285419),(1953,17622441762509),(1954,16246161098813),(1956,4583551050282745895),(1957,8315765919869461),(1960,158763983572918554796940885040),(1963,29847547545),(1964,17480430464142),(1974,8636831934548116),(1978,34274623118),(1979,4258729340560791632),(1980,16386434642598),(1984,3537026248799969317),(2003,28362481289),(2005,3392910653373043239),(2010,17548748608671),(2012,2199422119911302156368),(2017,1912738515754624294532),(2021,3396511158398372583984),(2022,32528492181),(2023,61437099),(2024,122539),(2025,49888918),(2026,4295746327954907708),(2027,49626777),(2028,25550470806),(2029,27698740883),(2031,8495681052187332),(2033,27836912270),(2034,181077),(2035,11971289486223892),(2036,13353362459780),(2038,27025822361),(2039,4583548983463936536),(2042,8847113526539938),(2043,1088250721305268557792410),(2044,65885834),(2046,41757838),(2048,63292124),(2049,16935246204054),(2050,16513092575768),(2051,34548834984),(2052,8811378329081498),(2054,62215818),(2055,34424350933),(2056,53310635),(2059,32932193938),(2061,16796194261652),(2062,29175148198),(2064,6849983777411741756),(2065,6849948454386434613),(2066,28628561032),(2067,1173622339608992046633),(2068,29039080084),(2069,29173310630),(2070,29032788628),(2071,13414058937318455),(2072,158763983609432858009000765972),(2073,49114783),(2074,215893),(2075,41759380),(2076,131297),(2077,6836921314907270),(2080,28637738137),(2081,13449243308622391),(2082,211839),(2083,64309892),(2085,30248350868),(2086,40184980),(2087,48050836),(2089,6886012574027243039),(2091,2310247732943550005),(2092,6849983638758523451),(2093,2217922837779799710874),(2094,28361698446),(2095,32274502889),(2096,17556546614943),(2099,23932512403),(2101,6903987312525075478),(2102,4511353542591983236),(2103,566865534806481813436712090),(2104,34274623126),(2108,13449243309403679),(2109,4620674419475448994),(2110,55930521),(2111,6849983638758520373),(2112,16593392081550),(2114,59093200),(2115,8947705527435806),(2116,34274623129),(2117,67233943),(2118,10913279717174822),(2119,196465),(2120,34418833624),(2121,34420649625),(2122,26268053304887),(2124,8811376986659482),(2125,59087561),(2126,2273154701721233337481),(2130,115408),(2132,64828052),(2134,66940575),(2135,22588494470),(2136,14595412535945),(2138,3500503713500958852),(2139,25543128217),(2140,49888921),(2141,50161323),(2143,16383207119558),(2144,3970782161138690180),(2145,6633810856246811184),(2147,13449243309435966),(2149,4620001779515423285),(2151,598288106006883776978568346),(2152,32946379498),(2154,23666706056),(2156,16589230019214),(2158,4331810379952923802),(2161,8811378329098372),(2162,65893547),(2166,48050709),(2168,13764333998724),(2169,16039070225028),(2170,2272956331818946997391),(2172,23381421615641),(2173,14680696061730893),(2174,48053902),(2176,53550724),(2177,27824829063),(2179,605618033157360828066372),(2180,3429363253768696981),(2183,5047131594090096648),(2184,4040793278797349406),(2185,8811377792988308),(2186,34273574554),(2192,4331810036355540122),(2193,29032788616),(2194,64828040),(2195,41759374),(2197,8530729726726818),(2198,13449243309407287),(2200,34288816344),(2201,3699790403672804484),(2202,8953628183588521),(2203,34423825065),(2204,17625266892969),(2205,17625266868889),(2206,300138674135202012910626620570),(2208,32939020485),(2209,17624576897684),(2210,28507738309),(2211,22722979975),(2212,14866129954951),(2214,16383207118025),(2215,17556546616507),(2216,7613590855297156),(2217,1182883853432964804127),(2218,67224280),(2220,27824827531),(2221,2310249450925222425),(2223,67224217),(2227,13449243306260015),(2228,586260312361920717789430946),(2229,17555867409094),(2231,104595),(2233,13378874293663803),(2234,119979),(2235,13449243307570735),(2236,62740106),(2238,6633810993684193327),(2240,8495405637407368),(2241,28494080658),(2242,32931145365),(2243,6147422235541944380),(2245,4758337232893643780),(2246,62212740),(2249,15420046226005),(2250,23380216818196),(2251,64309909),(2254,6849983638351935547),(2256,11759150178277902),(2258,29577264788),(2260,49888915),(2261,8175717253204072),(2262,15969947823752),(2263,25550470798),(2264,8847524773337796),(2266,1737170462747014487591),(2267,54075014),(2268,121509),(2269,7507628377325204),(2270,15406063711796),(2271,29584632453),(2273,4349084185837261448),(2274,30254925972),(2275,8495405234754184),(2277,32805857988),(2278,32265787968),(2279,27410094656),(2280,3735817413582200452),(2281,12393710260367437),(2283,2180108781720246972981),(2284,67224277),(2285,62214309),(2286,16520094734872),(2287,55937177),(2288,13449243309403695),(2289,12393711870980176),(2290,12393711870976073),(2291,2310320025827830297),(2293,7188484778655774),(2295,32122162831),(2296,58531465),(2299,27690344070),(2300,15415752818728),(2302,20218434833935),(2305,10351222039006729),(2308,2365585378145981462581),(2310,10351839440555529),(2313,7472843820673088),(2319,27690303503),(2325,4582205921134403103),(2326,24471752335),(2328,30106253376),(2329,17482428505664),(2330,15829951401609),(2334,16036109831814),(2335,31327609481),(2336,9330737541040644),(2337,61164169),(2339,31320527015),(2340,95403),(2341,104583),(2344,33603810979),(2345,121515),(2346,10281334062729737),(2347,24206461151824),(2351,55937172),(2352,61170341),(2353,8811378329097375),(2361,6363595017655728188),(2363,64072388),(2364,7516516383613558861),(2366,64072345),(2367,25140474510),(2369,32927468164),(2371,6412437603778614),(2375,15421658409025),(2377,26887659145),(2381,14664681468548),(2384,7755155661992082),(2386,7507624615810182),(2389,13766487773828),(2391,605636534014242895994942),(2394,16933634019990),(2398,13378874294442549),(2399,8494098757800584),(2400,8177645701632135),(2401,4041780021495364120),(2402,66975421),(2404,8315765930383413),(2406,11757088458443807),(2407,11757088459230239),(2408,8177644760814215),(2410,1182846522605064448532),(2412,17549017314986),(2413,4620000817442748977),(2414,8811378329097365),(2415,2106899606564699736713),(2418,41492105),(2419,9058972856847502),(2422,7297136859622022),(2427,16522764386865),(2429,17479744419392),(2433,22962928651278),(2434,17622442811081),(2435,3970782154280478853),(2440,30255718093),(2441,2953788875111891234863),(2443,4041778093449574965),(2444,28642218649),(2445,28637755033),(2446,13378874294460981),(2450,32274499747),(2451,1182847719083229604372),(2453,8945497771111967),(2459,55915144),(2461,31998188233),(2463,529875341137587553456132),(2464,16387099433670),(2465,1140123200426475392943258),(2468,12798482479669),(2469,4403829691055138876),(2470,16519543431744),(2471,7261737586036800),(2473,6849983639568040508),(2475,53565093),(2476,6886012574018330143),(2480,64309897),(2482,6849983777409644604),(2484,32946903764),(2485,4438204754808360086),(2487,1182847719701704632852),(2488,13378874293660213),(2491,32943220915),(2492,48055961),(2494,130785),(2496,310085905486925885401491988),(2500,12805892547722),(2502,5588936221332884502),(2504,10351221367918095),(2505,34424350873),(2506,67224272),(2512,48846479),(2514,26199325977168),(2515,17626460673695),(2518,3898195765886259332),(2522,32936923333),(2524,104643),(2528,30104643608),(2529,58801204),(2531,13766483058313),(2532,54075017),(2540,31316856463),(2541,17693180533951),(2542,25549422234),(2543,13449174319686254),(2547,4620002472362049596),(2548,52769415),(2549,49901215),(2550,25146769049),(2552,2953789297324354988592),(2553,6363595015633018382),(2554,59089049),(2555,66962073),(2556,8988608281543842),(2560,123617),(2561,34426678943),(2563,8672016845615316),(2566,7826077123966635),(2567,17625256383129),(2569,8988607600222882),(2571,67478193),(2572,63036113),(2573,25684423319),(2574,63036135),(2575,4439367835569164935),(2577,63000625),(2578,4330012463664752158),(2579,1376592682942696028213),(2581,21381067406),(2582,4439155627148529817),(2583,16035438998164),(2588,27022144150),(2589,17620688266905),(2593,17487022105231),(2596,3897946999360131204),(2597,40183955),(2598,16933231366806)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27532,get4 s27532 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27532 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x493869a46e466f0c1830a016865e186868219b91b516bd28a4bb868616b46a319392e516bd2ee08d8482484928a1a492e61938eee39386fe16b8fd91a4c59e1a4923d1a1c68619e866e461923e819925516be08a821933a0b79145129d18e76f9b1d08dc3060bf84a60169d4a129805a0bf83066b182360c0830a1a891ea2a1a0562c38af22b285ae84846a3129805a0bf83066b1830a14986a20a086c91a8c2fe0c2851728285151a4c5ba9bc9145129d28a4bb92e63bb92122c582fe2bc830a12986a249d8de2076914616e83060c09d8e7459e1e10dc43647444a70c182fe0c0830a24c8f1a4608d5e388802e6b142371b9805a4a292ee08d859e4b985d64478fe23bb862e1a4865e0c1830a65284a624c46e70bf83066b1830a08d85261a485621b9928a1679d490ebc64e0eb46e72ec86cb2a18b0e00f801a2bc829a646990a31985af20f86e508dc69215882fe0c0921248a91f22ec805a2bb85ae639912e468856e27ea2be82089566c3a1aa0f791621b28ee248291fa4888236387a4a224989ce29087528a94aef01683060bf9d491a4c69248491f201686dd1a4c2fe0c28692016928a4bb828e63f46931b783060c2861a0bf924e4a984e61a498c67a3853670d49330bf830246c98c23c648f71079c3d228c8a24ea82de5ac48a3228856e53048a30b496b1221c202385a83e09248672a1805a8d247ab37b8d351c3ca368d8470b460876e38f47077329f350a9cc2a1ea401f007870e1c2870608682a51c3c2e2007c01e44f82a61c1821a0ba91491c2c2de4a447072c28aee315801e9dc96c21c1886644f47079dc96c20ba9241057c42e70a404338a918a75b841e79f403b1bc85a900bc28e3d6401f00b82a62aa9eae007870e24c870a00e8aee9dc87060108f128b58f9605792a22259fc6228883a3b08eba29892fe0a2832a135867670340439dc87061c28a060a98aaa24c8b9a07f89c6385856e2c482a62aa9eae01085020078aee81b832a0a385251c1e7720a98aaa0078b0a24c870a00e8afe2bb8b1a2e68e8a1c18cc29a0809e81b832a0a39ac51c1e7720a988f64b182a69dc88f62218a061c18aee223a3be32c4e8b9dc84d60a988f62218d4a4b14b9b0a98b9a23d92a12c6ce969dc870a0a9a2d63a6802e00e8f960578a067a1912a2c28b122c68afe2bb8e8a48791667189ad53a6c48a44a4e979dc82a61c2a2d61354e8b9dc8f964a882a600b803a0579fc61c2a2d62819e8622882a62c48aaa7ab8042140801e24c803a2bb809e0ca9ac639ec28e67d4e771fd8bba213467f19f948a5898686587467f39d867e9154e77540868253d4e7319a8666528473b01e85c61cea035398e34aa13856d2d0c64e2d04e5729ba55d392cc6620da389344c4823448dd938ad18a103842a77c47bb1e987ba2714dfb9f38dfa735841e6ff4dfb105842e77c4deb076a349341c8be22d97a9262c98a7969e6a3389e6d262c98a3418cee79d498b2629e5d376df7233f8d167e24d1333c8d227de4cfb33e8d127e242f32cf82f134ac41e6ab41df27b81dd31dd8367824a7f42696ed077c1de98348a72298a7e31d90ae34a4a0b6d78a0a14e850e6c048c3230937d372c9fa323a07536fc26a1884dbb8b38c7a12898b5353ce529b74d3b30d88d61a984a231e8dee7a84d371a9916d340c4a231e87a92dbc8e62db47371cda08133acbf2a1c9b0e03c808a8d64cbf2be8bd237ea80d32ecd0678b44fb14984fa15e4cb360e8e41328c53a6ec4c93039a581323c0de5b64c87237a3c92c1cb0653a4a6729a8a664ac4c5b0cc8c591cdc1da1cd8c8530bc4e61909eb52eacbaa0b88c2d2eacbaa5154c833948c81321cff27f44c83190a2b531cc5aa7cd4c6f16a9eb50d3c642904434b0d3a48e0d28ae237e9471316db266ee4c2f0b295592eac2d64cc41f307c86aa835a0f116cc5b21a98fba8964b9b476974d2e5c5021494b8b929884d091cda680b8b8a0914b933028cbd2e2c0263c848171249ced0d4c8160d44b8713084a255b400b32180092dbcc7a2e24b47a07965289b48032818be68c080ee0388046055880286c4b3f237a69d2cdc8ba5f54b07387a139262ccda798475f2aca45a82e834907ddfb636e400b320800a07d875e2624a8b27a89965b58a892b1ceea5c74abb31692a52a7c6ba25ec97a39d9f6929fc8a67104a733b98d010c8ccee0c84a1f01c8b3d286cbd24114a0f96f8ac5282c53647149e32c98f8d26bc3b63cb499737c8dd9255c05a82548932118891251c9a6867459737e8595216c54666f481f6ef8dc9205cdfa40847eb193a04d049c9ae04947e718c92011eacefe7e540570159e3d16acee201544a712985a91e7c6a6817475b22e97b51d5cb96365469f19b869d1ccc2e20ba9405177ca1228385dd1bdc9ca90946e32a4896282d458f1afa171160c2e64cc44df0b7945511fc05a1a344673118a7a3a5444b93e97e110fcee632c440329e8401016c05a81c44031c589ce373a30e251438b16090fd) (ReplayFast.packedGroup 6 0x1659882622868279185e270945975fc84325999a524f186720b495569d38f2e1ae9ca1123c14e13588a25fc843297b8f1a962848e263994e16e859e0a3945281493c5123cdf62ab8a9209a97f2a06896217486ba83099c607d86e20858595053c4d62a497f261f865210c826a97b966601399566548f1a3998962804985e7da814e483443322897f25e28636599866697b865a10c85aa1bf859e12393c5174c2d2555448f5e297f297b9666192987e1968e5216a84321bf848e16e95e25149fda827a0fa60781b6410986d10cd7f2192865a16a978a61f96660fca5ee3f68fde3f28f9243b85de174a0fe14b84313cbcee25be98893cac4625fc86ab0b58ed5118c8a200d8ed63b8805a2a1a7ea9fb8e4a22682d260097fe5f98dce29d8f2a4f184621aaa25a403826a44391160a68bc240a81b6254894e580896e5eaa13623e97c25f5880e9664f2b9fb98023938e4a5f9a7ea82781b61958a76373889a9938e8e410896e43a97aa407a13623e97c296797d53c8c63e19597953bde06e3ca91253b5cf2207fa09a3bd8ed65fc8f2215b80368938ee206d81d607381da3a897e65f588ba92b90662f09fce5ff4ed73c8a7ee3b54f2b07581ce0298ea28db4f233bd95190dcc1360dc4ef73bd8f229fb82ea5554f23281a05a893810e00d8b42029a2453bdcef63b595653c4c0362d04e4b016a4fa8ef81da1cd8e4a9da4f03393864e9c04ef73b88ef652786823c088a2558a09e393864e83e81b69c0954d3c0cef63a793c65278ee22288f0209a8f1a558805a414a0825534f034f188a21678dee53fa84a8bb86323f34ef73a78ed789380363c6886627e81d60738ea29e4a24522ac8aa45b897e593403f07f8ab2029a4fe0ad9eb200f90dd09cc272011440b0548ed6103840a63a4ed7654841663749431bb894210492f27c44ecf01d8282433a1c53b2c41e7544ec73b28ec679a4ecb103842a7784ec71079d5d3acc116027a495372c5aa7d043970a4a5b908adf2271d842678a40db08a839692080d9308cc222c4401f0078dc91cdc01e1cd4ea3007a3a1200c01e2004a8b0078a89083c01e0834c7f0078c7d0f6c01e0f64baf0078bad0dcc01e0dc472300787211fbc01e1fb4dab0078da93a6c01e89e4e97007a2d1251c01e2514e930079f853a2c01e5de4e6f00795a9380c01e3804e2b007a89137ac01ea094d37007a7f106cc01e06c4bcb0078bc9330c01e9a14c670078e6d1cbc01e1cb4c57007a0dd06ac01e06a4c2b007a1692f6c01e9524bb3007a25509ec01e09e4bab007a3750b0c01e0b04b9b007a2652d0c01e81d4b1f0079fd12c6c01e7fa4b170079fed2c4c01e2c7404700780452c3d0126e148c323094612c2c5e617899412bccaf29924aff2bf9cc21059de12bfc42e1079bed2bbcec26e74a0b1079d5526dc05a3c644fb15e8076007803615e852606b8a0a07984fa7e68e6a2a389b609a91e62bba54a267a39620ba4952bbc9b626a8119290d34216885b616f93b5282c03613e857a1499f9a39a829224cc01e836469f1a7a656548492381990d91f9cb5a9bb47a72818e3d1b9c13204d86cb0078fe91a8e1529c942ab8d7917e0aa9fb11a6e352178a0cd1a4c01ea0e8c562c38c0a83d4687961945519bde061918ba919ac01e00d81c60c68ae63fd461b2f68e9116bc9ea92fa1821e98d0d166c54a6fe44e765f85426324483120852a1509e961069d71120db2a1069b321449b2d10dc81e69e43037de9dda1069cb9021dc8e7d4841a76c403f37d8dfe1b1403700f803602182e244e4087120803e281929e47c80362ad9296021843645d88e681681b60c0448300f8a064a791f200d8b160bf8af20c2848281681b6076927e3788dce7f3852681a862e43d927a3ca92a5120c03e45d84370b580350c0c1da49f826f92b9fca7f342373738ca505bc40a6c7403f0ba80370c1830a00d816e00f92121a882d246199c608d865a16a423700f830a0c1803605b92120b49186671925608d923e139830209b84c64b78f0e75f8436742426f00f830a0c1803605b92120b4918667192564b9823648f866239486a21a485da1bf8a123f790ee498a0b24b58dc627a8f2a8b992dd08dce0e0c0830a1af8216166416f4a2803f9be803716b803600f8ee28af91f2016a3b209b403f00d823616b866a00f917647c816e09a861a120426f2c58af2378826e6dc461b47c805a0bf830a820991105bd17605b924d120c2ca44e416f0b2913a05b923100fd1f2016803e00688666468482360a7ea319826d120d2962c382fe2c0830a46e8cc2401403708d85ae186866a19b848200f801a00d802a1a182d20b791228af8ee29bc919245a859e2d0468708d85ae248866f19b856e0b7912d19bc03e0068866646866ea0b8c6519bc05a0bf830a644466b16b866a4a98a8648a805a0bf830a0b7915a37a991119ad19a0b492a5186c5ae01683060c2865e186866e48a92a649787e619a92469f5919919bc3060c285ae016865e186866e)) (q (ReplayFast.packedGroup 6 0x114e2b43f906e8f14e1b2d08a063234e138d48ea20b04e079f48b41266c99a26e8c8e3ad8895380daa269a841e6864ddf74489472518e3d349cfa68ba4c673198d2534adab63c9842e34a46fb1be8dde107842e6fa4ddf775841672d4dbb673841e67a4d2b34a9ab52bfddea7ce841673347ff924826a1ff41ab06a88650cdc12e0cd487f2bf887d361c65615b412b04ba1ca04a83f9334e36a7884c033009bd5319cc6610784167254c676f9842e76d4c27019807608e4c232119ed9139cb5a21184e5218e37a5a5456f218856ea0096ad300e372010486315b88612f2cdde93e456f2ad856e9e14863a0088629e1456f15b8bc92ffc65218d96992f2cab60b8a7812e0c40a8dc8a151ffc29a01d989d0f6c7fe24b89e695a8e1238183da2f290e52cdc03631945bb33b85b90a9cefe0a94b2b3b98db915ac38215a486f0c1886d251c9b22514ac71b4a2112a0ce4e193a061295c03606a4a170548a16103841e65b4a176548412661411f04789891d5cb8e1d549bf1e18796684841667742c70b189be6f7842e76149bf105841e717498726198de63d842a63a4987261842210b996d261d9861099951252de8a054998610698e924cc93279742f725289860bd99d1261c42610a99d5252da3e67a842269b493310b9c150bdc42e68b410b301810a0bd427b09e8625245d71e0b494f121cd96665a8a6121bcb82308485337f87a5201cd7e3e447ef3d6828e2a0473b00b85250f1c4b61df821e23c8e1a25280a60f146e7436a30aa2545bf1ee805a16d85be71a462b5c68ac65c4455f5458eea548455b3c38e0114cc1d62d0a83e38a44e736d9ed9129cab2931448713998f1120e0ae50144571299c4a7b0855a6dd435b01697f61ee805a5d993fe5c4855e5f842ab0bc82aa6e242f323488d605342ab0bc82aa99d830323997c10aac2aa2cd42f305397be99d82a90afc05a30994750aac8e622f97d10a2c05a54c82d25ef404b0128f8200d87ba0168c320a5868e08ea15203780ea03c83ca827a09a1e9898626f81fa24c90da0118a56962865a04581320438f1a17b8482706a5ce6da82f20b494863df9c51012c04a135409305380870b883f1012c65a0a282962ac8036016a066012a24e7fe82be26789aa26f89c219786ba17ba22604687ee04d80923228c4602140930248c464ac82aa0b882ea4fc42ab1ee805a18b84868f3984d024c05a021c7325fd82de121404b043853204e807a019807e925a0660a58f8201283e60d68ae22be9ed9012c5323ff8852043813a01e806601f804a0a5a4961a6a066335828a3e0835e1ee873a21c86e602182aa18a880621b85022be835a024841a0c084561569df62459ce5115db422459b210c0da2215699b9024cb2a02499ee67999de678881216e40933008c322ff84562859cae0c080927314bff6f49bce6f2809320480912cadbf66739bb6245cbfe11c8a151cec7ba17d9b91021c69a81987ba30c86e60aa862a201886e14080862be835a1ce9c9e7249be66769bc67268b2a0c8473b1069b3a1569db91b9d1d61ee4533043869a819828a0a58ab23e080361ee86e604d865e1ae85ee17885e60ac8ea29e48916187873a4268836416898e24b8152423a28210685311cec7ba0168c320f985c6071873a2b88ae63348d861cc82e23e389ca373915e0ba93b671a940a37b81923954f8f0ba93f9361c05a1218f8e3618f933608e35361c7ba06e805a18b8d861f58ee28c982de5fd91ca5fe4f8f0b797e1121c05a51593fe12193c13e0cbea1354f734c982e655249b735789b53d1c7ba18ba5a9164e6d616446eb01b86ea0ca4ecb2ee8b5e31844871ee805a4de945a12185d63bb911e3f8a7e1344cdf68a747bb0168d125ab8eca52f474b2d9874a28887b932fcae232f4f3f5b896ad3b2c05a34488625ab4a9b22f8a9a29c4e9329da041376ca6e4b44d133448e923768d1102fc1e224b8bda36a80be1fb4e9315b82e24e44ddb0b9856e016a781344c05a9e1498b2628d12790840e76d4d1310a8ec9262defa7648412788497b7909cfa1159d61230cb6209f487304b85e60aa46e32628d123428dd91a0cd6635b8e35199d09a21345df16a999516ecb2e1e18b7699f45975f68dce5f343f350083f201685d10fcc5de16e932e165946250086661ae937e80293e20fca4921359d4d199d40217785ba4cb8596518914e856897a1b993c64f88c5e8ee86627be45df517865250045d30ba814d0dfc37e73c45bb0b49401165d40216582d24cb4597517940216593e2802937e81993c619e8eee8f0911e3f8a7e222845971658e9e053825e453886606a85ca1b182160ad810e01d8a860168ab25008dfe27d945e57ca12218e869616e80463a480be230998e27145bb24e803221c87ed074c8660859ffa07481e2043a00602f8045165c2ea500448f0438b41118c4628af443316a9ee1053c14e64e8c5e5fc843297b84d60b482de55594523cb8ed679f414f5fc843297b9666135814e228848e) (ReplayFast.packedGroup 6 0x16862e3b8a17207f91fe19797e23738a7606ca87208f97fa81090ea822a25a5c4a0660d4423f01680ee07f8ee215181b2a1c95b21ee8ab22818f0e163971258e84da168881506cc7ba01691fe5f88dce07f97a627381b283897664988f4643f81b6412922647397bd06cc05a47f97e25e989ce1ee8dce18b97fa0f0836d03bc54600d831e1ee805a18b8ee229b80ee06ca17247f865e1bd823e3c3838a0daa0662e0a5f62cf8e2a3a3436b85c865e47f8a6e0da83da5ec94ca5c043db237a3ca4198bc20f0a3290dac6f629b83690e2c6f629b8dc637388520dad7ee5c397a23938dee566423f03b81b247f86f607f85461ee805a3b88f1a3caa69a83885525d88c3a31441b306c8f0e3b8854603b8f2a9a682d629b87ba54185522369512419a4fa43b8dc698e41b303b854629b862e3b881b293e8dc60b5950654888de939a3c906cc2d61ee862e5418fca237902e8f240ef1518a0600d831e1ee805a18b8ee20b581b208f94d2081885237f9a8e03880ee03ca5060da8f1a18481da2a3a3be98c83da16b8a1e5428cf6121436b03b85463b88aae3c38ed6239855254481da2a3a63216b423f06c82d615187ba016a17247f823e3c3858e8448ec23b5970e5bc82aa647423f47f81b2151831e1ee805a18b8ee23c6823e0daa7da5c3971e9d28e910dac1fea1c91fe85c835328186c6214a09e369a7d20d4836908fc03623488ba196825e9f697065c28a921cb41b30b5854629b8a0600d831e1ee805a18b8ee21668f1a0e2825e85c81fe47f865ea1c81b223488ba08f8e4e896910e43b8e8e165880219681ce1a6423f00d97ca5f78a921cb865906ce172197a24e07f80361ee86d241890668228bc289697ee373a0ae8ca977206d85e206c823d1b4ca6e92b8a965fb95ae25da25a16891123ed90a658d438b29b87ba18b9522184a4fa8efa6323718712542a0422348389184d5123f28dce43f906e412a4ae4dd88ba1c490e6543459b0b585463b88aae3c38ed62398552196826a399852e8449511154c7ba92b906643ba6e1151c05a7eba46114bc1da27ba225147cc2a08f448f3dc95110c7ce22409828e0c7448309a8a923a6431f0c78f5a1ee44631ee805a4f493fa12093fd0c7c31e3878e2e388865a17c85e2344888e147831e3c384d50c7c05a12389b6388805a19685f23c68bd62fa831e118451f3ce8461146c022009a711123cd7a3c644631ee828e64d859a61a414705193f10cac56e228424b3938c36229420f151851a1fb411f207a1a103ac28e01240b302c851e14b9d3102cdd021549d0500fc2fe0c19ac5007ca86800a2be3b8a7ea9fb8036392846203a801e04780de02ba00e00f8dfe387824a0c6918100fe7ee2a1a00200d846203a801e04780de2e1a2be9faa00e02b80e202c803e9728e4a3b889fa2a9888229298ba90fa622225820e6e78dd61c28249047c036309811e2c78b4225540eb00d89fa2a9a24a08e8ada0478531007c03600f8a86800a7ee016801e09a86ce1b784da03780ea2c7401f016803600fa2be9fa89fa9fb8aa6255811e2d0801e02ba00e1b786d2184820e0da853220fa176285411f00d803e04c820e047403f27ea7ee097886685ba246a15803e123424b56f958a56e95ae564a6e21e7956d047ca868008c5e0caa24a00d89fa9fb805a2a9a24608e824a2b681d608085322c78116047432b2a1a0023178036392a7ea27ea7ee01684d61ff807a0c6832a1ba8cea0379b9e270a1522468b1e2d0a2b2047a5da26647ff2a1805a1ff9ac5083ca8680089fa0169a8e37fa5ca083811631786ea1359ac5083ca8600d9a8e82781ce37f82064018e4a800a2be9fa89fa2a98b4200785320838e0602ca85a292891a2258aee375a6ee43c411f1b484d62b1811d24cd7660b594f5108c3b691a422b08a893210a842272d4d0734197d6238979d405d6d62c4473793ea3be1cda769402e6361a35007075a09d0fac2960fa86593fec29a8df8b1d156caae2d6855a8904517145856d36ed1f636e842e1059a1d3fdcdfe27d8e412e5cf922e5856d177c5de640842e66b4ff31928fc13fac2d20ba94752bfc5aa71d8d8272249832608afd3f4d7e28f397f53f3d7fa0b59521245c05a245a50e5c44b3f2cf9c853f2d5223a495110bedf2e0be9f113f0c6569a445171459b5d0dfda2e0df9e093eede2668b9e2e0be9cf13a4cdce3a44fab02980453e9ca522208b1d3e8c2060f6a5352e0c216881a09e8ac8b41269c9a62638f39188c92e1d38a15071d09a07143bb0ee8fbd140ca52293893624e862218986b214041c7268898e071a4c275e87d9071c07a268898e07187da2fca759071c1c69ab82fe7d389aa0c68b8203c9ffa11f41c70bf893a263807a0c681c62d5a5a23954f971ce87b93e4cf2606b852615b47ef1fb9c2d346dbd649b8d1a8d54f8f67984166864f83054840e65746678c686653dfcd2233b928278d84167084f2715e856d181c60a18190cd3badd8a77e9c653adc136395c132))) (q (q (ReplayFast.packedGroup 6 0x3b87ba06d859216f917a14a85c616b87e69b48b5a69e829620c99062be8c5514ac5be171859216f917a06d826a03b87ba14a87e69b49bbe69e990636c90cd14ac4ca16f81b600580ee1ee805a03a9cd61a3852a1a6a0664369ebd16fc1b603b87ba1608f65164c1b65ce81b600d85921788baa11f459392f85c62a3892e09a80ee1ee9906416801600d805a17b8baa1a3411f2078b5a164811d16bc12603b9b3e16b9cd916cc0660438fa9164c5929bb45af04980ee6cf9b4a5b145a74708d1e33e455b1569f927e38ce679c459b2ac8aae1b342bb2f5a6ee2e7412792482ba04ba49217f85fa16691e6049459b2ac847d06ec7ba01680162e881ba165dc6a7f78eee3be9455164c03603b899627a9015160c0ee19a42bb0ae85f23e542bb40980ee11f8e3217e85e60ae447f005847d15fd75218a455b3d89e7e3368d0a7a0455778a933e78d45471518f0a3cf44e76d59b5210b9afd0c4c8361a242bf2fa8cb22daa26d091cd7235b90a908edef61559b8d03fdca667840ab2ba8afa2fd402f01685be11b401702a80ee005a876081a12637f802e1568a066a3a3be1ef8072091a556164401700b855a02a90da005a50613f80ee17897167eb87ba01684ca0af846e08e80fe0c49c050afc4fe13290da005a50617ca30a03b87ba8b782961399b3e0c4805a0af82ea8fc423b15f87b903fc05a16040ab0a380ee165823a826903a02a80fd165ce8200b855a1db87ba132a84639e402f03b8e361ee855a3ef802e03ba72637ca11660b9f9a826458312a846d15fc5b61688915156c0ee0a386a20a3823a03b828e15680ee6db828e28187ba15fa27681486e649d99f601685c115fc28e854455ba179039154c49a6224513843a222557449b3b897161968499138c6ca1a3449b3b885123b484e212682fe3b48e5e3b68c1a39b8319126ca5e28d8499151d6b63bf96ad14bd76a5ff86420ca45133b88eda2238ed22978a4e28d80361568e35138cee23b48eda30697167e7a6fa16a8ee25c58c661b6848f3f0968e19196b5121cf220ca43773b8846e6228376366446b8089af9119d1e2261809d118c6560ca444b62a842a62543eb28b80a60dc436f756841e78a435b0db83590f6c40e68743c30f08d1632e43c37c78d0a78a438b78c9f2e33c9f390d6e6960d69e790dbe69610a840e77b435b1079d690d4c48e0b582ca511432f2a48b890c7cd5e35087763a2412745ea2e903bc0ee049847d0a2d73a1ee805a0a282d21238dce16095590a2c2ce373828a12342b32aaa1e90a2d2b65f8420f0b882ea4d14127049865907dccf65ef412781981f60a2812601697fa3b880ee0b882b1049cee203b81f60a282b20b88ee203b812607d820e0a2831e01682b20d48a8e27a87ba5c497f607b8dee29f963a1a9a3c216c911256c8fb69c6857e0cb84e20f78d6e0a3804b012a5910d4c7ba016862e0b88fd10acc7ba18b93b6501940a0d4940a501805a4ff93b618b82b2896910e44690ee41b8c8629b927a9b28dc6311895d0a2c20e01681f603b8ee20a282de0ba94590a2c2de0a2805a1cc94550a2c05a18b8e4e0ba93c2821867a307420f01681f603b831e3b8828a08382ab0ba8e09083c7ba18b8ea635182aa4ed820e0d4d3fa3a490ea822a3c24da420f3518ea60aa93b637b805a4ff8e4e1ee862e27a83523aa910e43b927a3718e3e8e5973a37c9f9a426820d0d4d3b60acc6a64da42ab1ee805a16982e25c4428b9f586b219641f73c381270168f1a0499eea196412701681269628f19049c1260ac82160168f1a37d8ede00d98e207d828a38441f719681f6671428b04d83e9049c28e049423f0a283f1049c12608f805a3c6a0e203b87ba3b89fa61af8ec20d6922629982aa11889da0a28a964198bc243b83521cc87ba18ba1f28ce97610d4d2b287c97c50a2d76a5ff8c825f941270168f1a0978df62ac8a8e3439fa63af812508fc05a3c680ee3b882ea08f805a137423f83882de016814e1ee94464f792624408fe2097805a18b9fa688a865e382a6264de41b306d8d4d03bc0ee0b48ee206c9fae0a28ed608f82ea0b4805a0d491023f8846a53982d21ee805a131a7e219c94990d4e6e21ee428b3c381b27eb828e0b487ba01682ea827955a557905253941b37eb81b2016a51e0168f1a2ab8a0600d892e93e8a8e8efa66e22190e22c7a58a416423f0b4805a080c2ea55641b37eb805a06ca0fa94741b312b8a061ee820293e81da2a38a7e1b999f635b84ca01281b1080c05a94741b31eea09e1b9a59103bc54601680ee08081b22ab823e5f8865a09a8e6614b423f11a831e15180ee08081b23c39a8624f917a868805a05384b630e86e613587ba78585c6780851270742031ee805a3718dce11241b315180ee01697fa39381b254580361ee862e3b8823e081820207e971283c910e43b84663a4828a5f8873e395423f03b805a5fe81b2545854628187ba18b8ee211a971283c910e43b8e925f881da09041b303b85460c787ba) (ReplayFast.packedGroup 6 0x774841672c42671fe82650d8c01636f433b005883e6b143278a3868d0c7c50e14d88f66f6404f005804d0c3c03604242fb00582fa715853a71d42fb005854e32d42ef00595c90b9c2ce0b9878a689840e69042e7795840e77342cf799840e777429b0058cd273c428f005a6fa3c3804d09dc0167d59e2e0d89c79023c0160234097005873501bc0161624003005806e78c8096005827601b9e320009f3a21d818e9e49a6d09dc01601b82cd070c01e0fc40a3098804501bc0160009f3a1eb84d6355828d000c0160009f2201b82760649a6d01bc01678c84d2000c0160009a6e0a6818e78c400300580a20bf82ee01b80020faa1e1000c0160a68c6a028830e0f4838a7cb82fa74a82ee78c82e67688442070877e1ed80010c3c0160be9d2a0bb80a60a69e320b99da211080a201b81c231a843a0fd877e1ed9f2e0e280037c48b2e000880a28b42fb00580a20bf82ee16c806e661998a0ed89ae9558a0207e99210bbc0160a680a20bb9b6674a42ef0059aea78c81c20288b7e9c88f8a921905e7cb9ed60ce85c67cf42e700580a201b829a78ca4867cb8b760b983b67b59d2a0bb9aea0be9f3e0ce908636884460c39efa7aa86029d042fb9b080a10bbc016028850a3e2905e0cea08e7cf42e765180a10a6c0a20b9a6ae00584d6a0b82990b9c01676884ca00580a201e827669b83ce0ec9d2a117801605d9aea043813a0b6880a0be427775e80a1070c0160d784ca78c82760709f2d09dc0160e99ed5070cfbe028c2e600580a2070810e6b19e32661998a9d09ff23ac8e4609da132227818e69b42e707080a200584d6a0b8dca24389023ff42db20d807e88042cf7c8819a78c41c30059ed60b69f2e00581c269b80a20b39f220b99e3233f83290b9c56e1e342db00580a20709a6e7b582ce7c88cee0ca42cf0059c7e8eb854200d9b9a06b85b1070c01622c410b0058371028c016028809678c40a30058c6a0b39a6e6ba9c7e132810a0d783be0f59faa74a9f2e0288476070410b00582ce69b9aea71f82ee91f84ca7cb835e0ef9ed62cc8b7674aa3fa3e187e20b6889e8b7a4967688a1e301810a7c485ca1c0806241590d636785068eb42db005835e6ba9d2a8fe8f863fb9ed60199c7e661998a202813220d88267c480621c78726435877e24f9cd2150a3ae00d9b9a06b8db614190da0e5a162011860a80e8c8d0b3c0ca0059aea05d9a6d0a6c90e37242970b682e63b583f10a3e72a372422701b84220ed8ae20c941bb0058a9d030c016030a32e9298c5e86898da10288323038395030c0360058b5a8cb80c205ba4a66368226005a32e6368b5a030816e2c48db23b3884a318416f005893610283063058b11030c01603083a220f8756243a32e9299bd62f18d9632a83de0dd40c3005a32e2d6a4a6636840a0898c6206e8afa2c08e1638980c204c816d030cb022be80c20c742273038c120e541bb005a32e929840a6368b5a31888320e58db200d8b1105bcbda9b4412b0059cbe7ca84167774127005860e6b240032de80022ed411f19582cd03bc01666c405b0058299012c0160169ac6012802e7e88d8d016c0160128f2600b80363e4805a01d8f1613280ee0478116924a2ea04b9ff2627826a2b98292377411f00586fa1a3811e0648db9047c03616c8ace6289ff903bc01600b87a62148df22e540eb28e8a5209a8129016c02e38d404b20180166b18312012a4ee2818f263e4a305012c01600b9ac60c48b720458986478803e01280760a0829204e894611a404b0058f2500ec01600e402f0058bea00d8fbe3c98f9200b8e1e38b8d7a4789ac6261804a00581160a0829214ca541012c0162f18bd604587222fa8fbe3c9807600d8f920118be615b85261468616479a4ee20b8b5100bc0162fa8fbe00ba01e2658dfe2e5402f0058bea3ef8f2601d802e0058f923c98b965b981e500bc0163c980763e4982e079401700585c61604017196801601280ea04987ba016802e64d828e2c2986a089849a165402f0168fd60a3804a0a580ea04980ee1ee802e04789663ba885a05b9b065be81b9047c0360169bbe10d813604c85ea138402f0a3826a00d80ee00b845a286811e2888b1a4338435047c0ea03b87ba01691d689b855100bc0ea03b87ba00b9a52290404b11f828e19680ea03b805a3cb869a132804a248a26d012c11e01287b9047c0ea03b805a047988a1168691047c65a132803603b8d6635c8d4a1a08b5a48b8b1a115811e26489b2390411f01680ea00585966ef826a00d80ee1ee8436207811e2a489622a28bae2c880d214a84068589b6914ac05a0b78b3d115cb5a03b8bbd0a2c79277940eb03a865905bcdc6005828903ac28e03a852a09a812603b87ba6d198ce6349b1e1069bae0a58bba05b8c6243385f639a8c22115416f03b852a0499b4603a9b1e1069bae1ee8b5a3d940eb05b852a03b828e0c6a37203a9bad05bc28e05b852a04980ee6d1992e6d6416f14a812603b828e6d1816e6d6452b09a8036)) (q (ReplayFast.packedGroup 6 0x2d98db237843fb211882e20d807e2109d120fe89a224e892e0ff88b221f8306045804a13280468a080e68e143ff24b81c613343fb211882e210890e2588a62426856e2ac816a0fe864a90f98be10b98b10fed09a0128ab21b7873604583fe0fe888645e46e716a8805198c0d606c463b194800118cd02618945df1f581b1176c30e88040f303c81b116ec7f20dae29a06cc1b20b7836a2a189f684895f217681b20e38c3a19485ba00043a320f83a1176c36a00781b20b794150dac36a176438fa0081c10dac2ea06c425b881810906cc38e04781b20968b2217797ae17682e24fb91fe12597a237386560da41b317797ae09685da856a0662c897560b893ee47f849682781b25e845df0968632176438f5eb838e541825a176863a17782e24fb45df097805a0969266177a24e073970216c9a8d18ec38e54197aa09682ee1768a8e2a497a21bd979a8e9906643b82e24fb85de125970249886610e3c25a0b585d9096c25a541801e0b293ed096d26606a865ea0097aa9be89f65eb97b2096863a98884b630e98d60e3463ba0097aa9be825a5ec97ae5e6863a58a46bb1918001198e0665d5463b2ca8d3a5d5a0665c045df5eb85de82282ee176a69a0b5950647fa17212597a2197a0ae896975684497b1177c5da41885de47f86330b59505177c2ee17697a26e2a4ad176d7a618c98260b4952617697221d6941247f981a17796bd176d7a617697760b4a06654946335e989225e985da5dd86ba85c86e5176d7a6248863260997a6047814e131863260996be5e9982221a9722047814e198863a16a8e529f885da3f78a1243ba2e521ac63285698251d6c2de5e946335e989225af97a618c875a39691fe606886a43a9262608486b5e9a24e04f92ae407a08a8219722827900659281ce3a8886a0e349230b495251d6d7a61b9c2de504463316a86325af45df41498210e3c38e605801e50382de5e7438f0ba979d089c5e211f838e0e0839a170822616f439309d85c20e486e516ecd6aa0c45777e7862514fdd421e49d3d08ec23a14f8ca1047cdf63c3811e89c857600d811e3c38df68988e3a34d8d3e2fe9fa218945773c3811e37d803637a8e410aac26a1c041f707d88d21d6411f9be8a061a3811e15b864a9be803a2818f0ea0182aa110428f193a62d047c5766e98a069be856e047828d15dc48e0a3451f00d8a06147454759a801e4e042ef16a82ee1928fc21958f2e918440716a8f9a3e78bc23eda11a15d85228ca894e39f97f50bbc5460ca415f0bb85ba057840618f415f057a5b516ec0560579e7d018c06216e45272a4826a80490ce149a30a012431f2f88bd22c640ef1f980ee17780c50b1c7e60b1831e16a43770dd8459155cb1a39a8bb27bc8b35005c016155434700583450f0c0160f0444b0058449119c01611944e700584e50dbc0160db435b005835902cc01602c491b005898110cc01610c49170058c7100fc01600f49030058f7d23dc0163e44517005851522cc01626148a70058d19177c01617745030058501228c0163ee462300586210dfc0160df489f0058afd225c0163fe4887005900921fc01625248630058a15216c01638048530058db90b1c0160b1418b00581890bdc0160bd481f005887d1bec0161be427b0058279205c016300440b0058409201c016331422b0058229200c01626247ff00589411c1c0161c144fb00584f91fec01639847ef0058c6d010c01601047e70058df91f8c0164d447bf0058c75015c016015417300581710d3c0160d347bb005a5b11edc01630b45ab00585a90e3c0160e34197005819513bc01613b46ef00586ed1e9c01641c479f005926d15ec01615e478f0058d291ddc016950476f00598d91d5c0167bb473f005a3491cdc01664f472f00591e11c9c0168d547230059c0d1c7c0162e6470b005a0811c0c0162c546e70059bc11b7c01663b46db0059d251b4c0166b746cb0059ec91afc0167c646a30059d951a6c01678946930059d1d1a2c0166b846830059f2519ec01678d46730059a7119ac0167cc465b0059f45190c0166bb463f0059c8918bc01671c462b00599d5189c0166b146170059b51184c016654460f0059955182c01666046030059ba117fc0166e545fb005989517dc01665e45f3005989917bc01677f45eb0059f1d179c01669a45e30059e2d171c0167b445c30059cf116fc01670245af0059e29169c01674845930059c75162c01669945830059ab9156c016743455300599f9153c01668b45330059ae514ac0166ac45270058625146c016766450f0059ac1142c01676745070059dad138c01675344d30059a0d126c01666d447f0059e0911ac016693445b0059ac9115c0167ca44470059d35110c0167b8443b0059a7510dc0167d244270059af1108c0167c1440710980010fac862195863e5e343df005a49237e43db8578a3200a8da90f4c3d20f69a3d0f4c41e10a9a090e8cc3a000438b1698559057c42a05743776b4841e6af43730059f1e) (ReplayFast.packedGroup 6 0xa0085aa0d1818e17e85f210e8d6a00082f6104807a13480c6627422324281b107ee4968808a8600780760fc8866034a3ee98281b1062c5aa015843a057817a28b842505cc4d6a00a82e13581429258d7235685aa1b9844619687e606c847604588fe0598425050c90a24386e606c41033ae8f19022c73619e8d0a19a403300c8d82040803236084ee043814205c883a022818e17e85f209384d105cc14200c8d8235a80029ab818e05a414300c8d8235a80023548cd615385e2170867a050a6ae138845e21541433608836050410715381fa17840e314287921a8408b00c8d6a104800100cc0e20d1818a01f810e04182fe05c8c9e022a38e27980324234173044834505ac54e10484d1041c0e2040c3e202040e3132834642683e502bccd602ea802041834602b8d5635b800213282820f9808a327a57e279877e324816a3ff80e2040817e190416b16285a61a085ea2788b2642184f6368851a8fe957e1a240af16a80ae10e4107a0085aa02e8cd63608d72356891610e8446000865a0268b7a2c984ca0f9810627884f64218506368a40615a8566108a1761fb41071df86e60a08c9d040c17e16085322c9832201f989e14340e315486721628ade12640bba008d7a16a843a35e85aa35f80af064845502ac0aa3458ce219e40ab16b8ce61a0408302a8082132811202b906a05040af05c808202e84ca00f810a00780aa02980ae893880621a8d760c68275020c17200780aa02e84ca00f810213ba24e201806621a8d760e4810628080e22c7816a0908292020837d05ac20612a8225041cd7613ba5560bc410305c80ba132803e025801e02a810221aa5ca05a8ad6066808e35d88fe02281b20358692153837a179410305c80ba132803e040810641a854d041c0aa132817202e803e040819a35d80960638612178810606ca28a07e41072ac8a028c0a24a041420f2d0a059065c022043827105cc17202a80ba065419b066882d065c4ca11384ee8808a2e01d82f6189818e58184e60238222a00820e4d6417302a890e1a3813604c84ca04483da05084aa12b820e56c4143153869a06485ae2428d7606c879217840f70e093f102ac0f602a80ba000814285281720e182de0e6a846065439b8e680010e1c0ba00080f6050a14a05c80aa0fc84c2065a3b90e0cc36501419784d84ca198854d05cc1720b783f24d78c360e8934d05cd5b656e8c360e895a5050c0f6050820e56c82de4d6414303d80aa02e800205c82e20fc84c2050417302a80ba000814e12f814305081722e38dd20e140f702a80ba000801e03d8a066a3a24621aa786050861e3888fbe13e40f71aa814d02ac4ca0c680f600780ba02a838221a8886065438303d8036893810307f810e16c80a621f40f701980f604083da1a3a13611342f30e082f10e4c5e206085310e0c3a60e085c10bcc5c611f837a15640ab02a82f204040ab019803638b8e2202a80e22c78fbe007837e0a4857a816a7850dfc05a2d08116132862502ace1e3888e2e00d801e0199c4602aa5268a88daa921a7863c6873a1f89f9a1ada85905cc37e93081710e1c4da13b414313084ca13b85e233681428f78679050cd0a153838617040bb02e84ca05084ed07ec7921a64143132a3b607ea15e04080ae05082760bcc7c61f280f601983da842868d050c0f601983da050427709d83921b641fb00780ba89385da8ed886a221845a065818632585ad065c39a16f40bb18684ca8ed80ba28c81969ec808d02ec61a13285da8ed801e02e80a622186120fd88420bc82ea05381fa17880168f7839107ecb4a9498a028f88b0600d81fa16c488712f84c21aa48430fd85ad0bcc01e0c382f102ec19602380ba6a3a4790fdc5be02983f60e6c39a178461b1768c323b8884228c80a6007886a0a791fe3b5888646a95b256b810a29995d292b95a6419901243b861a56e48872108a32007886a07f80a604382ea46c85b221fcb4246f486b3faa3f1210c84220f8869050c1423cc486b1768c5d210c4ca176a84620bc5ae064854d066c19a0638589176c82e35b88420668192176854d0e6c39a11f45db0298a3201985d9210c82e0438d6e35a85ae063858a0198a320298036042813920bcd6e35a8807201819a0608689201c5ae06184591d6c5ae17887861a647373398cda178469315486921e486d91b0c69a2829e5119dc6c219d88010d1c7d60d181b1123c48e3fc8bfd1bdd40619193d11b7c9f22b442733f1827118ec2ca53d45171e481b1133ca06a0d89c502fc25e02f82b5129c11e0bb40e703981b108bc22e11f40bf0978a8e27a805a04380bd10bc76206c43fb2a381da27ba2922254327a2681b10c2cc3a18e430327c81b10bcc2f20c097bd044c8460a0909a18983fa0448836012826a3338d8e3888d910a0c3fa01f830a2978a5a2948a3a24384ca12982820c98b1d0c2c2fe0c283fa2978a5a2918a520e5851503aca4603a43ff42686250fed09a211804a21083fa25680590fec84601283fa)))) (q (q (q (ReplayFast.packedGroup 6 0xc497c298881ca15c97d50c4cdee013886606d929606a865e45b97d604980d2277a21e0ca418b10b8889013c18a05382d601342fb16684cd0bde01a11942f32918fa50bbceee3c042778658001065ca2a09d401300481950b9c3d200142672a482650b6cf82182424b3b982490b3c77e1d041b31f781b10b1c7ce06c42bf1f481b10aec8ee06c42af23f81b10a8c72a06c429b2fb81b10a5cbe606c42932f381b10a0cbde06c42731f081b1091c76a06c42431d981b108bc9fe06c400b37b8009089cef22db404f062814e54682962ad804e558951a1938329062c01e062417f05f9a9d080cbf206c41fb24481b1072c90606c41c70f0800106fc2fa06f9b1214d85fd06fc2fa6e0405301486ce20041a73b180021788412142415392189a207181527d3888a06c81a612b840e3418609069ca52293995a657878621c41a30b98005057c03a057419b68587861e59a11064ddd2771878a68640331f581b2064819a00c9a35066c7861e59a31064c7d606c9e5a68e878a793418f1e787261e1875a7c09c11062c3f212782ca546412f0a0812e0cb40ff00183721f581b2685841603f417f7dd87927d740bb02e800505edf8e6a987927d941737749f6e10785e902bc00602b81721e29caa1059dc505ccf8e00140af26f8005023c006023885a02b878a1079dc505bc636001416b0b38455050c36e1d5412723e81b1048d6622a0966d041d2b25fb97e25c397ce60f9635038e4620b4820102cca0206c403b129803a02c85aa0bb8d865fd40b30bb80b206c8be63b880e215fa12604140e30ea82d603885620bb856e02c81b227f85aa3b8848a195873207f8b461d7846e132831a31641070b8859502cc8de049857e0b580e22ac85aa1bc89d61df81060ea82ee3b882e21658a0647fa24e125a1722e8813e1b1812289b846e0d280d648681d60738ea23f9885e02c8c8a24d8e6a0c6852502cc33289381d60739f9a3a880b29e4831a672412385c86c68938a0615f82ee3b8814289da28636b8e1a7e682be9b481220b14143371a172197a24e04f8ba207f8ab21df83aa11b84920358332168840611e83ee1408142854a78e89241432e88a061df99fe271810a1d48c8a0e7879a40f91cd049c2d60388ab204182ee3b88dfe08580be0b88596281982e849a2760ae40e314480e1041caba3be8f064c040e3157951d036c6263038c122bd8ae605b876e29840bb685841e6a49f5902bdaa21e29f61023c7961e19a821079a11022c6d60a8948d014c0521a7867d014cfb239c867d012c53e68140337928792796400700184d6001804a014a4c20d184ca0ec835e00c80ae244846a1b28516171404b0148006012808a0cf87ae0d1408b0238089027c192214408f00191a6012408b001804a0148346356a832014834600181720129fa20008852207806e40c862e10686a1012c006014808e0d1808a92984d68baa82e01281420d9408f00180ba135408b022809e1358005022c08a01480060008852246841a0238506a0b80021068006014885202385060d18d7a135408f3b885aa02382721b781b1023c00233785aa3b880da06c891224181fa02340db03480e235f81c1022c08a04180061358d7a03687e5041c05218b808a18a80060d1881e226879206c84d6244889d022c05218a809e022a8320d1408b064808a16440dba0085a9027c0520018d72359834500cc35e0ec83ce00c809d014c006014828213540534268051027c0ae10c405301fa2026278052214808f05d878d014c00621180523178d723599195014c74e2248846001876a1d887a23178d6e091a36e16a8426115817e10e4007001808e2118c5e066800602388922118051026c7da06c408f066800620f808a089810606c8052a0c8005022c83e3588c5d014cd6a2448189001c4ee0278006023809a01483ba03681061a680021788b26153819a28b9a56202867a02296ca2dd82ad036c19a0b684ed027c006023809a01483ba06682260b688360c4812605e8241026c6120638449023c00618390264268225014c006000808e05a84ee063902617084e20018a2e202819a0b6810601481b20a6845e241867a1a58055023c006045809e9ab405308988a1001c2f6063862602380060d7960613b400722c872e189808e03686160bd85be014809a3dd8f520de81a217b81a60348005068c58613b8c9a9f58abd036c116068400716f8052185809a3dd8f520de800216f8b3a01487be08b80da00181bd026c00216f8b3a0de8315023c19a18983120bc81b204182f6170808e045872e22c809a068c292093409b06c80d216f86160c8861602685be0148626000a4aa3db8f763688f5207281a606f86ee17b81a22d38db621b867a2dfa41a0d0847215890821c842f30bd85c2026808e00085be0148626045877e0bc813a01d86160dea4aa3de8f368c5437b16f832315087bd0bcc626045846509dca3e19942731a8878a146422712d848a12b822658f424300082f6104a6ae1344227) (ReplayFast.packedGroup 6 0x3ecd6601340ef357804d03ac26a02140d73358f19031c6b2021402b08e8435006c02a0068dc102dc04e03e80b607a408b191805101ecee281c8039014c0e200782a9009c0261358d722438d8200e80ee00984d6243803a044822235f8d8235c89a675e800605e841e014807a022879266980c5022d8ae031407b66a80c5014ddce0a29a25009c05201e82fe009407b01e80530ce81160bd4027349a31a009800621882e620d80ea1b0808a035865205b804e021826a040841e645a132399805223c8cca5979d65040c0260b9883600180ea1b080d6013886265ca132399805223c8cca5979e7503ac83612d840e10a804e0359dc9022c83600982e621880061b080d602280ea2a9801e072a132034826a1bd40eb04c8826218800600e80423c68aae84c839609a825e147866d035c90e088803a1e4804235d81a5022c8361b080260b98006022801e07280d203587921bd93460c781a5022c04e00e80423c681023998ebe0218802191824a5909d6675884723369cde0ee81a5014c03a3c68041009c83e04c82f6921808a0a6802608881ca09c8f1a37d86e9009c13620f803e04c82f60c480260378319009c13620f803e0c4802602282b204c8daa0bda4860a688362a481e6016826a03a80860148676383a08e0aa82f225a835a1918ac21ff8351079c1320bd88368cb813662381e50c4c10a37042b304d85b29e480a60cc81ce0ac408b04c82f66d9808a21da791022c83e04c803e04d8daa022890e23c8311022c1328bc883e00e80e20108d520138f1a12d8c3a0e88ec20dd897a02288010ccca921cfa5c90bdc2f60ce432f621864e5fe40cf08b80cd0c8c88237043139be8cc9005c3120058d2233f86690aac3560aa42af0ab804d064c19217742ab3c79405066c2aa021419306681910c4c01617a8cf21a042970a582ae05342bb23882bd0accdc20ae40ab02a80010a8cea2222406b01a8dc105ce11202140bb8198085023c08e02e817103fc06663e8dc102bc0fe02b85dd0a7c29e19486565a9429f5f6864a5b4429b0e28d8a013429323288de5ef424b19785ce1ee8085086c29a01341fb357890e05741d32a183022b241c31b88d8e01341b30a5804d033c29206c408707082de070832e85289f607081d256780ce0c896f237f821e021821a049804e13a84c218e821a87e82160ac84da62440879be9772021975a074959e5d7824a07e804e1309a025db424b021a80213c40870cf8086243804e27d8342988975d074c1c20cc824a070832e013833207481c29be89f60c4976e5d6977297d8c3a3b983425d783c623c820210b82c643c87120a88dc65d889d20a743435dba6fa5dc8ee630e924e12d98d62a6865e05281aa53d43330c881c20b796f1092d73e0cb41d307082de0c881c2087924e5bc8dfe0cc8ba62fa804e5db833e0218a869be89f65dc824a5d782ca85294f6097821687e81d20ac893a1dd43335db833229e81c20d083225bc8dfe493973e9be89f63fd804e97d8e3e3b88c363718e8643f904a473976207486390d0c3225bc8dfe202822e3908e3e3b88dc65db8a7a0cf80865cfa6fa013a5f62358c363a190ea43f887a406812610b82c61c488190c8c3120c8856249394f60cf808606aa6fa1b1433f0b881c10ccc1c20cbc2e202143230b281c10c4c2de070418b1fc81890a7ca7688341c3070829e00780850bec90e013429f0a781c1096c04e0a5825902ccab600e9fce37381b632980b2576429f2ad82ea4938932893829e5d6810a02982410a7c2ea5db8ab600e82ea24c91fe5d888d292b90662f0968e7f38dce06d8ca602ca059070d3d2070838e4f9938e0a7a6fa2a193d219382fa4f583a257c42fb4f493ea10f90ea82291324d9429f07093d1047c11e013428fa00804d090c48e001423f03c861d070c2ea021d766495823e09095a20a796f65a5859e37d80864f78a060a385f60c48cbe07094fa893a17207fa06e1878c8e38682fa03c81561de431309095a202193de49583f90a7c29e07094f90a7e15a08f42435d982425d984ba0d7823e07094fa893858e91696f6588833204784da17097660a39695096c2ae10b82c508fd76608f82430b793dd08fd7925d981c253ea17247f865e5e1969681b81b60bb978d070c2d25d941b309082c5021c2de5d9404f0138086174414f08b842e06c40938818f11021c1c20b7804f096976a013832a0c4803a05380926008e5a5ff852e02197e608f89ca82b87fa2348a925f0409302497e6021c312053804e47f8085024c31200e832a096976a013829e0248ed616393c65ff834e13f87b5024c0920c4c312013886601d801e2a1929609681321218daa00180a6370831707295f10c4c25a5da8c5e8e686ba5ff425b013a0664f1804e0c496fa6008dee81c98024a5804e00e814e0b883f285c91fe19797e65ff8a762728e4e44188d222e97c209697d50c4d296013829e3b88ed60fc82e205381aa586865e58f980227da14a5ffa25a44491163d5902a)) (q (ReplayFast.packedGroup 6 0x983a20be811200e803200683460f2812e0128136011803e370878602981861b4403f00583a20be803a00684ca009811200b83460f283be04b804e011804a04c880a039818600f8452010404f11181ca01b40471c181ca20740431af86a2072841a000403f0be803a009852a18f816606985b9006c0160e884ca009812e00f83ca00680e600d8016009812e04d811204c80462c7871e06b837a0df80ce09e824a2d6870d006c02600583a20be803a04b84ca00f83ca01280320068041012c12a07286f9010ca9204482fa23788b60e780ea0bd819900fc03200583a20be803a04484ca00b802617780ae064808e0ec817a072817e0129dc2237845e6c5403300583a20be803a04484ca00b8026010803204b803e02b819217783b2023817a072817e0129dc2237845e59a404300583a2044802e009834600fc01613280de0c3403300583a211840170108016044802e009803e00c84621d6403300c8132806805600cc026005811200b803e00c804e189802e009822e0b189ba1ba404f005811200b802600f8032700801607a810200d803e2a4804204482fa00b8026202815e1db87261e7816e20c804e19180ea03382f1013c69a02085be19e835e018403f00582fa00984ae01382fe0c1803e4a2815e1e7816e23788ba16e9271013c042005811200b802601384620d1404f12b80160be804e017405b0b582e24c5404f01384ae122906a03c82e24da404f02188de04c805a0138182009804200584621a2408712b80160be805f1229639013c0a6058804e04d8dc1016c4ae12280160be963a2a4801604480261fc83a60d0893604d808609c8aaa04c82fa00e88de01682b2093816e05a405b0298311010c0160be804201684ae5fd88ba23780865f6405b00582fa016805e13797f5021c0262a4801604482720be803a16e842e7848085017c02600581120108a920be803a237805e1fc85ba10b9e1a09c808705b8815017c04222e82ea5f6405b0098016044802e00c8036014804f016a24d010c016044802e00980520138032010a24e00d805b0298109010c02600582fa014804e2a4825e0448ab26578e7600e9e6616b802e00c8132016804209381421e78102433816e03082fe8ed83b60e4404318d80420e7404f12284ae59040430b89405005c4b601088e200980160138141010c02600b80160709fa200583fe009802e00581c612d805e05088be010842e0a7405f0058057009804f00b9fa20704017929802612d802e2118032019884a0d6835200588a6063876e102879e1c98902010824610b81fa3ae811a02890cd010c02e009822e0b1401700984b600b884600c806620c884a0d3835a0d4836e0dc8b62065815239d8016021825e022402f01084ca0f5824200b4043013804200b80269ca84b6009803a0159e66239839d013c09e010804e2a480aa01788e20c5405f0e084b6009805d02ac04e010838202784b600980aa017c79e6b3a48605d805d02ac04200b88e6238839e0808081027c042036804e0e0835a02a809d036caa62ab80d502ac02626389a218882da7d382b9027c04e0108b4a0e6835a09f8a9200b80260cc8266098825e027a17e1dc8eb5027c162029808a001404f010802e009813218c83660df80a9010c02e0098a92027804203b811221387f6409838d010c09e010809e0be803a009811201381320cea486068821a8ed40430be803a00981167e88041027c2fa00e80fa079a4c20e1402f036809e06280ee388802d062c2fa409815d036c09e0be803a00980fa079a4c204b87e5027c22a23888be009809e0e080da0629fa202a418b009826a638818a0a7426b00985ba0a740db02788e222f80261329fa20f585ba0a78005027c0da18c84ca0f383d602740db23888be2398026212888e16e80da13283d60c58006066d86219497d1036cb4a0d6835209a833e20c884a21188e200980ea04d819a0d880da74481960e2a48626882bd08ac02612d83a2658995e08a879e05082fe2d5834e0d4808508ac22a0e0cb4a0e0422b00983a24098229026c24602640b733580b507eccd62e4404f07e804d0f1ccd69ed43c333588e90eeccd613c415333581510a5c29601343ab335891d0e9ccae013424317282410e8ccd6135412f04b804d0e7c5ca0fa439b33587810e5c5ca1a1408712080850e4c556021438f1728575044c112013438b181808500bc02e013438717283dd0e0ccd63d7437f172848d0dec8f601341bb06e80850ddcfa2013427b09e80850dcccd6230436f3358f4d0d8c36202143671728ccd09fccd609f435b3358af10d5d61a0214353335a8390d3ccd664c434b33584bd0d0ce96013433f335a0bd0cec5ca2084333335a1b90c7ccd6a21431b9f680850bdc04e33080850bccc5602142b3840804d0a6ccd620a428b3358c5d09cdfbe013426b2c68085092c70202142233358cc907acc4a01341e735e804d072cd6e01341a7355804d05ecd4a013416f350804d045cd920134103313804d) (ReplayFast.packedGroup 6 0x180160ea41630e8800503dc01603d8005051c01605140970058095057c2a600141572c38005054cb2a001414b0898005050cd02001413729c800504cc0168f5800504bc34a001412b00180168e7412358c8005047cd2e001411b5978005045c31e00141139ef8005042e63a00141070a68005040c01643440ff005828a00140fb4ba800503be18600140e709f8005037e2fa00140db8b38005035c01687940cf2368005031e0a600140c3088800502fc4b600140b3131800502bcc7a00140ab30f8005029cc3a00140a330d8005027c0165f2409300597b5023c0165a8408b00592b1021c0165424083005970501cc0165ef406f0059269018c8c6001405f2338005013c8d6001404b2398005011cd3200140433b9800500fc0165f1403300593f1009c01650b40231288005004c0d6001400f005962d002c016001828a0c2400700182e2005800a0a397be5fd8c46008800e371800608780420ca865695e800243f8b5a318901a3048c0a45097d200f8011008c00a0a380325fd400f0ca8016001800a0a3800e00897e25ef97f6010a1f2373a06a43da579008e4ee005832a2a3892e002828e00397be5fd80060b295162ac825e0058c461958eca00040130ab8369003c2e2001400b0b780070048006009a15e00d8022003800a00180a636a4027001800a12c802e81b4007009800a001a24e47f8a0612595da6a3813e06d802e0ba80160118e9e009828e01081f6041826e92ba4669f997d900bc1fe8ac8091001c0060ca4013012802e08f80160ca80360028006019801204e402f0ca8036002820a07f800601985b200281fe085832a0118026010804e19782ea00593f250193b63938c461958dda896400700b80061959405013c0360b0404b00280360128ef6893404b00982ea005832a00989d6237828e0118e9e002804201393f25018a96418906682282364fe804a371973a89a8a564ed865e896404b00594064fc804287d404701280460479409012c046012811e601404b0ca8016010800a47f804604797ee00997ca234a4ae41d8f4a4198bc2893813e02c8dce0328ca6591819e03c849256f40470ba80270a38046009811e5164027005828e0119426010945639393fe00993c2175910e43b8fad009c00a097a7ba005828e011804a5119456002811e5168e4e0858dfe50991462ac804219780c64de839622a9436017842e08b829600982ae271807224e8a4a0a8405f01084020ca404b011828e002821637f914602f4047002828e0478a0600d80465fd97fa393a05a005828e5efa172197a24e01081d60738ea25f488aa58e4047005800a0ca8036281811e0a3a17219791fe8938042011804a01798724ac95de0a18e4e323a05a2d081b6055812222a9859017c00a011804a0ca8036281828e85c865e893a24681681b607581ce0bb8ea20068546579986208480f1012c01600d8a06047a24e04f91fe07f828e613987657a8c8e187a05a2d080ca03c81562179865011c00a0ca8a06047828e85c865e47f81fe010835e12e85b6011832e62198761bf8fde43b9262031875e7a48559011c00a0ca80360a3a17219791fe8938042011804a01785465d0a09e0c690060738e5a3a888aa618405f0a391fe85c865e0ca804a16d84ba893813e097804219386fe3f68fde407a08a43ba18e3a48de625f9736981a09e401985a0738c7d012c01661292b25caa1da0bb4047002832a47f828e011801a002832a00d8a060a391fe893804201185461ea9862881815608340471fa9052598400b0ca804a00282ea01140571528601011c04a0028046371a4fa0b4828e5528dce55640470058036012800a0a3811e015805e55695325578a7a81190fe41280160a3811e557955a393953200280425b3949a22a953e02580464739549017c04a0b48009015c11e0a3800a0b48016556953255783ae539400b005828e01080564a397be4a195162a8811e5fd97fa29e8e4e01788ae5c4a25a37b910e44491164468bc243b902a01897e224980820ca900e3738e9201b8c4247388121c6880e0098a265f48256094814a966a34225b894e002852224a4083005828e010811e5fe97f6896910e43b80625f88bc25ef8a7a1c4832a01bcdce3a4895214e852207c4063005828e4a28095017c0160a38056281928a081805e8efa4fa2a381da2f2a04a077832a28383761d181f603c8bfa06f405f0a3805654580160a397e204797fa5fd8e4e010805e443963a9ac80625f4804640182cd018c01644390020a3811e5fe97f639397be01086ae9aca18e5f4897225f80260a487165ee8799017c0160a397f60ca8dce5ef804243ba579011ca060ab8045015c0160b5950a547811e548805e0159065017c01654288d245d804292b8096544405743b80423938c46118a6a5013c01629b8a6a5f1404b0a39329011c20610b8aaa06c80260538dfe43c8d0e1d240430a3803900fc01603f4033118800500bc64a001402708b8259006d84a005c016132802e))) (q (q (ReplayFast.packedGroup 5 0x13803e010948e00ba09d00cc00e001963605497e9006d4060299391001c00e006806200a8e9e00c801e501936a00180f639380ae008804601b90ae37ba08a4ed80c602e931500cc00e00680623a7801600c401b006803f003802a3a7803e00794064da800603e93f500fce9e00e801200f401b3a7801a0048056226806a0108206849982e37f82822888325010c06a00e806601097f5019c00e29a8066590971a0b58dee1a9951e05291fe27297e9019c00e29a80a239380665848072443911a43b906e3a1a4ae371a4fa58d407337ba0f28638f6a523406f00380ee8478111019c066003406b003802a501936a4ff806702b8022050815e42b89728228111015c00e3a7801a004803a10b822e00a805605382c6039804e7df806603c80f5015c00e0808ba63a7803a00480560178067132906a7994057003803a00a93fe58e97f604b80ae393811e42ba08a0318eae3da951500cc03a03f812a0049f7d00ace9e00c802a006812203080fe04a80be012c16279d402b00a803201288662958a862ac821e03480567fe89aa270806603f81620cd82e5015c86601d810e04e404b00c802a2a195f2097899e2b082b60038e9e00c8a8657c802a0438056045886601e821e8aaa3b20c0816e034815a01a9aaa6a280ae1c5963500cc00e00a803201280ba05482e258e404b00c807a0b88043003971258e80228f080ae041403f003804e3a7816a04880c27e040330b897f500ac2ca54780a652a402702996ad006c126074400f003803e00380260ba8019009c00e00782de009400f002802a0078a8600c804a027804201c808657c889a01b80ba87e800e04f810e00880da01591163d090ba06780de03280d22e98302049809a059406f00a8a86012807202195f221981b601b81aa197809e010801e00c808207ba25a44491163d590ba022808e0498136024408f2778231022c02a007814501cc02a00782ca00c404b9be802b00e8072012808e00a801203580860228179035c2d601c408b05c91fe82b808900ac08e01c804a00e810a3718dce00a8e3602281e293b80d61ec87a5042c072042806e27289da022809600c410b0238072012803a8f1906643b810905ec2e200c410337380a2017a4ae93c9065019c0660c840a703f80a6195800101fc1029b4405701f813900ac23a00a8056110410784780ed039cb5e04180e60da40b707f823d001c0b600141770f18005005c0160f0800505bc00600583b904ec01604e416b) (ReplayFast.packedGroup 3 0x589e5d002c00a001401300ba059001c00603f812a0df8001001c012001801a9be96ba0299805006c0265fd401303f800e0068ab600e800600a80126019646028802279f82e23f384ca02d940900ac0ea06e800e2ad803a0b580e200a810252a401b0038a6a2ad803a033906601780ea0b580160b8801a7df815600481ba00ac05a1c29511006c00e00180a204c80f605c9805001c02a006800600d8095001c0320078e9e01e8006004803e5fd80425c4a12a44390ee49896ad010c00e00797f6028a87660b96ae01f827500fc00e013807a00182d692b906282280da003801e)) (q (ReplayFast.packedGroup 2 0x3f800200880129e180120078009004c0fe00380020df80be004803600b8a8606a83020d5a12205d802a012402f05a8019002c00a0aa402b0028119003c0aa003402700293ad001c2de00140231928005004c00a014801a049822e004800600282ea137401b001800e01380b203f80aa) (ReplayFast.packedGroup 1 0x2801e0008006009400b0028016006400300380fe0088001002c00e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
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
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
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
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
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
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3536:=zb 22 0 (by decide)
  intro h8 h16 h22 h70 h78 h87 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27532 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z1093 u86 86),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z192 u72 72),(zb 61 5 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1304 u90 90),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2083,(zp false [17,63] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2851,(zp false [18,24,29] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1503,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),Z1503,Z1503⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [23,24,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3279,(zp false [29,30,57] [] 0 0 (by decide)),Z3279,Z3279⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1152,(zp true [11,38,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u70 Z1987 70),(zp true [37,41,62] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2751,(zp false [17,24,54] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨(R u8 Z307 8),(zp true [11,38] [32] 0 1 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1321,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1321,Z1321⟩,⟨Z2175,(zp false [20,54] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2868,(zp false [18,51,63] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [26,47] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1526,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96) u126 126),Z1526,Z1526⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u124 (R Z3103 u92 92) 124),(zp false [23,30,53] [] 0 0 (by decide)),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z960,(zp true [11,19,26] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1779,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,20,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3395,(zp false [29,53,63] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1201,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1201,Z1201⟩,⟨Z2041,(zp true [47,55,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2801,(zp false [17,29,54] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [14,41] [32] 0 1 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1385,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1385,Z1385⟩,⟨bk43.1.2.1.2.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2886,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1581,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1581,Z1581⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,33,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3176,(zp false [23,54,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z998,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z998,Z998⟩,⟨Z1840,(zp true [28,38,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3498,(zp false [39,54,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 55 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u8 Z1220 8),(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2060,(zp false [9,17] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2835 u87 87),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z483,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),Z483,Z483⟩,⟨Z1430,(zp true [19,35,37] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,9,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2942,(zp false [20,33,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z775 u80 80),(zp true [38,41] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2478,(zp false [6,20,29] [] 0 0 (by decide)),Z2478,Z2478⟩,⟨Z3246,(zp false [24,57,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z1022,(zp true [11,26,47] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1881,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1881,Z1881⟩,⟨(R Z2654 u60 60),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,(zb 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u22 Z1099 22),(zp true [11,35,47] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1955,(zp true [35,37,55] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 62 2 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1309,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1309,Z1309⟩,⟨Z2092,(zp false [20,23] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨Z2855,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2855,Z2855⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1507,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1507,Z1507⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u22 Z894 22),(zp true [11,14,28] [] 0 0 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1731,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u124 Z3296 124),(zp false [29,33,53] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1158,(zp true [11,47,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1996,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1996,Z1996⟩,⟨(R Z2781 u126 126),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z320,(zp true [11,55] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1325,(zp true [14,41,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2180,(zp false [23,29] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z2874,(zp false [20,23,30] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u22 Z1534 22),(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [23,33,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z985 u87 87),(zp true [11,19,38] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3417,(zp false [30,39,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u8 Z1207 8),(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2047,(zp false [3,23] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2808,(zp false [17,30,51] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1410 u92 92),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [29,63] [40] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2890,(zp false [20,29,30] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1585,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1585,Z1585⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,39,53] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3182,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3182,Z3182⟩⟩,⟨⟨Z1002,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1002,Z1002⟩,⟨Z1853,(zp true [28,47,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3528,(zp false [51,54,63] [] 0 0 (by decide)),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 57 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2064 8),(zp false [9,63] [46] 0 1 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2839 u87 87),(zp false [17,53,57] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1487,(zp true [19,37,55] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.2.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z2970 u60 60),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(zp true [38,62] [32] 0 1 (by decide)),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R Z2486 u80 80),(zp false [6,23,53] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3260,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z1031,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1031,Z1031⟩,⟨Z1885,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨(R u124 Z2663 124),(zp false [17,18,51] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1106 22),(zp true [11,37,41] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1969 u6 6),(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1313,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1313,Z1313⟩,⟨(R Z2101 u72 72),(zp false [20,29] [40] 1 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2859,(zp false [18,29,39] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1516,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1516,Z1516⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u124 Z3089 124),(zp false [23,29,30] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z932 u86 86),(zp true [11,14,38] [] 0 0 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1755,(zp true [26,35,47] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨Z2522,(zp false [9,18,20] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3320,(zp false [29,39,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1162,(zp true [11,55,62] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2020,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1360,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨Z2203,(zp false [23,39] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2878,(zp false [20,23,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨(R u109 Z2328 109),(zp false [3,29,33] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,39,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z990,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z990,Z990⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3464,(zp false [33,51,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 54 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u8 Z1211 8),(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2051,(zp false [3,39] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2815,(zp false [17,30,63] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z406,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),Z406,Z406⟩,⟨Z1415,(zp true [19,28,47] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.1.2.2.1.2.1,(zp false [30,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk49.2.2.2.1.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1589,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3220,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3220,Z3220⟩⟩,⟨⟨Z1006,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1006,Z1006⟩,⟨Z1864,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1864,Z1864⟩,⟨Z2626,(zp false [9,29,63] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z176,(m.conC 0 (by decide)),Z176,Z176⟩,⟨Z1254,(zp true [14,26,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u8 Z2068 8),(zp false [17,23] [46] 0 1 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2843,(zp false [18,20,29] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1493,(zp true [19,47,55] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [20,51,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(zp true [47,55] [32] 0 1 (by decide)),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u16 Z1633 16),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3264,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z1038,(zp true [11,28,55] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1889,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1889,Z1889⟩,⟨(R u124 Z2669 124),(zp false [17,20,29] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 (R Z1116 u6 6) 22),(zp true [11,37,62] [] 0 0 (by decide)),(R u22 (R Z1116 u6 6) 22),(R u22 (R Z1116 u6 6) 22)⟩,⟨(R u70 Z1979 70),(zp true [37,38,47] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,(zp false [17,24,29] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [11,26] [32] 0 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1317,(zp true [14,37,47] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2864,(zp false [18,29,57] [] 0 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨Z589,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z589,Z589⟩,⟨Z1520,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1520,Z1520⟩,⟨bk109.1.2.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 Z3099 124),(zp false [23,29,53] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z941,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z941,Z941⟩,⟨Z1771,(zp true [26,38,55] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3337,(zp false [29,51,54] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 10 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1166,(zp true [14,19,38] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2029,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2029,Z2029⟩,⟨Z2791,(zp false [17,29,33] [] 0 0 (by decide)),Z2791,Z2791⟩⟩,⟨⟨(R Z352 u87 87),(zp true [14,28] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1369,(R (zp true [19,22,37] [] 0 0 (by decide)) u87 87),Z1369,Z1369⟩,⟨bk43.2.1.1.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2882,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2882,Z2882⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1577,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),Z1577,Z1577⟩,⟨bk45.2.1.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R Z3153 u126 126),(zp false [23,51,63] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z994,(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),Z994,Z994⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2574,(zp false [9,24,57] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3489,(zp false [39,51,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 55 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1216 22),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2055,(zp false [6,17] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨Z2821,(zp false [17,39,51] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z455,(zp true [19,47] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1421,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.1,(zp false [53,63] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,30,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z767,(zp true [37,41] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1610,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,17,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3236,(zp false [24,29,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z1016,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1016,Z1016⟩,⟨Z1875,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1875,Z1875⟩,⟨(R Z2650 u60 60),(zp false [9,57,63] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z187,(m.conC 7 (by decide)),Z187,Z187⟩,⟨Z1276,(zp true [14,26,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2077,(zp false [17,39] [46] 0 1 (by decide)),Z2077,Z2077⟩,⟨Z2847,(zp false [18,23,29] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [25,31] [16] 1 0 (by decide)) u90 90) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1497,(zp true [19,55,62] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [20,53,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [47,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u16 Z1641 16),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3272,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3272,Z3272⟩⟩,⟨⟨(R u22 Z1044 22),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨bk109.1.1.2.1.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u124 Z2674 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(zb 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 35 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z1094 u87 87),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1939,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1939,Z1939⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 62 0 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1305 u90 90),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2086,(zp false [17,63] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2852,(zp false [18,24,57] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1504,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1504,Z1504⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [3,18,63] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,24,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,19] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3280,(zp false [29,30,63] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,(zp true [11,41,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u70 Z1988 70),(zp true [37,47,55] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u22 Z2754 22),(zp false [17,24,57] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u8 Z308 8),(zp true [11,47] [16] 1 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1322,(zp true [14,38,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2176,(zp false [20,57] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2869,(zp false [20,23,24] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z615 u92 92),(zp true [26,62] [16] 1 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u22 Z1528 22),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk109.2.1.1.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u124 (R Z3104 u92 92) 124),(zp false [23,30,63] [] 0 0 (by decide)),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z971,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z971,Z971⟩,⟨Z1780,(zp true [26,47,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(zp false [9,20,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3397,(zp false [29,54,63] [] 0 0 (by decide)),Z3397,Z3397⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 51 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1203 22),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2043,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨Z2804,(zp false [17,29,57] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [14,47] [16] 1 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1397,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨bk43.2.1.1.2.1.2,(zp false [29,53] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2887,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1582,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,33,54] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3179,(zp false [23,57,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z999,(R (zp true [11,22,62] [] 0 0 (by decide)) u87 87),Z999,Z999⟩,⟨Z1849,(zp true [28,41,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3500,(zp false [39,57,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 56 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u8 Z1221 8),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2061,(zp false [9,20] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨(R Z2836 u87 87),(zp false [17,51,54] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1437 u60 60),(zp true [19,35,47] [] 0 0 (by decide)),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2241 107),(zp false [3,9,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(zp false [20,33,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z776,(zp true [38,47] [32] 0 1 (by decide)),Z776,Z776⟩,⟨(R (R Z1620 u87 87) u96 96),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2482,(zp false [6,20,53] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3252,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3252,Z3252⟩⟩,⟨⟨Z1025,(zp true [11,26,55] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1882,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1882,Z1882⟩,⟨(R u124 Z2659 124),(zp false [17,18,30] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1100 22),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1964,(zp true [35,38,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 62 3 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1310,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1310,Z1310⟩,⟨(R Z2097 u72 72),(zp false [20,23] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2856,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1509,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1509,Z1509⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u124 Z3079 124),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z907,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z907,Z907⟩,⟨Z1742,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R u124 Z3307 124),(zp false [29,33,54] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 44 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1159,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1159,Z1159⟩,⟨Z2006,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z341,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z341,Z341⟩,⟨Z1326,(zp true [14,47,55] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2195,(zp false [23,29] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2875,(zp false [20,23,33] [] 0 0 (by decide)),Z2875,Z2875⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [28,47] [16] 1 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u22 Z1537 22),(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk45.2.2.2.2.2.2,(zp false [23,33,63] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z986,(zp true [11,19,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3434,(zp false [30,53,63] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 51 4 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1208,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1208,Z1208⟩,⟨Z2048,(zp false [3,29] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2809,(zp false [17,30,53] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1411 u92 92),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [29,63] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2891,(zp false [20,29,33] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1586,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3183,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3183,Z3183⟩⟩,⟨⟨Z1003,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1003,Z1003⟩,⟨Z1856,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3536,(zp false [53,54,63] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 57 3 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(zp true [14,26,35] [] 0 0 (by decide)),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R u8 Z2065 8),(zp false [17,20] [40] 1 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2840,(zp false [17,53,63] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1488,(zp true [19,38,55] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z2972 u60 60),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(zp true [41,47] [16] 1 0 (by decide)),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u16 Z1628 16),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,23,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3261,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3261,Z3261⟩⟩,⟨⟨Z1034,(zp true [11,28,37] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1886,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,⟨(R u124 Z2665 124),(zp false [17,20,23] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 Z1108 22),(zp true [11,37,47] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u70 Z1973 70),(zp true [35,47,62] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1314,(zp true [14,35,47] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,29] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2860,(zp false [18,29,51] [] 0 0 (by decide)),Z2860,Z2860⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1517,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1517,Z1517⟩,⟨(R u45 Z2312 45),(zp false [3,20,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3090 124),(zp false [23,29,33] [] 0 0 (by decide)),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [11,14,41] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1756,(zp true [26,35,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3324,(zp false [29,39,54] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 47 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1163,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1163,Z1163⟩,⟨Z2021,(zp true [38,47,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R Z2786 u86 86) u126 126),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1362,(zp true [14,55,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2204,(zp false [23,51] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2879,(zp false [20,23,54] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1574,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z1574,Z1574⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [23,39,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z991,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z991,Z991⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3465,(zp false [33,53,63] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1212 22),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2052,(zp false [3,39] [46] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2816,(zp false [17,33,39] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,26] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1416,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1416,Z1416⟩,⟨bk107.1.2.2.1.2.2,(zp false [33,63] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z750,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z750,Z750⟩,⟨Z1590,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,53,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3232,(zp false [24,29,30] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1007,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1007,Z1007⟩,⟨Z1867,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),Z1867,Z1867⟩,⟨Z2628,(zp false [9,30,54] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨Z177,(m.conC 1 (by decide)),Z177,Z177⟩,⟨Z1255,(zp true [14,26,47] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u8 Z2069 8),(zp false [17,24] [40] 1 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2844,(zp false [18,20,57] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1494,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1494,Z1494⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2999,(zp false [20,51,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1637 16),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3266,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3266,Z3266⟩⟩,⟨⟨(R Z1039 u92 92),(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1890,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1890,Z1890⟩,⟨(R u124 Z2671 124),(zp false [17,20,30] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 39 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1149,(zp true [11,38,47] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u70 Z1982 70),(zp true [37,41,47] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2748,(zp false [17,24,30] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [11,28] [32] 0 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1318,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1318,Z1318⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2865,(zp false [18,29,63] [] 0 0 (by decide)),Z2865,Z2865⟩⟩,⟨⟨Z593,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z593,Z593⟩,⟨(R u22 Z1521 22),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.2.1.1.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 (R Z3100 u92 92) 124),(zp false [23,29,54] [] 0 0 (by decide)),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z957,(zp true [11,14,62] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1772,(zp true [26,41,47] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3357,(zp false [29,51,63] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 47 5 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1167,(zp true [14,19,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2032,(zp true [41,47,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2795,(zp false [17,29,39] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1381,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1381,Z1381⟩,⟨bk43.1.2.2.2.1.1,(zp false [24,63] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2883,(zp false [20,24,29] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,38] [32] 0 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1578,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,29,63] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3169,(zp false [23,53,54] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z995,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z995,Z995⟩,⟨bk107.1.2.1.1.1,(zp true [28,35,47] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3493,(zp false [39,51,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 55 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2056 8),(zp false [6,20] [40] 1 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2827,(zp false [17,39,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z459,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),Z459,Z459⟩,⟨Z1424,(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),Z1424,Z1424⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z772 u80 80),(zp true [37,41] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1611,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1611,Z1611⟩,⟨Z2435,(zp false [6,17,53] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3237,(zp false [24,29,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1018,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1018,Z1018⟩,⟨Z1876,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1876,Z1876⟩,⟨Z2651,(zp false [17,18,20] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zb 61 2 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1278,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2078,(zp false [17,53] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨Z2848,(zp false [18,23,51] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1499,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1499,Z1499⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [20,54,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u16 Z1642 16),(zp true [26,28,47] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3273,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3273,Z3273⟩⟩,⟨⟨Z1068,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2677,(zp false [17,20,54] [] 0 0 (by decide)),Z2677,Z2677⟩,(zb 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 35 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1096 22),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1943,(zp true [35,37,41] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 6 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1306,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1306,Z1306⟩,⟨Z2087,(zp false [18,20] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2853,(zp false [18,24,63] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1505,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1505,Z1505⟩,⟨bk45.1.2.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3284,(zp false [29,33,39] [] 0 0 (by decide)),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z35,(zb 41 4 (by decide)),Z35,Z35⟩,⟨Z1154,(zp true [11,41,55] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u70 Z1989 70),(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2763,(zp false [17,24,63] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z309 8),(zp true [11,47] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1323,(zp true [14,41,47] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2177,(zp false [20,63] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2870,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z2870,Z2870⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [26,62] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u22 Z1530 22),(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,24,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3105,(zp false [23,33,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,19,35] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3399,(zp false [29,57,63] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 51 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 (R u8 Z1204 8) 22),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨Z2044,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨Z2806,(zp false [17,29,63] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z363 8),(zp true [14,47] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1403,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1403,Z1403⟩,⟨(R u43 Z2225 43),(zp false [29,53] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2888,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1583,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1583,Z1583⟩,⟨bk109.2.1.2.2.1,(zp false [3,33,63] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3180,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3180,Z3180⟩⟩,⟨⟨Z1000,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1000,Z1000⟩,⟨Z1850,(zp true [28,47,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3506,(zp false [51,53,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,(zb 56 2 (by decide)),Z141,Z141⟩,⟨(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u86 86) u87 87) u96 96)⟩,⟨(R u8 Z2062 8),(zp false [9,39] [46] 0 1 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2837 u87 87),(zp false [17,51,63] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1466,(zp true [19,37,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2952,(zp false [20,33,53] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1621 u96 96),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2483 u80 80),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3255,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z1027,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1027,Z1027⟩,⟨Z1883,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1883,Z1883⟩,⟨Z2660,(zp false [17,18,33] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1102 22),(zp true [11,35,62] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z1966 u6 6),(zp true [35,41,47] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk113.2.2.2.1.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 62 4 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1311,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1311,Z1311⟩,⟨(R Z2098 u72 72),(zp false [20,24] [40] 1 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2857,(zp false [18,29,30] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1513,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1513,Z1513⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u124 Z3080 124),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1749,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1749,Z1749⟩,⟨bk113.1.1.1.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R (R Z3314 u96 96) u126 126),(zp false [29,33,63] [] 0 0 (by decide)),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1160,(zp true [11,47,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2017,(zp true [38,41,47] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2783 u86 86),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z344,(zp true [11,62] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1327,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨Z2201,(zp false [23,33] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2876,(zp false [20,23,39] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [28,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [23,39,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z988 u87 87),(zp true [11,19,47] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [9,23,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3462,(zp false [33,39,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u8 Z1209 8),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2049,(zp false [3,29] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2810,(zp false [17,30,54] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(zp true [14,62] [16] 1 0 (by decide)),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1412,(zp true [19,26,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.1.1,(zp false [29,63] [46] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2892,(zp false [20,29,39] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1587,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3184,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3184,Z3184⟩⟩,⟨⟨Z1004,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1004,Z1004⟩,⟨Z1859,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 22 1 (by decide))⟩⟩,⟨⟨⟨Z165,(m.conC 2 (by decide)),Z165,Z165⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(zp true [14,26,37] [] 0 0 (by decide)),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2066,(zp false [17,20] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2841,(zp false [17,57,63] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1489,(zp true [19,38,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,17,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u124 Z2975 124),(zp false [20,39,54] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [41,47] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1629,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1629,Z1629⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3262,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3262,Z3262⟩⟩,⟨⟨(R Z1036 u92 92),(zp true [11,28,38] [] 0 0 (by decide)),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1887,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1887,Z1887⟩,⟨Z2666,(zp false [17,20,24] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1110 22),(zp true [11,37,55] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1975,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1315,(zp true [14,35,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [20,30] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2861,(zp false [18,29,53] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨Z579,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),Z579,Z579⟩,⟨Z1518,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z1518,Z1518⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u124 Z3092 124),(zp false [23,29,39] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(zp true [11,14,47] [] 0 0 (by decide)),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1768,(zp true [26,37,47] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3325,(zp false [29,39,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1164,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1164,Z1164⟩,⟨Z2022,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2022,Z2022⟩,⟨Z2787,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(zp true [14,26] [16] 1 0 (by decide)),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1365,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1365,Z1365⟩,⟨Z2206,(zp false [23,51] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2880,(zp false [20,23,57] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1575,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u126 126),Z1575,Z1575⟩,⟨bk45.2.2.1.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z992,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z992,Z992⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3467,(zp false [33,54,63] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 54 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u22 (R u8 Z1213 8) 22),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2053 8),(zp false [3,53] [40] 1 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2818,(zp false [17,33,51] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1418,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1418,Z1418⟩,⟨bk107.1.2.2.1.1,(zp false [51,63] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2916,(zp false [20,29,57] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨Z761,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z761,Z761⟩,⟨Z1591,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,54,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3234,(zp false [24,29,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1008,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1008,Z1008⟩,⟨Z1870,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1870,Z1870⟩,⟨Z2647,(zp false [9,39,63] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 61 0 (by decide)),Z181,Z181⟩,⟨Z1267,(zp true [14,26,55] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2070,(zp false [17,29] [40] 1 0 (by decide)),Z2070,Z2070⟩,⟨Z2845,(zp false [18,23,24] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨Z512,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z512,Z512⟩,⟨Z1495,(zp true [19,47,62] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,17,53] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨bk43.2.2.2.1.1,(zp false [20,53,54] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1638,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1638,Z1638⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3267,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3267,Z3267⟩⟩,⟨⟨(R Z1041 u92 92),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u124 Z2672 124),(zp false [17,20,39] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1150,(zp true [11,38,55] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u70 Z1984 70),(zp true [37,41,55] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u22 Z2749 22),(zp false [17,24,39] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1319,(zp true [14,37,62] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2866,(zp false [18,30,53] [] 0 0 (by decide)),Z2866,Z2866⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1523,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),Z1523,Z1523⟩,⟨bk109.1.2.2.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 (R Z3101 u92 92) 124),(zp false [23,29,57] [] 0 0 (by decide)),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z958,(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),Z958,Z958⟩,⟨Z1774,(zp true [26,41,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3359,(zp false [29,53,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 48 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1169,(zp true [14,19,55] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨Z2035,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2035,Z2035⟩,⟨Z2796,(zp false [17,29,51] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1382,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1382,Z1382⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2884,(zp false [20,24,53] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1579,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1579,Z1579⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3171,(zp false [23,53,57] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z996,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z996,Z996⟩,⟨Z1833,(zp true [28,37,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3495,(zp false [39,53,54] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 55 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u8 Z1218 8),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2058 8),(zp false [6,23] [40] 1 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2830,(zp false [17,39,54] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z475,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),Z475,Z475⟩,⟨Z1425,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1425,Z1425⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,9,20] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z773 u80 80),(zp true [37,47] [16] 1 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1614,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1614,Z1614⟩,⟨(R u16 Z2455 16),(zp false [6,18,29] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3239,(zp false [24,30,53] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z1019,(zp true [11,26,37] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1878,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1878,Z1878⟩,⟨(R Z2652 u60 60),(zp false [17,18,23] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 61 3 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1301 u90 90),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2080,(zp false [17,53] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨Z2849,(zp false [18,23,53] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1500,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z1500,Z1500⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u16 Z1644 16),(zp true [26,28,55] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3274,(zp false [29,30,53] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2681,(zp false [17,20,57] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1097 22),(zp true [11,35,38] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1949,(zp true [35,37,47] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,23,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 62 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1308,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1308,Z1308⟩,⟨Z2089,(zp false [18,29] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨Z2854,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2854,Z2854⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1506,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1506,Z1506⟩,⟨bk45.2.1.1.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z883,(zp true [11,14,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u124 Z3295 124),(zp false [29,33,51] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 42 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1155,(zp true [11,41,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1990,(zp true [37,47,62] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2772,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z310 8),(zp true [11,55] [16] 1 0 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1324,(zp true [14,41,55] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2178,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Z2178,Z2178⟩,⟨Z2873,(zp false [20,23,29] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1532,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1532,Z1532⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [23,33,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z984 u87 87),(zp true [11,19,37] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1782,(zp true [26,55,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3413,(zp false [30,33,54] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,(zb 51 2 (by decide)),Z88,Z88⟩,⟨Z1206,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1206,Z1206⟩,⟨Z2046,(zp false [3,20] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2807,(zp false [17,30,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [14,55] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1409 u92 92),(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2889,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z2889,Z2889⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (zp true [31,47] [32] 0 0 (by decide)) u96 96),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1584,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),Z1584,Z1584⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,39,51] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3181,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3181,Z3181⟩⟩,⟨⟨Z1001,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1001,Z1001⟩,⟨Z1851,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1851,Z1851⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3519,(zp false [51,53,63] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 57 0 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(zp true [14,26,28] [] 0 0 (by decide)),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2063,(zp false [9,63] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨(R Z2838 u87 87),(zp false [17,53,54] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1468,(zp true [19,37,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2965,(zp false [20,33,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z784 16),(zp true [38,62] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R Z2484 u80 80),(zp false [6,23,39] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3258,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩,⟨⟨Z1028,(zp true [11,26,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1884,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨(R u124 Z2662 124),(zp false [17,18,39] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1104 22),(zp true [11,37,38] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1967 u6 6),(zp true [35,47,55] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1312,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1312,Z1312⟩,⟨(R Z2099 u72 72),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2858,(zp false [18,29,33] [] 0 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨Z565,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z565,Z565⟩,⟨Z1514,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z1514,Z1514⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u124 Z3083 124),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(zp true [11,14,37] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1754,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(zp false [9,17,63] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(zp false [29,39,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1161,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1161,Z1161⟩,⟨Z2018,(zp true [38,47,55] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(zp true [11,62] [32] 0 1 (by decide)),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1330,(zp true [14,47,62] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2202,(zp false [23,39] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2877,(zp false [20,23,51] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,62] [16] 1 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z1572,Z1572⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,39,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z989,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z989,Z989⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3463,(zp false [33,39,63] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 54 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1210,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1210,Z1210⟩,⟨Z2050,(zp false [3,39] [40] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2813,(zp false [17,30,57] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(zp true [14,62] [32] 0 1 (by decide)),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1414,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1414,Z1414⟩,⟨bk107.1.2.2.2.1.1,(zp false [29,63] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2893,(zp false [20,29,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z724,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),Z724,Z724⟩,⟨Z1588,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,39,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3211,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1005,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1005,Z1005⟩,⟨Z1862,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1862,Z1862⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨Z175,(m.conC 8 (by decide)),Z175,Z175⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(zp true [14,26,38] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,⟨(R u8 Z2067 8),(zp false [17,23] [40] 1 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2842,(zp false [18,20,23] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨Z500,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),Z500,Z500⟩,⟨Z1490,(zp true [19,41,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u124 Z2986 124),(zp false [20,39,63] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(zp true [47,55] [16] 1 0 (by decide)),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1631 16),(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(zp false [6,29,33] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z1037 u92 92),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1888,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1888,Z1888⟩,⟨(R u124 Z2668 124),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 Z1113 22),(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u70 Z1976 70),(zp true [37,38,41] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2731,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1316,(zp true [14,37,41] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2862,(zp false [18,29,54] [] 0 0 (by decide)),Z2862,Z2862⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1519,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z1519,Z1519⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3095 124),(zp false [23,29,51] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z936,(zp true [11,14,55] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1769,(zp true [26,37,55] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3333,(zp false [29,51,53] [] 0 0 (by decide)),Z3333,Z3333⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1165,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1165,Z1165⟩,⟨Z2026,(zp true [41,47,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2790,(zp false [17,29,30] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(zp true [14,26] [32] 0 1 (by decide)),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1368,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1368,Z1368⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2881,(zp false [20,23,63] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1576,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1576,Z1576⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [23,51,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z993,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z993,Z993⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3488,(zp false [39,51,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 55 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2054,(zp false [3,63] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2819,(zp false [17,33,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [19,35] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1419,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.2,(zp false [53,63] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk113.2.2.2.1.2.2,(zp false [20,29,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z764,(zp true [35,47] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1592,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3235,(zp false [24,29,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z1009,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1009,Z1009⟩,⟨Z1873,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1873,Z1873⟩,⟨(R Z2649 u60 60),(zp false [9,53,63] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 61 1 (by decide)),Z182,Z182⟩,⟨Z1275,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1275,Z1275⟩,⟨Z2076,(zp false [17,29] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2846,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z2846,Z2846⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1496,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1496,Z1496⟩,⟨bk107.2.1.2.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [47,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u16 Z1639 16),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3268,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3268,Z3268⟩⟩,⟨⟨Z1042,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2673,(zp false [17,20,51] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1151,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨(R u70 Z1985 70),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u22 Z2750 22),(zp false [17,24,53] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z300,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z300,Z300⟩,⟨Z1320,(zp true [14,38,47] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2155,(zp false [20,53] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2867,(zp false [18,33,63] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R Z613 u80 80),(zp true [26,47] [16] 1 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u22 Z1524 22),(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk109.2.1.1.2.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 (R Z3102 u92 92) 124),(zp false [23,29,63] [] 0 0 (by decide)),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z959,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z959,Z959⟩,⟨Z1775,(zp true [26,47,55] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3392,(zp false [29,53,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 48 1 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1173,(zp true [14,19,62] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z2038,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z2038,Z2038⟩,⟨Z2797,(zp false [17,29,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z360 8),(zp true [14,38] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1383,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z1383,Z1383⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2885,(zp false [20,24,63] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1580,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),Z1580,Z1580⟩,⟨bk109.2.2.1.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3174,(zp false [23,53,63] [] 0 0 (by decide)),Z3174,Z3174⟩⟩,⟨⟨Z997,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z997,Z997⟩,⟨Z1837,(zp true [28,37,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3496,(zp false [39,53,63] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 9 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1219,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1219,Z1219⟩,⟨(R u8 Z2059 8),(zp false [6,53] [46] 0 1 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2834,(zp false [17,39,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [22,31] [32] 0 0 (by decide)) u87 87) u96 96),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1427,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1427,Z1427⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,30,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(zp true [37,47] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1617,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1617,Z1617⟩,⟨Z2456,(zp false [6,20,23] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3241,(zp false [24,53,63] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z1021,(zp true [11,26,38] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1879,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,⟨(R Z2653 u60 60),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 61 4 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1302 u90 90),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(zp false [17,57] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2850,(zp false [18,23,57] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1501,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z1501,Z1501⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,18,39] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [23,24,29] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [55,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1647,(zp true [26,28,62] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3278,(zp false [29,30,54] [] 0 0 (by decide)),Z3278,Z3278⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,20,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 35 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
