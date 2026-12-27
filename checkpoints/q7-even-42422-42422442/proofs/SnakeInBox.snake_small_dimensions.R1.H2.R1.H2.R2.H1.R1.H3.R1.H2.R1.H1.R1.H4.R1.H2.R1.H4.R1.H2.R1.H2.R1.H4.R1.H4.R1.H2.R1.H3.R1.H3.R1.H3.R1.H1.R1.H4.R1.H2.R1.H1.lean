import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s34939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 6272631653468280750094) (lf 57349)) (node (lf 1368227) (lf 918813493921284112) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 6715398556030482104350) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693605) (lf 122604673695752) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209030) (lf 3211631) (lf 8707745989688981749780) (lf 79791760605869320014209030)) (node (lf 837765199679471754) (lf 711652306021744664) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302198343) (lf 7527091329569755938856) (lf 5302198343) (lf 5302198343)) (node (lf 15772246187) (lf 1062965521542905892) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387271) (lf 131954482479132) (lf 6936741474914936373286) (lf 96216999387271)) (node (lf 35737416622121) (lf 8855274908481676066840) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707800064226900869260) (lf 1080969471201902636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506990739664) (lf 6936642379230459625480) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10268893331) (lf 107214061633582) (lf 855787287454646320) (lf 10268893331)) (node (lf 105015642742935) (lf 116553870114844) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 131949449314356) (lf 1728711) (lf 1728711)) (node (lf 8523817025) (lf 8559955859918876213260) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1204363) (lf 3178821) (lf 8707709957593427836942) (lf 1204363)) (node (lf 1368103) (lf 756683905188560912) (lf 1368103) (lf 1368103)) (node (lf 140200686117023) (lf 819742001653530654) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047274567) (lf 116007872364556) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 765702099828031524) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 6420178589958019465240) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477237857281671176) (lf 7822284270745919422504) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1957999) (lf 950367284923760682) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 927848736225869854) (lf 9002812839971183280166) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 86864371630108) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8781650092566125297862) (lf 1144046255204073516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 134706416615636) (lf 747672308155727880) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14563877001) (lf 1080971125167358006) (lf 1062977062656868400) (lf 14563877001)) (node (lf 94905178124558541550665754) (lf 954865381221548060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827037) (lf 9372026953419035902006) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 6936723446222775697420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 6567788569145960087572) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 927820693310373904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 8855355976573503766558) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 1004392886386851854) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 89620398571544) (lf 1062939679261065252) (lf 1155085)) (node (lf 61026184060967) (lf 783709901133545496) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 95661001654316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507191861423) (lf 129757338239024) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 936828446616682632) (lf 92369916461096) (lf 114360618188842) (lf 936828446616682632)) (node (lf 1089973376418857106) (lf 819747494782369820) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 941365585509941392) (lf 9371783754641110941742) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 1062924286098276360) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 107215269593152) (lf 8781505966376422457404) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1080976068271767580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810645) (lf 8855337980866691924032) (lf 1810645) (lf 1810645)) (node (lf 3522845) (lf 855760899175481356) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 1044916484390125588) (lf 9597689991)) (node (lf 15637749927) (lf 8855274904083629555728) (lf 15637749927) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 783718697629237288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 1062972117538930708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918813498284261508) (lf 13086588956) (lf 9002857874867945439268) (lf 918813498284261508)) (node (lf 105015105904783) (lf 819738698689445912) (lf 105015105904783) (lf 105015105904783)) (node (lf 1495254455082844172) (lf 864791188308672556) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 62129856946225) (lf 5239505895649074839560) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 116559171977260) (lf 9002857878166480322602) (lf 46731190542357)) (node (lf 1499191) (lf 8053424156) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 864793387331960884) (lf 121510330671253) (lf 121510330671253)) (node (lf 137454792966332) (lf 1044949471886901256) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 253977) (lf 684626311687372816) (lf 1044949475913433156) (lf 253977)) (node (lf 12886450362) (lf 7379454321087469649950) (lf 12886450362) (lf 12886450362)) (node (lf 1892547) (lf 954875279242330188) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 9002857861673805905932) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 6936723447322287325198) (lf 155655)) (node (lf 29140078370853) (lf 79172890492944) (lf 29140078370853) (lf 29140078370853)) (node (lf 96114251527134608856891438) (lf 783713204634501150) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15906709733) (lf 122609506254856) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111943) (lf 3342703) (lf 9003074038853966594068) (lf 110512261111943)) (node (lf 8633913991695749628042) (lf 83566373601304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512007) (lf 819747499211669544) (lf 13490512007) (lf 13490512007)) (node (lf 62129722466349) (lf 1099000915631702052) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113811198713999) (lf 139648916504604) (lf 9002776811174164250662) (lf 113811198713999)) (node (lf 62126769446959) (lf 7822284261949826400280) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695823) (lf 954873077803057196) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 102265520603188) (lf 1062952873400696880) (lf 10671546515)) (node (lf 12953510041) (lf 837769590141796380) (lf 12953510041) (lf 12953510041)) (node (lf 1826967) (lf 8855274924974350483510) (lf 1826967) (lf 1826967)) (node (lf 8121098305) (lf 6272631652368769122316) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1597587) (lf 3293509) (lf 6272631656766815633428) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 7084306408210998558736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015911243935) (lf 8855274911780210950174) (lf 105015911243935) (lf 105015911243935)) (node (lf 16577798375) (lf 1004406080392364044) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 878288798419763216) (lf 7231889378995314442276) (lf 1006739467)) (node (lf 59926672416781) (lf 7084261376612771282968) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013061) (lf 7527172394363048755240) (lf 119311039013061) (lf 119311039013061)) (node (lf 110621361578709332567834670) (lf 1062972119015325738) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1140973577) (lf 1144021518340046878) (lf 8560136018197622521894) (lf 1140973577)) (node (lf 63225878454323) (lf 837756396002066460) (lf 63225878454323) (lf 63225878454323)) (node (lf 8781650092016033906830) (lf 954858784151732270) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114783987) (lf 8560036922513145774088) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959676955) (lf 878307492936286266) (lf 1099009158747635760) (lf 3959676955)) (node (lf 105016045559963) (lf 900825483422728220) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810587) (lf 864793391090106426) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 8707610877302113878028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 765693303735009300) (lf 10000375941)) (node (lf 57727112241189) (lf 1143993478645383184) (lf 57727112241189) (lf 57727112241189)) (node (lf 532543) (lf 954849990474891294) (lf 532543) (lf 532543)) (node (lf 108807456308923179341512744) (lf 1004407180038225934) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740957921293) (lf 89620398637080) (lf 7010564478907416199204) (lf 24740957921293)) (node (lf 34637770743847) (lf 864774695634173976) (lf 34637770743847) (lf 34637770743847)) (node (lf 7181295691) (lf 927837185984806956) (lf 7181295691) (lf 7181295691)) (node (lf 140203773452495) (lf 1004410481660166204) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 107214061027372) (lf 6936777505910978658346) (lf 1204243)) (node (lf 64325524299827) (lf 1080956277062172700) (lf 64325524299827) (lf 64325524299827)) (node (lf 696403) (lf 9371810776238875213870) (lf 696403) (lf 696403)) (node (lf 16846315707) (lf 936846588155150344) (lf 16846315707) (lf 16846315707))) (node (node (lf 87421577519247) (lf 112163273244748) (lf 8781532987974186729532) (lf 87421577519247)) (node (lf 1548349) (lf 1080980466318344220) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 8855355995265201438784) (lf 1826975) (lf 1826975)) (node (lf 3277089) (lf 1062926485121531916) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 6936777493816350752788) (lf 11208351879)) (node (lf 128104447385737) (lf 7822284257551779889168) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840344261) (lf 8855220874082240544808) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 950352990869733412) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 13086654492) (lf 9002866882067200196644) (lf 1171471)) (node (lf 131404458746023) (lf 918817891967991832) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1080963973643681836) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194665) (lf 6272523563778688778248) (lf 7584194665) (lf 7584194665))) (node (node (lf 83418980732527781374738436) (lf 10939727916) (lf 8707746001783609655338) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 837765192095219740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8117540287063797563540) (lf 900825483422728244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523735103) (lf 6051171644292049518604) (lf 8523735103) (lf 8523735103))) (node (node (lf 237593) (lf 7822104113566684741648) (lf 8781713156148537688168) (lf 237593)) (node (lf 35738356244511) (lf 9371702681051725103134) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925283) (lf 1080980466855444564) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 9002866868873060663308) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 846754799298150414) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 711647909451644944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691405487) (lf 864777994169122846) (lf 106115691405487) (lf 106115691405487)) (node (lf 16443613413) (lf 666609716234977292) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3252619) (lf 6936723459416915230756) (lf 110511187370117)) (node (lf 59926672416811) (lf 900803493189877784) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 7600896320263237877800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177963) (lf 1004407181648838694) (lf 16175177963) (lf 16175177963))) (node (node (lf 113810124955783) (lf 878297595452440606) (lf 114360349753382) (lf 113810124955783)) (node (lf 62125695672361) (lf 9371846792941266337816) (lf 62125695672361) (lf 62125695672361)) (node (lf 1504262753983447054) (lf 1080976068271767596) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224480056519836713138) (lf 6567779555349635563528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 10939727924) (lf 1062953972912341040) (lf 12282159239)) (node (lf 12886392984) (lf 927841584031383580) (lf 12886392984) (lf 12886392984)) (node (lf 9076798002143725928598) (lf 864791192066850870) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3187075) (lf 7010501415318493364236) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 7010501419716539875348) (lf 2483101701)) (node (lf 96218610196615) (lf 9371702673355143708688) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200551833775) (lf 7527136360068471586846) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911047) (lf 1004410478438940684) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 878307490117713936) (lf 8781415881189735350308) (lf 10403029131)) (node (lf 59927477723149) (lf 711652312061558808) (lf 59927477723149) (lf 59927477723149)) (node (lf 128106595131529) (lf 7822338313941447966760) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 122608163455024) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175837705) (lf 92369915904040) (lf 8707718977986822127654) (lf 26939175837705)) (node (lf 92487031319406406267060242) (lf 927828389891653660) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 132505178595529) (lf 6863008546213539004462) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577781943) (lf 936842190108573704) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 1144021520219095098) (lf 8781496953679609561138) (lf 12550627475)) (node (lf 138001394393267) (lf 1080969471201902620) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728715) (lf 918836586618650682) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 6936741460621285212172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3490133) (lf 7231889370199221420052) (lf 13221666949)) (node (lf 26940786647049) (lf 9371729694952907980816) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575613) (lf 1144001175227400222) (lf 12953575613) (lf 12953575613)) (node (lf 132506789404873) (lf 950350790772703252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 80999653353768227677749252) (lf 837759151089598488) (lf 8707664933691781955620) (lf 80999653353768227677749252)) (node (lf 61027123585067) (lf 1143997876691894296) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 100059182432300) (lf 15772278987) (lf 15772278987)) (node (lf 9372026984762366017710) (lf 1062965523153518652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 107214597963820) (lf 8707664936990316838954) (lf 12013707411)) (node (lf 33538661720085) (lf 3490021404) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 9371900848231422787630) (lf 1728659) (lf 1728659)) (node (lf 16846266557) (lf 936852085713371144) (lf 16846266557) (lf 16846266557))) (node (node (lf 999903581552459926) (lf 131952335061104) (lf 8707908141265799938108) (lf 999903581552459926)) (node (lf 33539064504365) (lf 1144046255204073500) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 9371873836529263165504) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 8560090967907697573900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 9002812830075578630164) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 8855355968876922372112) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747289221) (lf 837761893560385576) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960235) (lf 950357388916310052) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750411) (lf 107214866432028) (lf 1071971071530221604) (lf 25840603750411)) (node (lf 1071961176664260774) (lf 83570937200664) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960662733) (lf 954865381221548076) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192107241) (lf 936825697433911304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83572884127876) (lf 95668450787374) (lf 9003083058147849257002) (lf 83572884127876)) (node (lf 12819292339) (lf 954858784151683100) (lf 12819292339) (lf 12819292339)) (node (lf 581655) (lf 1144019866924613684) (lf 581655) (lf 581655)) (node (lf 140204310388927) (lf 6051198665889813790732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 532505) (lf 711647907975233552) (lf 532505) (lf 532505)) (node (lf 69823350956079) (lf 837756396002181150) (lf 69823350956079) (lf 69823350956079)) (node (lf 8929278100447367282850) (lf 950336496316022792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260721) (lf 1062963870664851468) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1597573) (lf 3162431) (lf 7010609502809062080526) (lf 1597573)) (node (lf 92370051022980) (lf 7822131135164449013776) (lf 92370051022980) (lf 92370051022980)) (node (lf 106115691372703) (lf 6863008537417445982238) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443547813) (lf 950350790235832332) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261243017) (lf 3539321) (lf 8560036937906308562980) (lf 110512261243017)) (node (lf 33538124898317) (lf 83570937004056) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259986953) (lf 9371783751342576058408) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823949) (lf 950357389318963242) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7600842263877932630150) (lf 878301993499017246) (lf 6936777503711955402790) (lf 7600842263877932630150)) (node (lf 62126769446929) (lf 1080947481506611224) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405666967695) (lf 1080980466318344236) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724918087124272316500) (lf 8560027915313891016712) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893333) (lf 837769597188259894) (lf 127557308317744) (lf 10268893333)) (node (lf 34638710399019) (lf 1144014369366392860) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 918834387595395126) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 8781388846397831544844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 8707601874500905631764) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 837748699420786704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9371810785588751548590) (lf 9371810767442782191646) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 9076870068535266164902) (lf 1062972117002059788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 89620398440472) (lf 855774093315014692) (lf 11476787339)) (node (lf 26941189349391) (lf 6862945483724127797272) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906121) (lf 9371900844932887904296) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058063) (lf 122608700391472) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114908697059469) (lf 837761900606865448) (lf 801734195516145706) (lf 114908697059469)) (node (lf 133603213598867) (lf 1144001175226662940) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912724066449) (lf 9371765740242601426990) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523833403) (lf 846751500763267080) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878293) (lf 954868685058244672) (lf 9002866889763781591090) (lf 4093878293)) (node (lf 105015911211163) (lf 109959216431132) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 1080966173204283450) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 8707628891700623392780) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 846758097833033748) (lf 1006706695)) (node (lf 11342766245) (lf 1143993478645448720) (lf 11342766245) (lf 11342766245)) (node (lf 1630403) (lf 837761893560320040) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 950362885400789012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787531) (lf 1144021517937393688) (lf 936852087592419364) (lf 112709673787531)) (node (lf 61027123585039) (lf 7822203197156533583896) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928551661581) (lf 131948911951916) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372022478413690945710) (lf 1044957721847988286) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1220629) (lf 107215269134380) (lf 936852087995072554) (lf 1220629)) (node (lf 11363464594523139899412) (lf 109955994976284) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1531270608053633044) (lf 837769590141796404) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 15906611389) (lf 936853185225015304) (lf 15906611389) (lf 15906611389))) (node (node (lf 2080612377) (lf 139651063988344) (lf 936856487383826494) (lf 2080612377)) (node (lf 33538661785629) (lf 756691602306826270) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 1080969471739166784) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 936852085981806604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 8707718968091217477652) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 9371900831738748370960) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 92367030222888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846282987) (lf 950363985986175012) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 112163272884252) (lf 8781713118765142343716) (lf 87420906365067)) (node (lf 26941189365801) (lf 8855256894083166552088) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886822541) (lf 900825483422728236) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990184) (lf 6936615357632695353352) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 864786796906020910) (lf 114361155076144) (lf 1237015)) (node (lf 12819292327) (lf 100059182432284) (lf 12819292327) (lf 12819292327)) (node (lf 1827033) (lf 954875276826345524) (lf 1827033) (lf 1827033)) (node (lf 1148553160883421374) (lf 6567707499954620760076) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 319523) (lf 79168327090192) (lf 319523) (lf 319523)) (node (lf 69823216705591) (lf 1080950779504066590) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 1004392885984198664) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 9003074034455920082956) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 738668407435853838) (lf 90117)) (node (lf 1400995) (lf 927820693310242832) (lf 1400995) (lf 1400995)) (node (lf 69823216672815) (lf 6862972508620426952734) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852564549) (lf 950362884595482632) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869320014209028) (lf 3244399) (lf 1062963871201722388) (lf 79791760605869320014209028)) (node (lf 1053944579064422562) (lf 756688302966538264) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 98531217785703672605851654) (lf 7600878305864728363048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1062972118612672548) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431687) (lf 10939727900) (lf 7010528451209908797478) (lf 113809185431687)) (node (lf 26941189333009) (lf 837753101628162072) (lf 26941189333009) (lf 26941189333009)) (node (lf 8707854109071898132620) (lf 105561169854508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 7231790284410349322248) (lf 1990771) (lf 1990771))) (node (node (lf 10671562903) (lf 1144009973803499566) (lf 882808885621522480) (lf 10671562903)) (node (lf 135802505322663) (lf 131948911951900) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 1144046255204073524) (lf 2023635) (lf 2023635)) (node (lf 1040497) (lf 8707529812508821061644) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1335435) (lf 3195205) (lf 8781496933888400261134) (lf 1335435)) (node (lf 30239724216359) (lf 6420223621556246741008) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911309487) (lf 9371765731446508404766) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047274535) (lf 122604942131212) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 3408255) (lf 6567806592340562624548) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 711652307498156056) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 8855301938875533361192) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324303) (lf 116012436766762) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9346855575561) (lf 954870333990141982) (lf 7010609516003201613862) (lf 9346855575561)) (node (lf 91882494649641645356941328) (lf 783713199668314140) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8191291231262545068174) (lf 139646433427500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 6936723444023752441864) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 100066497855542) (lf 1071984262045827120) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 1080966172666970140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 1144014369366933558) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 7010510422517748121612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 6936723450620822208532) (lf 10000343173)) (node (lf 1384489) (lf 954842291477250064) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 918821193455861790) (lf 35738356260913) (lf 35738356260913)) (node (lf 66527500509225) (lf 1004396184921784334) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 15944059559947) (lf 107212584615960) (lf 1071946878650023972) (lf 15944059559947)) (node (lf 34637904994319) (lf 83566373732376) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769480) (lf 819750793317302316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485263) (lf 130856849883184) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114358941237388) (lf 107213658980392) (lf 1044928579018031146) (lf 114358941237388)) (node (lf 8929061901273685835922) (lf 837761893560287260) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080978823360118928) (lf 7822284274044454305838) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114816755) (lf 1071931485487235080) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080563215) (lf 1144019869408149568) (lf 936856487249608764) (lf 2080563215)) (node (lf 9224227824150619963546) (lf 112158239719452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810637) (lf 900825486644019264) (lf 1810637) (lf 1810637)) (node (lf 3440927) (lf 882782497342357516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1062930883168043028) (lf 10134560903)) (node (lf 128104447402121) (lf 837748703581650960) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 6715398561528040243240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110232232) (lf 1098994317488193556) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112159850864778) (lf 95668450738204) (lf 936853187104063524) (lf 112159850864778)) (node (lf 131404458746027) (lf 837753097467363352) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323595) (lf 900819985864507436) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584211049) (lf 5460866824533992112136) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801155093) (lf 116561319460908) (lf 936853187506716714) (lf 46732801155093)) (node (lf 34638307680295) (lf 139646432804892) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 1080966172666970164) (lf 134705007206549) (lf 134705007206549)) (node (lf 1126034063100707004) (lf 1062963870396416008) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 253969) (lf 6862873421732043227152) (lf 1062977069367787624) (lf 253969)) (node (lf 1564735) (lf 7600815249972386922526) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 9371900864724097204300) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 7231979437793722482700) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 8707610878401625505806) (lf 155659)) (node (lf 29139809902597) (lf 1143993478645252112) (lf 29139809902597) (lf 29139809902597)) (node (lf 96114251527134608856825886) (lf 9371729702649489375262) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16443580645) (lf 1044951121154342920) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3482023) (lf 6272640672762163413028) (lf 84122371432581)) (node (lf 26941055131685) (lf 819738698689249304) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 9371765736944066543656) (lf 15503843527) (lf 15503843527)) (node (lf 13429734148749317144652) (lf 950352991003951142) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 96217938911371) (lf 139651063988252) (lf 801731996492890150) (lf 96217938911371)) (node (lf 62125695688721) (lf 8855301930079440338968) (lf 62125695688721) (lf 62125695688721)) (node (lf 1504262753983479878) (lf 1080973869248479276) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16846348531) (lf 6125057697579801018376) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282159251) (lf 107214866432052) (lf 1071960072789655600) (lf 12282159251)) (node (lf 12282306713) (lf 864791188308672540) (lf 12282306713) (lf 12282306713)) (node (lf 2023623) (lf 837769594302578742) (lf 2023623) (lf 2023623)) (node (lf 991297) (lf 738667307924226060) (lf 991297) (lf 991297)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 738671705970737172) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 7600815242275805528080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866543) (lf 837756400163045406) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257863) (lf 950363984375562252) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 878294295977984016) (lf 936842191987621924) (lf 2885787659)) (node (lf 33538124849165) (lf 7526983234382605828120) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 7600959370658021179432) (lf 128107132035269) (lf 128107132035269)) (node (lf 110620845065368920025317422) (lf 1071979318270083114) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 26939175854089) (lf 92369915838504) (lf 8707709970787567370278) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 864777994168942620) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858317001) (lf 1080959575597154350) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 765686706665242632) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 102265521111098) (lf 7010609522600271380530) (lf 10671579283)) (node (lf 138001528627387) (lf 918839882200645660) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827019) (lf 9371810782835944980538) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 9002758782482003574796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 6567806583544469602324) (lf 11074117765)) (node (lf 26940786663433) (lf 7084333429808762830864) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362575921) (lf 9371900839435329765406) (lf 4362575921) (lf 4362575921)) (node (lf 108807751456828358694338600) (lf 1071979316391034894) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42333143965709) (lf 107212584681496) (lf 7231925407792333471780) (lf 42333143965709)) (node (lf 25841409253391) (lf 954846689523761176) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893214411) (lf 954858784151683116) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452463) (lf 1044951124644003900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422724115) (lf 10939170860) (lf 7010564482205951082538) (lf 3422724115)) (node (lf 29140480991253) (lf 92367030124572) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 918829989548884014) (lf 1745107) (lf 1745107)) (node (lf 16846250171) (lf 8707664918298619166728) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014032031887) (lf 113262784872526) (lf 1044949475376562236) (lf 105014032031887)) (node (lf 35738222026805) (lf 116556286296092) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 918839885153534016) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 1071933684510490636) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 7010564470111323176980) (lf 13355835527)) (node (lf 15637749897) (lf 8855301925681393827856) (lf 15637749897) (lf 15637749897)) (node (lf 125908377215173) (lf 783718702192640040) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742763) (lf 1004396186398179364) (lf 7315742763) (lf 7315742763))) (node (node (lf 25840603766799) (lf 100066497314844) (lf 9002893903664964468772) (lf 25840603766799)) (node (lf 131403384938639) (lf 927825091356950552) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 100063611633708) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695729) (lf 630578717843881992) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980840616371454885892) (lf 8053612588) (lf 1098992669697146922) (lf 83418980840616371454885892)) (node (lf 11437512784544503578646) (lf 864786790262095900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406036) (lf 954868679756480564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529086) (lf 639588116121894924) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 237585) (lf 8855121781696298680336) (lf 237585) (lf 237585)) (node (lf 69823350956091) (lf 783713199668428830) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990851) (lf 9372026969911710318676) (lf 1990851) (lf 1990851)) (node (lf 3178801) (lf 936856484028383244) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 114358739140622) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 6715326490739862650896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691405471) (lf 1080950779504132126) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676933) (lf 950340894631034892) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001391241) (lf 3375481) (lf 7010510435711887654948) (lf 92919001391241)) (node (lf 33538124898341) (lf 918817891967795224) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 7822257249148155150376) (lf 1646665) (lf 1646665)) (node (lf 132507057873101) (lf 1044957720237375526) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113811198828687) (lf 89620801290270) (lf 1044926379994775590) (lf 113811198828687)) (node (lf 35737416605713) (lf 8855392002071987912728) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967755) (lf 112158239719468) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 6936714436824497684488) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 13087211572) (lf 1098982770468175920) (lf 1253401)) (node (lf 12215189656) (lf 954863182198259740) (lf 12215189656) (lf 12215189656)) (node (lf 14564368585) (lf 9371810780636921724982) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 936838891842076684) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 7231862348601457147924) (lf 4630585349)) (node (lf 127005338443943) (lf 783705503087034384) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551833759) (lf 7822284265248361283614) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 1044951121422778380) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 1144003925214478352) (lf 9002776810074652622884) (lf 11476770955)) (node (lf 1433647) (lf 9371657641756916432920) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 9371864816135868874792) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192090831) (lf 116011227922480) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473613) (lf 107213658423336) (lf 1044949473900167206) (lf 3288473613)) (node (lf 102816619585683) (lf 954849988058529820) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858284177) (lf 7822239238048180518958) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144050111280365750) (lf 8707628889501600137224) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12550627467) (lf 900827140743299136) (lf 9002857882564526833714) (lf 12550627467)) (node (lf 103916399583387) (lf 105561169854492) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056403) (lf 8855392020763685584954) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 7010528436916257636364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 8707628896098669903892) (lf 13221798021)) (node (lf 57727649128485) (lf 864770297587728400) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953567420) (lf 783718697226567720) (lf 12953567420) (lf 12953567420)) (node (lf 132506789404841) (lf 950352989795991572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000834017446539126980612) (lf 878304192119652376) (lf 9002812838871671652388) (lf 81000834017446539126980612)) (node (lf 61026049810447) (lf 783709901536215064) (lf 61026049810447) (lf 61026049810447)) (node (lf 8634004080183119200394) (lf 102258474123308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 1062972120223285308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 102265520603180) (lf 9002812842170206535722) (lf 12013723795)) (node (lf 64325524299813) (lf 100059182366748) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 1080959576134516782) (lf 1744981) (lf 1744981)) (node (lf 16443613405) (lf 8560136001704948105224) (lf 16443613405) (lf 16443613405))) (node (node (lf 999903581552459918) (lf 131954482544752) (lf 8781695117560772362300) (lf 999903581552459918)) (node (lf 33539064504349) (lf 139646433427484) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 8855392024062220468288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8707664920497642422284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3228009) (lf 936852086518677524) (lf 1122313)) (node (lf 58827026571307) (lf 918813496874467344) (lf 58827026571307) (lf 58827026571307)) (node (lf 125908377182341) (lf 900812289283096616) (lf 125908377182341) (lf 125908377182341)) (node (lf 16846266603) (lf 1004400584444756004) (lf 16846266603) (lf 16846266603))) (node (node (lf 25840603750407) (lf 105564055535644) (lf 1098992669294493732) (lf 25840603750407)) (node (lf 1071952929991475342) (lf 1143997876691959832) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510062301325) (lf 1080966172666970156) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192107217) (lf 8559919828922833928200) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 116558434312338) (lf 107214061076526) (lf 846774590507466800) (lf 116558434312338)) (node (lf 12282388647) (lf 1080959575597105180) (lf 12282388647) (lf 12282388647)) (node (lf 974871) (lf 1080973869248479284) (lf 974871) (lf 974871)) (node (lf 1148555360443678942) (lf 6124985642184786214924) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 532497) (lf 756683904920027152) (lf 532497) (lf 532497)) (node (lf 69823350956063) (lf 864777994169057310) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 1004379691844468744) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 8707908114877520871436) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138823) (lf 3277119) (lf 7231970431693979353102) (lf 1138823)) (node (lf 125355601207458) (lf 8855148803294062952464) (lf 125355601207458) (lf 125355601207458)) (node (lf 140200686117047) (lf 7084369466302363254814) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369543845) (lf 1004393985764278284) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 8707610890496253411364) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 1143997876691763224) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259970569) (lf 7379562412976084877352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177933) (lf 950362886877184042) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842271574581174410) (lf 878304192522305566) (lf 7010564480006927826982) (lf 7600842271574581174410)) (node (lf 91882494649641645491191848) (lf 9372026936926361485336) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 113813078204559) (lf 116556286296108) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724904574675183108148) (lf 8707601867903835865096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268893321) (lf 878304194132918326) (lf 129756331606064) (lf 10268893321)) (node (lf 33539064487979) (lf 864793387331960860) (lf 33539064487979) (lf 33539064487979)) (node (lf 679963) (lf 8855392018564662329398) (lf 679963) (lf 679963)) (node (lf 3326211) (lf 9002749775282748817420) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3440973) (lf 8781388850795878055956) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 864770297587662864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9371810785588751548574) (lf 900806794946347038) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1908841) (lf 1071979316256817164) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 83567380234264) (lf 882795691481890852) (lf 13624270987)) (node (lf 61026184060971) (lf 7379454317788934766616) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 1080956277599633448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192058031) (lf 127557509644336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114908697059465) (lf 878304193193394216) (lf 846770192460939306) (lf 114908697059465)) (node (lf 837769598262853778) (lf 92361929850908) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178579089) (lf 7084387489496965791790) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089211) (lf 855758700152225800) (lf 2089211) (lf 2089211))) (node (node (lf 4093878285) (lf 954870336271843392) (lf 1098992670234017842) (lf 4093878285)) (node (lf 138001528610987) (lf 1144024264971190300) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 9372026955618059157562) (lf 2056347) (lf 2056347)) (node (lf 3440925) (lf 9002776796880513089548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 855765297221992468) (lf 2617319431)) (node (lf 92919941079177) (lf 819734305072136208) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663171) (lf 864783491727196200) (lf 1663171) (lf 1663171)) (node (lf 132506789159081) (lf 1004406080929234964) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112709673787525) (lf 107212987154460) (lf 8560136017098110894116) (lf 112709673787525)) (node (lf 105015105904807) (lf 8855220865286147522584) (lf 105015105904807) (lf 105015105904807)) (node (lf 1495254455082893380) (lf 8053489708) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1974385) (lf 1071972722542493758) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 112155286667299) (lf 8560136020396645777450) (lf 29139004465171)) (node (lf 11363716799950764785684) (lf 113254932512796) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1531287650685304852) (lf 1080963973643681844) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 137455329968348) (lf 8707718961494147710984) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 2080612369) (lf 684626310076760080) (lf 8707746012778725933118) (lf 2080612369)) (node (lf 95507501207548606221221916) (lf 6715371534432717832222) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876163) (lf 9372026958916594040896) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 8560136003903971360780) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760533807327459983364) (lf 3195245) (lf 8781505944386189901844) (lf 79791760533807327459983364)) (node (lf 102816082649227) (lf 1080943083460100112) (lf 102816082649227) (lf 102816082649227)) (node (lf 8412670170696942895236) (lf 1144006672784982056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943819) (lf 1004407181514620964) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387275) (lf 113262784528412) (lf 9003074047650059616292) (lf 96216999387275)) (node (lf 35737416622125) (lf 819738703118647320) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 918839882200645676) (lf 130306960629901) (lf 130306960629901)) (node (lf 1085498367919587536) (lf 936826796945555464) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080579607) (lf 878307492130979886) (lf 1044932977064558640) (lf 2080579607)) (node (lf 12819292311) (lf 102258474123292) (lf 12819292311) (lf 12819292311)) (node (lf 1777863) (lf 112158239719476) (lf 1777863) (lf 1777863)) (node (lf 9408965512754617893054) (lf 6936642381429482881036) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 819734300642738192) (lf 352291) (lf 352291)) (node (lf 34638576082975) (lf 86869472018462) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258149) (lf 1004393985495842824) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 666610813397794830) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 6936714440123032567822) (lf 155653)) (node (lf 1466531) (lf 954842291477118992) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 7084333437505344225310) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564517) (lf 950363984107126792) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3260783) (lf 1098992668220751892) (lf 84122371432583)) (node (lf 1053937981793255562) (lf 83565836730392) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893181639) (lf 7822239234749645635624) (lf 13893181639) (lf 13893181639)) (node (lf 1941613) (lf 1071979317867429924) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 8053612572) (lf 8560054953404329705510) (lf 96217938927759)) (node (lf 62125695688745) (lf 9371783742546483036184) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854107422429315212) (lf 1144019866924613676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 936830095480487944) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 100066497314868) (lf 114361826246704) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 8053489692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 139646433427508) (lf 1728663) (lf 1728663)) (node (lf 1040449) (lf 9002677717688710758412) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8781713106670514438158) (lf 1597579)) (node (lf 56628540153895) (lf 6715371526736136437776) (lf 56628540153895) (lf 56628540153895)) (node (lf 105015911309471) (lf 7084387480700872769566) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449927719) (lf 950357387305697292) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 6936741473815424745508) (lf 7379454317793767399556)) (node (lf 33538393350157) (lf 6715326495137909162008) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035271) (lf 864783495485456424) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438291503) (lf 1044951123436044330) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1140973581) (lf 1080971123556745246) (lf 7231970444888118886438) (lf 1140973581)) (node (lf 32439284441139) (lf 86864908501020) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 819750793317351470) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 7010510420318724866056) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 107214598504502) (lf 1071986461069115440) (lf 1269787)) (node (lf 105016045559987) (lf 102262634922012) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 7822284280641524072506) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 936839991353720844) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 8707610881700160389140) (lf 11074084997)) (node (lf 26940786663461) (lf 1080943082922672144) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592305) (lf 9371864810638310735902) (lf 4362592305) (lf 4362592305)) (node (lf 108807751488355205487820872) (lf 122605076348942) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42332338626571) (lf 783715955561054232) (lf 1098968476816900132) (lf 42332338626571)) (node (lf 61027123601455) (lf 819738698689380376) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 837765192095219756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773485231) (lf 1004407183125233724) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114358941237384) (lf 1144021519011135528) (lf 1062942977795948586) (lf 114358941237384)) (node (lf 33538661834789) (lf 864783491727163420) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360086160) (lf 8855301942174068244526) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17114816747) (lf 6936777487219280986120) (lf 17114816747) (lf 17114816747))) (node (node (lf 4228112399) (lf 1144021520621748288) (lf 8560172059089269456956) (lf 4228112399)) (node (lf 9224218816401005428890) (lf 1144026463994478620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827023) (lf 9371846814931498893376) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 114358604922892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 1071938082557001748) (lf 11208302727)) (node (lf 11342749833) (lf 9371783738148436525072) (lf 11342749833) (lf 11342749833)) (node (lf 97926681115943859833552900) (lf 6862972514117985091624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1080992018976014504) (lf 950350791846445092) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112159649513604) (lf 107214061027356) (lf 8560145024297365651492) (lf 112159649513604)) (node (lf 131403384971407) (lf 864774695634239512) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 918834384642424876) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913457) (lf 6051162634893771505672) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 131952334995500) (lf 8707718980185845383210) (lf 46732801187861)) (node (lf 65425170161703) (lf 95661001654300) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 102262634922036) (lf 134704470204565) (lf 134704470204565)) (node (lf 134156258083004) (lf 1071971069651173384) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 532511) (lf 7084234350616960499728) (lf 1071984268622545000) (lf 532511)) (node (lf 35738356244535) (lf 8855193846986918133790) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990891) (lf 1080976068808933452) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 8560145011103226118156) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 6567806580245934718990) (lf 548875)) (node (lf 55528894341157) (lf 6198817656675055681552) (lf 55528894341157) (lf 55528894341157)) (node (lf 96114251527134608588390430) (lf 819741997224329246) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15638241477) (lf 1044957718224109576) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454789) (lf 3178869) (lf 747687701318516772) (lf 92918464454789)) (node (lf 33538393350187) (lf 837753097467166744) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 7379535391378320605224) (lf 13893165191) (lf 13893165191)) (node (lf 13429734148749317144620) (lf 1004396186532397094) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 113810124955787) (lf 89620801224734) (lf 846767993437683750) (lf 113810124955787)) (node (lf 35737416605737) (lf 864774699392434200) (lf 35737416605737) (lf 35737416605737)) (node (lf 1504245711217672206) (lf 109959216431148) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16577880243) (lf 6272631650169745866760) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 107215269134388) (lf 1098981670956531760) (lf 10671546503)) (node (lf 12953395353) (lf 900819985864507420) (lf 12953395353) (lf 12953395353)) (node (lf 1630359) (lf 9371783759039157452854) (lf 1630359) (lf 1630359)) (node (lf 925761) (lf 6567779557548658819084) (lf 925761) (lf 925761)))) (node (node (node (lf 1089541) (lf 3162439) (lf 6567779561946705330196) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866527) (lf 9371783745845017919518) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257831) (lf 1004407179904008204) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 878297594512916496) (lf 8560054952304818077732) (lf 2885804043)) (node (lf 59927477723173) (lf 7822131139562495524888) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 7822320299542938452008) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361578709332567638062) (lf 1098994318964588586) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473615) (lf 107213658357800) (lf 8781496947082539794470) (lf 3288473615)) (node (lf 92487031319406406334308386) (lf 900806791724777500) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 132505178595533) (lf 95665565106222) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783975) (lf 6936741458422261956616) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 107214866939962) (lf 936852088531943474) (lf 10671579275)) (node (lf 103916399648939) (lf 927847081589604380) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056415) (lf 900822188109135930) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 765688905688498188) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 6936741465019331723284) (lf 13221601413)) (node (lf 57727649128487) (lf 8855220860888101011472) (lf 57727649128487) (lf 57727649128487)) (node (lf 532541) (lf 1080950780041494558) (lf 532541) (lf 532541)) (node (lf 108807751488355205487591464) (lf 950349691261059092) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42334217707533) (lf 819744752580083736) (lf 936846590034198564) (lf 42334217707533)) (node (lf 61026049810471) (lf 1080947480969183256) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 95665565057068) (lf 15772262603) (lf 15772262603)) (node (lf 140203773255855) (lf 1044957721713770556) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10134659219) (lf 13086654508) (lf 936846590436851754) (lf 10134659219)) (node (lf 64324987412517) (lf 1144006672784883740) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 927837188803641390) (lf 1728707) (lf 1728707)) (node (lf 16846332141) (lf 7010609499510527197192) (lf 16846332141) (lf 16846332141))) (node (node (lf 105014031999119) (lf 1144027568137027662) (lf 1062963873886076988) (lf 105014031999119)) (node (lf 35738222026797) (lf 1144030862041055260) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 9371864829330008408128) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 1098955282677366796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 936846588960456724) (lf 11208417415)) (node (lf 1044928033423917192) (lf 864770301345923088) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117111478853765) (lf 9371729708147047514152) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960523) (lf 116009482977316) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789811215) (lf 107214597963804) (lf 1044949473765949476) (lf 43432789811215)) (node (lf 131404458745999) (lf 954846689523826712) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 1144014369366392876) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194609) (lf 6936606350433440595976) (lf 7584194609) (lf 7584194609))) (node (node (lf 117108257235091) (lf 13087211564) (lf 8707908131370195288106) (lf 117108257235091)) (node (lf 11437512780695877238806) (lf 918829986595848220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 1080969471201902644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204578889919) (lf 6936615359831718608908) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 532509) (lf 684626316250775568) (lf 532509) (lf 532509)) (node (lf 35738356211759) (lf 86864908615710) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990819) (lf 1144030862041350228) (lf 1990819) (lf 1990819)) (node (lf 3211569) (lf 8707745985290935238668) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1062927584633159694) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 6862900443329807499280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117051) (lf 86869472083998) (lf 140200686117051) (lf 140200686117051)) (node (lf 15906676901) (lf 950349690724188172) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187435657) (lf 3408249) (lf 7231871364596804927524) (lf 110511187435657)) (node (lf 24741897609229) (lf 954846689523630104) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 8855274917277769089064) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726093) (lf 116009885630506) (lf 15906726093) (lf 15906726093))) (node (node (lf 6420178585566483398790) (lf 107212987334686) (lf 1062940778772693030) (lf 6420178585566483398790)) (node (lf 62125695672337) (lf 954846691940007960) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858300559) (lf 1144026463994478636) (lf 114912858300559) (lf 114912858300559)) (node (lf 64329148440629) (lf 7231862342004387381256) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1677893641) (lf 139648916504628) (lf 114362363183152) (lf 1677893641)) (node (lf 12886278296) (lf 1080963973643681820) (lf 12886278296) (lf 12886278296)) (node (lf 14564368537) (lf 900819989085880374) (lf 14564368537) (lf 14564368537)) (node (lf 3219847) (lf 8560027917512914272268) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 936838892378947604) (lf 1409392645)) (node (lf 127005875314855) (lf 79168327221264) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551768223) (lf 8855301933377975222302) (lf 140200551768223) (lf 140200551768223)) (node (lf 16577781927) (lf 1044957718492545036) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 1144021517400522768) (lf 801730896981262372) (lf 13624254603)) (node (lf 26941189349415) (lf 756688303235072024) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 927833890268758056) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090799) (lf 122608297689136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473609) (lf 819747502097350696) (lf 8707908129171172032550) (lf 3288473609)) (node (lf 133603213631667) (lf 1080950779503951900) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595473) (lf 8855256906177794457646) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131113) (lf 8781415865796572561416) (lf 8121131113) (lf 8121131113))) (node (node (lf 837756402512576650) (lf 918841539252813888) (lf 8560145031993947045938) (lf 837756402512576650)) (node (lf 138001394393259) (lf 1144019866924613660) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728667) (lf 954865383637680186) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 7231889365801174908940) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 9002776801278559600660) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 1080943082922737680) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 92362466754600) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 116008409235476) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017453136196747268) (lf 878307490654584856) (lf 7010609514903689986084) (lf 81000834017453136196747268)) (node (lf 61027123585063) (lf 6715398552731947221016) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 105557411659820) (lf 1679437) (lf 1679437)) (node (lf 9372026984762365821102) (lf 1098994320172548156) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013756563) (lf 107214866432044) (lf 7010609518202224869418) (lf 12013756563)) (node (lf 64325524299797) (lf 102258474057756) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 9372026949020989390894) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443613373) (lf 8707709954294892953608) (lf 16443613373) (lf 16443613373))) (node (node (lf 999903581552427150) (lf 1144046257687216240) (lf 8781713131959281877052) (lf 999903581552427150)) (node (lf 33539064438813) (lf 756691601769955358) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 954868682172563520) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 9002812825677532119052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40133852274697) (lf 3309929) (lf 8707709960891962720276) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 9371864802941729341456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172896167502018) (lf 954855485616848936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726091) (lf 950362886474530852) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 107215269134364) (lf 8707908128071660404772) (lf 43433863667727)) (node (lf 1071961176664260750) (lf 7527091320773662916632) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 102262634922028) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074449) (lf 8707493781512778776584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 116558232961156) (lf 819750800632234030) (lf 855781789896425520) (lf 116558232961156)) (node (lf 12282388631) (lf 95665565057052) (lf 12282388631) (lf 12282388631)) (node (lf 1540295949250248726) (lf 109959216431156) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 1148555360443547838) (lf 6272559594774731063308) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10625612833327407104016) (lf 79167790219280) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 34638576148527) (lf 900806791724892190) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315726437) (lf 950340894362599432) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 9003056020057410568204) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 936852086116024334) (lf 1204359)) (node (lf 1026913085091496068) (lf 711647914015047696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691307167) (lf 7822239229252087496734) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892455) (lf 950352989259120652) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 8781397866791225835556) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 6198817661073102192664) (lf 59926403964941) (lf 59926403964941)) (node (lf 1477237857281687620) (lf 7527136365566029725736) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906676941) (lf 1004406082405629994) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 864780749256523806) (lf 8560090982201348735014) (lf 7600842271574581174406)) (node (lf 91882494582086001678942224) (lf 1143997876692516888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131405532717199) (lf 1144030862041055276) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662549) (lf 9002749773083725561864) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876937) (lf 878307492667850806) (lf 130855843250224) (lf 10268876937)) (node (lf 34638576115755) (lf 900822184887795740) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 954863184614424630) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 9002749779680795328532) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 900799095143497744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9371810785588751483038) (lf 9371846796239801221150) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 66528037642313) (lf 1098994316951322636) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 107212584484888) (lf 114360215535652) (lf 11476885643)) (node (lf 34637904994343) (lf 756688308335345688) (lf 34637904994343) (lf 34637904994343)) (node (lf 7969930299079227113608) (lf 9372026945722454507560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 127558314950704) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697043081) (lf 864783498371137576) (lf 855777391849898026) (lf 114908697043081)) (node (lf 1089973376620322978) (lf 783718697226534940) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178546321) (lf 8855274920576303972398) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056435) (lf 114358336487432) (lf 2056435) (lf 2056435))) (node (node (lf 33537050976269) (lf 1080971125838446656) (lf 7231979464182001549372) (lf 33537050976269)) (node (lf 102816351084699) (lf 927853678659469340) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956932425629850) (lf 1144016568390189114) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 801717702841729036) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 882786895388868628) (lf 4764803079)) (node (lf 128104447402149) (lf 9371765723749927010320) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 92367030157352) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 950367283447365652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79174300680324) (lf 107213658325020) (lf 8707709969688055742500) (lf 79174300680324)) (node (lf 96218744414351) (lf 783709906099617816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1495237412451287052) (lf 139646432870444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856946281) (lf 1071979319612260414) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801122323) (lf 112161125400620) (lf 8707709972986590625834) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 116553870049308) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308434414017740820) (lf 100063611633716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 137455329968316) (lf 8781505937789120135176) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 4362330141) (lf 5829855753602429288464) (lf 8707908142365311565886) (lf 4362330141)) (node (lf 11658630518499585720364) (lf 6862945487022662680606) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1925351) (lf 1144019866925072448) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 8707709956493916209164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 9002866873271107174420) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 9372026932528314974224) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412670172895966150788) (lf 6863008542915004121128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943787) (lf 1044951123033391140) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 116561319460892) (lf 765703199339659302) (lf 113809185431691)) (node (lf 26941189365777) (lf 9371765728147973521432) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 927847081589604396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507124990160) (lf 6051198663690790535176) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3691192343) (lf 954858789453594670) (lf 1062947375842476080) (lf 3691192343)) (node (lf 12282290327) (lf 105557411659804) (lf 12282290327) (lf 12282290327)) (node (lf 2023641) (lf 113257751363636) (lf 2023641) (lf 2023641)) (node (lf 8523817073) (lf 7010429357724455305228) (lf 8523817073) (lf 8523817073))) (node (node (lf 417827) (lf 837748699420655632) (lf 417827) (lf 417827)) (node (lf 69823216705583) (lf 1144001175226777630) (lf 69823216705583) (lf 69823216705583)) (node (lf 7852630117) (lf 950352988990685192) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 8707529813608332689422) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 8707601871202370748430) (lf 90119)) (node (lf 1351717) (lf 1080943082922541072) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 7822203200455068467230) (lf 69823216607263) (lf 69823216607263)) (node (lf 6778560549) (lf 116012436488200) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454791) (lf 3285391) (lf 8707908119275567382548) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 783709901133414424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503794375) (lf 8855256902879259574312) (lf 15503794375) (lf 15503794375)) (node (lf 59930564993069) (lf 1098994318561935396) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113810124972175) (lf 13087211548) (lf 8707628905994274553894) (lf 113810124972175)) (node (lf 35737416622097) (lf 7527136356769936703512) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898083468) (lf 918844280247222316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 8707529810309797806088) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282175639) (lf 107214597963828) (lf 1044938474622779440) (lf 12282175639)) (node (lf 12953510057) (lf 139646432870428) (lf 12953510057) (lf 12953510057)) (node (lf 2023647) (lf 7822257256844736544822) (lf 2023647) (lf 2023647)) (node (lf 991345) (lf 6125057699778824273932) (lf 991345) (lf 991345)))) (node (node (node (lf 1335443) (lf 3260741) (lf 6125057704176870785044) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 6862945479326081286160) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866551) (lf 7822257243650597011486) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040927463) (lf 950362884863918092) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 107212047613968) (lf 7010528450110397169700) (lf 1138699)) (node (lf 59927477755949) (lf 6862900447727854010392) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147913) (lf 9371810772940340330536) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438094895) (lf 1062965521945559082) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854093) (lf 107212987891742) (lf 936852087726637094) (lf 26939175854093)) (node (lf 63225610018867) (lf 819741997224149020) (lf 63225610018867) (lf 63225610018867)) (node (lf 8781650092566125265038) (lf 837765192095268910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800631) (lf 936839991085285384) (lf 8523800631) (lf 8523800631))) (node (node (lf 3959660571) (lf 1144014371850010678) (lf 1099008059235991600) (lf 3959660571)) (node (lf 105016045559979) (lf 1144016568389681180) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056413) (lf 8855301948771138011194) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 8560036924712169029644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 9002758786880050085908) (lf 13221568645)) (node (lf 22542605918217) (lf 79172890624016) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592305) (lf 8855392005370522796062) (lf 4362592305) (lf 4362592305)) (node (lf 108807751488355205487820840) (lf 950363984509779982) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 15944059559941) (lf 878297595049787416) (lf 6936777502612443775012) (lf 15944059559941)) (node (lf 61026184060943) (lf 837753097467297816) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302231115) (lf 918829986595848236) (lf 5302231115) (lf 5302231115)) (node (lf 131407411798191) (lf 950367286131720252) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 114358941221000) (lf 95668450738220) (lf 1098971775351783466) (lf 114358941221000)) (node (lf 33538661834773) (lf 900812289282998300) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080978823225868432) (lf 864786794020339758) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114816699) (lf 7231925392399170682888) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551816850382935736334) (lf 109964249989192) (lf 8707746011679214305340) (lf 10551816850382935736334)) (node (lf 9224227823600260169882) (lf 113257751363612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2089183) (lf 7822338327135587500096) (lf 2089183) (lf 2089183)) (node (lf 3522847) (lf 1044912086343614476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 1098959680723877908) (lf 10134610055)) (node (lf 15637749925) (lf 7527136352371890192400) (lf 15637749925) (lf 15637749925)) (node (lf 117111747322053) (lf 7084333443002902364200) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 1004393987374891044) (lf 1925227) (lf 1925227))) (node (node (lf 112159850864772) (lf 10939170844) (lf 8707718976887310499876) (lf 112159850864772)) (node (lf 105015105872015) (lf 900803493190074392) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 954863182198259756) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210993) (lf 6124949611188743929864) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801122309) (lf 8053424163) (lf 9002866885365735079978) (lf 46732801122309)) (node (lf 11437260579116744491030) (lf 819750793317302300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406084) (lf 1144016568389681204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 1098992667415445512) (lf 2089087) (lf 2089087))) (node (node (lf 1946361873) (lf 7526956208386795044880) (lf 1071986467645800556) (lf 1946361873)) (node (lf 35738356244527) (lf 756691606870229022) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925315) (lf 9372026965513663807564) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 8707718963693170966540) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 6936741461720796839950) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 711647908914774032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691405495) (lf 837756396002246686) (lf 106115691405495) (lf 106115691405495)) (node (lf 15638241445) (lf 1062965519663857672) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 3277173) (lf 6567788577942053109796) (lf 110510650499205)) (node (lf 26941055131661) (lf 864774695634042904) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 7527109343968265453608) (lf 15503777927) (lf 15503777927)) (node (lf 110016382146554406048989228) (lf 122606686961702) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911367) (lf 107212987269150) (lf 855775192826642470) (lf 96217938911367)) (node (lf 26941055115281) (lf 9371810764144247308312) (lf 26941055115281) (lf 26941055115281)) (node (lf 1504262753983479822) (lf 1144024264971190316) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315699) (lf 738665108900970504) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 131952334995508) (lf 114361960480816) (lf 12282224791)) (node (lf 12886393000) (lf 918834384642424860) (lf 12886393000) (lf 12886393000)) (node (lf 2023575) (lf 8855301946572114755638) (lf 2023575) (lf 2023575)) (node (lf 3162371) (lf 6936714439023520940044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3342663) (lf 6936714443421567451156) (lf 872488965)) (node (lf 100617059377319) (lf 756683910288834576) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015642808479) (lf 7379562407478526738462) (lf 105015642808479) (lf 105015642808479)) (node (lf 16577847527) (lf 950367282910494732) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 107212047810576) (lf 8707628904894762926116) (lf 9597722763)) (node (lf 59926403915789) (lf 8855148807692109463576) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 9371846801737359360040) (lf 128107668906181) (lf 128107668906181)) (node (lf 110621361578709332299202606) (lf 116011093688368) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1140957193) (lf 783718705078321192) (lf 936853187238281254) (lf 1140957193)) (node (lf 92487031319405306755432466) (lf 918821190502694940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858316945) (lf 1144009971319865390) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783927) (lf 7010528434717234380808) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550660251) (lf 1144016570873266234) (lf 8707709977384637136946) (lf 12550660251)) (node (lf 103916399648923) (lf 954868679756480540) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826971) (lf 9371846811632964010042) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 6567806579146423091212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 7010528441314304147476) (lf 11074183301)) (node (lf 57727112241161) (lf 783705508053106704) (lf 57727112241161) (lf 57727112241161)) (node (lf 532529) (lf 9372026940224896368670) (lf 532529) (lf 532529)) (node (lf 108807751488355205353373736) (lf 1004392886789505044) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217805837) (lf 878301993096364056) (lf 8560090981101837107236) (lf 42334217805837)) (node (lf 34637770743823) (lf 83570937135128) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980235) (lf 1144009971319816236) (lf 13758980235) (lf 13758980235)) (node (lf 9372026984762366017742) (lf 1062952873400885308) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 100066497314860) (lf 8560090984400371990570) (lf 10403094675)) (node (lf 64324987412501) (lf 95660598984732) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 954858786567913518) (lf 1990867) (lf 1990867)) (node (lf 16846332093) (lf 7231970428395444469768) (lf 16846332093) (lf 16846332093))) (node (node (lf 999886538786652302) (lf 116561319755860) (lf 1071971073140834364) (lf 999886538786652302)) (node (lf 35738222026781) (lf 131949449314332) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 927847084408291392) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 7010564465713276665868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 8707664924895688933396) (lf 13356032135)) (node (lf 1400875) (lf 9371810759746200797200) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 819747494782468136) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960491) (lf 122606552743972) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863553039) (lf 102265520603164) (lf 1062963872275464228) (lf 43433863553039)) (node (lf 855780147877691534) (lf 1080947480969248792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 918836583665713196) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161841) (lf 7010393326728413020168) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108257235077) (lf 139648916504620) (lf 9003074050948594499626) (lf 117108257235077)) (node (lf 11437512784544503480342) (lf 927837185984806940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 679959) (lf 105561169854516) (lf 679959) (lf 679959)) (node (lf 140204578824383) (lf 936826797213990924) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 204817) (lf 9371630615761105649680) (lf 204817) (lf 204817)) (node (lf 35738356146207) (lf 819741997224263710) (lf 35738356146207) (lf 35738356146207)) (node (lf 1597603) (lf 1144046255204139120) (lf 1597603) (lf 1597603)) (node (lf 3244337) (lf 1044949472155336716) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 6936777490517815869454) (lf 1335429)) (node (lf 125905424130181) (lf 7084261372214724771856) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691372719) (lf 1144001175226843166) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443547845) (lf 1004392886252634124) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261177481) (lf 3449251) (lf 936839992964333604) (lf 110512261177481)) (node (lf 59926403964965) (lf 1080947480969052184) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 837761897721184296) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 122606955397162) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600770206283894702214) (lf 819744752982736926) (lf 1098969576328527910) (lf 7600770206283894702214)) (node (lf 35737416572945) (lf 9371900836136794882072) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967751) (lf 113257751363628) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528305913909) (lf 936838891573641224) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1261021641035644936) (lf 139651063988276) (lf 1062957271447273520) (lf 1261021641035644936)) (node (lf 1531963) (lf 100063611633692) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 9371846809433940754486) (lf 14564270233) (lf 14564270233)) (node (lf 3252619) (lf 8707601870102859120652) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 8560027921910960783380) (lf 2483134469)) (node (lf 127005875364007) (lf 819734300642869264) (lf 127005875364007) (lf 127005875364007)) (node (lf 7084410014100092207262) (lf 864777997927317534) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15503777959) (lf 1062965519932293132) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 83565232750616) (lf 846766893926055972) (lf 10403045515)) (node (lf 34637904994347) (lf 6420223625954293252120) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035209) (lf 9371873823335123632168) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203907735783) (lf 116011630624816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 79724190736521) (lf 878301994170105896) (lf 8781713119864653971494) (lf 79724190736521)) (node (lf 133602945163411) (lf 86869471903772) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178579145) (lf 819750797746552878) (lf 132505178579145) (lf 132505178579145)) (node (lf 1693419988264583272) (lf 801715503818473480) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1946329101) (lf 927848738507571264) (lf 8707718984583891894322) (lf 1946329101)) (node (lf 105015911276715) (lf 1080973869248479260) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 9371900854828492554298) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 8560054939110678544396) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3408215) (lf 801722100888240148) (lf 1105927)) (node (lf 57727649128457) (lf 79172890689552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1614019) (lf 819747494782402600) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 122605479002132) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81000834017453136398098436) (lf 107212585238552) (lf 7231970443788607258660) (lf 81000834017453136398098436)) (node (lf 61026049777679) (lf 6862972505321892069400) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 112155286732844) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 1099000917242314812) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7748434236364146507923) (lf 105564055535660) (lf 7231970447087142141994) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 105557411594268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531287650685304900) (lf 1144009971320422446) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443482301) (lf 8781496930589865377800) (lf 16443482301) (lf 16443482301))) (node (node (lf 8191210140077751713934) (lf 1144046259834699888) (lf 9003074060844199149628) (lf 8191210140077751713934)) (node (lf 35738221977645) (lf 6420223629252828135454) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925349) (lf 9371900858127027437632) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 7231970430594467725324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 9002857866071852417044) (lf 40134926016521)) (node (lf 90068884532267570048622626) (lf 954842293893496848) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7822338331541218279556) (lf 1080956277062271016) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726059) (lf 1004406082002976804) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 109964249595932) (lf 9003056033251550101540) (lf 81604190059559036492267526)) (node (lf 1071961176664227982) (lf 7822239225953552613400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960629957) (lf 1144016568389681196) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057856721) (lf 639585917098639368) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 116558434312324) (lf 878301994572759086) (lf 882803388063301680) (lf 116558434312324)) (node (lf 16577388723) (lf 1144009971319816220) (lf 16577388723) (lf 16577388723)) (node (lf 1777875) (lf 1144024264971190324) (lf 1777875) (lf 1777875)) (node (lf 1148555359906676926) (lf 666609713886167052) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 303139) (lf 783705503086903312) (lf 303139) (lf 303139)) (node (lf 34638576148511) (lf 954849988058644510) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852597349) (lf 950349690455752712) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 8781713105571002810380) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 8560136005003482988558) (lf 1597575)) (node (lf 125355399856260) (lf 9371657637358869921808) (lf 125355399856260) (lf 125355399856260)) (node (lf 140200686117039) (lf 8855256897381701435422) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449944167) (lf 1004396184787566604) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 9002758795676143108132) (lf 7379454313395251101828)) (node (lf 33538393350181) (lf 711652306961285144) (lf 33538393350181) (lf 33538393350181)) (node (lf 1477237857281687560) (lf 7600923341861002149928) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1080994218402152652) (lf 950363986388828202) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600842271574514024582) (lf 878307491057238046) (lf 8707664934791293583398) (lf 7600842271574514024582)) (node (lf 91882494649641645491191824) (lf 756691601501437980) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 131405532684431) (lf 131949449314348) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547861) (lf 6272640657369000624136) (lf 16443547861) (lf 16443547861))) (node (node (lf 14563877013) (lf 1080963977066709046) (lf 134154378182704) (lf 14563877013)) (node (lf 94902964506261946789871642) (lf 918836583665713180) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1558312546783019034) (lf 1080963974181027894) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3547567) (lf 747674507178983436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 747678905225494548) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 918813493921415184) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371806279240076607646) (lf 7822338308443889827870) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66528037642281) (lf 950349690858405902) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 878288798956634136) (lf 1044925280483147812) (lf 13624500363)) (node (lf 26941189316623) (lf 9371702677753190219800) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 1144006672785539112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735727) (lf 129756532932656) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724123619464) (lf 878307491728326696) (lf 882798990016774186) (lf 79724123619464)) (node (lf 1089971177395601554) (lf 92362466721820) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080978823360118984) (lf 837765196256067630) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2056427) (lf 1044909887320358920) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 105564055994432) (lf 8707718990081450033212) (lf 10478020865789331144716)) (node (lf 138001260109995) (lf 954875276826345500) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 7822320312737077985344) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 846753699786522636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 114359141793812) (lf 2617368583)) (node (lf 11342766217) (lf 7527109330774125920272) (lf 11342766217) (lf 11342766217)) (node (lf 46734412161093) (lf 1144006672784916520) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110461608) (lf 1044951121959649300) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 918813498284261508) (lf 10939105308) (lf 8781496945983028166692) (lf 918813498284261508)) (node (lf 131403384971431) (lf 9371729699350954491928) (lf 131403384971431) (lf 131403384971431)) (node (lf 1495254455082893324) (lf 837769590141796396) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7584211053) (lf 1071986468652433516) (lf 7584211053) (lf 7584211053))) (node (node (lf 29139004497941) (lf 112155286855724) (lf 8781496949281563050026) (lf 29139004497941)) (node (lf 11363716799950764670996) (lf 131948911886364) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134704738771141) (lf 1144014369366392884) (lf 134704738771141) (lf 134704738771141)) (node (lf 137455329837244) (lf 936856483759947784) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 253981) (lf 6198790635077291409424) (lf 9003083069142965534782) (lf 253981)) (node (lf 12953559227) (lf 7084306415907579953182) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 1144024264971583560) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 8781496932788888633356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869319544422404) (lf 3342701) (lf 936856484565254164) (lf 79791760605869319544422404)) (node (lf 129204361715851) (lf 1143993478646005776) (lf 129204361715851) (lf 129204361715851)) (node (lf 1630279) (lf 7379517376979811090472) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1044957720103157796) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 131952334995484) (lf 6567806593440074252326) (lf 87420906365063)) (node (lf 62125695688749) (lf 7822257240352062128152) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 954868679756480556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124957392) (lf 666607514862911496) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3691241495) (lf 95668451344430) (lf 1098976173398310960) (lf 3691241495)) (node (lf 16577388711) (lf 109955995041820) (lf 16577388711) (lf 16577388711)) (node (lf 1777815) (lf 116556286296116) (lf 1777815) (lf 1777815)) (node (lf 1040505) (lf 7231790286609372577804) (lf 1040505) (lf 1040505))) (node (node (lf 1351843) (lf 864770297587531792) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 783713200071098398) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693637) (lf 116007603929096) (lf 7315693637) (lf 7315693637)) (node (lf 3506485) (lf 6125057700878335901710) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p34939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140ff8329064a0d3c782804f043e185430d8f631ebe115492e8f310cca19ac11485d30fb22274434525da3ea013c3d58005072e07fc14380b324c221b2916c7ab000a0e5c7ae87ab000a0e5c1c383e09ebb07fc7ae487f872e0e647ac8371067a0cec38481511ece0d54782479d8f3a21fa51fc89b0fad1eae0fc8f2704b207fc3d58a3f0e311eae0fe8f4903f63cc40ff92510431001679e81ff000a1eac10d82190c2a012c7b18d1185523bc23d5c00503fe1eac51fc61504351eae00287198d0e3d9c7b18f3d03fe48f410d82191ebe175430780110096013c7b08ef10a023c1437584d91a2228fc1a787ab0df63d241b9920c8d0f07fc30c821a842f189c32f4005800a1c647a486870096014c10b804f1e0a0d1c1a78f51245a3d9a06ac0d509b2494e3aa8f62a45b1d544aecf5f1de23d8c28084d912b91a1e00282671ec20964793862324a61c647a482431e7a07fc10f85d70be6185430d86191ec63d7c7b386eb08aa1c141a48f510d0e3cc443680b3050e03741d381211eb20c741b187ef0452256e3cb87da90db07fc10f861b1ebe18547b18f3d1de2140426c895b147d1a1e92e866b0fd2174c3ce886c800b3cf40ff8005245a3cc2002c2671ec20964793862324a61c647a482431e7a07fc93080051eca1a1c10f85d70be6185430d8619050e3d8c7af8f67054e19a422a87051ea2174c1d388691eb21e541b187d904511a1e38c8f491e7a012c0278ef11e0a0aa4152834f1ec63d44198c7551ecd001693082591e4e494c38c8f49048607fc33e828505ca0b8c77d8f5900be0d8c11387d70fb21e443ca882110de1e4c3fb8869000a087c016804b00a6013c7788f5f1e0a02a422a814b001d00161338f6104b23c9c31187191e92090c79e85f30c2a186c30c8f631ebe3d9c37584550e0a191c2e983310e2e1a1c0028464a4c33cf40ff80130166087c778861505523d8a929d25304b21992929c2b31e7a07fc12c92311e4d1f2644387c88e3307fc38c8f05009e087c2ec925323dd497e14882a7198f331c798525382a2494a92ec66b04ed496e33986750b7949663eb889b0fd5494e1c581708e331c6479881ff24a6175c2ec86191ece0d547a883ad06820084143525383fe087c009801524a60d0492bc5e5050d494e0ff821f24a2012c7788f3d076e0eb47ac8f51037a0d542218f6724aa0e1c5ab525180963bc40098f3d03fe0a941548f511ec649261d692488e333cf40ff8719245b0a3c1488ef11ec6012c446c615043d1c66929836104ce3d8413782590cca090c79e81ff0e32176430a861b042e48b419f8f631ebe1354010866b0dd6136413b8ef10fc603843c881210fd60c7238cd2551ece17dc79e81ff043e00540258053067e3bc47af870324a215543f18791111a1cd438c525583fe1864384821f002a0cfa929c26f04863cf40ff825904ce3c9c3328f610c4608a43ec87950fca4944778804b043e18547b1866b052209da928c0ab051e09d2927c89d0fc949360088013047a1774142432b82960caa915c1ff2455492e22b80530c3611e2924c677050d491e44d87e2a48b08a419692438fb222743fb450780360a12280c5070b4a1402920c891104948fe3848340a47b07fc029861b043948ee02580dca47321f491bc8910f9d257666b895d06963c5c10f821b1e7a099c12c87ab1ec148d634080bf050d48ce0a88709075a0d02663c3ad1ea1257e30c87090682005410f495b817218ec4ae821f0bae18541428f6305ca1bac37d8d108f57331c793863b049a335c31182b312b625744af8015005a012c029804f1de228fc7af8f050bf2035479882e52465035605580d50f221f5c3f1822904ea0d84192839706763d2206ac7ab104203540b28464a4673d9437286ff1a21331e793895d198e1994918c2bf05823bec7b280b9245f19f4142522d8be618547b1866b0dd609dc34787e3113621e2915c3a51ebb0cec19e80150bb2087a51fcef11df605040938a3e823b07ec02f82cb0455046e08d801b02393d0e38487209e773c5c7a883511e093cd602d862304553cbe62e86411a193c967928f2f1e760b447a14f2f85760adc7ae4f259e563cd41628f2e9e3f3c9478f8f2b057a3cba792d22b1e4a0adc790522b85920ad479d5229817e16f278ec5f10d721a7a78cc5790aee02dc05d85bc8ccb3c9c79e82b51e61198e33285d50cc53c2612682451e313bf677e8f0906963c7277ec34f069a3bf2257c1f903ee07ec84544a3895e128c2c852278cfa1b4a912c67f05091c2e2c885bd0e1617c43a287328e931d2c3a485f0a44706b401544c5890e122412044bf898a15ec25f522188ae159430b847ca43f19ec33c85bc8c9f227c425464d8c9e172c32647bb909a225c3dd521d898e13723b6c5c70b221db42de521b8b8a1214265852b0a4548663a38776a42f132c27e46d78cfa0a2236ac6d70bba1b5290ac1a707a60e82909c6810b7948461d980bd050d483e0c481ab03ad48361758240a417182c32e52098d2a481e34e85f0a40b06bc0e85203864a0daa900c17d02c6065a8ffc993132217c28fec1a323f7024c1c751f9a3f230dc0f08b0ca3f307c40f28ab0a3ef3d947b186e11e793d2e783834b1e9502d605880b50b7947d62f485d723e7013c10f51f183f60b441cc8276a3df054419f51ed83ee084a8f5c04901bd) (ReplayFast.packedGroup 6 0x8541eec7cf1122205c1ee47e583ee0a2c13a47b78cce001478b81511e0a054c0aa80211e7a0814704833d0bb2177c387870d0e123d9c1ab87b71ec61f941368c6118e20a1c798866f1eca0bb47ac83f703a22f623dbc6670cd61edc3fcc2891e611f960028f1706ae199c7038e090fca0a24798866f1eca1bc4369851f0b22197425185931ebe155469447e5800a3c5c0fb86671c120a1c798866f05163d9413a82ed1eb20fdc1fc877503a2305a3dbc66b0cd23cc41728f648f2b001478b81f706c20dcc793824504511e4e1ba8153067d1e462c985908ba3182432f439b80a215940ba432f80de08fa196c05124410cae10080051e2e3d4479d834506a63d247b383730e1247ba002c7b704b200120b5c1df16f5003613c800d0ba5015e3f7800b912221ca004c1b3036200aa002cf3d00ae3d4422587b704ce3d84121816b06563cc479386650c46002c3d68791102a00240028cd5070e1e4c7ae40578f6e090c0b5832b1e623c9c33282671ec2188c00587ad0f221fac79e8057043f1bbc18d40578012015c1b8922a80af3cf42228f5880170cac332816b000a3cf4660821f1eb2002c2238cd480170014004816b0f6e099c7b0838719b6495439a8f6680133c9c3db82671ec2188c19586651e6207ec1218f4900161f943ca87d9045204741b18efb1eb200243378f6505da4942004cf49065619940b5800519823c9c3db824306563cc40fd866504ce3d84311800b0fca1e543ec822906c63d6408e8efb0456015c44087e30f221fac004816b1e7a0bb47b286e506360c7435584410242142408b842908960f847a8400b9e4e1edc1338f610c460cac3328f3102d6090c002800b072e0e6c1ce8f511eb211441f0421f86563cc40ff866b0cde3d8c7b28615043d002e0fd827704ea1744003800b0456490c197421f843e0bb4025832c8f5b07ec3eb87e30456001c13c4797913a1eb2004c79700123d240108013065619947938f3103f61edc12181ff04ce3d8410f86230bb208a41b0833e8f2f029c009832b0cca3cc40fd816b03fe1e5a004c0a700260cac3328f3103f605ac0ff80090f2f1f643ca87e504f219ac4468f628013029c918886d00260cac3328f271e6207ec0b587b70486001479e81ff045208ac08e836106c6002477d8f590216099c1768f611eca1b9433782790fc61f943f387910f2a1e5c3f588810ff20c6c35484410ece10ec1cb832f0e0a087c30c8f66a4633c9c91887b6a4cb1d041e2525f88361b42922c5e50da148c631182671ec121b6195866524a11e3e3c7800e8fef0b7403482850bba09023c9c16b000a0e5c1ef83dd1ea10cb6778816b000a3cf477d8141024e28d2195c32d0cfa0cac1cb87b704ce3d840b581ff050e004c059886c8df71e4c007432d8f6e099c7b08f3d1eca1b94195839702d600140ff8cd90df6185433b821f00260a1a195c7b704ce3d8479e832d1eca1b941958f4902d600140ff8cd319b20eb437d8f510c2a087c025804f1de206f4782432d86563d243db82671ec20964793862303f205ac12180051e7a1fdc77d805f057e08ac3eb8791102a0cb41718f5919a60eb47a8844307b91fde33e81ff01720b94142432d82d6001479e81ff24623302195c7b704b23c9c19583631eb2099c7b0816b000a3cf40ff832d009602cc10f85d70c2a0a147b182e30dd61bec66c432d9de23d840b5800510da334c02783a71e0a3d440dec1bd16a10cae3fb87b704b23c9c0fc800503fe0cb419587051e0a3d9c0278619043d1fde3db824304b23c9c1338f610c461fdc3ca87d9248a3cf40ff92310f6e090c12c8f2704ce3d8431187f70f2a1f64922925182d6001466041cd839a0452922c1f9056608a4115836300be3d641708efa82d71edc12180051e7a07fc0b585d70c1e185430c8f611ec63d9c1548291054e3bc47988f5101660a1414382b3072e497c1d38f491eb207f438282591e4e188c1b1924482d73cf40ff816b1ea20a94928416b83fe05ac016821e82d73cf40ff816b1ec60aa492852638cfe16f243ec89110f905ae0ff816b24a33bc4025821ea3e707fc10f495d8eb21d4405a47f5a4b20c8223ec457066313e423e416b89ee3c140b5833089ef07fc8f9416b9e7a0a3c79881ff0cee05ac10f44e789ee139c2de416b9e7a0a3c798800503fe004c0299251050e3d7c7a4839708aa180c2aa81fd0e0a052c19787f50f221ec4410816b019e11923dbc1ff0436257479e86151ec60aa443f8ef08f3f1e7c3db526183fe185410e476585d23d623aec75d0b4e1d9292ec62d0cbd48b609980d09a23115c23e4cd780de1642413c45508ca1c6c413888f910e223a4afc68d06361eac43d495d800a48f47af83290c2a3d8c43f8ef10a02136466b487f83fe012c10c486980d208f23d5c89d0fd91c6611c823b00361774144432983fe086a002c0051e7a07fc10d82190c2a012c7b18d110e3103560ff895e800b090c3d58005072e3cf40ff825904ce3c9c7b086230652186410f8015005a012c029804f247e3bc47af8f051e9211542fc83471ea221a47988665051e0352434c1ff0f5600141cb8619043e005491f8f49009e3c140258ef100a6004c79e82870cee3d8c154895c8653099c7b087ab000a07fc7b383291e9248b47a8887f06aa3cc492e8f048653099c7b085f704b23c9c31182430f56)) (q (ReplayFast.packedGroup 6 0x3bee35886b70be13bc62e484191c13063c0e84e07835a03e40e74d298cee0a12663c74118c3170c34d876097ff06bc2e49205078206240c7833e92bb09f42f8488d846e0e12441c32506b51286250884b9096227c419484d912e2132212c425031e4812439c89f114521b631387728f8b21943e2486783064812414c1ad03a1084e01f8212903316fc2338568902f02cc16f922e8faf01f43eb889b0f41205631b86350b211fe633e86d08fcf1d1c3f2c72f0ee91f8e2fb87350c8d1f6e1bb8709005217c2197c2010c6e0cba3e7c5e50bd205541a047cb8406484491482848f6f012407247b590ca1ed23d6c0b301b91eae31685d08f2b182c32f47938c121a7a1eec20307b91d963b486e30d511c0e3ed87691122220c35446658cee0f722e6c7ab0f99172e31986d08ac302f42de40e78c221d7a071c0e30026039a283c6330cfa141c12043db840a0f6a274c11500ce1642251c1eb151d11ee0f58a82888707a44f943e58c4e1b421edc151247d0ef60ef8bf2876301244ae80e4873316f405a84e901c90dde1028709067d0cc64318828865728fc3e542778c121a7c13ac5dd0cbd08a6072821f89d613ec2de4211964a0784544420f89d216f2006c4550aaa118a001cf3d000a3c5c00182451e4e090c1b9820504a63d84316823f00da01bc00e8e071c120cfc2ec870d0b220e4c2cb866080073cf410280051e2e07dc0018373041e0e5c11482b307323cc4145821f06560cc411f8f5104c20ddc1d88f6104ea17ac38183390e123d9c10887cb11361f8c43387e5001a02b47b282eb1df508460028f1703ee381c704821104260d5c016803f006e3c140158f5f1de202d42b0817484eb001478b828b056608140fb91ef04ee3c147b2803b05d6084c77d87cb015a226c3f182748657001478b85df0c6618b47b28f610bf609da10fc3971c0e3824008801d00de01b4034832b1df61c343848591043e3d9a1cccf3d0006083c11482b3000a3c5c16f82db075a3d947ac8f51053e110c36d91f70dca3d84304826124b908a61cb8373040a001478b8229065608e412082610c663d847b285fb0dca09dc79883ad076e3d447ac829f058a110a13bc205000a3c5c0fb828b057619bc13b87e711221f3c109803b23de3c12195c373040a007419f4229872e0dcc1028e071c12177c19c870d0e1209047b3801100de01b403485911df6087c79883ad076e0ef41958f5903ae0b0c0e28bfe843f001478b860503ee0ae414580ad04ea1f9c44887cf04220d5c782819f02e1083e0018373040a083c10f85df0452090210fc20506e60cf2107c00306e6081410f820f0453007419d421f80060dcc10285df0679083e79e800306e608a410280051e2e07dc704823f04c23d842fd83db1e620a2c19e833b0e061c240aa815302a23d9c782803b06ae083c3e587cd113622743f188670fda00347b282e905d63d640eb8efb015a1f9410f83e907ca3032006c66f0c3e0032198c0051e2e0a2c1b9820506621f2c44d87e3073202b477d920d05ce3d947ac866f23e10f6e00183db06e6081492b833c88870cc422187cd0f560c6a1edc373040a008419d4399800a3c5c14f81f704f21f9433783990eca3d92114c205056608a400d80210482177c1a14229856608141148241003a01a41a18efb0bca0ae43fc42298566177431982891eca0aec79840039e7a0814793800305660afc33282c1057a3bec7b28f59017219f41db828880073c9c79e8205000a3c5c0fb8e071c1208a444d87cb06623d441ed8377042600b40008003007e00ec01b8f5f1e0a3bc422b815102e205d40cf81990ac211ec2ec870f0e1a02d42c8802b091201ac23c84e90b7a0ebc0da833b06e2075223dc151040a001478b81f723de0d041b08397075a089c79887d9249e09d21bbc0051e2e18141bb8f6687b708140028f1705420a2c1518ef11e623d8c059924886ef001478b860124a50cc60028f1703ee0f2414f83db1ece1c241988f630c0208441098f3b007e3d7c30b85650e410cc610287090f26001478b81f71c0e38243088331041e084c79d86070bf647bc7af8f6106ee115c0288565094611ea198c611000a3c5c016803f007600dc7af8f051de2115c2b2833087b707dc3028353042108a67938f3d07b608a21eec0b3050d0346054812701a10f6e40c87e30fae08140028f1703ee0d843ca8371044e18742e585cf0c4a3d64000800700be3d9477d83db042609e43e68f31113a19f417280b90fda0a241cb83ad1ea2110c18d84090db61d9c36843db840a001478b82a1053e0a2c7788f511e6202cc1d682e5050108a67938f3d040a001478b822906760cfc3848f670b9a001478b8605072e07dc1ed8f31076e0eb47ac8f5108860d4c1ee821087b71f8c3eb827704ea173c003822a84531f8c7938f3d040a00840aa815302a23c1411483db067a17943848f670f6e0a1c0028f1703ee0d5c3f187d71e621eb413b82790c4a001c0568f65044e3bec7048cc105da3d641fb81d117d91ede0028f1705160a1c79843db800a3c5c1ed85cd853e0a2c66343db872e001478b8f05007607dc13b8f31076e0eb47ac8f511e76110c10787cf1122205c0dc83da8453001478b81511e0a00ec3f187d71e4e3cf40fb85cd0b9e08a4115800700be3bec3db83970fca3cc41db83ad1eb23d4479d829f0886) (ReplayFast.packedGroup 6 0x64605780e4831706440c552c3809a0392960c7510b79136e22f855909b64afe41e884ea543117c9508558a53b0624015524d8c2e11e2906c4cb0a4117368f685cd06453cd6263850c95932b245ab4f1d8312055a784d23723d9228639d8776913f1cbc3ba489d8c1a11e23d8c0b301c91e3e3c787b0913719f4143489780a6186c8f948918d7a222e39d877291134aa43b9450b898e142a443c05108f121ee27185bc90ef219437f486b8086011c2b4418b831600aa432c6711e39209e301882690c7165c94e47db840a1f6a3b2c61f0ec9084e30382128e33080c38c47f784061fda283c2030a0d21861258f0890bf093c79a481f84064932113c1f9044d09e6100920c845707e411541fb83f609e2230c45508c1118e22a846288cb1154232455d8a9215722adc5490ab5155e2a48556842b07dc10a4813903e204a400c81f100121664328858905f219441747bf90ca1efa3d2c8910f491bee44e86fa9047227441147cd913a1f3242bc89d10f520f6445883c8aeb225c2ba47fd912e1ff241cc89f10712076450885690172284405479b903a1e6a42ec81d1111216e40e88769057207441547a790c61e9a40dc8871035120e44d84828f1f226c3c747af91361eba2e9c86b0ba5167e430859e90b3217c2cf485790ba167a2bac8590ae920be42d8574905b215c2ba4483905a120a3cdc82f0905003e3cd800ea57b188c116c1f904594aee1db82830bca0a04010834086eb1c240a98375067d4ae60c181d088d71704235486d8b8e21b294ac59725294ade39d9276905317244144f27840a3c9a434c20110d1205e10188169e8718647a1523f840a48fa262c201098948961019224a433171c90c46d784061b5a23ac45708e91c462a78710a423080c90841578aa2055a10ec1ff043908660ff8218847f080411f424184020902140c203050108f6100823c8477080411d4239840208e22b6c54b0ad915a62a5856889a7116c269447788ae11da7a4c0b123d511e622b84788a471714291449188b21242144c20305110a0e1018282850f080c143428584060a12292c5c50a4914862e285208a531714294477b8b8e1dea3b9c5c70ee51dde2e387769e2f001478b400380063d221a0c20506810d0e1028342867f081419f433b840a0cea19ec205067947be10291ee83ab17240ea41cf8b92073a0e8c5c903a11dd62e387748ef3171c3bc52578836495a7b2c7291ec919961018664a46b080c91a520f8b92483a95ac1810345075e2e481d6a567121c2c852b19c0e00aa957c105035e10a40e9c5c903a54ab6020809aa557177c32f446b8a961c7c235486d8e5a21b2954c71f0e3a3bea953c69118ad4a963148660a547171424285909c0f1724703487d8d1e209643e8824a543212c24e4b3b96761cda94fc0f901fe00aa1ded24907794a7629e809503461634261421b83fe086a94dc73f0e7a17c294cc52f09f920d644b8834a52f1a5c94b528b8e764a2a3e0c81f0f814a5e34885f0a4ff14f493f5295830602540d1528f83da4a3a949c73b086a49da439d2910a764a4a406c8731019485639c83f924294a4e0c185c9020a073c0d581ad156a068c3db813ea523060c2e48105028a073c042808b0356488a947c3bd250e3414946c73b071e1f962e484330fc94a2e1f08c608a4f172435e81070ee6162c293528981b600aa2acc5490ab14a1e3bf8d029a1718fc3218d0a8f33003c4318798a5071d04941456b8a9617042b55285812a14f40a25283885649da213c5c7084d4a060d18187071d49fe2cb8095028e051405780e5009a012425e927d8b1a068a428c86510a120fe450883ea4f7010406e4d29840634a293bc5c724ed49e62a481650e2e156a40cc54b103149de35f8776a4eb170c34d875aa4e716f43ad922f0d36134a938c5c30eb5159e0f58a3a88d711ac2b34867885a171c433526f8b92219a902c5c9240949b62e18760a4d7088c1b74ac983d22b22934c4cb0b79499e0b6802aa4bb1c742f852578e5e2f562e38bd48fcf169c2d483c0884b17242124427884e1f9a704c5190235316e2d485a11c112cee3278894956b022c042802a92572cec49581ed03d2316c1c48ab487430dac1d09251900a488644f880ca407152422f855698bf010407048039142200a62ec6c518ad31662408855914221542ba4c578e521cb42f8456b8b2a15aa422c88b1089315634d853b0a052f5639d877492572cec49581df17a9314e392920294431054496c3df08a524ae59d892b0afe07b462d857d18ba488462f492b9676494462b8c5d18be10842e4892b125a07a40f58ab51442060c43381d103aa20a462c81ab020a03fc1408c53047200ac1fa808b03463c9c62a83252236452c929c2b522e931763bf8c5ca42b0c9490a5251967607b462d52498b9210b490243358e920cd2921c54f0b790cd621183c107860cd44ae5231816a00aa293c5350a4d48a61ef9228a45f1a4439f875a8437183c10d522b8b92104c90247c7903e1f1a403c897100d48a63a0875ea443171c21087750b7607428fbc7450e8617c28f8c04902e200840724f658a9e1d0c3884f6385a6462a7b0c5c70e8e10b43bd4f5f8a9616fc2b54f598a9615aa79dc52f099613fa798c54b0acd1e4e33886f10f253c9e0a8833a814b171c21a86bf0ef1028e051801101493c1636286cb0be1))) (q (q (ReplayFast.packedGroup 6 0x125c03e86a50d4e120c3d04bc787be1d041c68a99070e2e5c48181ef141228840f08b37035e104c5ff81d30bbe17945e98105020e2dd45e386d908061a9c83d504f864a30aa78ec53d028d2bf620a8452959706ac78e47c587ee05fc99681a910121f140e348cf831248aa441cce10e01031e0ef80c690a319c490347b38ab6214444140c783d20e343d98b1525ee0e1c57d8ab1018e0f8c228841d0842104c56e8b1d16061c9c90a873907a60c94407922120b2201c451836905821daa063c0c7241e0e341c38afb162a4bdc22983df03aa2c0c19d858f064a2f5483583f91639031e1c692f7070e2bec58a80c701f204142298add07be2b3c581828104e20fd482740c783d627b2007c0c7001d1ece1c3838d119e07a499587b308264d223d9cacb0e2e49e40b28afd10a61ecc4009340a657108420a8aad154a2a9c4f4c71724f205941e983252655233e1c692f7070e114c1e489e90e2e49e40b2885310021f041ad835f03d24d44510878717aa4d540d38325037e23344678ac515f20a841578ce120c54d562c78aa7158e234c4688b0103a233840d281bf26a70a841579062a6a307a422983c9070e0e344f4871702ca49e4429880106b62bf419283df0f654b16324807d1e131e9c43a4af78a7a4b1256cc3230c023c243f749e993d207a4565c77f162d27a65ea873b07be163c3948777067a07a457b8aad15962bfc414832515b24d0c4f44ad995fe2b6436b9320a69f14642a1534d8166317a287c4c70a1d4d2e17e8fbe95fb1dfc57e49e983d627a258dc77f0f0e2c6a9a4c77f15652c5658a8bcb02c62a6258ac15f02ca2c5294ec18d25394d1e08281d2a68b104c22953378e764cda0bdc17d02f62c9a9a1c41d020a07529a0c32507a60d6a99fc5a90b4e108496c933d88421dd2928d25124294cee20e81d4a6731afc37c4b3b9676156a99bc75f08a22f5299ac11303a54cb60bf932ca667179434f533189a616f2997c0f52021159e22f8566a65b0fdc629532b90a20d6a994cfcd052a451a993c32526414c961728280a64709c4853913d05423eca990c3f504e2452a98fc65b0a7a12fa98ec77f1a814c668a98735229d4c4e989931d263244ec1558faca63b0a2c150829f1f614c6e3b0875d0e7a1c8298cc293052a3efa989d313216e3e2c14c90a0a6274c4c7c482a521494c5e14582a3053e457298ac293052e4622989c28f051a3e3a988c28b05423eea987c5df0e414a2e0278d638c3247ca695c899160b2c1420383fd18312c1660083ff1a61226639b83f9080a300a39bc40107ea100c61644b39a56358c1388cd889331524259884910a6193c42a879f112a065c24c87368f671dfc582455d8212051226dc4c725421ba426d44b38a92157425981970f661e7c42a8899251512ce24b849b10aa224c39b44a5896612942c8530d8c5618a42c8488387a2220a985c6190e414c26975929aa60f2c6c0f08c4ea60b1e1c6f553039b0636143c18d80a5d7182c97553018f0e313a97fc69b01c14bf630a91f29b071e1c3bf8d82a5f7117c2ac52f980260a1297bc38d02e5214642887fea5eb0c941fc8727242a49441b5524fa49e1fb2977c4850a62130a0bbc5c30d3613f20b9c177002a05ca061c0130139003e06580c308c220ac00747f781721fda975c6090eb94ba633e82df0509345668a877f1a254afe0598284a54f116c2de528b892a1cda943c7090781341635e85209a07163c0eb4d018c4e182c2f84cff81720a1267ec04b23e51e6e3cd800e99f7184467cc6710be10cc62e9833108c11b0e36486c30be12d5e7ac8f310eb605bc564c61308f12566392873692af12442c845678aae4afc2704469a43a4afc2ab43bd92ae25642348d010b82340c3bf8d050e76159c95487730b1e33841de87608acf2b24234895912ae34045ab928f1a061dfc6828cfb02de1cec2e0859525d63cc493a8ce119f21dcc379856699f71cec2e085951eb24aa43b9858f19c2068c13586f899f31a6c34b847899ab02bc06e43bd96ae0ef41f04bf3890a148251dd20925361d6a293c2e5244d11a62348d0119aa149c39d92871a09149e67f8cf916ae340c3bf8d0502b22b244ab895925de156c0f58849147620fc0ef8bf30a4e219c67e8481251633ec95092e90c761dcc37c8ce18d2e4a9a66acd0108d233e467f8ac916ae4a3c681877f1a0a1cec97781eb1476024c1c58cd519c249e439288490c9e20fc44a87370c764bc467d92e90ee64bce2be858f03454bc634d853b0e014bbe6818cff0e2e3352976c04d08ed4bae3ae875b0e820f82974c6a10d7a33f4973c4810a154b96081802aa42f075c085c10b021e00aa13cc06904f121ce083814490c714b490b44699a022d5c947846910c5159e5ab92c50acd11a632d8ac901322d5c2cb895712b2077c0f58bf3147621cc29e92c5098612fc1c584c508d201448f9826c90c7196c56488630acd186e30d8d109a0334043c38d02a5c719c434f52e188660742250c45f0942156296fc04d08f14b7605780e0a5b7193c2ad52d98b1e074296bc5b70a0908d611a87310c714b5621692d0a5a700740b852d18e8e1dd2359c04901b9134626886b30a414b3e2a484c3097e11fc22e882d0c9e155a966c02102e1212e4258556a597487c28e84d2a593121429152c789021432962c0970cb6051c0a284bf009a) (ReplayFast.packedGroup 6 0x1cca464c4bb04d612f224ac171005611de22b856888e707ac5444167871a059c5788495018e0e340b38af108ee2a8c46588c9244611cc5c0921ca447108490ec77f15e5059e23b80c702ce305448a89130f0e1dfc6098c17173b1cec2e08b9d18a7170434b89978e3e1d6a0b3c0c7071a314c0b380290032115c4c9877f132e10845ea85c10afa48060b8856882cf059c3bf9201084203c2900c787240207a45c15201a4021dfc07852079fc21cd47ed44738b821a5c38f875b0b761a940e8857f1e623d642398170a403480434b9207241f1ddc3bc872d23ed480690092070df21ddc32991f6a40f1ac435b8c5723ee4cf2900c0c70e3e05822ccc65b25dd04462cc8574821b0444086802aa3c3013496e51d98166037a83fc7010a321be283dc04f0ad9317602780530ad11dee120872d0c661dea629c1e911cd2ffe046826d0096051a5e3c6bd0a6a1bfa444d2a911121bf25cecb8108a22e463b088890ebd2e3629b869b0e012e0639d8bd50eee1ac462b4477871a078423b4b7f8d9a48625b8c1d50b7216342944aef9e622bbc7ac4b5d8ec2194c32b929a962b0cf4387870d0ee92bbe028817095db17045ea873b0afa1ddc7ac86c50e3e315a575c53d0cb6130a574c2330c712b9e2a285431033164c40c4ae38cea134a570c59309852b4e142867d0cee1bf2543c5c1266e15f47ac492d809201342b448b98d4a22e2482cf2b032a4122444c73b19c2222245dc60904d922e694f88a4916f17042b448a58d4a07540e9818d2445224e62b8778910703ec080802a90e70234043802a9077012c97e4839815e046241ad1f7105f1dd462e8776905b14c435e86fe9013225c13647cb8e8e10543ba47b3812e051223bc1df1511031e1c6805d018e2bc423b84958f0e2bba246c3df268911de1c6805d018e2a2423b81eb13c111de1c6805d018e2a2423b8ae307be4d140ef8aa288ef0e3402e80c715122bc457681df1546123457484950f662bdc573845f0f9611a40468aeb08ee14d48f087010e6a1a142b347cb88d22bac29a88728f670e340678ac28f43041407c86d688d3117c2408469243a20ec3cfc8350e6a127224ac38d00ba031c576838715c22a240ef8aa3091a2ba497b863b04d6195c32d8ae708ea117c24a853515d61204950849d1066188641c8499836e487224ac14520fe04140dc8ad323860fd422891d8891b01741c680c7119623242e1869b25e214ec1358657028e051498d80d901b603fc22886a50055120e0d781d286db1cec0b0933d0eee19c43098c56832f15fc2c684c082f713f42db9274818f0174063816783d22e12063c0c700ba07a45c041618e76059a063c0c70e2601743c3877f02c1059e99f875a82c307a40f08b8711ce23a45928b830e764cfc99e8ce10eb5040e24681030a4503c60f48b86818f031c0b080f102ce05ec1ef805d16a22dec47488e70f0e1dfc5c18197170e4adc39d8bd50eee2d943948ce10d6209c477d828322ce44f48b2861906bb0a8c853419780ba2e1c39d877717061afc5108b6507ea2dea0bdc45302cf031c0b081670efe01745c34167818e058402e842103c22c92078c0c702c201741c38b78818f01741c380c703d22de2063c55b10a61e7c0f0877f0e4a05f424c8b3b032e1e1c31d81e903de01cc5c18b25170e2dfc4fc842117aa14f42be92ce80bb059c49684830f421c5c078816303c2156c327889510a61e7c400884910061dfc0b38549018e4bdc1c382430f0e05ec392817d2402256424c882d0c76188402e81ef092a2f543e587b318a60c941fa835d06da00c42fd91ed065608aa3e5c9fd174623bc4788b9d0a7a220a24aca0b16722f445d38bbb0d4a0c9429e833b20d905ee2418387018e1e840b380f10f0e1c5c0b181e10ab6214c3cf877f02f6065c0398b2711d623b45ca8b99267e1cec5ea87770afa162c391872919c23bec24c875b0c162e3430b84c082f7120c1c380c70f42059c07887870e2e058c2ad8849107e1dfc0bc857102f62e545cc873b0eee1a8435e8b910a2203a40ea40f1892a059c3d0838d0906031c1c38a8d117a22e454583250f0e1dfc54b8a9b256e171c39d8bd508a603c454387770b061ca4670933f07ea1ac419e91b7150a1f2c8ba829122951ed60f189da892b120c063838d0efe288454d41678906031c0b38413082a12540f0879b8efe2ce224ac167082a120c1c680c70929059e3d08483071a031c1c387b502ce12563bf8a9a82cf0e1c0638483071a1e843da8421083e03c20aec5e50e4103ce04b931e81e31c5c2a48a8d150222dc45d8a8b150e4cb43e2817f0e4a2014404880301e603d4078864f105e224c2ad855712b2059c0ae84950c421e6a3dac3e30e2e058c0f0855b1092200c3da842102f62c9c6298b288f6b1dfc5cc871702c6156c424880302fa1dfc6298ba68f430e3424180c70f422a540f08b3308421dfc5e647a1870e120c063838d17262a540f081ef16662814352877f179a2f54510858f17420cec4149343064a2d74140932116e1120e24180c71795120e06392f7071a0e1c1218b1515322f1c5cb8ba503c22cdc19281ef1412120c352833b20d60fd41fc8b7517a64d0c2c78bd48d4b06ac0c481d089070c940be89050a920f8c20e842116ea2f4c393873906d6201440488070c9e1ed441788a50ab248043b5805d0066)) (q (ReplayFast.packedGroup 6 0x1dee0108174892b454489c82a3214511de396858f0afa1cec100823b047e1b14008801d003e019424a8c56841f01745ea872d0b1e15f439d877724ae083c23b8201047608fc3628011003a007c0328c57072612560d181750b82265a23bc20f00ba495c1ef8b1517aa11dc4a4877b2146454489c90ff054612523bdcbd51292495c1ef8b150e761ddc457877b22fa447c868828b09291dee4a4872d0e7611044a38ac1118a238c3bd86630cbe0254305875b0b86038c4b28b5f03d62912462cad5118a1dec3768663096e45e2560c94915822b5456b829712552b0639189490afa163c0d18ac102b2238c3bd86630cbe11ac30581750eb600842e1807712ca2bb2560c159009205bc4b2892b15822b5c576cd1925de336256bcad50dda442c1238f3695ab1bb485a4ac18c7e238a4a4c58f0afa0864022804f0345251e35f86b10db61c8c39d88e30ef61bd486682971982251c4a48b4f18ae314c665895f8e2e059459d48e38cd617d446290b5211e0a44126895e918b0a5c49582530492442a3bdd17b223a433c1488495848a24aa23bc20f24ae0e4a107c05d17aa15f492b83df162a1cec3bb838d018e17043ad871f041e452c8a89139092a43fc15e8477100a0a8c49691f32145125612c82792146403415182c308ed083e92b873b0eee0f7c58a8bd500ba163c06385c10eb61c7c1c6820f056622bc10082790ef6075400e801b0b06171c24a81b5243d22be45782b70592442a457d175056a446a107d2570e761ddc1ef8b1517aa15f402e80c70b821d6c38f838d0b06171c4578477100a02d410788c5092a179c49688e322ea0a448db48e39172238c5b381e915a9238e47181e916460fdc5b448e395420fdc56b44958afa2a244b18c57003e1252462c8e303d22312107c5c70b0602d42c7857d26861b14544896301ca05c40da820f0ad111de38f85c10afa2bb456086c51512258c62b817108ed2bb646081e911bd22be92b873b0eee0f7c58a8bd50afa017406385c10eb61c7c1c685830b8e338c40288af19e62bb45604cf38d7e252495448af928e1afc4574ce3816a24b406e4ac1969e07a45604aed8b822f542be925707be2c5439d87770d8a2a244b191f302e215a422b8aed004603744b288ae950f2d4c0f58a3680bb2f5492b83df162a1cb439d87770ce21d543ac805d150e4c643788ce30ba12a1e58a86710e5a2a1c671c38d06da031a543d29f21462a1c379914c950f17448a7913904a61bbc65d44bb959e07a45b0436d8afa0db202ec7590eaa1cec3bb867117aa15f402e838d018e0db65778f310c26258a02ec75924ae0f7c58a8bd50e5a1ca42c1873b0eee171c94f836d0046009405a885119c2259402e436da53e495c1c987590e761ddc33883df162a2f542c185c7097601dc4b2805d0d7a1a5c26989630b7a06d4543836c92cb25947c6828b1f79017639d87770ce21a7c304929f24ae0f7c58a892b19c6017466d8ce98f0e336202ec7550eb22f542be873b0eee19c434f86131e62495c1ef8b1500ba290c6728ce90f0e33ca674c3f703be2d4a672c78717f1338e8ba90c904a646d2521cb61147b077c5fd498f99ce2d4c6748ce519c6059431f84a089774a7c3ac87550e761ddc338925707be2c545ea872d0e52160c2c7857d0b8e49d434e865f1512258c52184bb036a16f4273845b09963cc442886d302ea080468682ef12ca03a44a58953121a25a43e2894e8977171c39d877717aa163c2c1872d07be1d5493a86710d3a2a244b18a4324ae2c5439481d5147a12ec42888af243a47fc3c3898e92cb0a5414790b4915f25944b444bb8eb21d542be84571e6205d468688af243a12ea457c94d11d203244574d0d9f1a3ef47ea8fd11ef20a2c39a835719b5290e338821f01ba06d451e81d492c7009c0148c5680ef163c2be87b701c6039404581a280bb114c063929f0e761ddc3388a2117aa163c414828703aa1a9403b805d12c33ebc89c82a121450db6229873b0eee19c45108bd50b1e20a414381d50d4a495c34f86bf0de645341b6921d00ed0db61b68c57130a26244a5932112e10db64c3898b129a4c844b940778d4a114c3aa84bb00ee005c4b0896906da237a25dc01912c625b4470836d82ea1c5c0b2907080ef031c229892b17aa163c0ea87550afa1cec3bb86710e5a1c8c2c5836d18ae33843048a3d269e12ec03b8a43259e346c0b28b60948727d40b28a42947b4d0c08386d280ef28f468d8d131a1a347c523864100ee128251ed2cf147a290c522864125df1c5c59d52cf8f0e07ac5af4a8797aa1a942be87590eaa1cec3bb86710b162a1c5778f31033a05bc22b861306da25a496784790d3e1bc437984c2a59f49d44b2c78712c9487613787590eaa15f402e8805150e3cc427c87b680bb017490e8295051e0a7485a917d253f1854194521d80ba48747de887f216a0a5c8be875522fe0d5c82b9223809205d290ed25707261ca4148828b243a058498590d0a43b163c2be86712446185434e8f8d0f6e487407152238b1e15f41948f8d151205d466a921d826e068a544c0170032315a402ca891f5e3ef414582911f1a20147e94a8995120a54147829d216a20148be4a89a2720aa415091512146201630a8c5d23e50dae0bf81a907ee45d41b58fcf051e0e7e4029221073d232e06781be84f318cc13c46298c52) (q (ReplayFast.packedGroup 6 0x1cb439484770ce21d543ac89330d7e1a5c11d895500ee25dc4ba8efa926715f44b8897318ae184c7988933131111de92b873b0eee2f542c183df00a20e7c3d0816109660e4c4a488cd079211dc4a7875b0e2625444b8897313121c7c62b86c512a601dc47149898f0e2e544008d9a92e71e1c4d049718f0e267a4a9c7871a69254639d894f0eb61c4c92b8bd50eee12cc1c984770b060f7c028839f0f4205844a488cd07921ca435886bf12a620044a88c5312aa01dc4bb897518ad25564cc899b1df5254e0b083df24ae2e2403b8b66900349e40b2835f90a620041af407797aa12cc92b839312921e841cf872d0e76171c13890a1214e0af403b4951990a361c699894784e2251a4a7d25717aa1cec3bb84b30726160c1ef8051073e1e840b08949119a17043ab933f12761c5c60e81df172524ee85990fb05224312466c73b0b8e19f414383dd1272214400980210d7e17043ac87570b8605d446688d312671c5c3c38d9a91a73e6c87d82a9218923361a5834d0412422464386891901214691a867d242216f2259d257073e0584259838d0f0e2e540f48af8896705845ea857d0e761ddc92b86b1071a031c2e08c5312c62a240b8856908ae315c46681e911d505860b0816702c21e841cf805117aa0f7c39687290e761ddc92b85c711a608ec49c885106c601dc1ce8d271312262c3c38401056e12cc6078ce1267e1d6c77d86191263445414b908c80ef160c1c990fd1292422c15182a1220e3e743aa8759016a442403b87350d36174488248518e761ddc1ef88d31272495c5ea872d047605843d0839f0e52160c2e3893b129e0e4c89e8949214e091415182a1126624c48b28fb30eb2214405a8076929f0f7c1cf8bd50f421e1c259873b0eee495c396823b12760e4c4a4894f21720a5c8c786f32321253e14582b5052225c44b98ce121cd24ee49c91030f0e12cc89786f322620a4488749398cfa0a0a469c16117aa1cec3bb86bf073e163c3c38b8303be07ac609934314a905861cf805107be2f542c7873b0eee0c940b086bf0f0e2e8c0ef81eb18524d0c530436d925a051a0b0c36d24ae2f54396823b0e761ddc1ef8051073e1e841c98949064a1e1c46981610412423484b82f91a7a1ac4379828321360a4484541618f0e0f7c3948b43127624e464a81df19c23bec35e86b117ba0584305894f0e01234e3c3832506c6234c64a82231a79234e39d87770d7a1ac414188d30dea253c10490b9049a43924a7c73b168624ec49c8c9103d6315c5138c5325e214f46498c8f191a2536067846891a7463c8b1828b21c523460f18b28918b077c0f58a1486db0144192839f07be2f5439d8777071a031c46288f111de0db43588787174523160288325073e0f7c5ea873b0eee07a446888d306da1ac43c38b0086db170439d8c570e3e0db43ad47a1873e2f542be83df0e46163c39d877724ae23146698b5519be25544a981df03d607a45f88a39158e1a9441481d50f424d0c45c8ab504f233140d1838d02b2013c0b78f1f125633c411187171676095412b908c918b0e7c0288bd50afa0f7c391858f0e761ddc92b88c519a22d4c4a8894f03be07ac0f48bef146e2b14352882903aa1e849a188b9156a09e466181a3071a0564027816f1e3e24ac67387171676095412b894b849e4232462c58f0afa0c945a8894b129a077c0f581e917da28d456186a5105207543d0934311722ad413c8cc103460fd40b3804f1e3e24ac111910f04a2424a1cfc05107be495c1cf8cf519d60c9466d439fa4ae0f7c028880517aa15f42c7873b0eee2314352882903aa09e44c789971aca26ac4d681eb03d2298c581934311722ad40d1838d009e0e7a4cbc98f1052075499283251322264c41486a503d607a452b8af126862ad445c8d2d03460fd402780492645263e41481d5264a1a946ae89a31b1626940f581e914b62bec9a18ab5117234dc0d18271071a013c6448209128f0be485048c5a4ae0f7c028880503be0172402cb85174a0c945cb439f864a34fc64b822304120be4846436b83be078454c405d982a413c610405197aa15f492b83df162a0f2439185830b1e1cec3bb85c700a209bc91a867d050e0f7414192110026008441486bf0b7a17043ac87570b86031c0ba83930432068c02e839f100a0dac5f3894718850dae462836b03be2e5a462c1df174920166cf8db906d631321cfc39f100a23143c38be5188e310459a82090e2e033c7cd48c5841e23124a3c3110d1245f2462c78703be2e8a402c8051189238e3c38d88918b1e1c60f48058f0e1ffe0ef8b94873f0e7c0b5836b03be2de21cfc787182501764958a4319d201cc672805d041e263c04a8a86841f06a499683f7073d01760ef8b5480a3083c02e8bd50afa495c1ef8b150e7601441c680c70b821d6c38f84bb092a33f44024051841e01745ea925707be2c542c78393129212545218b610d4a20a44b6896900a22ad40f58a4680a3083c5ea857d00ba495c1ef8b150726252424a8b6112d225b42c78a4303aa03a40e885b919ea069c66d83c90e761ddc35081a302b22314389875706b61fec3ff883f0f7e06fc06081eb148e22e408380511a2e14142878d12892b1254471917d05164342471c291052e42d2462cbd524ae0e4c4a4820f00ba0f7c58a873b0eb605842e085c3148612544b280770092) (ReplayFast.packedGroup 6 0x10ac9684a418c4e19e42f84a33946633240758a40946703d40768a3295db02e433e8aec99df33bc74b8ec305a6391274ed16321c63a7414f8e6aa1c70a3487151639d6239bc1498e96a29f02cc69484110cc944be00d80dca213004400d80e09da73b4c884829f055a3b02884ce6f054e3a0a23ec04d0c2611f276bc1e313c93b1673d8ec5053e3ad2764c6bb0d6a17c272dce5b1dae15547644d8d80324422672c4b109fd332e61a81df1761308e0e28c388e6f171c2e48ccb19ca308c39b83fb1b19447e0088013023d356e6ad911d8efe1e0c6a94c238b8e172467287371996308a887c9dd03d62a023dac1df03c21ed2885cddd0d4e373a884c6390be144160598d28a20739bc76082971d2d217e0fc885e9c9316242bc81a29b13362472450ff8bba0a1287dc13d01b9439610182870bce00aa871c28b1ced422600b80e49da73b4c75882a31ced413e0259260a01b02cc1404f378c1e012c10e4f2f8b9207b40f28b209e430de478fc62d047538a6699892b1927323c7118e29053e385a647cc8f1cde0a9473b4c8f85420aac7584c8d8c1619824a6cb43191e323464b894d19253b7630782691d57011410e4dfb84c637ea3e9c7a70fa539fe2ee869e95f30a3c57c4d0789b2341a706c2db08a536266c48e0d04a239fa6c4c2531b113a4e45e81e111b53a460328e8f8c6608fa746c4b7013d399e48f81df11e92ed65d9877f1769392e0f08a8e9c9339bc70082551d79390e316823e9c8307a455440d1836e03426fdc62d1bf3019411f4d9b8cd607ea612c5c907ce366c20383fd1849366e2e385c918720fec6d54d8b83c22a5a6a4cd490efe351a69ecd3d1c81362612b8df89b0f18cc11d4d5b9aae300e3c38d5487d301a411c43e787ce0fa21f9c3f31d1e38041238e6e87e70fcc122824b1bf10fce6fd82511ccd0fae334868e87d3171c2e483e91a820fcc60143e98b8e17241f483eb181533962e385c91996302c6728d389a7b17244b84d3b80ca08f2686c065047133be6778d0c9a6b18b411e4d339a6634d473382531d2534d612682451cfd34ce7378ebd04923a3a695c627047934966928be90802322a692c40708062f6a68cc04708f12ede68c83f187e20b145db43f187e23ad268cce4b1dba0b0c7614d1783e627c2602c5c70b9234ec60283ff1a91344e0ef8c3699b3016c66c4bb785660b6416a8e45176e3a3a1f8c2b3058e0b047248bb71d210fbe319823c87cf171c2e483f107de0f9c616422d80b608b2686ceab0572392a661c2df1985342e33781fa99e71b94678c61f0c9133be2e285c905660aec16082c71d1a390c03480af023d33a6173811e99cf017c16b8cd899cb0fdc6a04ce387f20ffc5ed4c858b8e17245ee8c851931337e6328c6d07fe2f5a66cc6250455334e0ef8bb49997171c2e48d2a998b285c0ec89fe998717142e3867d0c661b62660c5c50b8e19f4648c6270db1321e05c86d6990b101463e4c818c9231be42d87e0983b31bc0ef8c1c98df172458f85c9184307a454e4a8383be2a0a60ec1e1150530365ee81df16852fc63198868976f17142e480b900d2047a5c9c1df17f12a165429193228e0b448d44a85950a477c15d9166950b0adc162917086d30784542436786d215cc1b34b4781720b741424b3b806247b2581c06f00d2148a580d2390d1d2be60558af895f712b49254af98cde0aec18e924f03f52b5e02f8ad695db0b941424ad78c460afc18e925904552b5620e9346958f163c3b987750c660ba41c08240958b010409b92dc95871ae42458520958311bc27e4ab1829e02dc0154aa1831e10640ea4a898b2a022c0b781a2950f3efc85b82af23112986023860d096211e252fc67714ab185434f4a398096039251bcb3903d22aca51ac1e9155d0dae1b58b3703d22ac2455c8ab03d62372513c5c10b863442457c20304020814457914b21fe0af489c4a25802e008c2e180e49343184c30b875c933f2edc31f8b468c7b2d2431e8b46933731dc31e8c729297252c129824d04ae3c2a4a5c94b04aa0924790494b92963c3a4ccc2ab04923e7a4cbd0c505563f324c7c98b22b6436c14591869317262c146829f2159262e85f82932285262633e92be930f261c86d8fdb0542461a4c3c9871f8e0a7c7ca498785560a9485f49858d7a150438049779fa247bc7c049759256342c7978d1e92e7010c0504971838a2a840f48b2292ab170406349538492093485b49518de21742471c8e31b15032e51c8b55019633ba4a7c94f12a2439c15390d492a30a7c15191be929f42e48c882ad230125260229260926f0b7c11d49339266033c0648a5e90031c5c4004935a5d6197a499c9fd019a2e7a466c0c70725014602884528f43059c1c944b399b60c9467a4477802e03721cfc67d07b90586154916480ef19c430a8a8923e5014692b816100a22de403b81df181901de3d084b302c2495c0288c6f0e761ddc1cf8bd50f0e356c35f8d2505f20f7c6ac827112721cb411d8729130e261477d8ce1267e1d6c305807721fa09248a14051896605843d0839f00a22f5439d87770d421ca4391858f24ae11dc1a5834d04122d0449b89350f0e321c35e8efb1906314c64281df03d649e459d8bdb144a212431d81d525e220fc074850f190111de92b873b0eee2f542c183df00a20e7c3d0816109660e4c4a488cd0792))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5419848cd919a0e42602c3df198d0cce20f9276836306c419948eb826e23aa1f3c3e7180906260d581888f231a043c852738a8a49ca5abc5c116ad266614f8998a80b1334341540394da1e3453d54018d321c02809c2a91f1d11be6b1846f23e53dbe7b7813120254ffe2a8854f067d2c766ee87831bb12c6658e878316314fc629781409d6f3adc2de53b5803e009422c81150a4548362e284cb0a5a4ed4906433588464fc419a53fd8c5e1cca953c655254d4fee02591d8a7f315fc1c252a78ca217c22a2c54d254d14062828501099615129fbc69b0a6e13f29fac54f0e410cce199932ca4d3171493453f388e215a2275c4f509d614829f8c23705ed2fce41188708a57132c2958bf2a7df10ac41752438be21d2492147798e5e106c3bc4d058a6a34129f6c7610ebe1a5c3904c558b8631529f5c1df11e548c62c2818524614fa6245859091970f6446553e783be2e2a9f2c73b18a64aa477dcf651df54f8e1ea83bc911b108c44653e18e7631829efc017004e05c29eec0b501c94f6e018860104294f660a8804f02e901c62478070a7af21743f0524d8ad249347ac53d5809e0862440c85711014f4e07d80b5027d4f4634d853b0df94f3e1258cd8a79b0de43ba53cb83be2eba9e4c10300114f1e034823ea4d74ad4015440182fe100493553c58c26184479844c38a7a130a583c1e1160d4f0e0ef8ba8a78319dc90853bf811a04fa9dec06100554bb627792eca77714ec280446f88de15b29dcc01d03694ede03481148aaf117c2ab92e688db11b4435892d18ba01529dac5810b794ece4118880a763099443f53af801216f29d6c5170b21211629e8700862f2cf418b89f68aaf21142ab459981321662959c731256511d63098474a757218449553a98d02134a9d3c5d50da54e9622e84e0a7471cbc3b953a18c1219723ebc85f00b61f5a422c845109d149635e8524a73f09940a38519027d4e760259372a737205411f499f8bc217ac399899ea7334c3432e48e98bc211642f3845b11d14e5e084853ea72b05743b15393815e018408a4f1d812a3c7230dc0530c354e463798772a71f21b449a42758bae09d29c6c04f04394e2e25b86628abb14cc2ae5389809e4bf29c3c0af02294e1611c823b00da205218ac689062a03347e44791817e0a22244c4890f214cce2ec9332a70748d42de53818cee0a1a9bfc6db0c7e266a44ec4ab11394df628a85bc8113122404484c0913f106c44f4d118c2e0134688537b8e5e1de29bcc5790b794dde11782eea6eb1844309856ca5cb19dc14140fd81fa4b929b9c6190439149629a8524a6e31cec3b0536f81720bda9b6c415243126164c286f8a6d71af439d877319c21d829b4c065013d4d9e2928529090a151a0aec5d702b94d9638b855aa6c7107c028536187a20e8e13883a2a6bf21ac0d1535d8022004c08a535b86820e129acd0c124b245129abc2870bae47ca4cfc4590a9a164231ec99f0c8618f29aac5c70a96170439d80b4a56b16540b692b49a2f079468b53518afa163c39791fca69315dc2c281a2927724ec9a482a3051645ba9a4d1a7052e451a1afc35f0ab54d1e7e685551eed4d069a082a9051e45a29a0d197053a44fa99fc5d70bba1982996c18102ad4cae0c28070a64b14d42ae5315a53e0ca430c875aa5933e0c7b882a31eed05861478160a4fb48d417a86c10d6a134a48cc57b24f923ae0308041013d212e39d86bf0ee512762cb81a301320e3a041c8ed11d600aa040c84b0939000604080010105245e48b8919005520c621492048a1b14cc96441c3898e120424e8831107e21540e1850ca5c31cbc394833ea597063c21781d4984b178c10082030bd21b3c1784ad783ca07cc4ee4933849a2b5a065c9330195083e192820e980b309460241898312073a92cc28b26292c1658288998ece2262612c2b3184925463138950926f18cc49b4ac780da2b1a51cc0b31471084e0c792e083ef07dc109450785be141a919c205246548ae0c1922a88d7164c23547918a961e428f2c5bd01764b2a8f1c1af039d46d626392c6a1d7025c29f490f9186078448750998bce17ac2f785e10bb6458c3bf89d6929722f448748fda3c6466437091e491d31b4429448e18b761d8245ec8bd03be17ac2ed85e70bde178446ed163120122f62f585db117a252c45380930bc2025433088dd0032087484c872108ae4bc40ef890711ee23a447e88e111f21c5c104845f21d5426622b85c10b2a06742b4494b917a0e3445388bd003217842ed801f11ba252c10e8f290cc221841c4823e9e5314f492c494b91ba22f400c85e10bb6007c32f8389047e0874430c94b236a218484c82511e5123760ef88dc914f077c0f188a6917b07840ef88bca6471bdc09e894b131d4c8600c802501ba03940bbc53b02ed0ee61dc85bca63f1f040df531b882e114a98cd14f08a54bde3a08760a2e31cbc8b852dd8a5a05da967c45702b2057c2b4859511a905de22b845b02ed496622b8459243b02542cb84bca3df14d48df49c5938a1e2c3c289d8938b27043bf89c4a3bf115c22d85c30d3614128dfc45b08b234128dac94b1e7e42fc1239112a353077c494518f83be241a8b1c78d0be21e1c8b189c0a2e3061c2c85163a2c6241c028842122cf077c49351638f062762871c1e911e93b0e20884529c8b26d422f89ba9993) (ReplayFast.packedGroup 6 0x1faa49c87110ea1bec3d3807ea923188c3234a7194e2033c5034a93875e1f3a4f3ca930192033c4f3464d97e61932549c9db019a2a4aa26c1ed1789367e6cf92faa0f7014c83d52cb820a4b2a99dd29d0b21368605792fe9b3f212441f92e690d7041445c892d10d604fa6c7c5c10b792e560c1933a8fff367c3ff877f1b411ffe3ff8b95196a363a5cac1ed1729307e0c18e07289a2ad23ffc7ff183d523e2e0871d0e223c9c7ac548d85523d5233dc67b09a5522e1fe86a70e721daaa44c4cb2436121427f81370979478627791e097bb146436a43fb97ba0fec1fe8be897bb2f742038c98a90f18649c6477d945a28c43be8184a90b2d0c5a68b3d080e100c58f84251681520e59e83fd00a22d32a03c5f9280d52060d78747085a0f0a003c6250cde0b340034647845631bc323547f8b7e119c27e44db8902136aa3ed313077951ee08582e10d4951e662b884aa8ef2a7c0f48b20a8eb48d433b8561050d51ce05880dea8e3081410183c6a8df153c1a052dba5b62102a36c183039d51ae5368dd90616351a8c9cd53060e29ea88bd17f228e445c6989192a8d304a40928eeaa2e3171c8b85467853a4282a32c20104060bca77bcef7025e3daa698c39d05920d8c6985231830248c2a31d21f0a26134a9bec1cb26f9517e213941712721dca92cd45f262e496489d545fa16e437414890a4a71f041c55051e38e764e3a53cc085012a066c4ab4a7784c2390a355c2c10d5529a60c191e29433010c0ba4a05883a114a423c73b27221d823e3c7c7143229dca2f8a69196a1dfc53c47c783be28121d1c1a707aa0e8a2cdc843108e15d43e3859aa8c301bc11e545f83da2812561c2ed0dfd083e1e8820e90c7315c44544d18a5a218c2688ac30d331a642f8545d90d64932a2dc18f03a14f8e1428411050d0f3e1e793e2a8b31ba43f15457a6ea15b47ac84f90b264b7aa2ac2dd0c5a21a21bac6630c160dd4384865f261a164c39054438afe0df4a294def9bde1e1ca2153b3a7661182a29c32f047e01b42c8544b9b0a1e2c6b851b38dce1bb48f34d179a2e07940ef81e313fd345e68b81ed03d6285a68bcd17165541a600d8013013d40f681e9077036e06e47d082451f7d40f681e8f71037640ba81ed03d037641641229042a07b3ddc1228f7286a740f48d9906906a60d1483850c793f2078c5925077836e06e47c7503da07a41dc870834f218d41de1a3835521a540f6816902f069240f2834d1b320d20d3483b51b386ae0d441a591b2a86f006c009809a82af06ac0ab43eb8dc20faaa12c1a10972028a9b0c60506ae00ec10a47d380661f4c03e41fb80260872003c22b000e07ea99ac5bb03ad2af630686609287107499a4185830a2af40f48b4a830b512ca1b8be7128606146524943a8a6060c9a18c6b2456325c65a8cbf07fa1ce45a581a71286228c4958c7924424d8265ac42100a1250e0c1934318d648ac64b83f51286250439c87270ed61e0c3538cbb196a0e860838535284906a6393817f03520f4439c83250741514e1c48c88a8a31b0437e544f80c220e2a26c13b0356073aa25ca2f03d62d2a0c2c1ed169503fe0c280ff039d51260f581ed13c9209e2aa8705104d3b5e39d91e50ee52b5e1b8833a95532b5c76b8aa881c3009400c80e0a88f008c00b80e08c2f185c96f5445807e1f3441181f70d1211826f7cb1d0f1a1e146f754438f161dfc6ed531fa63e214a0a9c33b1e4e054c0d15441829e06d2a1fc17f25e950f6390875c97b7077c5ed543b83be2f92a1ccb4b0f0e2d2248bc91703be020a478c65f10c123b647888ed07ee236a3e9c7d303ed24960ef8924a86f077c5a5543581720a22a19c77f17d150c621681af25a248642c78aed03ad50be5c28d2d268650ae0f58a56a853183c10e4d739ae60e24a15877f2456060ca198167286201445c381eb14b24d0ca14942ea86701446af543180a231eaa17c0511a5d50b63bf8cdca857108420e8d73071248ac0b3877f1abe31ec6979429844634bc6b38cdd04e20be487e8d8381720a026b9c3891ae6059c6c1537f8aa2152c0ba52c18eb24b026c1c06904f2060c2e4823f047218b49a182e702261bfc37c81d10b6a20542cb869b0a8135ce1c48279030650a417381d10b761ddc6c1499ba6fe266c3218d72a85301a41c4816704714d7e2ca816f26bd509e384833ca84b060c70381cf028a06ac55a41c7835205fc1fb81c6a6df1cec3f2525d8b82314c92e875aa02717e442f846110461f6237dc6070f9a208c37d8214950f2a1c8094d03a3ca340a5f5c28326de0a1a236c59308d91c5638a8beaa84719fc143542187a20c9410490c681a7006c11e40a989b202a4069541f80be0afc1154a87a83e2a1c14f82a11fb92a1ea0f8fc905562a1aa0fc2ad055e0a8c7df5013a83e404c7c582b1150d404e1539012a83f43047cb82a521b9507640a8956a83710442118390a8331c9c1b754178cfe0a0a3c7cec90df105a63c78168a82b170439d875aa827053c0b844018e4a10023d0c7a10721166e2cd81c6a8231d1c3b9540f96fa077c608527786f249daa06c07f0df7058c23140c588aa1f643ef88230df61e9c23080c500f9502e00a8013075a0a1c2f28340a81300bc2fa84d9280f126c230527785ce096411c4cff8d020a12667c67719fd2d3e3bf8cce8e2b077c5a743318c06)) (q (ReplayFast.packedGroup 6 0xc941e9859f03463d6455a942702ad167e0ce8f271e8a45cc12591188adf24340d385c90306108420c841d118216544cf87390efe447469683a1101e485497a8d4d1a96204c2b784c70b3d2436210841d11bf2ddc461c77f16e923066a8877f1a9d226e789824b212121362e48105255e2b549a188470b6a06b42bf858f28a61774319828705e9211e08292af15aa0bbc17b81ad113520ce1018201020a1074177483183a6075445285a90afe0234063892d027d20b62e19268901f1a6c2e184510ec214ec34d85c30b6e1cf427e87010dfa1834520480d802647ca403c61b04d91ff60c188308f7f19c49d392e28f3f31746b1476b8e421d6a38accd72839020622f8481010119b622f8fe28cab12dc2a345738e4e1ce490a880d0ed515c690983c68ab7257417a4559815e47aa292d23903ed12ce3cf8842894300cca0344018caa50021b4c36928ed0f2e48681df11bd0d9e8869011059644ea1acc2e91b0d0cce1bc8d8683bb1a9419d911a82f305e40ee8a4703d62d820eed49f07960774199836706b10fb61ef8ec286cf04145ca839286b305e4521433382f2527c666835916c20f2c1998ced02f2348c20181dd1256088c67a8cdb09660d9a1acc3df268a290a0bcc77f066605e40ee892b0c86343c690863b07960d645c6927f07250d663bf8a4903d62d8a199d49f02f218ec1e581dd12560d643c3936300a232d424f8451066610044ba83ed03c62b34522809509762182200c33302f20d640ee892b0c8610040ef8b5888030ccca4f805108a24d8c510873b06b205e431d882d18c20f2c200836983be0da2200d27f1466077c5a98b550f8a2d42199d49f00a2114465a873b02f20d640ee892b0c861e1c5fc8bf518c22c840f481eb153e49fc50740a588420ccc05285bb25b10d66a4f8cb5148505e60bc8359077a1e2c5b0435982f22d8c0bc83cb16a60d641e58cb50e2a014422881dd093e12840bc894b11be32d4590892b044628842ac85a516c22d5420088070f86071c0f189f501d203d42928b5a8ab34dc4670888b108e254489944d7a5720e4a250c3cb094234841ac817903ba24ac0288cb508a21c548f1849f0446444c1828b5e894333ac3c387fe893f08ec6c3872d11150fb63c394a686b305e49b18b62866307540e9858f0b764cf2105c23b07d208e42f08011114905e60bc81dd251e0f2c198854b0b82082c22883df00a20e4c6768595093e0fb42e486a509420cec1ac44a18b2a17240c18b9526be267c085449f92de25a21acc92b270a128411183590efe100c259911a86b333dc66e832507ea446a198c1dd251e346c3bf8d1d196a077c5fb420b83d2077494783cb0416165419883590b92060c502899f03d2082c198835903060774947922b0b920f2c67685950a9624ac9c2849f044612865a78ccc893f33b424f8cdb1a4612cc67a83f906cf49441b3449f8a961dfc4b78cdd19ee0c941e9912922324bac986833d25361c34a47435986b228f21f6c35919b6348c5fd943f19e90d660ef83ec8663077494785c1079624ac2e3873b00a232d4510875f083e1c7438a833d044a0cc48f18b930f0e0c1467584b322f50cc65c881df121908960128029036a1512105cacd1182230c5c88ace82f307a40bc81dd251e0f2c24f8ace82f3077494783cb02f2127c676417982f2077494783cb093e12820bcc1dd251e05e42a483cb125625ac4b38ceb19b6059424f8d230e4e077c5fd922b096633d490a81a707a60fe439c880f10224884409859f0ffa213440387bf11460d6c1ac855906ce06fc3b5820b044a135c336833082f307a41e581dd251e05e424f8acf19da12840ef8d2319b62fec97a922b19e91286392895f2859127e65a81df17da2fec5f7872512bd05e60ee928f079615cc0bc8cb5093e05949778ceb02fe2fea24fccd102fe2fb20bcc17902ca50b466d41798ae6077494784a11a4215c40bc849303be07ac24f92a100e6345434d8bfb148e4d0c29d92f1028a1bf499f8107192112863bf92ef19b9127e690857102f2077494781df03d6128424f88330c9e15642ad845d0e2634542e1869b24ea1d742db85bb08a213f40e8853b141d12ee94f86870eb90fb63bf8bfc87970fb492b8b6307da0e2492b83cb03d22b421e5c77f07950fb61e5878b07790f2e0ee83cb251e2d821e5c38909750776a4d890f0e761dd4397949d077a1e343c58d1f19d64adc66683ed2942336c0ee8b1519ea12cc1e583e1235507765b081dd10ce2feaa50d4a10779526ea4e949b07795276487838d00a22d8c0f48acf959e1dfc5684ced99d61dfc6764b6396c21dfc5b1490fa93e059c1c68387018e1144a4e890f294a33ac5678d2302fa528c67a92f516c1528e567841329462d82a52c77f15a207a45b1496f8efe25ba487c421121e2e4446081e112195276a4e8d219a42348c3c18d1e9a431e1c3bf8d20a93b5274566cacf0f0e2b32a4eccb5293a32d4a5194a4a94f07845fc54a58f0e2d7aa51c1d928ed52863c584baa93f0ef43c583bd03da2d825c8c5c10e762e42a4ec1e117f5526e3c2878b1a4552661d2833c87570ea41d5821ea92f1e2c6a9489d89de22721ccc04d07310476311864918de0472a4ac5951e613206127882b8c46126c01985ff2026217c3448c80801b00f4006406380c6066c04d4825904a1a2a3d4c82b0f52) (q (ReplayFast.packedGroup 6 0x1794333867708861a941a08051005a17242208167071a0e1c06387330aa6152c2e085bd0eb611b40e484910b22157c46386db0df21bf4133826b0a8213541068178904b180459d420d841a209448d891f217640cc09a81951229247e15191770696417248dcf031e2a0d2c7a348258bfe2094232420d922e08347a58f1a841b04d448a8321032a1fbc81c9081248208342324917a2fa43041a59062922b27bc47dc77f13d9231e236920b15ce13f407188c7008a00140bc88fb21063fc40ca89e691f723ec7f78fa510563faa47dc9e70552065482f48c781c605e445f89e7118e23dc4b391b3233923de0f48a0691db4cfc37c48db916232ea46cc1050dfa1be433084b7095614dc071832900a91dae0c180910cc1110e3e480b9050e19dc2f285d708a21a946c1810f21ca508c2218183257216a49af876a91af16441c4882f0e6502462cb80910345231e45f8133217a0abc8cd48bf9f8a3e4c1518ff088871f246c1810508851fc609a812f1f891f2622885c903a616a42da85bb035a214417b82808887110c23dc1ef08f5110e22189de844f089c89b82c72015089e16082bf204907d60fa82a3055e3e7c7e582d71ed507d60fa9115234a0b5c80a41f585423ea41608ff681af035c11381f502f1089e84690c305ae400a0fac2a91f0e0b047cc40d7a182426c15f900681a3256c11340a785ca321a01ac1b7006a04cc37081c10d4a424c162831f0fda1fc43cb87c901a222fc06b81f51ffe029c26c8195212a3c2c22b8047277922fe0db922c917b2cfc1118b78915722ac0ef81e51c9522ae4558b2b03e22a02455c1ed1c8115ce2ec92aa810715cc04148a99ef63ddc14f8f708ae722f42b9481d8a7a1982353c57d1115166e0b8856c8107020c2cd466d8b821512052c6a71ec1020e05280830f1619b44d489c50f874b54353c58f249119b6052877f0106123465a89b08b370294041891b0b3624a43c58a21123d166e3bf80a48ae7077c0f288f482ef07a446340a5810626b48c78927120e07b40f489c12456235a041c5eb0bde176c04180a513a6179c2f09162814b05dc45e8177010623ec49385c9196a27640528183120e0e244d2899f07f2165c2ca89c7139e166c0ab86a70ae6264a2cdc90708ae25b499091df1392033c33640a5810605dc65a89d90e7223ec00c85e70bd600a42f085db11ae241c0d3817123fe057c4b6932123be272426388cb019e1ee4708881c810705dc04180a48663171c19840a58bce17ac2f785e10bb6458c3bf890113ae32d44924083810605dc05281df03d222fc65a877f11b10cc665a88a8838f170422b801900524802052c08302ee3a4c65a81c6810705dc47d80a50662020c0e3c77f121504460c1934281073ca447b80190052009400f838901061c9465a80190052009400f8083072e178446d88ed022203a407a88e50d7e107c17b838d047d04460bf8481038e166c3e18111258d0cc60bb833111561dfc8d448ab82ee0e24052817703064d0c2e483311e52267c00f85e1048200642ed838d0342198410e88610efe2512198c389196a171c1cb891703be24544f489230e76170411240a5914e05dc05281830b9200642f085db003e0e341c4821d133e08fc2cb81a10cc20cc2052c025003e0292198c8611155029621080a502320cc24c1c1eb0f8d25760638660921f4c4c9d548d584460be487e48b7a2b2450414f90aa91631dfc4ae47fb8b2e45c2285c50b0f16274a285c5e70bd617bc2f085db22c51266082946c86b7165445b417782ee1e2c0f6890682ef27140bb928d1ccd05de47d84570bd617bc2f085db130622c487188d5137603cc4d989c502ee1fec73389b7133a23d424c85950b82243c4c68713064a0f4c967835a82ef05dc4da873b08ae03cc4d98481072e20fc28591b50d424e8c4e592931ccd272e2f380250bc2007c4bd828904820b5c16382d321f926ee4e08787137926de9b789c491531cec112443388661f940c79334914f229c45481eb11b5238647090b9214e0a3c7c8498383d623d248bc0190052009400f89168933179c2f585ef0bc2176c41b884922c626f40bb89bb136a391424c92fa930316ec3ad492183e61f1a2a2c7410a8923ee49089b703da23ea4bac5950ad115162e481af0a8924864e588bd124232d43bf89cc92df16cc2d6859092d716842d1930c91c323841508295227923867e0828b1f651f9e33b8b468d5f16a447046ad8e821f9a2e7c6ad0b9e1aba4b4d3090ec1259e37386df233525763c38cbc8fcf1f9c3b0494b98ba50a2487c5c1245e3cc422b85f0921b1704798400d8bee126c00648c3875a4d5a42cc26526e5204e79c8811825a3be20abc157083a108440988111185204e52881eb16ed20460f5877f149d203e3bf8c0282af055c20e84210b3e1dfc56f81e916ed167e56e81e916e915be0f48b3c82af104c20e84210ade106420e84210b3e204c20e890d1a5a10745ba8157084210746ab8739130215240d39215223a20441d088591a9a203c2638d4a921b243420e84210efe34ba486c157083a10844f488c18efe2dda409c41d0842204a0abc419083a10842cf81571027260c3bf897e8b3f34e43bf8d3682af108420e841302ae15be6a0877f1a7d055e486838d083a106421084131182152c2e48595270a060c4cf84511c0e17042b78d2f18da) (ReplayFast.packedGroup 6 0x2b766fb82571cf92b462ea8eaa959f0b7c69d4acd8efe2d323b1c2450ec52a7e00d86d69527153c2a68d00950319c452a4a4986f20b9c1f449d98c660ba412047e98a9e153467d40738cde01cc372861f0fd2217435449278b66160c3b94763849a39f2039c2bb1a1500de01b8e6900e63b7401b8e6900e6011474a85b10a9e152c2a885a31d4a2a0475087631c3a2164756892704ca394c93085551d4e141426c8cb11af209341a78e8b1d320dcc19f4763806e39a49d88073806e39a4039870584ce086a039cea50e0a00dc73480731bfa16042bb88971d42130424d89d90eaa4e2475687631ca527667508e1d1d2a16c42d18ea70a0a0aa468347639bfa00dc73488971d42126c74a82570a9615540068cad1a1220840638259147e36fc74582fb10bd1c1674a8dfd04ae00dc734804b13b221fc41d8a4323e6358c44b82591d4e394c2f98ead1d423a2c375800d0c46112e5f9864880e716d42d9854f0aa201cc1e183c506e20cfa039c54f00e6387401b8e69107616cc2a585a326161d8a039c0371cd201cc6fe81bd808a099410c40738a9e15441a08e991d3600dc73480731d16112c12c93d51d2a3a6c15281bd1ca5112e01b8e6904b22922039ce9b0a9e15441a08e99006e39a42a5807306924c2c75640739d2a092c74d80371cd2152c3828a93018e225c7528e9500e616042bb8ea10982126c2258d6895273a9403980371cd216042bb923d1d42130424d8c728e0b00dc734854b0c1e2a0413383bb271a3a8463a87051d592a0601b88971cd1292601b8e69068e0d2472994871d59291e311941e948317ec12486230c91286616093ce93b3152c52349278a96154450c488f86f234323e8c49b13b11c6e3bf8ba68c0b153c2a587208777153c2a583ba806f3a5454080371d5a1d544938ea6806f3a540bc82a10546387475380370486094c12282511d4a3a2c6fe82010c5a37ec69d8a41149211f61bc82f4806f18142a5847d1d4200dc063854b18ea290c382c5551ca518161ab8a431ca500de01b8605150208543e8888f0a9611f4750854f1486394c2aa871b1ad61c1474c89cb088e3a7a540ce9b053e05e2524c54f0a9a182467c40378a9600fc01b8ea108fa3872523c49309363a849768ea2948b0164095807c948701249bf4a41808215342a880af277928f62bb9378946727ac5028f82941f0a347ee4a05852213dc7ba49f59dd20a4477a49ed9f3a0a447d442b193da0ac47d6829b1f7d0ac6158829d227527b67e49145053246224f5c9eb05420aa414790ae93d7276c7cb828b1f71276e14882a31f1125ee15082a91d012446a268dcc8a3717542eb86d0822b007c0128114887b17142c0851b0b7910de21b93a308790eee305872087730eec1dc41f383e251240f989da91cb4d1c7e148ad915a468c37491a4915b1b7c37191a082ef05dc4bd81ed11c905de0bb891103be23920bbc8ad0106041c0ab81d511ca060c0bb48ad915a07ac47249e78936118a4f0c58f2885277e3a393ee93b300cc80949cf8c0e511237dc03b0df5209e1a7882683530fdc0d4433194420cc24e6c72f28bd11963038464908f0a4442348c3a816230a199c2e90665272e1b89498939304e48f049c7826e4e4a4e0c26b284926ee1308f2092db116c4b648e991d2020a42cc04510b126de05f93a8936b02fc67f49b3a37e020a4d8d1ef010526b696e808293530c1c17e83bc934b0b7443485dd168d0cd6a328334801f1154007499d8b2a2d5a237c5bf08dd26362e193f692db4ed40414945812e2baa446c731111924a6027817088cb00fc232492583062a2445c4923970e07a457981831ae611440ea491f8082335247bd049052a3dda46cc041016643ea21cc43902ae10fa45fc04d08fa13e45708ac8910b0bac5f84847857202b46cd476b875e055491f47659526487a239c47313d607ac54b447383de23da206c473081a2782239c473081b07bc0f489f8862345d486482a11f9d08362df93f2806b083412184510abe043c14082870bae177433b867d05ee110c01a804110c2236432f403588a2157c14082870cfa0bdc08986770cce17942ee85d7108e0acc0879423041a080c220876b0eca0c4401a8925081a3ea41508178881b249c492431188a2090c1888247048a10340bc82af1dd6028c25b88be881b3d0405184b723350c4600c882f05661a9412181c1088210341258179110a0c3c1888f1b21ce43e40518769096e1bf453e4885803220bc12181790dda0c3c1548f911f321da446c8a7c881b42e486190c10c4a1b7c3b486a9110a206c206836106c60d0c85a4765805a090c43080470146124c494891f124642e485f8f8b2186430485d87650bea13649d9491f849209148d0891f1f8d24a601a892504a644d4493c2a302f1249688a891f1f3d248e1268f95118e43d246bc8d7124642f412690ec92470924122919891af44cc8888253212d1dae00c801108a2090c2e4818325721dac04885b510c212440d088d6806b423484e902721363e1c1548034923f0abc0bc410f84061a942af90e50502007c08788a4923717242de858503a124568158f712072231e15481788f930d3c1a590f28abf080c009802501722292221c3290432175c0098286835b360c14081ad03a5083691a84510d4a1f245768d830172044c08781050566508c14390e50bba)))) (q (q (ReplayFast.packedGroup 6 0xf7c92b80f111c2101c104856f0b3e0be44a390c30ed236f22b7c8e10ade33dc2c68d370e6a42b41ce90ce8b1b42841ce90b48adf0be45428735217d0db60478731002a114c1c3929f0eaa1d643b283df07420f241788d5d0afe16340c78aef0c7205cc37b856f06d20dac07882091a59023e00c80170d2e114c3a887550eca0e1c94b872b0e220dcc1b68ab70276023c33086fe956f1d9422983df070e0e84178929f0ade218437b817901e2082478b9097049642f22b7c453070e4a7c3aa875924ae24ac0c280f1080e2384a2b8d730ade2ada6b9ca850e2e35ae3bf8cb886db1d9422983df070e0e843a8801700324a5c3aa872b0e220dcc178929f0d2e1a6c3ac925702e647c4021836d0cc2218449588e1080f101c0f4948329090cde2f6872b066e00aa6b3cd2d06d53466a2b8f591aa2051c2c98d189a5b34b46af871721e5357e54a81e1166534b64008aad83d2077c5564c5b9a1e2f32491c34d069e34b219bc3370e211d9692b899302f20e1c579888508a60f7c1d092570b921a947788c5b031e4b2c9c785b50106357436c85e90eca48bc0ae88b9070a15f44914d5d8bbe1cc49ad4d1f90fe086460bc045027d2bce5508a37a4ae264e1b588ed8efe1e8651b81df0f41228e3aa875111450e8647683dd073e19941d048ed95e2264c0a189eb0a7a004c9c082870d6a23b2578c0b9014e4e041d0828693d7264c0a1813f0a7a028400d8065050e1ad417b4993a01a0a046c18143027e006c009853d0141248e2e0892d1ad22bbc3aa8296906714d429141c7820a4d0c419884d0afe031c0e388308f77059493c87bb1195228e388929681e3228c0ef80f087474a6c92e40f181e20e8c3bf8c1491470e8c406c77f1709035e9b1805124ae2c5466892e512724034140880d0bba006c12080d6874705ac1d141f5803a00440ba40d783ea035a1d1c0f107462e1a3d0c1e115351ce60b2931f24f1042e08588a48e4f4b2c4268105277d10362ca8d6886bb0d7468f43a383be305a1d0c6fd0df214f499f416b88a20142078c45101e20e8420692cb0f4103c61d08cb502d60f7c1d180f1035a1c9c0f48b648e4f09c41fe913d05f207a40b38b3e81e30e8465a80f107472bcc3bf8af0852f27ac14b43a1830632d40b583a30742055c0ea8d73285d0e861d083891ab90e861fe83a0874732d44918d8487431ce4393877f13222e144c983a30f0648846c088a3291635f41d0942a9abb357c3bf8d5c981f0a046c180bd039d05ae1ef816b181e32d46b3877f1ac905ae1ef816a9ad31704656c897195935462e0856c9a9f0aa489c4d4da0a6352e82482a91ee935068a38fbb055245ba69fcd3f051e0a748314d3f9eee0a447c1480d85060a042eb880c995b1e7c79843e58ce21bc41f24297995a0a5c1579466852f3e2c14b8fac9a3f347c85c4d398d36038a69bcf9b051e42ca114c01502aa08a2697ccf9052240e2696d02b122a40e41cf82912051349698686609a47008400a80dc9a432ae47e04d1fa3220a5c89e4d0b9a1645d23bdc0130ef5347602181709a370a3c8144d158b86038a687c77f1795342e864831105460a2c8db866522950d761ae90e7051645921aec29106b9342630c8cfc9a0f011410c4d03867a0cec2f28021050d34062d085ad0eb533fe14b906299f3414c82482a320512afe0958f6e95733f9c1518f90953b2f8ca099330880f2afc55b83fd080e2ae42128a9c99bf078c5f24c979162061263ec5df2489319664b8cf887f70fec66f4c6398fa318c63283f918d931f663e83fd07ea322a63ecc7d0806326267cccf9141933ee67d8cbb0f06014465f4cfb80a222c264bc1df03c627ca570cd2515c2318a644c5b70ede14a20eecc97191231ac0ee8c7897b72f6c5a04bd997b2077c59f4cf983c607ac58f436d8b26023c29e836c99ef34fc65a931c99eb132c94c4ced8306068a675c157257133763a383c699b7082466bd0a1216a3e2c14e8cad0eaa4314577834f02e640aa656c9eb2182451414a8fc895532aa40f78cac83670a144da8283036616f2668d36314420a0a666d211270533160a78174997b4e149d54cb7816a1eda658c5831a0532b655481f11989324617280610a3204ec6414c878bfe00e42304c838172046263ac5fb04aa47b203cc19500f131ce2ea8e7e98074f0c61747d78b8e171436a45038b86140a0e6c02f0fad019e03381cc97f72fec5fed4971a892fee3c3878d1a8d13fe2e184fe95831d842e180de906b020c36988350d9d0c76148812b0572211c927831c912749640bc47458b6e169c56047438e861d1478288929547077c5514bf999aa004441c4bf797ee06dc7ea8fe9073a3eea5fbd07d20aa0e748384bf580224b4a551c1e915452fc60f58a1c9227077c4894bef83d628425f6c16502be2c225f1c01325992f5e0c180ff25612e4e22c80831362045435e852896c707bc4fe4b5b82c62eba5a8d1b122e60aec1638b508c1b18343058f308427084c1c841dd864a0fd48a5925303b92d660f68b2496af2d9c1928b6896ab4c4c0bc464780be188c15f864696a72ad40d148bb8c2a22ea5a8d017286a45225a7cf39049e461a59dc55128dd2c862149216962b0b846c14aeb85ba360a570cc6d080a2f5a370cc83196e10145f1468f8dc219a426c868e95bf39d41298eca95bb2b7412982511c15) (ReplayFast.packedGroup 6 0x137c63f4a4784ae0ad4520c7f510bd20de4c784410db6048409e813708a61bfc73490050666305c4a988038fea291a263c49325be131c14690d70936436409e8f12898f42a424d88b7027a3c32149c1c71b1e36140bc829b0d2e263c9788293053e0a2c263849325be455c24d88b7027a3cb2263c08f1b1e361421c817905260a2c14f81c7131e1b6c263853d0dfe200c579835908a5200e12985fb024229044378a3f148e403c09b8f2d006237da263cd8f038e023c6c2843902f2263c149825305160a7c2fd829b0d2e4bc436d812125be2aec8ab803f098e1bfc4018af31bee2904796886f026e28fc523900e900731fc1ac8d8700a221348aa8caf09bf10145f044c78de604e4723845306df055c0f08be08527363c0e3808f1b0a10e40bc898f0bf60a6c34b868501824bc436d812116a22e9432380311c9614f429a86f325be114c1f18293093637dc0be4293a3060a4c89f417d99562aec6548c7f098e05f426f883710060dbca0c8723111632ba725c1c7011e363c6c2843902f22e943238031131e2d442fd829b0d2e4bc436d81210dfe392c6fb8af30c6639f611f8e798022006c0724e4b8926126c96f91949bef016c31192c4974b071c09e88b7173b0a4c6fb4b51849209545798647027a343422982e90dfd191e79c82931e5512362fb87350c8d10e60bc8d852642363c978897d011e031c60e85c1038e059c7258761252e1a448f88b9d0a963a7405a80e5002a010419f826d046618cc37f813908a610e42468992887310e45a88e6907a20f6438dc71b174939a680290b7057242925a8ce5316a20d2c82c828b2099394e149829f06a24122725c73d0e820cf48f8817906a61d3414d4d85838e36145aa4e418e9a4a6c37c86310c5e25ba6c2cd851c8218648f98045003212ec0ff8d8f0d22051c06382590de630746b485f10af615f431c4e47a2be0b1c8074e41912e1d749c48e409c8b307494b4e418976382e6a880c69067116c4194de18de6051a6c7cd8f1c16378271fcf2d22be387650c91009c233bb47ef8a191f41382e76e8d9b028d37f650782f09bef456414591849bc3071c0bc8d8f1bc243648c2828b116d37866c781791bc2071c6f1d0bd051a22da6f0c1c7052622da290c45908b614840414d8f838e1bdc6c78d9b1b7f05e414dd2591b7e0a6c14682a7215d0a6e860829b214136fe92c9317055a4d626cdc2671e6d363e37b8d85838e35f6158817893d7116422d80830a6a27aa6bcc0b30cca359ea1187609a5b02cc1f6c28507da0a1a2b7c0b30add3156602853b0d3648d437e839f18a927ae290895d95da1b044da8522874330742f841c7838e114c1d0895d0dfa2bb4171898902852576229853d13d602cc9f185d70bba1cfc33e87610df217044ae49eb8eba05e454384bb04ce216437c8aed027d0e86229869b0d22453c9f180b9017e050c29e8d67018e170455b874d1a59071e1ef89eb038e19949c086f70172050a0e3c45107be0e841ef8d2f0a7a14ec2288051246a023c3a78757119a34b414081c7132527ae22883df040635e43aa874f1a5e1be429a867d12721aec4f5808324ba031a6bcc45107be0e866bc83a093d719f4576839f050e004c4f54d7988a201441ef80c70b8248bc908828315aa264a6b9cb990efe2e5a6b3d3e3229e006c00980b9014204fa621cc430efe311269ecde10efe378a697c6fd15da0e7c0a14d2d802602f45f18a3d249934961ef92f699df02cc9f14cdb83d2078458f4cd7a5ca505c3b04c4b8dfa189c3804c1d8b821cf438e875e982f422c846828d21212bce579910105164432579c29f052643f2419c4591066020a55bcbe30042004c2e08aef1aa2164c5644aa3a3e2515a530cc4b0efe312251bcc6125e21a6c39e92eb2879167e2cf81b4941f1b040418ec892fb008c84448778a6a21da4b8c971049a092c77949719dce095c7d349479dd63e7c1278fc685630ac44a38971051e283a4b8c94722ba0a947dc4947854e0aa41488fb08ecb20ec60b92fc8e2b00842cfc01501c91636697902a8adf01040724407828a218429e8d2487f70afc880408f811e106451b4211954608421d1c17327be0e8a1bed29f04360ca437c907f0baa175c36c436d8a96363a047c45307be0e1c1d08765011e1be437e821b15e604e41b4c29702f1023e3b2845307be0e1c1d092570eb21d543a8869b253e023c55082f506d203c407c836d07f6082469e897101f738fc800900301f60a3c7b4436d88a603c4470836d01f630741048e7a86db00dc73c828b1d6503ee22983df06d903e622980f105ea0f7c07c88e119de03ec1b6c0b501ca005402081b5028a14d493940fb806e3b6c1698e4681f30fec10482f921860b64801408f88a61d443aa876507be0e1c1d0808f01f603e40bc40fb81f6042408082f10106080411b8337252d03e62298387253e0f7c1d0869b011e064447080f10eaa1d641e4925706da1bdc0a380610142298420384b9041224346b386a5271e03e4041802b040a335c17c8d370b3e1c5c4be436d88a603c40478387253e1d443ac876507be0e8492b86ff0a7a14d409c813b0106238420388611b1208041be837306fe01a445c811f00423c6438a8add19b5023e22983870eca0f7c1d080110026005404785df06820db411b862d0dfe14d409c811f02f2114c1c3929f0eaa)) (q (ReplayFast.packedGroup 6 0x9bc078820f041234cc162892311a61d3c3ab8ccd1cca1d8c73642c59f1a42d415490d0841f06145ed8c0d0efe083c5f4417b838e05f437c817b0a7601ec1c683df08a20144162887f027204f473c8e8f10c20b4c1ae892a85a70bbc47642c580f605f437c81c708a201441c683df08821b6c09082c5027e09e40bc80f1052e225c34382191eba0df401682b308720dbc2638d4107c64d0489c91452092136441342c5811608641b441c7871201ea0bec07b071201ec1c6817b0dea0f7c013817d038e114499f8af117d637ec09f41c7871a4cfc1ee417d80f60f7c1c6821b004e05e40be80f102f61bd429a80830a760a5c24a897d0e2a04e409e8919269211441ae82f50e6e3c7c498932b0b1a0d3c49d874f0eae182c05a866100564c3c2ca892c82fb340ca138645052d05ee03d838d07be009c38086fd189634bc10d86610bb2182c1c4833d038e05e20a9c5c30cc22af4305817a804f009c0be869b0a7a318451b85b728fd009e013853d02fa1a6c37e92f10ca201ec78e80db1e52054c65a81110db211442f488b882a701ec78e817d0a7a100467e8c550d360e24978865b0b2e0254602815302f203c424a80fd041242ac85e829121dd03f6606832517b5009e03d8f1d02fa14f42008cfd18aa1a6c37e92f10ca20e242cb8095180a054c06d85c3250a02bc79485c519ea132c2428467146e03f40cc8175198a290c013870a81fb041c2e181a3269206040da80fd24d21d3c1e581c781e21254491893a82fb49fc03d408f93221dfc4ca407b82f201ec1ef817d038e0b4c14b87590ea220ac1d1869b15ee1d5434b824301e2023c2208121018e11442a5805111c21d1479393df1062015c0a38143011a021c1358ab108f21bfc8f285791219015e14b86db0dee1bcc02b839d058a0a5414790bf218620dc86242c5873a0b147cd8f951f3220de3b487351b790b161a6828b1f99015e02b834d106e3eea02bd0b321624284856861f058a0c8402b87e2906f0a841a69146906325944b0474580f605f40e382d3052e1a6c3aa83a3018e2adc2a5845115ee1d443ac8697048603c41ef808f0db63d646a88d190af215fc56485350de60054939833b036a4d0c3a289650f5d1d160908745150a33dc5fb8b568e8b0d341a78f71205240ac57c903a85a70e8c03d82d30e8a1a6c3ac8aa3018d1d16047807b07be0b4c32283a301e205f40e3893b092a0d341a7858d018e47c4024853b24ea05c46258745106d0b4e03d83a301e205f41ef81c7011e1d54a1382d3092a1144028835d106214ec978826b04c205144f68105132520c60e3817d00f61d54078808f07be509c24a82d308a20d7402883a3018e1c7438f854b0eae1d3c9908af712fa1c5430b85690af202d441881390e021bf41308ec913db27b4498c34b19f234c4145893093db42ac6989096906320c40da85bd24fa2c143d048ed90c2318a437c3e91a1a04fa41bd321004e1c5494d92748c8b191419e482b810620cc2e281070449200e0a388610de60bc463147afa146454c1ab904a8c8b0cec39e8021002a49d407243a3811e0e4a169c07b0eae1d3c990817323e21594629853b09fa312c26683a282fb01ec1ef81c7011e110436d8121112e3d740be82d30d0e086c10c929f1a3e4f5402286f9110a1144028837d056605e4078843906de350426383e322720d3c82444c792e23eb221ccd3f087212fc1488eeb1f3e3f0c7e38947105512fe7fc834f1fa510e6147829d22fa0d3c8d342d382f201ec06382670872114412c8265048605f444b81c708821b6c09082d306dd10e62e092fd0eaa41ea1b7c36f268200e41f1914522863cac87e85ff093637da1f1c2a902c245b48838f33057a131a1b7cfad1f723edc7748f9d1f6a3ecc15e882a85a701ec22880c704b20994133817d07be023c7ae889703fe071c22086db02420b4c6a887550c321c7437c8a0f06de0f8c4fa829113da291c7f943e39f3e3ef46988fc086df0a3c14e9191222a34c48be42d380f6114449486a500f60dac228805111d90a4e69f8d4c82fb225c43f8cfd1a12183c97891f11c1501ee6c2807b023b012c07bd2fd1ac61d7203dc1c705260dbc85b8d8f1b0a10e40bc92f1131e04746f181c721420a6c34b808f0db6048429e86f3027204f499192df2186114c8018f0f217602b416985f9093600cc0ab807b26c6127a03dc61f00f619143bf8b1103c230f203dc05910de21d43d787a701ee078403d411d838e0a4c1b790a1011e363c6c2843902f20a6c34b8685131e030497886db097e3c3c401853d0a6a1bcc09c92df08a6400c85d83e30bf2126c08e817c90070dbc1498179038e378c85b44bf838e42dc09e8de286df0a4c6c781c7011e361421c8179131e110436d812106de12fc09e813708a61bfc8008359182e093426fc2bf100512fe1b781c71b1e36140bc898f0526110436d81211e1a12fc26382bf200204e445b44c784ae290225fcd8f038e023c6c2843902f2263c1b782931e1a095c978829b0d2e131c60b832f106e1bfc45f83591b0e12fc028884d09be429a41bc6850182023c29e85350de6114c1f1817c86df071c6c792f11b0a023c21c8179131e0a6c34b8293098e110436d8121051a20dc7898257148e305c5a8853d02722aec2298e6906dd2d4619786ff06b2361c45f8051109a435425f84df995e) (q (ReplayFast.packedGroup 6 0x1cec39e833d292a07742bf819f06a6054c09c81cf041e1cd4158826e83bb01540be875f0e7a1cec2dd922900f6114c02b914f071a4a7c1c481791d3a1a5c07e81dd033604f409b81cf133e1bfc4be8ec9087d077602a817d0ebe1cec914807b0712114c0ee8535264a0514083843e83bb01540be875f0e7a015c07e808303ba25f494b41dd80f605f401380570d2e03f496f949500aa0e24914875f0e7a0cf439d85bb0b660e3494f8453229e05e44c78e9d03ba218440a819903060d4c1b7c20f0563190c158420f970a077c60a41dda53e263c74e815301824a7c34286f3027207740cc826f06a61cd463c41dd902a073c0ee843e82fb015c03d8055071a4a7c348869701fa0e2422980270ea61d340be85df0bc2178c39088770352083c6c4892b1d3a453c649420fa56a16542a585e30bc20e8c0a3813f0de6083c0b7888303664c4c65e420f8b2a493448c92f3034600440098639030633a20d4c595078905f602b874d0ea601ec02a838d253e1a4434b80fd004e05f40d486f3041e17141b787210b2a0e8c0a383c5833a51721d1c59506fb152c49693dc86df06a403d802700aa03f402b86970d220e3494f875302fa1bcc10786c10b8a1d342a781b305a705e40a9c8b7173a054a107c389041e114c36c8ac305c605140bc8085033a066c0d08e9d092251749fa85908353015c3a6875300f601541c6929f0d221a5c07e838908a61bfc29a80830352080c8a783ed136e17c400d80bd0a9e08fc71485bc83531bfc29a808300f601541c4817d041e015c34886970fb61d343a98713071a4a7c34280fd004e0b4c0d48ec3078a08ec2da85af02f621844959313018225f42f88c1d04dd0b4e1c4838d022208ec5aa81831c0e030409e886101ca4d7c13741a98dfe14d4041817d00f601541c480570d221a5c3ed8713071a4a7c34280fd08a6009c21f81dd04024f1c11f85f1010a307409f80c102f2263c13782b10c860b4c2b38ded14c236746bf81a91b690b4e6bd8db128423662158c2b10efe35dc6d794211b2d0ac661d8d951bbe35d40d48dac84df09bc3bf818484df32cc65785671971077617981390276243a0becbc700ae1a449b1807b00aa26c465a8453082a171c34b875301fa009c0be888b0afa163c2c1858b19c2258c01184d3036a1db20bec38908a609bc0be819d034205eca2e93f482fb1bcc0a28147223e06420a9cde321b1015e03d805507120e34229875d00ae1c0437c85350666020c0a9817d0b42168c2e0815d03ba09bc0bd813f05da1b6420a8cb5286a447c1588219275509be3b8820f8e0e1cca0eec0550eba01ec0be85c102ba0e349ce81791a5a0a6a0bec07b00aa114c1c480570e0214d404181530df21d741c6876126e216cc2d6873d0e7e1b6439982ed02f604fc9ce80570df201ec02a84530e0214d43b0873f0712020c0a993710db20b8c6df417b834229e20a9c6f90eba17542ef85e30d761adc39085c10b2a34943b0843f0306390202bc0550eba03f403d838d08a6009c97592a50cc24c3c31585c10b2a252c692876112de06640cd924d0ad2013402b817881fb01ec1c680270a764bc434d8c4b02a50156013807b00aa14ec978869b18961a6c1c6815281f302cc3db4057827e2c5414b405582f201ec1ef805507123c9c1c693d508a201440ce819f0332015c07880f9264225f438a8e7900921edc52192231172064405985c1092a0d7407e817b1c8618341f9840682f71be474782d281f304fc578829680af01541ef802700f6110409086910eaa1d449c4899d0ef60fb43db8451071a0e240cc819f033a01447938147027e1bdc0bc80f111c220c44018057278e08246c4881515ba39b202ac07b071205ec34d80270d221d5403d8751133a11d41ef8759105601541ee864501f205e207dcab510c103e673c871512fa0e3494f87510eb20f7c078845100a203e407d80fd022208e40ee877f19160c9464c40fb871a4a7c3d780fb0516415c0aac35722fd03ee94f90cb205a434c2aa8d6b030903e610480f901f602d455a81551e2242d412b824b219e390c84741559dfa05541a7902b04ae092c81b8e43204d05568628257049643dc721909e80ab05ec348869b0eaa01ec0138751133a0e3494f83df02f203c40aa845100a201541c6817d0222083c57881430a6a03f468586e1129a338c5a681df17d1083e07e883082fb0a0c63188e080ab01ec1c6817b253e05e407886910eaa055422887510eb20f7c10480f901f63334470883100aa0444437817d069e071e7b88d1b205505f669b911681f73934738834f1d0d03e67398e4f069e3a2202ac17901e2082403d838d02f64a7c348869b0eaa05542288051004e1d444ce847507be1d644158ccd106203e407d86f70276218402a820110de220c99681a502fa077c6b98325080a2e9a0becc4314c201743dd879a81f71f2481a40f980f6014434d813f028603ec042819b03421bcc0e2939b01f20bc46058899180105560bc80f107be05ec3ac8751105601ec1c6929f0d361d5434b8027040a340c9ff833d0e1a0cec2ef9337003a00540c0815508a2198411f88b911c2200c0d0817d1a66164453c8535087a050a0becae1030a0bbc17880e923ca32145ed877f0f8a2fa20bdc07b071a0f7c0be86f9038e05ec49c811102f20f7c49c93630cfa24dc221839f1a06) (ReplayFast.packedGroup 6 0x3b45cd4a9f953e276254ac6bd19121dca547cb6b13fe03bc5d64319951e2dac18c89f6951f0c2c18489fe8cff19fca1a40ed84e20ef2075c0eb01da2dba544c41f08a52a165e2845f1775158633b87910ac20a223e7c7cf0b7916362c68cf9051633fa53cc42511550f0e06e80b301620f0a3cfc595112e1e7ca4a4a678a5e132c9e4926894c33e5c1a68fd289c313843de4a4782a2488a51dcdc108be372251bc1ed0192033c53340039e2e3d9c1a68002928b01d47a24943883a250c0898b708207132c29781031289130e04a84c2944b020c083883311d127d679c89ed82464042354c66f00b61894166822b84564f5c35449e7951249aa3e3cb910f8d11de01184768c1b183432f44b38aae12cc97349e18f8622aa349c69309f9003e24d800e89c320f427047c98f9251aa355c6250d5525362d8894c93b7175498749b98552276a4cfc5f913cd07ce22081f2909b107442645858b0a27823cdc7470f35265e0188c74932b1364643491f826e247a4c8c06924ed260e21e8bae841b1654106489d809a22724b2c6b70d621af404185f0818b00bc06244d1899613424b1c5c71dad00ee01d949292c3162491849578b8a4df24a6c5a528c522264d988888763290c1d8484da5962132105c2010415252e2999488916f080ca3d4429a53a10a2435c105116e21aa4a2c567028106c60b681b0926318b41f949238b8a1cc49f4490d8306381c5a9482f88b2116c32347438e8620ba476c7490ae217c2469c0830a6a14822adca0f0ab508360b7820c919f0b7c36c480b90164852214c1af085251c459048c58506224a291c523010522de100820305dd088e6ac8d27044631c244cc57d0709220e0418882898b0e3c049894501e6196c26248778b8648322ccc5970b31218e26c9124906f1394071482b820e29a2413c5c31475201e2e18f3a9007164440a9460885f10bca2d47db8cb62112370c6e111411f268c983090632293a0fdc1fb05091ebe8088f6322751e8621a82f485973fec82482cb207d1e6e21681af078d1db60db90588ec71b5c00993728e8b139427985bc8e6f00740c08956898b1314403470b88b62e4a370c6bd0105194636680831e09190e2da81ce898f07b46ea4475887a11d2233c43d098d10fe12290d8887b10fc21e8467166510f632180270879190e21f8bc90f0e2f2a21fc43f0ca232d43214583a6ce150a294c5290b4a16dc3af4467996a316a07ec46701fa11d2233c46701fa1b8403d840703da0ef41e789b9135a060c1cb81eb0f8e14ec2c18d43181e09c41f091588dc303f4263469980260a22263c1ed03be30ca07ec407098e03f465a865183be311c3c38c48898f03f43214485a536318203dc07b098e121223ac65108e9131e26386438c861e1c3c18dec8c8737ac3bf8de8898f32d4556407b80f61212248c6430dc2124203dc07b1305119e23384c7080e2e845e586990f0e2f2234ccc05175e1e145e6886703ca2cca2c1c53b2521131e2c18407098e03f46d987871b6903f607e89828b07119c2c181df0e151a4e34986988e1707b461986e110ce375a370c77f1ba919463c5878d1bd1160e2c184068c8f14a404145838b06288460293051bd9160e3bf8783180a37a2233c4670b062e842128d5e8b0707a42c14645884e37ba321c785092117a602485048b07119c57f84251559159e06c9288890b07a454a81ed1611119e233840688f350c4a40446788ce11e424284910f862e84263c1ed1b4912466eb878b1bd9121623c8785161207a45d744798b86119c65a84791b6e1d0491483df035e104c4678377078111e63c1847903d2343a23acdd30f0e3752233c8ab08ce11d42428ba103b2309a242ca210f4111d658b8a2115fd119e3c2878308ea119a23ccb13180a2bfa233c46708f230145848baf03b230ca23cc8c5174111d623380fd1155119e62381df1791101e2038d3c887f009c4c1443d83c61f1a203c407187e077c5df4407996a101c6e344398e8e06bc2e4842d25aa32c490c440783da2efa202c3b5076626dc2de4401867e0d4a1f1d31312550f2e5f68b5b151d03ee0c2878b01f50f16a2587850efe35ba107c78b0f0a355a07dcca50efe329a02bcdab0efe36a202ac7152445009e02a807b08a6015c07d86f7004e051c8a7838d253e0b4a0becaf3048a091c323402781f601ec02a838d004e015c34b86610c56177c95280fd011606740cd81a112d625bc92693ec81f705e407d817d00ae01ec02a838d253e1a442298389130e4c4c10189eb07da02e40a1813f033a307c0ee8735041e0d4c1db8d0283bb07741e2829f05423f821e2c9972319077687090c5054a3e6a07dc17d00ae01ec02a838d253e03f41c48453229e05e44c781dd0b821c5473c922301f60d4c19d8ec304720f141e5873507c64384862828d21650f8e729918d051645821e5c38d03090f161048c1712a609341b7d02b06aa431207dc05701fa39e438a805500f60e3494f8453229e0e240bc80fb06762884761823905624c8c0a940fb80ae03f40ee8715264228942d4805500f60e3494f8453229e0e240bc898f02fa1a4434b802724ca09bc07d82b198f21dfc63d40fb81f60dba137cefb10c503ee08881831c0e073c1f480fa83bb015402b807b071a4a7c229914f071205e44c780270d2e03f496f80c102fa1a14914875f0b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c9b8861f8efe2f422fdc78b179d173e000804b04ce15d69b9875c8a57095c12591288a4b29ec3bf8a7c892f3b5476385551cb1001e7968f571e460ad418d87ef0fd6256c923800688c740640958f4c863f04d4408430d9e5a3d544238ef88577391c15d82b9204509468ad8f5323a20c7480f409fa2b60aec8e94001977a00041218251061a0c7c04f910d12a6461c8c28eaf1d6227040208063261a12dc9758660863f0c3412881c5977a060609e9184813f0c34032831f177a01041288eaf1d62000412188930166080c04d809f0b2e14ac041802b0302205469d82dd05b6071218fc251230a0c344498bbd0166118a186c2511e72094444990b70002091c8868255230e0d941218eb10c5a1614a2a81c5a02246040ea845308920712128c001177a05e4128830d159e091418f840b827a436218fcbbd00821eb4449430d800205e4128830d177e2e841218bbd1126125c09e831f0816436224bc0410f59102e12983eb8546474218fcbbd027a1bf46fd862d1a760b6c4a7845326f61da46ed425182f2224c000800b09921184128836504863b4c3168585134a0c344a7900503aa125a03ccbbd09aa2e84277807921ba437c80290d7081617fc18f83ea80f32e84122912d225640242058079063f1e74096844f0fe60c7a264c4c91e26095c86d44c984a609447a9449788a607160e28b2a8017226c12882451e450006000800b1e7246145de840991b2224a195c0410f62224a005c32b21b205e4005832b977a0004449817906562364789432b977a224c15188d91ea900ee26a8bbd09de125c5d086f90a6e2bc426484090656180403c803b10f207dc51f8ce72035132613588ea892f3d547a7852500f1118e020813d01bd118678982a31ea9102e16082c720110cae81091c719ce0cac0fb4409a24a40240fb82c70f9a1fb4227831a86cb0b6c4dd43138ee618d4120403b8cd21f543ce868c800300048c28bdb0003000426a8bbd09de00ec85b91892316460c3008313230e126c58b431380762ef400084e509e6462c26a90b7231219a436f8365062640443008409221a118c6734409800200ec8c4918b0dbe11844498bbd000200ec26a90b72312462c33486df0c0202cc69186b320b210243ea879d0d1510269ed9361069646348b9837306ed0f0e22c86468627462436f86691d5e3ac44498bbd016604e4189910d0e06489480685bd07720f0c0d7935c86cb18045808824807700045de84f309ca13bc26a840902f20d945df840b21b6435c01d900488170a8c5b891d10076471a204cba100022ef427984e509de13540bc8bbf06ca102c86e90d7200a19a42ff812b0812424450c84638fb2215c345440988c21022205c17905462dc409582c7081644ac42e8a188817102c230c53b1791102e095840984c227ca1b2c179177e3b4c5d08893177a02cc09c83651cea4374189866921221c0c2e7850917f10d960bc8bbf1da62e844498bbd016600c41518ed11d9e471c3038313225628642e787d90a12208c230849717f228643ee881b058203a40bc8bbd01660b84381894f0cce13243518447050e4b1c1cb8843081610240bf83650ae90c4e5758b4717c206bc93140798c020faa000cb3d02f200045e6918480170a8c8e6400191262ef40598001216e46248c5918700621804071813920220164005807910e9002e30f8add28b2124c24d8bdf231900060bc86f911262ef40598ba1177e000486d8b6f200a00ec96190d6800305e45de8893054647442fd861f0002408409582c70076471c22783210fde002c67987e30926185c8eb403b89362912000c5fb054600c409c91d90092013483a91c7093633cc43888750076208c37d87a700b6118c0008acf0aa60c4c17e89a505ba031c6a24be185ba4eda5efc61723052cf65de8b3d230a2ef459e8bdb82f22f368e682a321b12f261308b48978f04ac80e4bbd950e05e259ec89301662cf402d8bc7216e462c0188bbc978f089c59e4bbfa3aa0a8c86f4bbd96de40445d7cce70fbe01e63d380e30f6e048403c90588e07189415982e119b21c0c4a7474984061d24a11422797422dbc110c221175e408411391d5025621746734baf82f20a8c86f900514320b04095885d947e1fac22783208b9f05e44498baf23aa28641608ae10fc2199c42e82850b9e0b843b4894e975f0a8c86f8ba58cd22b82567cacf21212e8637686e723a92e7694d8ac09727281c5b9830717612cf64498179172642dc86f909104c2269480282c7167a0b6c4a7844708a62d125c9c1791da6224c56782610c5a26945b88b9305b6253c2c2845303aa07142248bde972718b473c823c96e34044151902096df04e40714acfa21a0a8c89542638c4e098c5674b5b8c2a011458843358c12080c88280651bf62d6c020866500120cd25adc26328a92d5e0938932958701845614973833a25ca578c06504c62bc25a9c2e910692d46319867d0a32029c13c84270db12c861dc8b14962f12845f98adc962721f42504b1184ca0872584c5090a812c1630a81ff07412bfe255924a8cab1bdc32a4a45806617e45228f0919e52bc6020813d1d192b8650c93d70d552b7636e8cf0958704ec04f4abd8c5a198255dc61325bd2ac63078660955b2db45de80f5165d2a8e0668bc0940313645004809812e03cc32d88088a4f146429340ed96d6) (ReplayFast.packedGroup 6 0x1bec4c287d5060e2eac5be8bb313062a3c5d6850f1082193c9b281590796345c04c859719d901d60008afd004e1c0c03a8431159a118e187817888631d7453d843108c501d657e80270e06237c03a8303159901d657e875d00ea10c638f80c680eb237c57e80270e0603d40008431112635f433c85df0c661ae456e82b9171a331ca278afd070e0e3419e8075100a2ee44a28a9880eb230403a8f2d056a3c8a03ac77f153601d45dd4679804e35f4449804b0ca229ec24280e28ca300944d680de88632bf4013870300022c244aa875d1a4a216458b43098ec2349494d8025051103d618480f525d60004313875d14f619e49b186cd0d8a19442fd8083106a1c2437689df086246bc3c388048cf3000453d862725d60c2433c87610b821d743ca80c71bdd23765e8877f179d19e633c873d11ba4a6a184c0f500021afc184802715fb2ed44f9c78b0f0a2f4a184ca7b01ea000435f8703061227cc5664a7b83fe080c44949f38d82020c9758627090a29ec4f94309800203d4975830915fa26ee1018463941e0c6660e80c6861303d400086bf176a111c57e82e305ca09ac23140f581ea0004313875d0f2a0c6439d87610b82031c2fd86fb061226c63c38bb2863303d43ae80010c4e2bfc3ca40f581ea000418c86f5004e4bac31386fb1646171c358873b0d7a26c43b085a3168e0c044798b8118ae0e544dd817b224e092c7a84b4796961e2c5a24b23959a0c045da431981ea009c3ae871300021a843ed831927c21cec35e87610b822a562278a0397522eac4c1855717591bee5ba878b16d50c6607a80270df503d6000862701ea24d407a831914064dc42e180011442231412e8269118a2a5458b8d7d15ba2dcc3c38b74962f029c4c4812a952b2a545034a03800203d431386d10ff219e46be820f9a2a1d8207ac0010dea083c58b8cb51442495c35e88c502363b744088a0913ee280c4fc89f113fa27ec07a87c4962f2c5c5914b3d8976224a591c703159a0c0c46f4acd959a2d2a58bc20f00022bf438186f5161209a44c48a7c96132314580c9551a49083e00086f525d6189c18b820f0d621af44d987d51602224c6be81ff04d2012c40880af17392c0697586270406315c43e881104d22ef4059878180822e72107c781176a0c1c1074aff8ff22bf61338892918b224c33e88c486330c645c940a18036004c0504a7b8dea3cdc76e8a7c93e7224c5de82df0166317c005431794f60c5c183830113e52b76025898901be02bc15c4ab193b209b254ac7871411125e24b843c94fb21e40024a7b96d62d1418189fe8f032824505878113fd29d653a8245049a436a53ad09104a644a2539c557193529161078d48842f183c13382169463456415a9126945f46b486c834b20e52806449867d15fa2312244c6ed2399063637686ef23a1022633e82e5190624cc36c818d0112172431784890c3523e647c91c492670b9470448f9a03624cc89248cf8b924cea0ebd29d03ad226e00d828491032734283487d82364b5405342b98572403c15a900887f70bb422942b985720fea43cc1311fb1218e3138ab090bb0b8c22948578772114a408cbc71ea1173e848900521b612348704343877e1c3c1a1435b8cfa18cc46740018002173c1ad918923161b7c408484790b23ce2341cba3064a2e0a000c5cf06b646248c586df179e24045e0800103fe1dfc5e8873b0eba222c9b8861918ae16942e086830c3628e48c1884389b23efa40dcc6f10bd173e00086f91036099c2e74825964603ac4fb481b8df21bf41ad91890002206c57f91831e6e3efc26c88f9178607fc3bf8bc511162e443ae87292615206e00082670df118965e1878b175508ae312822a8b9f48f42e1875d0ec24e7496b435b8b9e0d6c5d08811979e1dfc5e885c326e1173e00086f906b6099c2e1875d18c24dcc2db84ab8096014c282435b80021ec41ad86f91742000425585fb17421d74a438bcf0efe2f443bc888b25e60e4a255c4ab06b61be42e78d7d17422f3c3bf8bd10b8e4db49b1873b0d5e1e441b680c6901f00bc03e47f39fbe0b047d044ab86b61be425547e388624dea1adc00106b61ec642c875c8df7113c5da435b86b62e8400085cf0c1e1bec5e08b490cc6197c249862d247a1ec41258fa110c644aa255cba10bf50d6e255802706b51a8e0b1843c86b7000425586fd0a7a492c37d80010c1e19842ef875d290e0d6a2fdc5fb17611a3e4458dee81032eac5d48bad0102260a255c0010df648f437d868f092612ac2e78d7d17421ec409a845306ca1a8a381ca090d571dfc50546a38d4627ca347c0010c1e1bec92585cf1afa07fc3318661254a1bf42f0862b0c5a1a3c2a087030fba1a8c7768f551e9e1364539877f14e91a8e1258fa122562804892468fa4962e8458486a31dda3d547ab868d1e9e3c8c33485ff0d56220434747dd945e1dfc51844ab8df612ac3ced1e31bdd12ae37d80010b9e2e8437e879d0a82124c25587b1026a1f56504878b13fd1ec67768f551eae1a347a789950cd213642ff887c8f3b183c9c68531249619842ef875d06b74c2c1ad83948e072e043b98a9528220b8433f46fb84ce0002351c1311fbe3f745d28fa0825704ac77681271df11a36a468eec825704ac0988f6c8d1704c47ab4647901e354a2e7c0010096173c2ba86f9174217ec5d880c70b82)) (q (ReplayFast.packedGroup 6 0x2ef444980b315b200ec16a80310dea4732018d0dd0062000437e91d5113a28648e387d90c0e1f3441180e30d66085426a907502ca119216ac2d508a6224c33e82e3026a0a0c20a87dc85ab016c36d884702f22efc16a894e807701e41848ad9177a224c05986db000207b47aa8f1308c2180401d80df005a17348f687cd0fda0c6c15982bf05823be47ab935d014e48ac23d403b80f20c24230803b0dea3d42184c309004e19a644987b117790b56334876905aa08aa56ccbbd01f64f840714ac380622b62423cbbd112602cc37e80e327c614dc99f403b9e261bf401d8f568f632514071476d977a224c0598a7b000207b449f80fb25d61cec5c0886d0cc207ac514853d0dfa0b8c5694309800207b407d92eb0e7621b433091850a7a211a03cc3090eda44343d8876d061201e49c591268edb0c243b68ac30f631ec453a4ac3a30e1ec44a9476d86121ec418480790eda09149c590d88edb4e2c8c2430980021db48868f23001614ac307938d20860c245614aff969e09341258f52930b261482c41c58dbe462a03cc00100f2071457f8b230e02211409e8fa1036e2c248214b2395fe071476e8b17959e05e257fc1c5221a3c8c57f800a838b07143d8876c88174cb455a41c580f21db40e2824508162ef2584c973033a2fd20e2c7b103892ab69f18452930b06dc7df476d8002091c18489850eda091a03ccaad00f22c243d88f2296132ab4886807915ff14ac57dc60f0aea2b769c690430002012c561c1b71f411db6184876d00012ab603c87b100020c243b68985849a092c7768f530c1e4e344c2476d9e723efc12791870c1e4e343b64079977a224c0598aad221a2b3c005804101be2b0c5de800b008201e453a4ac3a24e2ab65de8893016649ec12340798a6e2b0c37a8078848f002c12390b6901f016c40746838d063db40948eec952b32d4a1d4a8f91621e0c65f4a859bca1dfc6f34a038ed235524fac3290432175c97c45a78b4e4b5a4f6c1ed152d273e83b902e934337343bf8dca932b29b43bf8a6e930b06dc7804955836e410a4a2c5c31a4a35e249bc4351a2d237e5a381ed19461e1c65248dd98c2331ca1148cf890a31842e185d9134216dc34948c183da211e0f58a289087222c97592a4904b12dc83447d58c6624dc11e801b084e1b5a3c0c78123a21b7c8e947818dc61ba48ea47438f0e293a381d12722b20b348e744e9919e13a237dc4cb160512a679684a91ead1a66633878518d91a0e092812f1df119e611d82390baa004410e46519fbe3e841668fb08c4b437c80282d921a9187611c823b003643fa30dc7732822505a298d219282e1dda254c2cd1e45085e2548217225a0b248af44a9a2aa470416691228863165c55442d18afa4e12167c8eb0a62513a10bc2d505a24402044d28328461dda03ac2e30e85016615982df221a254c02f9490800301d48c4800101120164167821711b90b3e167875d00b201d4044918926e2288492b85c11e8645cc218807f230e1ba434144318ffe1e1c5cb42cf80b201d404491890bf637bc374918700ff099c8f14059800201d4044889300b221744499189118a288446e82cf0ff101663ae8001112619f403a90b7177a02248c48a7b0bf637bc374873b230e461431391e325d6482c44e85270486458c24984b72306404439489cf1e7200fc3ba87a300b20b8c03f88c5032619141c842178dd2085c8c34247848e3ce2167c62701df1ba48c3408980ea0004312808901de0b3c35f875d004e1c0c59e9373273a0b9402289f51f7d0b3e07780890c4a000416786b10eba288459e869926e50b3e077808900ea0004566875d061235f433e82cf0db20d6c313910d230e093c42342cf811203bc1848d7d00ea3efc167918486134e743ae40ef8112189403a8a7b0002224c5de90b7016603bc35d86c10d7e0b7c0418acd221a009c1248247230e3ce4975878081df224c5de80b300ea42dc0448625000223145108acd004e331c06f801100823ce412a8247230e34ac88640898c4a000421886fb0c4a01d48c48a7b0002022435e808327c2009c65a8b910236186c8089183104a2ab442182670e0203bc12c867881df2624075825906cd03ae0258cd481131bec31286db00ea462400088df004e1c0c0758fbf1afa19f40778701059e1b6430e8089198e029c07a4089a30e17d41218541092619244388823132a460c57d84a91e7202244f642cf800219f43ae86190c4a01d48c48a7b0d7214c42968309249617048c1843d09b22a143bf8bc281df000403a86f5230903ae013807514f6000402589890ca21f5438088c101ba44ec00d80af20220d9c16780eb01de18cc120918108322cc2460c52d01c51f56025875d0c32189c12e8b9d015e0d9a37dc6250002224c37d80c70eba1c7c4dd46fb80022c24312c07500021d7457e93e10c4a29ec35e808325521afc8c486c50c32186c8c184d919fa3efa362c89313122ef233cc98902720d9a18bc34b20b103d6092901080eb03d40c680750eba00042fd88dd14424dc49b188c50b82031c9b98b3d02ba1a62183cb450f0a2d32180cbbd027a09b203ac0f50eba1c4c00086a100ea4f8439d86bf0d7a1d842e083070602288425d88c486030c5c37d8b47108a0c045014307800201d43ae86bd0e761d842e086bf27c203d438986a1018e0c1c3ed8a94860f) (q (ReplayFast.packedGroup 6 0x19ac18e9009015e04e44e480df224a1354589415b8166237451c403b805e3c8c895910d0dda00040f6800f0486099c09a82d4805f083c5de800f04ca083c6be803b001e031c017845305c217043b080a90cfd00be107813f041e2ef4007815b005e00ec184800e81531704692402f844e083c6be86f9005e02a466380a68153083c5de800f04ca089c1078bbd0002003c121868301521a0c3158bbc805f083c6be82270df22bb4113820f177a00040078265005d0ac6527877f14a100be1218683005e02a644b80a8805f462479c91871f7e0ac42fa802f2496124c6fb42278602083e01d800f041e089c13282b9928a224a113c20f001e0994195820f801e083c08ec11d04d9083e01d800f041e099c449894508a6099c0b38387112602cc12181790e2a1edc9f184610bca19f419f8227062d083e0078267041e048401d800f1126031c1c6838702ce251444980b3057200040f6824302f21c548f880e508c20ee41d09185177e0b043fa8a18841f083c01d800f081203bc1844409801e099c300803a8773176430584008743224c33e8627003229ec1d0420f841e0944380840904ca003a128c26b001d083e01d800f041e0944380826d0a76031c1c6804b1a4605c4237430d816648ea128c00f041e29ec32b8653135a1212107c6db000207b40078243041e1c041368a3901c604843ed81392496018c158832104a21fbc3f5895b248e217c18643b7876e2b5a107c00f0076099c0138a7b112602cc06380df0b8200645ae415b84ce03ba095c5bd077202f436b403b807604ac0008def0e761d842d28bbd0eba18646be8a7b02b6071407782b90cfa189c293865d22c61c1c3ba82e3244e14343c381eb2805056e5de8def0e761d842e0800108ea081c0f6864d063504a60948812825700ec00086af0256056c09b813d0572083a0adc03b000237bc39d87610b8211d40f6800f02b603bc136831b040e19364008d6c82b704ac01d8def0e761d842e085c30eba3444357800f048621b4975920b023a056a18fc6af0e761d842e18a390b821d747a19265000211d406081ed0636369c0d387391ad90afe0318bfc82b729ec000889302b6071433e91630e0e1dd4171898882b7056c09c820f83da077c0f48c3528da2c2a0adc493024246147a891cd21b2470c02d82a30fa504ae01d8def0e76083a01dc03b177a003c132800f02561f6c090803b177a35f436d800104860c7c38086f90a76492c1588aed0153056c0f682bf11f20c8c01c87ef0fda1e943cb864d101e126c8e880a9203d19367a98b571df10afe34682a9019e474481091c7057e1f420adcfdb1fba3bb40ad8fd689131fcc3fa8eed14323f7a095c03b177a003c132803b063e003c24487010a5a020c6be86f9177a29ec000864d040e2bb409585fa8c9b2ef436d82431f7e00040bc80c90c570ac402980f68c0f07a44f24489801e00ec18f84888bf707b45298a6d0efe20043e38a6e8913090c00086db1afa1be40f6817915da28dc7b68fbf1fb63bb409582bf148111962328f38863f00ec180c00f0457099c5de41d780b608aa03cc0791e2500ee08e81d7001e00ec18087008077075c44989eb016629ec00786530cae237438a848910e61bf409c8893016605e4121846100760c7c808448981661d2433e8989050e17c4171875d0d5e4a1a18fc05b01ca00b45d7918a83af0c7c08e80a38df21c04007889304da02cc0208c5f192214b4041889314f61abc05182e303ae345a18fc00f04ce0c7a18bd173062e42da18fc893016623740714129863e04a4808446188c23ce21b3c49b0c9a128218dc5fb03da3762184c38d08e50b5e16b94908443292c0f689f680f307dc7a74031940e07b4535400f8062003c03c822101de0c6a110d38b04420ae6244918480c70ae41b34031801e00c437c8063000229ec03c83090d7e1d7451088c5008a4dca184c6f90d7a020c35081ed193e1d749f08b910e26230464e8ca1108a29ca031c0310df2003c03c80fb0eba009c229806310b2028a0c6cc6b0efe31b2051cbbd1126231402080b30e822b02031c2e3167900c6007806300623b743624031801e1bf425b8843001e1bf425b807901f6009c4128edd0061018e007807914f6018c31386f50d7e1b0407d8083004e233c76e8b3d269a2ef2031c00f0dfa12dc421800f0dfa12dc159807901f6009c35780a319d63192018d2eb0cc218ac9528027177a01045608063138225ba007c0790062003c18480ef831a03bc8c445579946236c20f8cfa88cb04bc7df42b1a3123ce48c3918302b717d424d80331bed003e018870108ca1a8403c8a7b000207b43ae8713001e2114013853b0a6a326c49f80fb193a327c5c885571941003e3ae80790002230400786690c322b749b9400f8976000403c8465118200c400793391401003e449800100f211944608031001e1c043ee831f08a624cc20980a6801f00043ae88c123123ce48c385f50cd2003c99c8a210ec62cf2007d48720b2016c0fc87dd26e6014c02582b123063efc0ad800e8c031ec4449446580621be43c0831b80f20c2600081ed19462a5446d42d5a21a44ac5678ac3212100c60188afb162d00c603c8031044207143138934838b2e840e291888443478c46d4215911603ea018c21b00f200c4013876c80772ef436d86fd02720882018c0790612) (ReplayFast.packedGroup 6 0x423782cd1bde04e409b85c7124e1cec445826d11764e8c2be858f0b164e6425e84f9009a289c3af8391065a1272237c43f08de4f444698b550002222c4be8ce08573000403182f3057111be21f8b5502f2118409c815288c3018c1798a44887f0b440008b55086713d416944098e8629321b2c41f05e10cae3c3877f260d0c5e69c8b5485f7391406342178a4a033454240e78b06085c2d285b701cd085e34f86750b0505f623b920901c501ae18b8b5500d60bec0be831f00c604e4381417d85f60c5c0be844105e2107c18e406b96aa0c5c0be800106ca0cac18f8063042e098c18f840908424e1c08d806b09d64422204c77d0616236a1dcce751d5e0a2c01b436596aa0c5c0be832b02f20d9465a836500021c2c1dc8063015e4d7497f43b9925e0e86670888a86cb06343ee82fd04c50cae0be831705e206161598157083e1f740c281e328650c7e634878718d50c765478556862f0bec123800b2716096a186cadb03d22dca184d38b19c90c0e58d8b18860314943c1878714fd0bee0be82d980021a6c01382d181c62d520bec17d11be05f43ce8246859b018c1798bfa84a3018c5fd417d82fa0f8c16688d300021a4434b81c584a2071449e42bb857605e2166c0010d361a4434b80e1288e094215dc9a905f628a2128c0fb18ae08520bec001048e1bdc290825102fa018c52282b9911633844bc878b12fd098e886913b059a462a128c2f304a20f8c131828982720b4a131c25107c6097669c800084b7461421f9126848f29d48868953230d002e123800b2219094600082f302fb1a6c0bc9313015e05f409b8c5e82fb091c0be9090838b1e2c4a040a980ca066c1c481a1273501be16d8a9e801f0fa46c38254800301bc0078259001e02a43ae806f00024dcc0088013047a08e42ee837906e61ab41444001801e000470680a980de1d740078d7d04b24e72037c00100de003c44980a9038a096c16f8a008153224c000800f0152094406383870e76097450088930e7609742e38bbd01664db43b987770f2218d42108241003a06d41b6425d85be107c3bb425195120ae2054c893000201bc007825b04ba094406385c10152335a12ec8db01de083c22982db111d03be3168934800301bc007800101de098c12e879c84c7003c00081c501de01bc449825b04c2098a000c001001e0964000806f0eba0aec39d87610b46003c2e3939d1afa098c01d868f27460b6c16842d583be30d2000cbbd11260aec0378001001e1abc40b81ed0e762b1c01d868f27460b6c31a824100d2077c0e78c34857701bc6f742b984c64db43bc871884c70b7c3ea425b8c660b7c3fc425585761eba128c23304020b7441780c70b821d743b0871f253508ae32388db0a4a0c0c3d7409980ca0264956420f899242dc79c8255230d01be115820f00de003c128825911260b7c13087010a6a28041ad422b801e08ac12c8251801e083c037833308a508ae007820f0c6601bc5de889305be330c462822b0e02094406383870a96090488484e509e6215a128c2df0c6608f43ea91090a5a0d6a115c6f504c20b7c69a87d522121bec1ad420f801e1be4037820f0df208ac007825d1e6e35f2115c6f900de003c449820f86ca114a051c2d9230101be107806f0d7e003c44082b880df028c0378701001e083c128853506b608aa128c06f0e02003c10782b904c62d44051800103da0b5412d830d04a10b56007820f102e2ef215cc00f0456028a131c0a3041e003c16f822b84b2224a051c00f041e028c35f87d51679028e007820f110a01bc3808633000207b40518d7d05be0d6c69d853504a1028e0378701001e083c31980a305be0d6c11e852d0a6a4422051c893009615d4449406f80de0984007406f841e1bd400081ed001e22140378d7d05be098c3ea814104a101be007820f110a080411586bf1a6a3c7c3ea806f0866224c30789650a9e028c431422b841e1bd40078633040208ac16f835b1a6a2c0c00f85a512d108ae79b8892844f20448c2420f801e1be437e862d041e35f45de825d0c1e08ac40e800f1afa2ef412e9455000207b411382518d062652113c25d096e01149b4420f801e1be413086f925d61bf4107853d157a003a107c00f0df209841078227001e1be4975822ba8aa20bc316820123ee2e049d182db1e3d083e00786f904c2089c007800103da1be437e945515e2083a113c6f9001e224c12e8f36841f04a44ca415b8faa1fe208ec2d91405034e31980d325d1037e2ea85d7113608f2051c7fb115502661c48d0c807f1cbc24f403b914237ba017c011225d003e007803b177a0994017800f013200ec1159129225644347d082a90dda00040f682431e4604c406383230fde4904a0491250eba15944aa403b801e00ec132802f01461d7489591290bea00ec04c910d0dda00040f6800f0486224c84882b9159e02cc62f8121012e173430b803e8147094401dc00f0076047204cc00f01be02641328bbc8133037c017912b221a1bb400081ed001e028c6f7873b0eba1d842e185c108ea34448929127147604f404c84728147037c007815b0e0204f413280a282b7094406f403f807e449206fc02f2256443406f88c71f41037e007803b04da00bc895910d0dda037c18f8dee81bf003c01d826d009600bc89591290bea3c8c88686ed04861c040ad91010522)))) (q (q (ReplayFast.packedGroup 6 0x2c0c2936d17d6107c14141858016249c2e380070002061410b88a114be170c39d8319085651d20c2c00b0002001c45082d70172061216bc00b0002001c2078243105e19dc101888b0e521cb462b8179241222ec97586110ade0b5c4c3440f842e1e7412388de85af0b5c39a81dc842f0004003821700150f0e37b8142859b34a49419380842f080c1d088a1004a116c1e1818585c234a2075c0931155002e00080070cee061420780eb00021d9400540eb8002001c0c28677081e002c0758001253e20ec18082650d05002e0c28001000e19dc0bc800b081e031c2e08c1d0a960e3433b846519260c6417b8411042e0b3218cc67706324b92005c00b048e105a232d105229e0bda20bc0eb192d103e05c8aac85af261c03985f30c2207742078307221a462c808805f05ad0c1e15085ce84c7103c0ee41859bde03ae000800b0db6061413181210dfe14ec01380eb04ca0004003800b0db6061413181210dfe14ec01380eb048628e426440eb8c2a05e4827821d008a0414075830684c7002c0c2841709ca06140038001082e0994131446393421e144884263865a1a6c9fd846504c6124a20bc001253e0616000869b0309030e00d80c281eb04cc07a440f9f7e3e842468f6c859b059c1c3845327c6004c010833f02e20d4a0c2c00b030a1bfc0008179000e19dc20780c7071a4c642a585c119260b342e0854b0cee0a1ca3a874d156d103e136824702f21b6c1b28121027a04ec4c38afd086607b47df8fa109be3db21b2c32d061307ac57e42cd8e823b0c0d941858002002c1668027000e4c640bc82470fba061456680c91f7e1fcc761818c830b0004003867717d6061414142cd8016096e12380fa81d707b40758c9c801700040058267253d091694f80008017002c135825b0002182400386770d3e170c005824526320b3405f83090cc5049e093901c84b7002c135825a8617103c20b8282859b19dc556425b80021a6c122800b000e00040bc8027269a1bdc12d82c1959a1f740648fd8848b002c13580011bde05e434d800b000e03ec2b784331f7e3e841228f8e842f1d34a3a41d78a5214fa0bbce751d5e0a84713400b800218240bb821705820b340058c97018e152c16085c10002001c33b81790d3e324c271830b03ad0c663a081b28617114c590813e83af000400381d706010b36134814706010b060009319000d085e0bb80010c12001c33b82030dee148410b865305730c642f84269a30a21e47a842638266119210bc001001605dc00380270fba075e2298677229e4f8c05c868282ef00046f786f7001603ec3298177028e0f140008def0d36001c10189c5252e30740eb8afd0922059483941d7983a01520bbc0011bde1a6c071848480e7118c039410595fe098c88640eb819e122203fc04524c20002035d1630a1626f2003c06b000e01140008615162101ce8c586e3230d001e035800100fe001c3b3810504c6118c039812101d6110441d8269061503ae039807f000e1d9c082846304c605dc0358001059a20ec15c82c111161d9c000806b0c2a07fc5fd81090106315c0eb817880e7001c035807301d6031c445857d1ad103ae003807306ca01fc3b3810504c605dc0358001209e0b0418f407380fe001c3b3810508c6098c0bb806b059a03ac01882b9042e04c42548f2d00e63d4a082d10d2276462c79c918715fe1b8c354400780fe05dc03580011bde11040038121020a098c41d82690616118e37386ef23a50c2e13184770911098e57f84f2820b11bc6f7910d04c62bfc6ad8c97020a0e344c9400782ee37bc03f800100d618540ff83010616090c063883b183a10fc23282170dce001c34a8d6901ee15ec2be8d8c80ff05dc035807f08c509a613486e722be0a3c7ef446382ee01ac2318267192d118e000806b02ee118c6cd82430cc611860a3853904ed0b061608178842f1a2c7ef40079bde110418085430a1211840988217000d118e035826702ee000403591e30617413c1808def0882118c45888db063a31ac185826288c70c04231846489e714ac791407381560a3c03944eb996a1c2c1d044778646001c3f7895b08ee44b48af91d3056a217a23bcaf91c3909a616083210fde256c708828f1c7d05de23b826902ee01ac272c001018e1a4407b8d69003215ec2be8639160911de134826700d511867ef8fa11f623bb43378ae0887f29f48c24269897601aa0bbc00100d607fc134817711a60e820ebc28f0cce44048af81d71e590ae67ef8fa11f621aa47764177800201ac13482b908ee07fc445817919c20b0404181770226229a15cc269105e0ae2134c06b0002118421f8121093a090c25e84c904d204ec37f42c184c6194414782c0899305e436d8afd086607b4244cfbf09123e8225ec69b0096064224ec00102f21854827821d01f601142198fbf1f42092c776443f80d610fc132800100d6118423b8179138a18540ff820709ee2bf421985fb130a124e09a8eec890b05e457e843303da3efc7768879132911de0258da0887f000482780fb02f22bf421981ed1f7e0c3c4ca443395fa1a6c0f680cf13410cb64ca82d983da2bf2035cb55000210cc035832d16aa0b64063888b0b824d542be892d01c90b6621f8b5505b20a24237c06305e6356a16cc2d906590b0688082c122bd10068f8871508010cb621f8b5500d6) (ReplayFast.packedGroup 6 0x10045aa831f15da050a200c31f00b2002c5fd8001000e1004576841f94624612200c141011a4bf218fc059030a1cec2e38001000e19c418f86d30c4e100413190eb04d910060c2873b000e00043388059063e1b4c31787750bbe002c5fd85c707c6018c3df85c309c61d7c98580f706da072c88f43e38e7619c452f85c3050a1d7c0098d62863f01640058bfb030a000400386c90a5e146429980632742297c136809300162fec0318185139a0e42171c5eb00d5098e5aa85c302f205dc0d940598016061400380010d9a1b2c02c812b04c6150c200812705da0fea131c6cb0d9a19c434e826307f620d41018b5484c70bb4171868316b62d52095c0310f0e500a02cc007030a1b3436580010ce204ac13183fb16aa080c172883525d618440bc841700b1098e17681428257001c0c286cb0d9a0004338812b16aa080c17188350d3a43ac45d412b800e061436686cb00020fec1768764801704ac131800b083e061400080070ce233440bc83e3063e054a20dcd2303690c7e3388cd10d3a32d4827831e87c70614131800102f2001c3388cd1196a04ac005841f02a61a74827923d043a201c022911f028104ae00581850002001c3388cd102f2054c005841f030a32d40958263000e00043388cd10d3a20ec18fc3e30236147424e412b800205e40038671030a33440058153001604ac000426380160004003826312a2105c18f8185196a12a41238cdf14590f8e031812708110c7e005841f030a001c000826312a2105c1f1824719f60c7c65d8421082a106c5f28c950ffe123407487c518ed1236031910502850f8e0008615209e3aac0a34263816e001c0c2841f0016105c24680c70a960e3413685c700021cec65a8a210b8215845aa89c700c60c32095c83b04c502de0008793000d002e20f81850002001c05b812b0016114c27a84930ce210847048497048e33441f144978c2a334410e8063008a041418f400b825602dc0008007030a107c24985430d9212a4123800b08423192246ca81000104ae05b8001000e061420f8671091a13d427884e3025633445aa412b818e152c13285c70e7632d4028812b1c1204a40318408891b02dc0008007030a107c24986710a86151c28980c70b26295413684ad0a96171c39d80510b820db409585691e922d5205bc001000e061420f84930ce2123429784f50da618bc3e580b7092e091c14183e2892f12ec05bc185000e0004338841f091a14bc369862f0f96138c27884f50b8e031c2a584530ede15842de8b550842099409f80b72772047a246c001000e107c3df8001000e061420f84930b8e1b2428c85170a66128c25482470016123418f8771082a018c88286d70036004c564813f014225cc0cd81a10b22152c3f484968953000454080068947171c540826d027a031c2298b550a961dbc20a85c10ac1124e2e386710c4e17449d086d3096e1464299873b144204a406384090a9617042b08062891b080c031892e883f2a240c2440196aa0b9409343fb8ce207fc30a883487cb0b9409b8b54860f07cc0f784a2830b0c1c0c28001000e19c46f7840107f61f5c1f286d50da2147c28e85e10bc618bc20f848d018e17049cf8492893b225c27f92e28927031c2a58b5510ae029a246c001060e06146f7840107f6001c3eb83e50daa147c33886d10bc2178c317841f17ba0c04134826515da2d5220fc41f026e122641d826c883f02bc1c680c71076152c1368061008202742c984e887f710040c28def07f6001a200c307083e09940c28def060e001c00080c70a96170420087d71ab60c640314401830a37bc003840110ba2d52242d1630be242644e94401830a37bc1838007000205e420084f508a60b8c0a94401818e30740b3838d070e4b8c3088400883f061418380070002107c136883b0d0611de09f8300883f19c41f286270d9e4e84094855d0601105e8c286ef23950c1e0c280070002254464b82c1848e2524082426384ca051a0fbd0db03ee4712093cfd9024e46120c2c001083e2d6c0c24059930e4c4c123826303ba0c1c39a85f700b240420c2c001000e05e420b817719264c4c3788247030a1a5c16089bb018e170418c42c1804e000437982c102f1030e02080dd01862f8c40c446f871a10040b344658d3610fe01380e2883f107c00080070de61bc40c2883b087e18540ff81050ce21a6c0138465018e47cc60e80110026283c14282b100c60064432811888cb009c3ee441f800e0004378826d020a06143798027082e09a43ee4417830a009c12e4185830a00040038aed082e2d6c20f4459819a4d2a20fcb55015e04dc02092fe882f00040038185082e000425e86f3087e051c19644178de20414207c26d01f50b5e231845f092106160c2849d04ca061400080070de60514000832d1a7210fa0c2c001000e1bcc10b818484c7091c131898683130624455425b8516455a10bc45908b6148a0c2c00102f2001c37882470db6061410b9105192605dc4c3840f0631085e0318a44830b000434d8697000e1bc40c286f30ce21b0435d8217040626dc507854f0d2e080c94d81790d3609b412386db04b60234043856f1926261c16b840f8ea610cc13142d7840651d4004924284b7118c0bc832d269a03347ec4217800e000437982d2830b001c00086f104b5002e67d85d1048d001e00380010cee)) (q (ReplayFast.packedGroup 6 0x464b8d5b04aa072c0778086839719dc30a81fa810f01cc1078d0d06f21894043901104a6407a0adc0071c1a056a0c0c2531f1d05de8c290d904a6472a0adc00b00022d5430a81279d5604fa08dc30b0c39029e0058007000218cc05386f3028234ec16f894916a9029e003800b023600043388b550c2a029c0ad81270c661b4c69d93f082b7046c5408b54824f03d46f7411b8c660b7c0ad40a7800e002c000867108a60166319835905d2497a005c059014e001c13086ff0a7a14ec000800b1576049c41982010d2e0e8408d91050cca08cc16d855b255e30740bb8180830b07b44f94181a392406c8c191bd089e1da4611411b8002001c10080591066029c1d082610dfe14f429d800b1576049c0bc825904aa046c5228233252e30740bbc2d90209049e0138058823b1bdc0a2411ba1ae096c8c1410585ae040e6e2877f1b85029e02c800700021bcc0534079a46e490403c81f7132e435c03ac033133d016602c8075000e000439d888b11424e8c31a8103020a0b6c3d0826100e60c6c3c58cca820b2fec1208255003634a2081c001000e016403a936d26c60e34972825504c201cc18640f58c6608043668b5280eb001c000805901ea097c03a9105027d01d6003825f04b20004338863300b201d407a86d30e7608045aa810502061dd439787290482482473c4103800e080400086710c6604145aa837913b200740818e78820b176c17140f58e76001c31980010ce2080436682df05d220d41fd87750c264bac34e857d0b1605e412f84c10a7e054a03ac0070c660004338805904024d8c02892570da61dc44ec801f018e30742e086c30c224cda02cc001000e016447480750016441412a8d5a810f021c8c5811d2301021e16382c3238101d610086710c66146c63e85f080b337bc03a805902f2000404386770d2a19d433982f5083a104405b8e9d0772054c09e80c70b820db49e9859e816f09640034087800e01d411780011076021c053c25f0289021e27a869f26661844237407582f2001c00080750cee018a03ac059105e001c11982010002097c0638141183a17042429209278a1844235857b03ad018e12c931280b3001c17484531bdd002e003825f027d001e000800b000e016469c40078002001c005806316aa061435f85c70ce205e414182cd136a05dc3a380bd016e16f2031c0010c2a018c022821d04ca018e0058001000e1bcc3788269020a018c1368b5515da0614003800b0d7e016451186bd14560004338893908f2334415d932f1419018e000800700161bcc0c286bf03fe19c44d9861518ae016435e806310fa09a45c0811b0842107c110406380021854003800b0de20414379826900b2061435f867100ea288c0fd806280eb0614003800b03fe000430a89650a9e1adc37989b323ee09a402c86bf0b8e19c403a822100c602dc0d94075800e000400581ff030a1bcc4d98b91018d01660c2800700161afc00086f1010e01d402c904f220a04dc12380630302009c2278c6680b301d40c2800700161af435f805900c203d40538b5481eb01d4043807e816f1afc10186f313661a5c3a98b8125763bea03ac087030a001c00586bf00021bcc03a904f220a0b4a043c185000e002c35f80010de6021c88282d30002001c005808704ca1bc42444087830a001c00586bd0d7e00043788059016e09b45aa8087014f029c05c87c3023d02de1328075801600046f0800680b3002c00080070de6050a018c127096e1a0a005c031001600043ce82c111bd00c60c2800b0002001c01880590c4e1b24365910517f6018c2448067826e513a02cc0590062000441d8075220a019c20b826d123e03d2033c0b70b8600c40c285c70e7600040bc80070ce2002c41d8075220a0ee405a821f0da6094413193a117f604ac4d4910d22760b248c0877100ce072c21892a284c713e408388ab2742165c4a542518002001c33886d324364e8203ac001006220ec128826d123e00c400080070016061441d825104da02dc34e807505de10d4075893684a300c405b8001030a1cec00384f900b209441768775274215f42c588c884a302dc2e18031030a171c39d800102f2001c41d869d00ea0ee405a821f05de10ac21a841b000201643d993a080eb1b34041820300e903d600582be816f02dc018800b00b22fec0009105083d02de07a8001006220ec05b826d158a00c4136934d0016061449b82ee81eb000400580311076016407a80b7082e09b409b848d17f903d60908001000e00c441d8059048602dc20b826d07ca461489391cb203a113c26f4059800200c427a800b030a001c02c8543269e1b34882825080b300040038671006213d452a813d0f2609b2018c03116aa001c57680f5063e002c093812a806303d418f8059030a002c00080070ce207fc30a826301061b4c62b8627082e00c443e841f17f900c6093803084c7000430a80f5000e098c265849c84c7000407a80590016297c20f8bfa81eb0c7c02c81850e76002c2e38001000e19c41f18263269e04ac341865501ea1d7c30892e281eb04ac3a980f51f7e481c3e443e3863e01640c2873b0016171c00080070ce207fc30a92e30b86138c200808318ae1dd41f18bfb0256018c4d4811b1d5e072c2de4401830a1cec003800125c6170c3af800b0b8e19c436485190fd206cc128431f800e) (q (ReplayFast.packedGroup 6 0x1a94085403f88563372018c37b0721002e3f88f3c800f442c6a34001800e002c0188059000201940348d35110a00fc37f813b134a0b3c5aa403f800e00c40058885000200fc0318dee80cb2b44434400180b2001c0058031110a000416e82e700c601cc5aa8041015e04dc97f803a80b3001c018800b00f221a431a80691a6a0194442800100b2413c03f4059800e00c4005888500f200fc43485d500d234d40328001010e1f9c4c8938d01f629147928afd00b22612043c7e716a901e6003800b0062221404387e3000201e482782e705ba019407d803b041e1bdc1694087800200c403c904f000e002c032888500d24f1c721863500ff083c10a4079800e002c16e8b5500e700c41224065800e002c01880639492114a02cc257013d00c6003825f000e002c00080b7006201643f3831680b3002c05b8001000e1f9c1448b54806300c4003800b00d2018c032938700b237bc39d87e500fd01660038031001601a40318065270e0e341308001196a0164039847280cb01946f78031000e002c034873b00f201fe13c831280f31cbc9e640658016018c09c81210062000488280b70486001c034844104c20e1c06384170482154c31b88bf02a601e43f783232309018e0058001016e2d543f3800680b319c42e540318062001c00582e705d60b7400080590076098412c86ff16aa13d41684059800e006c0054031800e002c17382eb05ba006c130825916aa04e437f803a80370b9c229400b800e00c4032801b0016080400080591a7634d42f08633007e01fc34d817900c634ec2ea8eab1a1a019404c8b55103e0e2404d407f80e6325c1158d5b0396021a031c11d08c6291412a910508b10166003825f0063016400080310d221a6c34b801b0016001c03f8063209e03848848d35047a083c31981c480c701fc02c800102f2006c00580070d06018c01f832c80ff016400080310d36006c005800700fe441482791091a6a08f411c820f0c66495c12a818c80ff0164000803102f21a4400d800b000e1a0c031803f0fba0ac417c82552022462c08d80a280c7034c94f931280b300c4005825d0062002c003820100021a0c02c832d02ee1a0c0058059065a05e400d80071102018a02cc683000200c40bc801b0016001c100805909d60ac412a92e51a5226d43a080bd04b2031c037cc9306d901660008031000e080431986f3042e0bea018c0010016006c02c800701de01bc341807f0062361c64b925711bd01be095830124ae127a02cc059001601fc0378129025501fe00d8001220a002c12a80a7081101be00d800100b2002c00386710c661b4c368925700a2276488484f50df5016600d800b00021a0c204812b0602288402c92e504a90166003800b0d0604ac180925714420144037825916a9006e00d800101ce01fc827800704020164093820f001634e407a412781f6060446f407f8002001c100800b00b201fc34180e701ea1a6c0c0817901f6118c18780cd1f7d03d60008def129203d203fc32d030204aa02cc0e70036002c003800100b2049c032807f255a075c37f84f501c501fe003812701ce01fa093c01b0002039c093904f041e002c9b181290fb9049e073801b00161a0c00093630fba4a7c10740598882039c00d800b000e00049b1831d060200c40328127209e4ab402c80a915be3aba0ebc3891d1d049e00380010036039c2209363063a002c180803100ff01fc0eb40e7800e097c003800b040200040738127030204a419641818d7e05de41783a0824f1a4434d86970466080409380e10571049e119820104b2031c5aa8c1d05be20bc94b40e7801600040938def0256089c34184f50a861b34073412780164d8c094830080b33b3475882531ced00c6341904f041d006e005800704020004316860900b2049c37886f7105e006c330811d0062089c82783351bf612e425382f507020e0c94b81790a9e3a742c8401b824e000402c800700161a6c00d91092636390a00dd31b0c121a447218011003608741f68b54824f016400087ab000d04761d0832c814f089c27a80e680b30984003400b8002002c053904f000e080402c8833024e0474882825502ee1bfc09e820f0742009c34c417780160474003805900021bdc3168176823b049c02c88330002002c053904f000e080408e86ff027a083c1d0815a823b049c02c88330002029c0038181023a0cd423e41818dee37ec0a2412780b2000400580070c661bcc09381779a7605120adc02701f5049e00382df00b20004379800b014e413c16940598016001c0bb815b007e05dc000800b014e413c00386710c6634ec093820f11be016467d41778002002c053904f02b603d62e3800726c61cec56380f5124e1f8c44588df0f3a15f41078065273503d639d9363000e000433882e901ea1dd497588df0e5e3a44107415b8002002c053904f000e03bc64b820f027a05da093c6330ba1029e0ad80a7105e001c10080010742056c05381fb0dfe14f40bc81f70016001c0008127130e03ec107806512e62bf421981811309049e0ad80010d2e002c093421f835e22aa0fdc15b078600020fbc02702b5075e7068b5482b7029c005800703ae056c01fc03f1115075e053800b000e056c45087e305b62d5410c888b002218d411f415b9bde029c005800702b6075c3bc886e83af056c053800b000e) (ReplayFast.packedGroup 6 0x76c08341e783ce0c0a186c30103b7076c07f430780ba242a182c007170d0bee573843c85f3165491e8c5d26e65252174c00713f50b9e0038a8a85c7023c54d42df800e282216cc08f152d0b5e50f808f14150b4e0ef8a0685a33ad47598802859b32d408341bf8efe06fa161c3ff07f22c9a158c28916ce0ff45cc41ef83de2a62144c28907ea100c5d3428996d20fe45bb4279952e1e0c54d41bb8376041a0fdc6ab03f5099662b92d08417176419f40d381a607ee50481e3166d075e1c4811b8f6a046a0eac1d518422c7a0eaccdb1505055e0f58a1a820f041c5e98783179d041e3c3861e820b266c63c8d810c8235d207fc1052602314206bc0a5000101760f580d700ba077c00380fe81af009c02e81df1442001c08280d7189d04163bf8783189903fe50e877f1442287a06bc7871442314202ec05d01ae077c00380271429035e0ef805d087a001c0138a11143a27a40f48a130712277202ec00700ba077c6148787185502961ec817880bb029439d889f087a001c02e87ff03be304c4f48c4c80bb029421e81df0f0e1cec44f8007182a01740b29363181205e406b827105fe4124793913881d3001c09d878706d502de0ef8c28814b077c0528007189e1dfc62640a583be1e1c3c18c51000f07ac0528007020e023c05b81ed0416055c0418867020902960f580ff000e041c04780b703da082c07481d50d7a0292074c20b016e219c0f680b7011e001c10581d701fe375c6b88a6f03f649e438b8a69084a212432780e91b2620fc44a89590c764bc46e68f35236a11fc1328dc48417041c04781ed058635820ebc8671bb9055e0c1924903a904164e1820a81ff044405b81832492041c04781ed1b4e041c04781ed03ad001e0f680b7011e041c3b3877f000e07ac6d4832d138a26fc07f400783d61dfc3b380b7020e023c0f68279000e165c08284d5163a0cb421287fd098904163bf8767011e07b458e832d1b96109434d8156800f02dc04781070ece09e43bf81ed0512135419681031baa041453487fd105603a400381fb0a1e367c310884085130a2404781ed016e041c3b382790e821dfc07e832d0206372c53487fd105649d4074800703f61c4c1e2848102ca4b6c28842898efe1d9c04781ed163909e60f68056841729bc07fc1af0306381c21280ff23f6279a0eacdab105629ba083c08f020d06e604189b312ae20ba0abc7db071d04460478dee820f0e5c1f083cf0001023e65a8289016e48ac0c181eb011e09e4083811107a60c94000838d08a21f7495c86a502f208242d482d1067642d486482f907f20ac445988b514fe01644f482cc8223298c3bf8a64820f296c3bf8a5c811f009c0474059883a0162047c1eb060202dc1c68289011e02dc0ab809502222894915819d0342041c48689d50efe27420abc0b7051204440ad817903724ae435281570b5216d416941b988a200040bdc3d92605055e95c820b05a22182047c0b7071a02dc0888a25051248ac0ab80951a0e06740d0817b020e2434228833b011e0b1c10e81792842056a0abc0b702220a243c182d702ae114400084bb02b6060c2e483050372067c0ea88610cc615cc49a8629261a121c4b5896f07761d7a0dcd2950cc6218419981b920ca1b8c83042d7a45604440c18c0f25721a9410585a90b6a0b4419d82d310c224ac6368c7b19164c9c64c42d38306172433192950b2e198c2b9930d0c1a1ccc91184a5028d0b462dd85a926290b3e36e919c859b4d7c21e41d58b920fa43219384820f060c2e481ab1596073c19e81070bbe1c34128417b8116044451281830b924ae40ea88b90b6a041c2f185ed0e6605ea144c389016f07b405b828901e90b1e3ff87830f0e368a10ec21d0f061e1c6de42bb86da057215cc0f1057109e652c877f14ad02de15d80b703d209e40f682be858707b41de83e105830f640004279804e09e215fcb0d0efe2c3a144c289057e32d4013818c857f07a415d81eb11f50aee013828885730f54000411d883a4d0c08e8ad4801f1c640074289996a09e60f4830281cf50c4073415b82b6325a054c38d015109be058841a847b0aa411e426985be2202132c5970985098e2d5894c80ff10f403f425f8b12161212ec4f91575096e9bf8a9c81af288406b4255883a1c9a114c021045109462a88736848f093c6fb42458e9615c211eca05137108ce2f58336845f25c44a3422b95e6305a0e6c24f0399089e9888d3684434c4c9c08a86843b36ec3bf8db8842f1d5434b869104dd07ee6e8877f1b9d07de0ef8c350f0e30da0ebc7871b51072e4d88bb0838b2ce40f68c3882ef05dc0f581e913c506fe0df81df03c6282a0dfcb3903d6287a04cc2a9013106360c681e903de282a0c6ca9b03d627ba0c0c9ed161505de5b18a8c827704ec6c58b348277077c51a412da7ce306a094d063232e15548d34127a7d6247208ec5a90afe21aa08dd10f03de07a44f8410b82360784085411b951a077c553410b83d22ca207ac3070c0e27fa077cbb303ca2cda073c939181e163c30d40d383be2fc205bc73b0fca0e42053c45f090212ca051c9390a61027e2158b7e8137213c429883d0f8213742ce81be81330abc85c40879c420a54736407f986607b45994079942e07b44f84073985e07b4596406580ca51a477b4065826a04b40998ee080c73afc4bd8e3680b3))))) (q (q (q (ReplayFast.packedGroup 6 0x11440b981f5040a067c0cc819d018e0e249cd88f0814305e4011845100a2088c1218209014210f41128389044e40e481586ed150a041c05b87fe844f05940834225811e2332050c5c11eb215ac3ad83930b2616ec39f94231de202841ee80b9027e046a111c45100a2088c2e08f590ad61d6c2bf94231052069a111c451040b031c67d42018abe056c63241a7863e041a011c45100a2041c047802302f203c43aa875907be1a14067805d000e08040ef8c19034e07a4552856b292a056422e84e1119508060ef875500ba1144028817901e208040ac815f0ad60c0a100c3df0eaa008c3ac805d04021144028800702f2033c0788685040a069c0f4878311962acc3de9495107a4e92102c3df0eaa008c100845100a2001c3c18c2c840305e40788451016f001c02e817900a202dc0f4820103be05642b58aae816f001c05b4201800e069c46581df0f72202c62740238046080400381df188108063c1816b000e077c622402382f203c41ef933317822e7c047833d171e0c9401193630f062f12011cb9f02f24b945b682ff004507be53880c91545049e87e82a91f3904269a08fb481af089c99490c4802f005c06b8109000e23ca084c017024e035e3c581ed1205008e1389138802f035c0bc820303fe005c011820508a201440f78831115e125406e84651ab6080c100810883df035c228805107be05e407881ef064a023c4d3877f134507be4d7877f135506e6078817881af07bc0bc822308a607bc0dc80d711de1054484878311fd06e60bc820303fe005c01180270371088e1e880008213309408482ee83df239c003891283734c4c97f829a80db0a0c01a8c0f0bba01b412041159706001c60981df170503860f68007281d020e04181ed281d020e0f78b24801f009c0078a21260501ae94f8219009635f2012c23910de19e40348e79053613d40a2401f812a024c68381050cc6263a007c00f0b2a009400f838d02f203c46b48e9d0a96023c9c2822b04460ae4035400f804a007c047802702f203c402e8b8316f22d945bd838d04e22cfc46a800f170a3c7c33c863f131501ae45e8b6480531d04a0b4025803e0e344fa802702f203c40128029150e333c09f4029811e18744fa900d016648ac14285d70bba197c4308bd8804b00640bc80f1003e080c1c689f5136a009c04a80850cc604144c38337016644142b78741050a3b4c2e183332729007e9b180272605006600c8907000e459a00cc3070bce17ac2f785e10bb6458c00c806b0efe170419889d680330c1c04185c50bd615342f785db0b8200644e2873b12ca1b840dc870b2506089200cc9ad060e17040418019004a176c0bc802701c2007c08a86c10de625b42a2802923e6088208ac027060e20bc1c0866d07be3b0c08a4381935a009c07081790032176c01491f3070500a618385c10106171422b801908b615343aa92c1292a504c2b6401f935a009c07083070b8200640148025003e34948728380860f0e8c18383b9077a07b41cb43bd920e1e2c47a43b9996a0ee2183c9c5060e0ef43bf8906877b01744e243b9a6c61c2a1d1c5e70bd617bc2f085db22c601ac02e8900872f001c7334383804a08821c0c1790032176c8f98296864742d4862834f20550c4e226800080d7179c2f585ef0bc2176c03542f9862604fa168c81b0c9108561c088fc83df07945be41bf87b20f441eb8b9a835330dc0ef8bb2830f0364267850281d316542a581870e6217041c4838b05f203a498688150b2218c40d4856b033a218410a41a9830e152c2ca873101d21644318930d071206a43aa888b03dd03a62e0838b05f20e240d485e30bc2177c2ee81bf0b2a17242e380e90eaa0b44191862701f637bc1f992a7033a49349e88d16864734cc1c142d18b8e18cc31681ef8df237ba074c5c107160be41c4856b033a03a41c141a9881a1cc40c385950a960e241c581a9102a08dc316837906e616b42d783c107ce39ec1688ec51db2094c49541a987160e2420685950b8207bc19181a9072e0fcc699819d096215a21cbc389071607bc1c1c5c701f506a62e3840d01f617041f98d3303521a6c33143239da63cbc1de41ef881a07bc5de81ef081a170419187411af236fa191c1ef037e0e2c2a58595030e4c343988591091e10342f185e10bba170405a83a3005606c40b682870ad20a6c27788d7125507be0df83890716152c2ca818725664c343988591091e0c8c2f185e10b821d340f7825d016a499c2b441ef837e0e241c5854b0b2a061c959930d0e62164424783230e9a10342e0838303de06a44874383881a178c2f085950b82152c34d83830ad2139c0049475262651f49478b610f122d7a1c1c19d10c2237a191c40d0baa17042b5949502da0674443886112560c8c34d88de8647178c2f08a870ace0c8a167d199059e466a1c0c6e523cd0dee37386ed23d10d662e38dee83df16542a58187124626dc39885e30bc24acc2c885bd249a123c05e9266837f17040c3935e81d324c46c4408f8712023a069c1bf01a5023e92b80e924ae009c08d808f031b06343bf81ef05bd03a60748106866f263c8068986866b225c29d93bb0e02195c67e43338a9616fc06d93ae86472a1c3d6829a856341ec2cd428985620a245c4431f86060c760ec80fe85870b0c5cc83f716710c5e2df94948627042444141db8602) (ReplayFast.packedGroup 6 0x261c68027001250e40048027000e077c5f2878717cd0026013800900461144007875500a2006c00f856b062e06742768146803f0174083401b820e13e418b805c801f0024013800f08a2008c12183df00a2170c00d923d0b4e4c5200dc45102f20a5c0518270801f006400b800908a2009c01180db1172114402882708013009c12180090cc6025400780ad08c1003e00d82430012086c0bc8a87004e09d467784528013006c1218009063e110a004c0190036005c013824302f2007c05980091da6009404a8ab50aa202a403581050412003c4a9909080d701ac86d83eb230d009600f800902f2083c012806b80d60a7c15691a080d743d415390be804b007c00d88610712090c4d28145065e083c059802702f2003c2cb853925861302007c243020a0f64007401f8036009c1218179130e007c43089a5027d007e1218095033a0414104800f07b2273a007c2430c7a2f3c3208bb88013006400d80170712009c33280b3003e02140458ab50012154415d83bf0672003c6998228801f025412e81a1033a0e24121817902d237e42d085d50ad21c84007843d0412396c74483551c9d007e1218861134a051427a8c731cf9006e1c48027048605e40358e9d262636fc056801f065e05a4107814900364ccc639800f04be08ec11f820926c600747368733067e164485a819f068e40aa00dc24300d605e49898dbf1d3a007c0b4838909ea009400d814482d3006400b8389004e090c04280a91bf215442b38c728293263c12b8253041e0a34786401f82f2090c0358027262636fc056898f0456093400f40ad8ba209dc331848709f213d490e401f848601ac0bc822b095e36fc9898389004e064c4c788610492254c04a819d003e23ac85083d904ba40ac183900321760d1c01e861100be02b422a90b506ee1c240a487210aa605a2012cd0d0049037e16d80de863f3b0c4fa430786de42da162ce430df10aee00c819d081507ce61881ed165d03d60f980f485630ac470b41c98906246c0e4920485630a3c737428396761f3a11ec6a5074a2b2a06ace1f1cd60a8474b4097a0520a3c7b8402381aa008c228838d0505008e04b82b1047a008c0c9817312521144352836b282a064c19542b181aa031c11e8097112e354206ac23d012e225c9ea8d5101aa025c43f93d5047a225c0118179087a0a6c1ef844285370a6c6a081090aaa352a14dc291053a2392143c6a5023508f604b8687071a08f4228828380a20c0a13fcd4f1f5d08f604b83df01aa008c684928b1ac6011430c817904fe34fc0da823d120909fe6b18045251634240bc81b5032a095448282a91dd10956148829d1dd503561ef809704aa008c06a8d63008a3424343889702f21144133838704b206d413f8238836b1a1c12c80c71ac60054009928b246a508c01a87571ad206d451e427f826609e47f38fa9073a0d8c4714279a6820a3c8c891151e824684164812f039904ce8a2916922ca441c799916d02663ee20e6c49b039909560118097037209541ef845100a2225c0bc8d51020e031c21e8165088621fc1134255812e4f5444b8451018e0e3402885c105621a9413842418ef610345f14239a2fa3f4c1479150826704cc24d82bd0399089e69f90528403439c69082a123210476162917d05423f4a051c1ad04aa043a04bc1b907be0474051809700461c541a0923f06761c3c92b875b0b8210f402a8179044e16320f7c2a31cc1050e9a992c88147028c08ec097011e340a051c02306d1025e0118179012e0a5c04b802302f2028c2c6845100a2038c08e82270879047600c845100a2005c083827102be249418140a38032114400b91f100aa1edc071892526aa09c2050ce6b1d060a4473740978142090404b83dd0166028c2bc85a101ca24b40ae40a3803202cc1ee900d246a038c38a82bb036a213408e80c6812f090422880a1246a008c0bc809701460a0405e8757028616f41b68225018e082410041439272360c5db8d5a812f090422880a1012e050c00c81ef1f1605e40118f970dda385c11292350eae01442398ccd10a216f411c815d04e207249af88b683df05e4011822504f20aa4741875703de214437390f884f305e401182251cde008c86081790eae07bc42886df2185050e0bc8023012e090422880a1246a09e403181430542245c76081ef0eae333442885bd04fe4694a2089671286150a0a1c17904f2018c91a8fc9157238e47e9834b1f061d5c0288ccd10a216f413f8ff728821da4373814284f348d40bc82af05463f047108fbd1c460d2c7bb875700a2333442885bd04fe3f2ca2087690dbe050e0038bd0812f00642288017012e0a1c2eb867d241e050c426827181fe077c083414380320e34063811d034d025e0bc824108a248d405e80b9027e050c04b8271041233ea138c451048209c40504097818e025c29f85c506d909c60119235017a02e414d8179044a050c09f8271122a09e429f85c5050509e60db8095096a12b43ab805104f215a4351429b82f2089470b82838eae16f2138c19d17c509063a780a08473160c7c990ef21e21b7c0f742259cda25ec70a422385420abc8d3834d22f902de05b8a61069a08161518fbc816f3fe41518fcc8143008c05080f9016e50542e0875b28462f8c05c819d00ca11da05bc0a1004634043bd82872846175c2ee875b0b46)) (q (ReplayFast.packedGroup 6 0x844003821504431e2c0f68b84842b06e45be4211842a2c941088bee842b2d64608421180120842106c02b0ee908165bd81ed1ac108062fa8623049e1922091cabf1ede048c7e241fba3224454164914483e709140d941e98cfa0a1207bc0f702f1079e6a091a7053a3f320eed13904720a747de41d7859e085437588fc833717e424d824683035144569415783e6077c0f28baa827704ec55782d9030104ee0c081c102750446083819b02ae066c088813a82af04440f48157155d066e0cd8bb102220b520cdc7851bb607b45e840b58d66290c3bd85bf016904ee09d8009033506ee0b381ab81962d520cdc1e305a5026669080990401055e004815682fb467c82f83572179056e15e8c808267001c40240f7818e059c1c38f5d0002056c0cd80f70b82004c099804b02fa0d1c82482991eed066e94593890eb9056e000828d054a03dc2e080130096013c099817d068e3dd2092c12502f2007c06580c126262a1c33b8cd1159a03240ad412582f2007c06580c126262a1c33b81250616114a0bdc179004e05ec083418f87b2041a092c01f02f2032c06081ab031e0aac1529313150e19dc66881d710c206ec0ee819d0336114c81e93e3017a02e480181cf024a07ea0eec1bb02f2007c06580c1150e4c4c33b9437155906ee00f8179019603040c79313150e19dc66880270375075e0658179003e03049898e0d0c3906ae0bc80cb003e030498981ab0c5a383411d41ab82f2063c15580cb054a007c0608a8703561bdc85e41ab803e032c0bc80c1150e4c4c33b86090d3e170c0c782ab054a42347368cd1191e06ac11093e3245242e41ba90b506c60b1a0d5ce6d02f24c4c54386770c121a7c2e1831919a2008405e80bf04f616f43a6834303ba42d410e83490572041a0d3c36b0c7e04ea0c7c01f000105f60be8fbd051a3eba0bec2a5053244e2099d3811acd04a6632800903a903c617183f905cd032e00f84ba80db0a3c099401f80da007c0048392803f007c047c45100a2034a036c01f03ae495c00f804d801200be01381a6803f0f7c03680690b86032c047887f196a005c0bc804d005e114435282ad040a03c43aa846528ae007a078c28906b901a621f8022805f005c008802f08a202a2026c0cb00da32d400b8ef115420e240d5804d00d20fbc69a80f100460ab40f340f188ca1be2026c0f11de216a45508419031e032c0368017070a162c3958129004e038c0178cd51072013411441299de216ec2d4806d035610640c783df1aba03c41c2872b02521d6c550891f10fe1e544308cfa8253005c2328025004503c60368aa1123e3bc40d585bb0b5221fc65a83df068248fc1b985df0eb611942e8812881970f7c20e86a5019603c41b9833a81e305e407883df00da032c42680e3002e0164024804d0022023c43f817d08ca163424a834f127608347788aa1046e16e4175898d191a1be2106ce8f058905f665a806d109a038c00b805902fa083400f417d82f203c41ef8cb500da032c42680e30b86005c02c8049009a023c43f83931de22a841bf8237060616e42dd811302fa163427e816305f505f63aa871102f9079e16681e70601032e036884d01c6107435283df019608fc1a0923f0e7a49c2065c3df00da023c20e82ef02260bc4065801700b2010443f8cb508ca088a11fc3df00da023c20e82ef02260bc4065884d01c6170c00b805900820124026887f196a05e4078858d092a0d3c49d874f04461aec0d0843d02ca2b3443086f509fa16e477884d684471b3c313812990c2325a065c3df00da213407185c3002e0164024804d011e175c2ee85e50d2a133439f8271280a13f435a86c715ce0572047c017201a0f740598059109a17743598011044600d2036c3df02f203c4036923d253e0ca410c93d50d0e110c6a885d9002a10f41a0829b025208e411384bf069e0a3c6a0406d87be023c0658d830502303c55080130042060c0b8806c819705e41ef808f196a0704078884d01960b5c3bf82de84472694550823e8197032c23d80170306303c02c8b9505ba088c01a40cb82f208241878f8b024a04bc8018f0f162a2bac08780430069023e65a817901e2023c170812105d208241878f8b019203340bc82970eaa1d4465a83df059a49d422880cb171e0c445e242e9800e2b32170c08f196a07041ef817906660b5c174845111c20fe4170433382f2023c65a83df109a114414488e086230fe4470415b82b61f72170c00713f90a2600382888447004c10293d5000e2d0c5a6808f1e4e2d0419283f902f220c418882e10501081669180490d6633540b880b128d904761a5811d055e081205bc223016d0cc6818902d06c6409a197c50704c21be2195c67d0035006600c8428863f00645eb410d8032043202cc01900b1099600c8264842f006410b417d803205f218bc01907410c1e00c8a6685b7006434942bb803223b2156c0190acd0a9e00c88a2853f00645c0427580324a5a138c019104d097e00c887284bb00645c8425380324a72126c01928f1092600c8960845700644ef422980321342107c0190f1d068600c925c8317006495341698032490a0a4c01927c9041600c936a815b00640c540a9803222e2051c0191149022e00c8ce0810b0064361406b80324a6a02ec019156900ae00c8c56804b0064904401b803217c2007c0190055) (q (ReplayFast.packedGroup 6 0x194c11a407ba0a20a3c7bf406d97660b24689402d90be1f8442d87df0f4e188c02d85f909361f44324831500f90046095868704ce0964008875500da090c6b18045005a004c684928b0c321d3c3ab81fd021201ec831911503f2024446183a722fa46441b1814b05b102463aa8619251634246b18013005a0114343824300da004412c826702561d3c3ab81fd021201ec0ff80ab0e1249544e58645084e07ec6fe8a4480f701ec68487550c324a2c6b18013005a0114343824300da004412c826702561d3c3ab81fd0212081444b829d012202ac8a190fd227e495437484270336032457e409180f618649458d091ac6004c01680450d0e090c036875500220964133812b0e9e1d5c0fe8109112e230c1d380c5012204ec04140c59caa395c82e903f20c2091464082b30509024630c928b1a12358c009802d008a1a1c121806d0eaa004412c826702561d3c3ab81fd021204c404880c4826301ec68487550c324a2c6b18013005a0114343824300da004412c826702561d3c3ab81fd0212081444b86e90122065c26c878b06cd024630c81ff0122061203dc619251634246b18013005a0114343824300da1d54008825904ce04ac3a7875703fa042404181ff1e823cfc12a8eff036a3cac3748681136a024408886f90d762bf40d0816500f5042644b808303fe042446183a70262056c15481d11de63b8c77786e9088e1a044da809104e5056e7ad82271e0d04c644b8109074e020c0ff815b043e04c416b8263057a09e442f8a3f0fd61bbc223832084f3020c113908684c7020c8228227888e04ee1e58d6902760e4210fcfe71fda3ea47f986ef0bf2126c31182bd05a1056e154821f02b616f412281b301220acc1138fe51f4632047f14227855209e437582630222089c7bf42799f021bb4223827382220f2c37c86bb0341098e15982a90dd632040888f73044f1be435d844703420f2a0adc2a91c6638bc70c815b1c55087e1548e2d1c3638c40ad8e3483fb04ac1f041d19be237cc2de4075904601d20dace011bfe16f20cbceb91d6d031675d8ebd0b7902ae095868704ce09643aa82431ac6011401688971a12042410281dd268202ac14e81270bfe13648a18f2b0c461284374849b089502ae3aa88971a1208149a0845503fa1a1c13382590486358c022802d01064a2c11391451e8244548d0814b0156126c02d86230bf20b643cc80c5064e217c13985d282130424154828f05c204c47994109832e1bb408441979f723bd47f68fa91fe60ad424d85f90c461bbc16841098522049c0848fb71dd232044d4819a827715f49fc412b8d0e004403680c708a235a4028857f03a2264a048c681246a09ec4da40118d0e0e34133875500da358c02288971a124a2c9a48e4925e61d3c3ab840d0b7a057404883e1008a004c44b812b105a04ec37c93bb00220466a368d168023004c008811702320bb495c413b808a140409f8def10ce332488f412b89a604ec0cb81471bde04ac4b18064832f151c28a813e82771c0413186f880db1d543438197071a065c09d86db1ac616a42dc84ab0ed601b41d981b480db358c022802d112e34243438259070e099c228821f00da099477a8fed1f523fcc09a819a84cb0a4409381091f663edc0ad8ee8843f358c02288971a124a2c10281dd268208fc14e821f227908fe13c9144843f0a7409384d9120a0d8c57a406d855201b20cbc21f035e04ec6b185a90b7212ac0228d090d0e18643cf815d0e42484438382670e02065c29a813f223e212c68480832516186457e8463019e0814519823982ca12420cbc1af1a2d04ee6b185a90b7212ac30c81ff02761e7c0ae802307c20ea41328dee8123065c048413b9ac616a42dc84ab00461dac3438259072204ec656857f1132358c2d4928b027611b42dc84ab00461a1c1338259035e16ec0228d0907522aa409f8bff0a7e08fc28c84368277358c2d485b90956008c1c883610d0e099c12c81af0ed6011401688971a124a2c0ae92111552048409d8227047207f40a582d905c23bd47f68fa905aa3fca170c28f268245b488382d51e650b6634382431ac6011444b8d09040a3d048cb91152342016c95e85f9093603120d7c1af07c1087e10f83e085af3d6c8ed91dd22620b56377819a85a7189c1954205912e3f0c7e485ff1ac60114775928b1eee00b434382430106099c12c8fc71f3e126c374805b040221c443a88230f4e50320dfc1bf040a0f541e68b7c85570aac65b40b5816a038a167c00713fd0b36289867a8593001c5d942c5876a508a15cc00705a90ab63ad92710557170402a429b884a49bc1c842998b2a52544438f58852f06640cf8814851b00aca08423b871e0e440ce826c82ab0c8c0aa9057069a419a0aac34b02a908de11d823685131e343c5831a850317149d6427b80563322138c4f110f5084610882f4848f42f48bc834b20bd08fe9cb8546847708ec874834f219108ee1ab834b237108de8359031069a41f2111c22321e643341a790348447088c8dd834b2109088e1a6835720d908565d681e5166107c69798390827707c40f2813b0d122c1a0f8c22303e20852114d09f204e0d3c84741e18592320209dc1e10275088e6188689186908565558689155d08461bc82f28383024c17c41b9837210ec17b41b985e60e9c17b4083837208440e080828423) (ReplayFast.packedGroup 6 0x3fb41d2803d1fce0adc0de8ef502463ea4125802d0e0a3fca091c37304b2066a08bc011001a225c0418fb91a823dd41a78faf074a06f408b821b03360dcc132411784ce0964132400d81060a3c154800c82270d5c47b410185420a2c1ab8f74812f035c0aa8831069a0d3c04b40398936188c091864a801b45bc0069053112e45a430193d5112e45a40de80391e65003644b91690c060d3c8a881bd1e6600e410d819b22da0d841b9800d220e2084311824f147e08b201cc0390486099c12c916d220e451424d8623005a048c17f864881ff0f8468b81af10ce084a07bc921130502e605c80af06d103a60eb811080e300ec0bc80e90ac601c2074c73b002e1d843088001045606fa038d28b0ea6170c02a8bbc807f1c7c38e80e9003500ee00783db0eae1d540418017007600fc038817908a204ac00f80c7071a0e1c2b2871f0e3a2f8c07b802306060874163832503b2125407f810f246a17a207bc01f071a1144013820f141e1acc32d826105ee0bc408d8113246a141407b4071801e0f8201fc00f007d00ee007803b007f4d8c1f0403b95fa041c00f8027071a063408d400f801e1dec0a7814d25161d543ab8d2500e2290c0248a4700aa1acc6628101007600fc6f7403b8eaa1d5c692874f074e0d643a2814515da00ea080c11727a214ec172814480e31ff43aa87571a4a05e4038928306d22bf468b8147264a04fc29d8aed08c61be406783bb080a38e470b82a31c4501c63fe80170c8a37bc1c7822b0c16345c09f836905ba09b2007c14f0ffa1d543ab8d25002e05b40b781a7071e003c0e08d16801f1d543ab8d25034e0e3c00b871f0456053c0b7816d0e3a06640a68167016609f400786b3003608c40808070834f005c38f822b0e3a053c94587550eae3494074801b04fa0da40b3c1171bdd053e3aa87571a4a0e440b388aa829b1d543ab8d250e9e005c0ce8d1d02e605340a8871f0e3a053c1c8827d111a006a0d0c13f00ca034e4ca81e501a502b60568384829f053c0b6941b078d045e00b874f0eaa069c37c86fd022e06d409c81ab03420e520dac21105e609841c741a1802e06ac1c7821101d21564a0281a083571be4329826103420bcca028558822f1d540d386f90c161bf43a78a43002e05cc3bd81f5244605744ed814f049a06ac8f588770e8a14dc2e48661022e0e2c13081b88357126409c821114ee06e20d3c7550e9e005c35d86b5034205cc0ce9223029e1dec52383e100aa1acc1e3853b05da0512043c037010e0a2c1478e1482d30eb433b93c1002e1d64153858702d1065e8068029032b0e9c1d683b303e5062e90c87750ce200aa066ca3713fe03345d54167835e10ba099c2831999034e0698a1e825f0e941f041298fc2216c3ec88230936128434482008247126c438887510461e9c25080cd101d0186030800e81ef00842a086fc81ab0e3400f40d38ece1dfc16f80d2817f384c71e834f1c49014e2a580c7017e03dc0278053009605e412c826701aa384c72e8e551ca2397c09781cd05fe048a06ac5770b0213042a5819501aa0f2c0f683d715220494763849b1d95049606f839081ef013c0258179002616d42d985b10a96168c6f88df5036e07e40da83cb088a0aa414782a51c0a383c01b8e03074e4e0206fca7907c103561108ae4817f4d24027937e80d7035415882950516388a034c4130abd0086035867702f20084034802319a202f60b382c1020d01a6035867700421a7c0118a5f00d219dc6688609022205e42298125130e037c64b80010dde065a037c55f02350086035867707da02fc05e80f70266004c34b91f30172080c0d380210a96307455b85c100de09d4a3682990ad616b40c5819d052e04a2010c1a7029601ac33b83ed01ee004c34b91f300421dec1a983b708a5069e0a5806b0cee0fb405f80bd01ee04cc009869723e601a40bc874d0ea601bc3bd8125192622a42de800106a23852037c06900de05e2099c0130d2e47cc0348179071a031c6498ab70e9a0db207bc755003e0e3455b80c680d703dc013813300d2069c1c68b5508a6046c209806a834f04cc03481aa8267069c228801701ee01a40bc875501ae1d6400f802707be031c1c3838d023604cc352865306762bbc2be82a6826705e44708083004e0f7c08d81770d4a0cec4188133073a0d3439a90ac834f1d540c7d389253e225c70540f7804603dc0c78a2100d5063e0bc8023000201a40c781ba81ef008c0348b5480d703dc065406988ca20ec0bc80e3001225f40348c73034e031c8f885c126ea01ac34f92e30cee000474e817b0d4e0df20d3c069263201a441d827701c6081409c8179131e00241c98aa1034d08160348453107605e4034914f02a507563b893fc82fb43cc0be828b22d507261678d168253218409441a7834e0752086c6a5021a028a0d6c9b5035a157c91281c883fb126c25080330f5107ee902855f04a507e61108b7c8337086419480150415052e0cd814b024207ac86341d19a52004c97e419b800e038465a880d0609065e4cc8f8a81c30884070415b8d7a0c5a0a5c221029603860708b7c8297009c0a58a11000e27e20a5c1df13f104ee2119376826300249a841238066066a084c4410511031610182d2818700248fe40ab8186038a044c6bf011101f635c807c8123370c0f68bb8800b048c002407d8916)))) (q (q (ReplayFast.packedGroup 6 0x1440c086fd15da205c20280db003202b4041818515fa12440b2812d0662016c81f905b06c6415a02dc20905460c8483790791ffa41143f7836300be0342029c08315fa12440b28e5703de393a028c01307c20e9c46c853b027214d424184051c9222aa01ac013036d00ae05982c50026005c2a580350eaa1c7c38e875707c20eb41d383b3005624b42bc8a3d032e0aec5078c4b033620da015c0b301ca00ac06e4035806a152c009871f0e3a1d5c1ac81970a9602cc1628133002e0f841d383b305760e642b489750afe22341c840358a9602cc16280130f6e1acc91985630e3e1c741f083a7076600ac1ac8245007606ca015d3d1018a4bc2009c013018e007a009c013005600842df80d517c64e043aa92288057004c3a8801f018e00ac01085790eaa3d7a015c677004216fc2a583df1999004e1ef801f08a20e3406385c10026008c013802b0eb601bca11402b87be007c1c3801300460cbc01380c70b820e34228811b006a00ec0d6401387be007c06385c1070e1144028838d246a004c05983dd073e403416285dd24e200ec40c802b09de15a451e8053004e0cbc01a826e80a7482c0888033915a1bbc1bd402b8dfa482c07440138b8248d42828471021e264a005c00b00560ed41d3927124ea0402005c02b076a0ecc1d6801700164e2494f92fd03a2297c3ac8013008a014c38281251c924bcc48c85bd080a0a9c57482cd12b9002e005802b02f20ed43ad85c1040e0e9c040803323ea0904142805b011204240e54033805605e40de83a700b6109c0f892d0801700ac1da875b0b8228e41d683a7010606f43828033037e027c08b84490796002c97992d115f9027e1d38f7d1f0a112439a82c91766002c8fc4033805605e451c8705037a0ed43ad85c1112e081c1d38017010605649ea91f509ee013c1208173048609641c585d903f60a141598033013e25dc7d38fe51fea0d8c03f844f0e2e364204fc6ef013e0c6c9418160813f020c1e4873506be01fa019ceeb1f863f1c0198f9e8103020c1e481ed019e101c4008dca80b7118c0678afc80170eb4041802b0e0a06fc10383a700b60e3c12c81c10102052c23a84910e6a001c9418fab1fd20af4005408183da020c1e4816510023de47be8f7306c6364202dc3ad010600ac38281bf037a109c1c5849101f605947718257038100ae041802b084e05e402d838b01f6082457e818507921094040856b00fe02464008d1281030e9c0158427076a191493a8afd02f2118c06781b50106016c1c580fb041203e40ce8ee5027e3e2c4d2824b1f0d016e06f802b805605e41da83a7071e0e44040823b033a141c3fb926f114237bc93a80f900b502061da83b3074e15ac0408def15fa49d495c8d17013601cc048859910120d6c37f40919a2e14f40394081874e2284a1882691a2e024c136402b8c7605e41da83ad074e005c041838f072200ac13e80b725a208ac941809f0e4619643049271282a04240b680811baa024418d8dcf1b9600b426d40b78c76005c0418def0ca6196c32b927515fa061400d899d09221c44391895f0592026c048402b82f226d41da83ad074e020c1c78261005637bc57e8a450ca6195c93a816908c6033c05b80f9046e055415e8126816f026405b8f87057a3e2a015c9b5076a0ecc1d683a7002e020c2e388a125a20db40f4867d00561dec32b823702aa049c15e8bfa82532fd45f182330721049e114812706ae0d2c8904127a08e0d34820407383be01ca04dc157019e119c04183c902ca117c04d92fa824716a44c041179fd20d3c7e741138eb2496a080c61503fe37bc34a873b041901e638e871f0035019666a80a280b704fc0328078807b0404089400b980e07946a140038006002a016c16508e900361b08897037a0dc4091800d005a016c14e9341024e450c795824f0079016e7cf822f1f8e3f0c775803d80b604a495e402d85520992006c897039200344b881411f723fcc7f68ef51f520adc01e802c81ef0a4c04180f70256003425f40f7852603dc14e8291038103de6a0834f04fd00e644b83e1029a045c1d281e7037a048c0e480391f5a3f1c7e18fc11dd607847cf40398bfa020c14e934121fa450c8248f2b09b2093c02d803903fa048407b41c9847e3f220e0cfbd1f9a0d3c7bb41bf9fa23e041a78ff480ff01fc0f293ca829b020c08b81e703ba0d3c0a641bb80e607945d441b983720f82019c033005906e61d281b4836f0f841d381b59a2e49bc07a4075875a0f8201cc49b0072203c38b80750f4506ae06780fd82ca03f2099c3ad246a04ca085c10b13fa1c6c65a88d08217002438d8cb50215069e34d802083371bf49e88535080905b6041816312be11d20b3d3cb00fd058e3c38bb082c32bf40c28d1282a305441d292e10ee905060b08fe705223eca09ad27f053103de041815f02c603da001c135000500160a0800500f301e40f281c881032ecc4c187170101052e2638bca822b052c08a414f82ce088c0a78a2f002e091c3aa86fd0e021ac4549816f0b1a0d2c87782912155059e0b3816c82df4a0c3a385c70eae06520b6c14f145e088c3aa870082cf43340a78a2f0446005c3058247053e0a2c1d3914c829f053c83683512199053e1a383452069053669f904880332b2c00c412ba34e418c1a7917c822f225c0088083001a045c69f8291097e) (ReplayFast.packedGroup 6 0x1d443aa802f02f2006c00c800b01061a5c34d80310342021c03585bd01762b8c28a81470006034a018c0e323e204d402a402f806200bc00e803b801605e401d80530d4a006404183df0676069c418821d064a0b1a01dc29b07c100c600c8451005500be2e4801d0032005c024803108a237bc34d83b0803b002c00b801d08a20da4024802f006302a4032402f803a0064026808f003b05e4016801907c21d046f7801b00160da40248a43055a345c3ab801d028a14ec9ee910301420a8c1458ea8803b00641f0874100160da415687570076290c0248def002e02e40c88139060e4f44625811f0db200742f284cd07360b6a016c0190055006e016819d005e011c016802f003237bc018819d072a09ac978800b02f2006c8f8806a803700640178def0d221a5c3ac87510eaa00b4018819d072a09ac97883910086005c094825b00fa006a017c02d002e010c01884510152067400c802e807b00644c94031805a010c0ce803108a20a1c0b84031805a067407a402d806200640058017007a1d541b4804109aa05e42c68051026e04f40c3803f15fa0f84023805d071e06c40164051807a00641b24041807a002c01880190eaa0da40208def158a011c02894730231014609e8701012602546258c8c808f006400583691bde0e541358701027a03d201ec4510032002c00b803d06d2018406a8992807b1d54018c03107be00c42288019002e00f4004801f004e0234181810701520c7201ec03102f2002c041801f018e0e341c385c11eb215b40558593008e025c04e801d067500c60bc803d003237bc02080510016020c1f0818515fa1d0493a80e5016200c4033858d0eb605942e0849080cf020c3ac945709221c5c689403d80a200640058083007a071c0c28afd02be059415f856b09210146005808300a205e406b893b004213d40be406180820164051810d00cd0146005806102f2035c0d783e10063005c11e805103a600c40e7406180de05e403881b9027a03ac03040719a2e020c09e822280df002c06b817880c3006404180fb041243ca00cc01902f1016e0d4803583da1e2c077401980c205ac00c872f072204c407f402580b6020a00cc025021205ac00c806f00c2002c04180350b1900960b58bd500c2020c01283e1074a053a016c0fd01050096005801902d61cec3b983690dea2f541f080ff084e04f4978838f1cf22ac200cc73b002e01c400c808b272100663ac816b00c2005c1f08427072200b4394872d004a10e400c402d82d60f842138391071e01bc08481cb08ea020c01680710e7601842e38bd50ee64b5466483a91a2e024c03c934904e101e60e5875501061efc2898d1325821c5c731407182d60f843ac801700e21cb43948025087205ac397839100c2006203ac017025e085a038cbd50eaa01840418071074a088a038c16b07c101be0b5873b00c2005c04185c100de15ac3ad8f590ada0e449ba857d27462f541b8814925c613b4111406f82d601c42e080610afa15a438f87550a961cec2e3800b002e020c1b4858d07c201bc1cc837d04560a7c1ae83af09de2fec24a834b048e0adc85540718eaa17040b5806100162f541b4806f8a961cec2e383e1084e0ea41c8839912e901860b5873b0b8e005c1f0806f14860aac03082ad07561a740c540618e76171c03780b514860aac06c80170b860f840248307084e0e440ce800b02a21e6c03880610a7622240a281f5023d01be1f0873b02a2002c00b8061042e0da2030c73b07c20544030800b0f3604240fb406393c20f82030c10900161e6c0b180ee8063060c018405f9a1220ec1f080e30e8249c2029c387003d014602080af00c100fe00b80930312097a015c00715f900660988d168017002c0bc4013a5c22b5c3ba400f84722bf2005c01307c2002c00880190eaa003c0318225055e0a8c710400f80161d541d38757076a00ac028800f002600fc0058011003200ac01d8a4507e23a1471d82af1dbd0146028801300160e9c01592330022014c2c48cc300760e14660823a80a7002c3ab83b5001e00aa028c00b0eae0ed40158587001f003c0ca403f8056002c0088013002e00fc1d3842725a24864283872d0e5219f400d860b047500ae00983e100160044009802b0eaa0064041805100a624541128017074e4b4490c816f0e5a19f403c805b821200d601681ca8057002c3aa80350056014400580110032004c0418053044a245401f805b03562bf202dc3b50016004c00b8def18a61d5c38e819515fa283c064819b065900fe00983e0806b004c1f080130032002c008802b00a200d47c587551ee238540418017074e0ecc1da8099088e1d5c0ca82451bde2bf40b2815f09220afc38f871d00f200fc1078653071d00d6028800b00220064041803500a704740a14051802601d201ac755001500ae0058011003200ac70b8e2305461d5471c402b801600ac15782a10eaa3b02015c00b002239bc15487551d05002e009800a8033004c00c800b80160f8200cc0190056057401d92be8033004c1f083a70026006405980351bde1914968857d0b1e22ac0d180c324f500d600994311bdd00663aa802b0022004c1f0815d257e4a0c00c860b0df21c0440b88d910c2103a00cc013002200ac3aa83e1075a0e9c0ae92bf2506014c15987570db602cc16280170e42181438380350242)) (q (ReplayFast.packedGroup 5 0x4543c38b84802b001c5d4401382f2000c5aa8dbf09ea054a008c0030eb9003e0f682b8801b000c000400b80062ef2004c0031b7d00161898003801200146f7800302f200440c7800302f2004444b80090046001400b85c324e2044408385b70e7e169c2558d9b19fa00cc2ea851b0d9e016467a830c800b000c00281790022063c39d8003000a05e4008800924e2008a002c179000600440029415001204240e5847507c2081c04183c90f860242002c003000a228403b8bd4800b0f8400186150b8e005c215842d075200144938113051900162e380090eaa05e439d800325fa00540068f65253e096444b93891aa2011430a883b0016005c04192e3010a447c0028271006e02fc5fd8025051e0b2a006d2e100260e945ea40098006005c0048615034e003403a829e801b000c0048179112e4e240088d510d36069c94f84630922061400c832d01e6040c22f800f0019006600481a7061100360018179112e4e2441d800b00f64172004c1790012003400187050df21c04008800b07c23404091874124ea1d6c2d185c10072013c27b93d527b205cc0ba85d50bb20f1c1c58199033e0754140825124fe345c07f802a8013003400187050e02004444b80170182012c00c805f0e2a048c00488450a6a354400d831f006a016c0b38003040e020c1e48801037608542348baa8037000c00687050e02017c29a8019009606441f08cfd0bae175443f86f90016006c36c813b0721006e00680628033000c43f800d066a017a006c00d00064f541c684510006013c0b886a5004e046a006c0030e0a00440058019052603dc00683df1eb900660018011112e382c43f4009800600441f087410559000e00180190016020c00d817908a200742c6835d005a057c00483df003e0e341c3811b01e205da004c01b0106002c0018179003a1634016815f003200240138302805b006c00c8107004e002c00d817908a200741ae801907be007c38d838d070e0634161401d803600842288003003a00bc0c980530076233427d802c805f00740c9803c805b1d54a2b401d8036006400f81a7071a0c0a00dc0030036006404183c915fa00b400e802f01f64a042ca849102f20824400805a805f05e400e80190006006c005801707c21d040178031001e17042ca81a306d216544968248806300bc001800b0b1900be00e802d00322bf46f780030d361d542b5809b1a2e2bdc039401d805a22aa007c00f0105000e0178019003a076c001802f001200f200ec003034e0072001c02f003a05e400c8083000616a40d28def15fa061434b869b0eaa118c4558d171a261eec09a807e800700646f7801d0eb2) (q (ReplayFast.packedGroup 4 0x1401a40038022000c00381df0019000e397800b0006005401180171116224400989830d42029c0144003a6de002c00f80028023002c00c80030046003400981df004e1c940bf8011002a007e011927e8023005c4c185490056117c00f884924061c4c39a80110386056c014401f802e260c2a4802b10aa316423f80291a0a169400f40018002033201ac001059d00ce00081c480630004076402f80022bf2016c00100ad00ae00088f2805300045d6402780022e2a012c00116550036000800d165500760008cd2802700040098156801b0074052800c803b00040704009800a002200cc0190019005e00b80248033006400e4021801a0f540bc401d800a00043e18007173500560028001002a300a00dc001000e2daa00ac0010029004e00080071755003e0008d1680170014000806d0002058c3c3800e8013000403640039156000600d800d004e05ec001801b08220002001c001001228840018d29034e01a40ed40038012000c00e800a800700a4882800301c500260048021003a004a004c01d0011009e20a80008007000c936402580060972011c00327c1007e0018104803b000c0bc80011442032c00e81a7017900760658b010001006e00184528003000c00d810b000205e41ec81150f0e359200dc003000200660bc83d107aa) (ReplayFast.packedGroup 2 0x1030a0024003802e8003000400480030f86003a000c011000a00340bc800903d6002c3c580230002038c00281e3004a4a4c00d803105fa039c7d64011801a0024001c78b0005001e3bf8007003a00ca006c02f030a00840164005801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34939 : (runProg 6 (evenMask 217) (s34939,get4 s34939 0) p34939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h86 h88 h90 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,Z7069,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4760 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,Z5223,Z1589,Z1589⟩,⟨(R u49 Z2529 49),(R Z5984 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z166,Z3820,Z7274,Z166⟩,⟨(R Z1089 u86 86),(R Z4904 u78 78),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u43 Z1789 43),Z5355,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2726 113),Z6334,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z332,(R Z4176 u78 78),Z7492,Z332⟩,⟨Z1206,Z5008,Z1206,Z1206⟩,⟨Z1992,(R Z5469 u86 86),Z1992,Z1992⟩,⟨(R (R Z2892 u88 88) u128 128),Z6755,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4412 u124 124),(R Z7652 u88 88),(R u107 Z542 107)⟩,⟨Z1403,(R (R Z5121 u78 78) u90 90),Z1403,Z1403⟩,⟨(R u107 Z2232 107),(R (R Z5647 u90 90) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3271 64),Z6912,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7141,(R u65 Z28 65)⟩,⟨Z936,(R Z4784 u86 86),Z936,Z936⟩,⟨Z1608,(R Z5255 u124 124),Z1608,Z1608⟩,⟨(R u49 Z2578 49),(R Z6054 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z3881,(R Z7411 u88 88),Z191⟩,⟨Z1107,Z4923,Z1107,Z1107⟩,⟨(R (R Z1863 u40 40) u44 44),Z5376,(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨Z2787,Z6422,Z2787,Z2787⟩⟩,⟨⟨Z353,Z4228,Z7520,Z353⟩,⟨Z1226,(R (R Z5058 u78 78) u86 86),Z1226,Z1226⟩,⟨Z2043,(R Z5505 u86 86),Z2043,Z2043⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6794 u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u92 Z611 92),Z4500,(R Z7678 u88 88),(R u92 Z611 92)⟩,⟨Z1489,(R Z5142 u78 78),Z1489,Z1489⟩,⟨(R u109 Z2313 109),Z5704,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,Z7204,(R u65 Z62 65)⟩,⟨Z988,(R Z4806 u86 86),Z988,Z988⟩,⟨Z1625,Z5288,Z1625,Z1625⟩,⟨Z2647,Z6112,Z2647,Z2647⟩⟩,⟨⟨Z247,(R Z4062 u86 86),(R Z7430 u88 88),Z247⟩,⟨Z1155,(R Z4952 u86 86),Z1155,Z1155⟩,⟨Z1887,(R (R Z5418 u86 86) u90 90),Z1887,Z1887⟩,⟨Z2823,(R Z6480 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R Z402 u88 88),(R Z4302 u124 124),(R (R Z7572 u40 40) u88 88),(R Z402 u88 88)⟩,⟨(R Z1305 u90 90),(R Z5076 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2097 u112 112),Z5541,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6825 u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z724,(R Z4580 u124 124),Z7773,Z724⟩,⟨Z1515,(R Z5168 u78 78),Z1515,Z1515⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5757,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3458,(R Z6974 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7233 u88 88),(R u65 Z115 65)⟩,⟨(R u92 Z1024 92),Z4855,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1754,(R Z5327 u90 90),Z1754,Z1754⟩,⟨(R Z2678 u124 124),Z6220,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4132 u78 78) u86 86),Z7459,(R Z296 u86 86)⟩,⟨Z1188,(R Z4979 u90 90),Z1188,Z1188⟩,⟨(R (R Z1969 u40 40) u46 46),(R Z5444 u86 86),(R (R Z1969 u40 40) u46 46),(R (R Z1969 u40 40) u46 46)⟩,⟨Z2844,Z6713,Z2844,Z2844⟩⟩,⟨⟨Z472,(R Z4346 u86 86),Z7603,Z472⟩,⟨Z1360,(R (R (R Z5099 u78 78) u86 86) u124 124),Z1360,Z1360⟩,⟨Z2199,(R Z5598 u90 90),Z2199,Z2199⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z6869 u40 40),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4738 u90 90),(R Z7818 u40 40),(R u48 (R u16 Z784 16) 48)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),Z5199,(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2513 113),(R Z5825 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,Z7007,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z7086,(R u1 Z9 1)⟩,⟨Z894,(R (R Z4765 u78 78) u124 124),Z894,Z894⟩,⟨Z1594,(R Z5232 u124 124),Z1594,Z1594⟩,⟨(R u113 Z2549 113),(R Z6008 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z177,Z3825,Z7288,Z177⟩,⟨Z1094,(R (R Z4908 u78 78) u90 90),Z1094,Z1094⟩,⟨(R u107 Z1819 107),(R Z5360 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2750,Z6344,Z2750,Z2750⟩⟩,⟨⟨Z336,(R Z4186 u78 78),Z7499,Z336⟩,⟨Z1210,Z5015,Z1210,Z1210⟩,⟨Z1996,(R Z5475 u86 86),Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z6762,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4426 u90 90),(R Z7656 u88 88),(R u107 Z551 107)⟩,⟨(R u92 Z1445 92),(R Z5127 u78 78),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2237 107),Z5659,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3282 64),Z6933,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7189,(R u65 Z32 65)⟩,⟨Z958,Z4789,Z958,Z958⟩,⟨Z1612,Z5264,Z1612,Z1612⟩,⟨(R u113 Z2603 113),Z6068,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3984,Z7416,(R u1 Z195 1)⟩,⟨Z1111,Z4927,Z1111,Z1111⟩,⟨Z1874,Z5382,Z1874,Z1874⟩,⟨Z2809,Z6436,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z358 16),Z4252,Z7534,(R u16 Z358 16)⟩,⟨Z1261,(R Z5062 u78 78),Z1261,Z1261⟩,⟨Z2048,(R Z5515 u90 90),Z2048,Z2048⟩,⟨(R u107 Z3037 107),Z6801,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4516,(R Z7685 u88 88),(R u45 Z634 45)⟩,⟨Z1495,(R Z5148 u78 78),Z1495,Z1495⟩,⟨(R u109 Z2317 109),(R Z5714 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,Z6955,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z7215 u88 88),(R u65 Z66 65)⟩,⟨Z993,(R Z4812 u86 86),Z993,Z993⟩,⟨(R u64 (R u16 Z1635 16) 64),(R Z5300 u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨Z2651,Z6140,Z2651,Z2651⟩⟩,⟨⟨Z261,(R Z4070 u90 90),Z7436,Z261⟩,⟨Z1159,(R Z4956 u86 86),Z1159,Z1159⟩,⟨(R u45 Z1904 45),(R Z5424 u86 86),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2830,Z6576,Z2830,Z2830⟩⟩,⟨⟨Z406,(R Z4316 u86 86),Z7579,Z406⟩,⟨Z1314,(R Z5084 u78 78),Z1314,Z1314⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5550,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3150 109),(R Z6833 u40 40),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z761,(R Z4640 u124 124),Z7779,Z761⟩,⟨Z1519,(R Z5179 u78 78),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5764,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3472,(R Z6978 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7239,(R u65 Z126 65)⟩,⟨Z1031,Z4862,Z1031,Z1031⟩,⟨Z1769,Z5336,Z1769,Z1769⟩,⟨(R u49 Z2682 49),Z6298,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R (R Z4140 u78 78) u90 90),Z7466,Z300⟩,⟨Z1192,(R Z4983 u90 90),Z1192,Z1192⟩,⟨Z1976,(R Z5450 u86 86),Z1976,Z1976⟩,⟨(R u64 Z2851 64),Z6718,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z481,(R (R Z4358 u86 86) u124 124),Z7614,Z481⟩,⟨(R Z1382 u28 28),(R Z5104 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2203,(R Z5608 u90 90),Z2203,Z2203⟩,⟨(R u64 Z3220 64),Z6886,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z4745,Z7843,(R u48 (R u16 Z790 16) 48)⟩,⟨Z1575,Z5207,Z1575,Z1575⟩,⟨(R u113 Z2517 113),(R Z5857 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3525,Z7014,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7109 u88 88),(R u65 Z19 65)⟩,⟨Z905,(R Z4771 u90 90),Z905,Z905⟩,⟨Z1600,(R Z5237 u90 90),Z1600,Z1600⟩,⟨(R u113 Z2553 113),Z6033,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z3854,Z7402,Z182⟩,⟨Z1099,(R Z4912 u78 78),Z1099,Z1099⟩,⟨Z1833,Z5366,Z1833,Z1833⟩,⟨(R u126 Z2762 126),Z6372,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z344,Z4200,(R (R Z7506 u40 40) u88 88),Z344⟩,⟨Z1214,Z5028,Z1214,Z1214⟩,⟨(R (R Z2021 u40 40) u47 47),(R Z5484 u86 86),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2942,Z6782,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4458 u90 90) u124 124),(R Z7663 u88 88),(R u107 Z558 107)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R Z5131 u78 78),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u107 Z2241 107),(R Z5669 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,Z6938,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,Z7194,(R u1 Z38 1)⟩,⟨Z968,Z4798,Z968,Z968⟩,⟨Z1616,Z5269,Z1616,Z1616⟩,⟨(R u113 Z2613 113),Z6076,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4012,Z7420,(R u65 Z225 65)⟩,⟨Z1115,(R Z4934 u124 124),Z1115,Z1115⟩,⟨Z1879,Z5391,Z1879,Z1879⟩,⟨Z2815,(R Z6460 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z365,(R Z4262 u90 90),Z7542,Z365⟩,⟨Z1280,(R Z5066 u78 78),Z1280,Z1280⟩,⟨Z2081,Z5521,Z2081,Z2081⟩,⟨(R u107 Z3045 107),(R Z6812 u40 40),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4552,Z7702,(R u109 Z663 109)⟩,⟨Z1499,(R Z5153 u78 78),Z1499,Z1499⟩,⟨(R u109 Z2322 109),(R Z5729 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,Z6962,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,Z7220,(R u65 Z70 65)⟩,⟨Z1001,Z4825,Z1001,Z1001⟩,⟨(R u92 Z1652 92),(R Z5311 u124 124),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2660,Z6178,Z2660,Z2660⟩⟩,⟨⟨Z268,Z4078,Z7440,Z268⟩,⟨Z1163,(R Z4965 u86 86),Z1163,Z1163⟩,⟨(R u109 Z1930 109),(R (R Z5431 u86 86) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2835,Z6586,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z440 65),(R Z4324 u86 86),Z7584,(R u65 Z440 65)⟩,⟨Z1324,(R (R (R Z5089 u78 78) u86 86) u90 90),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5576,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z3193 126),(R Z6850 u40 40),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4710 u124 124),Z7787,(R Z773 u80 80)⟩,⟨Z1524,(R Z5189 u78 78),Z1524,Z1524⟩,⟨(R u49 Z2499 49),Z5773,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3493,Z6987,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z7246,Z139⟩,⟨Z1044,Z4879,Z1044,Z1044⟩,⟨Z1775,(R Z5341 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2708 113),Z6306,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z314,(R Z4148 u78 78),(R Z7476 u40 40),Z314⟩,⟨(R Z1196 u88 88),(R (R Z4988 u90 90) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1983,(R Z5458 u86 86),Z1983,Z1983⟩,⟨Z2867,(R Z6725 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4370 u90 90),Z7630,(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1387 92),(R Z5109 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2223 43),(R Z5616 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3255,Z6902,Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4751 u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1581,(R Z5211 u86 86),Z1581,Z1581⟩,⟨(R u113 Z2521 113),Z5954,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3548,(R Z7023 u40 40),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3606,Z7137,(R u65 Z23 65)⟩,⟨(R (R Z930 u86 86) u90 90),Z4778,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1604,Z5247,Z1604,Z1604⟩,⟨(R u113 Z2557 113),Z6046,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z187,Z3864,Z7406,Z187⟩,⟨Z1103,(R (R Z4918 u78 78) u124 124),Z1103,Z1103⟩,⟨Z1847,Z5372,Z1847,Z1847⟩,⟨Z2772,Z6406,Z2772,Z2772⟩⟩,⟨⟨Z349,Z4208,Z7513,Z349⟩,⟨Z1221,(R Z5051 u124 124),Z1221,Z1221⟩,⟨Z2032,(R Z5495 u86 86),Z2032,Z2032⟩,⟨(R Z2967 u62 62),Z6788,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u92 Z594 92),Z4470,(R (R Z7673 u40 40) u88 88),(R u92 Z594 92)⟩,⟨Z1468,(R Z5137 u78 78),Z1468,Z1468⟩,⟨(R u45 Z2306 45),(R Z5684 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,Z6943,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z7198,(R u1 Z42 1)⟩,⟨Z983,(R Z4802 u86 86),Z983,Z983⟩,⟨Z1620,Z5276,Z1620,Z1620⟩,⟨Z2626,Z6088,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),(R Z4050 u78 78),(R Z7426 u88 88),(R u65 Z232 65)⟩,⟨Z1151,Z4941,Z1151,Z1151⟩,⟨Z1883,Z5407,Z1883,Z1883⟩,⟨Z2819,(R Z6468 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z383,Z4270,(R Z7567 u88 88),Z383⟩,⟨Z1299,(R Z5072 u78 78),Z1299,Z1299⟩,⟨Z2088,Z5531,Z2088,Z2088⟩,⟨(R u45 Z3121 45),(R Z6820 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z683 16),Z4566,Z7710,(R u16 Z683 16)⟩,⟨Z1506,(R (R Z5162 u78 78) u124 124),Z1506,Z1506⟩,⟨(R u109 Z2326 109),(R Z5747 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z6967,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7229 u88 88),(R u1 Z89 1)⟩,⟨(R u92 Z1017 92),(R Z4837 u90 90),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2670,Z6198,Z2670,Z2670⟩⟩,⟨⟨Z277,Z4120,(R Z7455 u40 40),Z277⟩,⟨Z1168,Z4973,Z1168,Z1168⟩,⟨Z1962,(R (R Z5439 u86 86) u90 90),Z1962,Z1962⟩,⟨Z2839,Z6612,Z2839,Z2839⟩⟩,⟨⟨Z459,(R Z4332 u86 86),(R Z7599 u40 40),Z459⟩,⟨(R Z1328 u28 28),(R (R Z5093 u78 78) u86 86),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2177 u44 44) u46 46),(R Z5587 u90 90),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),(R Z6857 u40 40),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4728 u124 124),(R Z7797 u40 40),(R u16 Z778 16)⟩,⟨Z1536,(R Z5195 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2508 113),(R Z5783 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,(R Z7003 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z162,Z3810,Z7268,Z162⟩,⟨Z1065,Z4893,Z1065,Z1065⟩,⟨Z1780,(R (R Z5349 u90 90) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2718 113),Z6318,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,(R Z4160 u78 78),Z7483,Z328⟩,⟨Z1202,Z4998,Z1202,Z1202⟩,⟨Z1988,(R Z5464 u86 86),Z1988,Z1988⟩,⟨(R (R Z2888 u88 88) u128 128),Z6739,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z512,Z4382,(R (R Z7637 u40 40) u88 88),Z512⟩,⟨(R u92 Z1391 92),(R (R Z5115 u78 78) u90 90),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2227 107),(R Z5626 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3262 u128 128),Z6906,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4755 u78 78) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1585,(R Z5218 u86 86),Z1585,Z1585⟩,⟨(R u49 Z2525 49),Z5972,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3557,Z7032,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7070 u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4761 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1590,Z5224,Z1590,Z1590⟩,⟨(R u49 Z2530 49),Z5994,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z167,Z3821,(R Z7279 u40 40),Z167⟩,⟨(R Z1090 u86 86),(R Z4905 u78 78),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1807,Z5356,Z1807,Z1807⟩,⟨Z2731,Z6336,Z2731,Z2731⟩⟩,⟨⟨Z333,(R (R Z4178 u78 78) u124 124),Z7493,Z333⟩,⟨Z1207,(R Z5009 u124 124),Z1207,Z1207⟩,⟨Z1993,(R (R Z5470 u86 86) u124 124),Z1993,Z1993⟩,⟨Z2893,Z6757,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z545 107),Z4418,(R Z7653 u88 88),(R u107 Z545 107)⟩,⟨Z1404,(R (R Z5123 u78 78) u90 90),Z1404,Z1404⟩,⟨(R u107 Z2233 107),(R Z5649 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z6913,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7142,(R u65 Z29 65)⟩,⟨Z941,Z4785,Z941,Z941⟩,⟨Z1609,Z5257,Z1609,Z1609⟩,⟨(R u49 Z2579 49),(R Z6056 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z3882,Z7412,Z192⟩,⟨Z1108,(R Z4924 u90 90),Z1108,Z1108⟩,⟨Z1866,Z5378,Z1866,Z1866⟩,⟨Z2801,(R Z6426 u40 40),Z2801,Z2801⟩⟩,⟨⟨Z354,Z4232,Z7531,Z354⟩,⟨Z1227,(R Z5059 u78 78),Z1227,Z1227⟩,⟨Z2044,(R (R Z5507 u86 86) u124 124),Z2044,Z2044⟩,⟨Z2999,Z6797,Z2999,Z2999⟩⟩,⟨⟨(R Z613 u80 80),(R Z4502 u124 124),(R Z7679 u88 88),(R Z613 u80 80)⟩,⟨Z1490,(R Z5144 u78 78),Z1490,Z1490⟩,⟨(R u109 Z2314 109),(R Z5706 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z6951,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,Z7206,(R u65 Z63 65)⟩,⟨Z989,(R Z4807 u86 86),Z989,Z989⟩,⟨Z1627,(R Z5289 u124 124),Z1627,Z1627⟩,⟨Z2648,Z6120,Z2648,Z2648⟩⟩,⟨⟨Z249,(R Z4064 u86 86),(R Z7431 u88 88),Z249⟩,⟨Z1156,(R (R Z4953 u86 86) u90 90),Z1156,Z1156⟩,⟨Z1888,(R Z5419 u86 86),Z1888,Z1888⟩,⟨Z2827,(R Z6484 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4304 u124 124),(R Z7573 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1306,(R Z5077 u78 78),Z1306,Z1306⟩,⟨(R Z2099 u112 112),Z5545,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u109 Z3143 109),(R Z6826 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z729 16),Z4586,(R Z7776 u40 40),(R u16 Z729 16)⟩,⟨Z1516,(R (R Z5169 u78 78) u124 124),Z1516,Z1516⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z5758 u124 124),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3463,(R Z6975 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7234 u88 88),(R u65 Z116 65)⟩,⟨Z1025,(R Z4856 u124 124),Z1025,Z1025⟩,⟨Z1755,Z5328,Z1755,Z1755⟩,⟨(R Z2679 u124 124),Z6226,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4134 u78 78),(R Z7462 u40 40),(R (R Z297 u78 78) u86 86)⟩,⟨Z1189,(R Z4980 u90 90),Z1189,Z1189⟩,⟨Z1972,(R Z5445 u86 86),Z1972,Z1972⟩,⟨(R u64 Z2845 64),Z6714,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z475,(R Z4348 u86 86),(R Z7606 u40 40),Z475⟩,⟨Z1371,(R (R Z5101 u78 78) u86 86),Z1371,Z1371⟩,⟨Z2200,(R Z5604 u90 90),Z2200,Z2200⟩,⟨(R u126 Z3209 126),(R Z6870 u40 40),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4740,(R Z7833 u40 40),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1572,Z5201,Z1572,Z1572⟩,⟨(R u113 Z2514 113),Z5827,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3517,Z7009,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7091,(R u1 Z12 1)⟩,⟨Z897,(R Z4767 u78 78),Z897,Z897⟩,⟨Z1596,Z5234,Z1596,Z1596⟩,⟨(R u113 Z2550 113),Z6010,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z3830,Z7398,Z178⟩,⟨Z1096,(R Z4909 u78 78),Z1096,Z1096⟩,⟨(R u107 Z1827 107),Z5362,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2755 u62 62),Z6350,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z340,(R Z4188 u78 78),(R Z7501 u88 88),Z340⟩,⟨Z1211,Z5017,Z1211,Z1211⟩,⟨(R (R Z2017 u40 40) u47 47),(R Z5477 u86 86),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R u113 Z2930 113),Z6779,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4428 u90 90),(R Z7657 u88 88),(R u107 Z554 107)⟩,⟨(R u92 Z1447 92),(R Z5128 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2238 107),(R Z5660 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R u48 Z3283 48) 64),(R Z6934 u88 88),(R u64 (R u48 Z3283 48) 64),(R u64 (R u48 Z3283 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7190 u88 88),(R u65 Z34 65)⟩,⟨Z959,Z4792,Z959,Z959⟩,⟨Z1613,(R Z5265 u124 124),Z1613,Z1613⟩,⟨(R u113 Z2604 113),Z6070,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3988,(R Z7417 u40 40),(R u1 Z200 1)⟩,⟨Z1112,Z4929,Z1112,Z1112⟩,⟨Z1875,Z5383,Z1875,Z1875⟩,⟨Z2810,Z6440,Z2810,Z2810⟩⟩,⟨⟨Z359,(R Z4254 u86 86),Z7535,Z359⟩,⟨Z1275,(R Z5063 u78 78),Z1275,Z1275⟩,⟨Z2076,(R Z5517 u90 90),Z2076,Z2076⟩,⟨(R u107 Z3041 107),(R Z6806 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4542 u124 124),Z7697,(R u109 Z657 109)⟩,⟨Z1496,(R Z5149 u78 78),Z1496,Z1496⟩,⟨(R u109 Z2319 109),Z5716,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,Z6957,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,Z7216,(R u65 Z67 65)⟩,⟨Z995,Z4816,Z995,Z995⟩,⟨(R u16 Z1639 16),Z5302,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2652,Z6160,Z2652,Z2652⟩⟩,⟨⟨Z262,(R Z4072 u90 90),Z7437,Z262⟩,⟨Z1160,(R Z4960 u86 86),Z1160,Z1160⟩,⟨(R u109 Z1918 109),(R Z5425 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2831,Z6582,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4318 u86 86) u90 90),Z7580,(R u1 Z414 1)⟩,⟨Z1315,(R (R Z5085 u78 78) u124 124),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5563 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3151 109),Z6835,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z764,(R Z4664 u124 124),(R Z7782 u40 40),Z764⟩,⟨Z1520,(R (R Z5180 u78 78) u124 124),Z1520,Z1520⟩,⟨(R u49 Z2490 49),(R Z5765 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R Z6979 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7240,(R u65 Z127 65)⟩,⟨(R u92 Z1035 92),Z4864,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1771,(R Z5337 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2688 49),Z6300,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z308,(R Z4142 u78 78),Z7472,Z308⟩,⟨Z1193,(R Z4984 u90 90),Z1193,Z1193⟩,⟨Z1979,(R (R Z5451 u86 86) u124 124),Z1979,Z1979⟩,⟨Z2853,(R Z6719 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z484,(R (R Z4359 u86 86) u124 124),(R Z7621 u40 40),Z484⟩,⟨(R Z1383 u28 28),(R Z5105 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2204,(R Z5611 u90 90),Z2204,Z2204⟩,⟨(R Z3237 u47 47),(R Z6889 u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z4747,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1576,(R Z5208 u86 86),Z1576,Z1576⟩,⟨(R u113 Z2518 113),Z5859,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3545,(R Z7016 u40 40),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R (R Z7112 u40 40) u88 88),(R u65 Z20 65)⟩,⟨Z906,Z4772,Z906,Z906⟩,⟨Z1601,(R Z5243 u90 90),Z1601,Z1601⟩,⟨(R u113 Z2554 113),Z6034,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z184,Z3858,Z7403,Z184⟩,⟨Z1100,(R Z4913 u78 78),Z1100,Z1100⟩,⟨Z1837,Z5367,Z1837,Z1837⟩,⟨Z2763,Z6384,Z2763,Z2763⟩⟩,⟨⟨Z346,(R Z4202 u90 90),(R Z7507 u88 88),Z346⟩,⟨Z1215,Z5043,Z1215,Z1215⟩,⟨Z2025,(R (R Z5485 u86 86) u124 124),Z2025,Z2025⟩,⟨Z2946,Z6784,Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4460 u90 90) u124 124),(R Z7665 u88 88),Z565⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R Z5132 u78 78),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u107 Z2270 107),Z5671,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3319,(R Z6940 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z7195,(R u1 Z39 1)⟩,⟨Z969,(R Z4799 u86 86),Z969,Z969⟩,⟨Z1617,Z5271,Z1617,Z1617⟩,⟨(R u113 Z2614 113),Z6082,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4046,Z7421,(R u65 Z226 65)⟩,⟨Z1148,Z4936,Z1148,Z1148⟩,⟨Z1880,Z5396,Z1880,Z1880⟩,⟨Z2816,(R Z6462 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z367 16),(R Z4264 u90 90),(R Z7552 u40 40),(R u16 Z367 16)⟩,⟨Z1292,(R Z5067 u78 78),Z1292,Z1292⟩,⟨Z2082,Z5526,Z2082,Z2082⟩,⟨(R Z3047 u124 124),Z6814,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4556,Z7703,(R u109 Z664 109)⟩,⟨Z1500,(R (R Z5154 u78 78) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z5739,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,Z6963,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,Z7223,(R u65 Z71 65)⟩,⟨Z1002,(R Z4828 u90 90),Z1002,Z1002⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R Z5313 u86 86),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2661,Z6182,Z2661,Z2661⟩⟩,⟨⟨Z270,Z4080,Z7442,Z270⟩,⟨Z1164,(R Z4966 u90 90),Z1164,Z1164⟩,⟨Z1939,(R (R Z5432 u86 86) u90 90),Z1939,Z1939⟩,⟨Z2836,Z6588,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z446 65),(R Z4326 u86 86),Z7586,(R u65 Z446 65)⟩,⟨Z1325,(R (R Z5090 u78 78) u86 86),Z1325,Z1325⟩,⟨Z2155,(R Z5581 u124 124),Z2155,Z2155⟩,⟨(R u126 Z3201 126),Z6851,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4712 u124 124),Z7788,(R Z774 u80 80)⟩,⟨Z1525,(R (R Z5191 u78 78) u124 124),Z1525,Z1525⟩,⟨(R u49 Z2505 49),Z5775,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z6988,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R Z7259 u40 40),Z141⟩,⟨Z1046,(R Z4880 u124 124),Z1046,Z1046⟩,⟨Z1777,(R Z5343 u90 90),Z1777,Z1777⟩,⟨(R u113 Z2712 113),Z6308,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z317,(R Z4150 u78 78),(R Z7477 u40 40),Z317⟩,⟨(R Z1197 u88 88),(R Z4990 u90 90),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1984,(R Z5460 u86 86),Z1984,Z1984⟩,⟨Z2869,Z6726,Z2869,Z2869⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4372 u90 90),(R Z7634 u88 88),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1388 92),(R Z5111 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2224 43),(R Z5621 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3258 u128 128),Z6903,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4752 u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1582,(R Z5212 u86 86),Z1582,Z1582⟩,⟨Z2522,Z5956,Z2522,Z2522⟩,⟨Z3551,Z7027,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3610,Z7138,(R u65 Z24 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4780,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1605,Z5248,Z1605,Z1605⟩,⟨(R u113 Z2558 113),Z6048,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z188,Z3866,Z7407,Z188⟩,⟨Z1104,(R Z4920 u78 78),Z1104,Z1104⟩,⟨Z1853,Z5373,Z1853,Z1853⟩,⟨(R u126 Z2774 126),Z6414,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z350,Z4212,Z7514,Z350⟩,⟨Z1223,Z5053,Z1223,Z1223⟩,⟨Z2035,(R (R Z5496 u86 86) u124 124),Z2035,Z2035⟩,⟨(R Z2971 u62 62),Z6789,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u92 Z599 92),Z4472,(R (R Z7674 u40 40) u88 88),(R u92 Z599 92)⟩,⟨Z1471,(R Z5138 u78 78),Z1471,Z1471⟩,⟨(R u45 Z2308 45),Z5694,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3327,Z6944,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,Z7199,(R u1 Z43 1)⟩,⟨Z984,(R Z4803 u86 86),Z984,Z984⟩,⟨Z1621,(R Z5282 u124 124),Z1621,Z1621⟩,⟨Z2628,Z6092,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),(R Z4051 u78 78),(R Z7427 u88 88),(R u65 Z233 65)⟩,⟨Z1152,Z4943,Z1152,Z1152⟩,⟨Z1884,(R Z5412 u124 124),Z1884,Z1884⟩,⟨Z2820,(R Z6474 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z386,Z4272,(R Z7569 u88 88),Z386⟩,⟨(R Z1301 u90 90),(R (R Z5073 u78 78) u86 86),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2091,Z5532,Z2091,Z2091⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6821 u88 88),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u16 Z685 16),Z4568,(R Z7721 u40 40),(R u16 Z685 16)⟩,⟨Z1507,(R Z5164 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z5749,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3454,Z6969,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7230 u88 88),(R u1 Z91 1)⟩,⟨Z1018,(R Z4846 u124 124),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2673,Z6200,Z2673,Z2673⟩⟩,⟨⟨Z286,(R Z4124 u78 78),Z7456,Z286⟩,⟨Z1185,Z4975,Z1185,Z1185⟩,⟨(R (R Z1964 u40 40) u46 46),(R (R (R Z5440 u86 86) u90 90) u124 124),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨Z2840,Z6618,Z2840,Z2840⟩⟩,⟨⟨Z465,(R Z4337 u86 86),Z7600,Z465⟩,⟨(R Z1330 u28 28),(R (R Z5095 u78 78) u86 86),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2178 u44 44) u46 46),(R Z5594 u90 90),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6859,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4733 u78 78),Z7799,(R u16 Z779 16)⟩,⟨Z1540,Z5196,Z1540,Z1540⟩,⟨(R u113 Z2509 113),Z5785,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,Z7004,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z163,Z3811,Z7269,Z163⟩,⟨Z1082,(R Z4898 u124 124),Z1082,Z1082⟩,⟨Z1781,(R Z5351 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2719 113),Z6320,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z329,(R Z4164 u78 78),Z7484,Z329⟩,⟨Z1203,(R Z4999 u124 124),Z1203,Z1203⟩,⟨Z1989,(R Z5465 u86 86),Z1989,Z1989⟩,⟨(R Z2889 u88 88),(R Z6742 u40 40),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 Z519 43),Z4384,(R Z7638 u88 88),(R u43 Z519 43)⟩,⟨(R u92 Z1392 92),(R (R Z5116 u78 78) u90 90),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2228 107),(R (R Z5629 u90 90) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3263,Z6908,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,(R (R Z5219 u86 86) u124 124),Z1586,Z1586⟩,⟨(R u49 Z2526 49),Z5976,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3563,(R Z7041 u88 88),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7073,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4762 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,Z5225,Z1591,Z1591⟩,⟨(R u49 Z2531 49),Z5998,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,Z3822,(R Z7281 u40 40),Z172⟩,⟨(R Z1091 u86 86),(R (R Z4906 u78 78) u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u107 Z1815 107),Z5357,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2734,Z6340,Z2734,Z2734⟩⟩,⟨⟨Z334,(R (R Z4179 u78 78) u124 124),Z7496,Z334⟩,⟨Z1208,Z5011,Z1208,Z1208⟩,⟨Z1994,(R Z5472 u86 86),Z1994,Z1994⟩,⟨(R u49 Z2902 49),(R Z6758 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4422 u90 90),(R (R Z7654 u40 40) u88 88),(R u107 Z547 107)⟩,⟨Z1412,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R (R Z5651 u90 90) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u48 Z3274 48) 64),Z6915,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7167,(R u65 Z30 65)⟩,⟨Z945,Z4787,Z945,Z945⟩,⟨Z1610,Z5258,Z1610,Z1610⟩,⟨(R u49 Z2588 49),Z6058,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z193,Z3883,Z7414,Z193⟩,⟨Z1109,Z4925,Z1109,Z1109⟩,⟨Z1869,(R Z5379 u124 124),Z1869,Z1869⟩,⟨Z2805,Z6430,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z355 16),Z4240,Z7532,(R u16 Z355 16)⟩,⟨Z1255,(R (R Z5060 u78 78) u90 90),Z1255,Z1255⟩,⟨Z2046,(R Z5509 u90 90),Z2046,Z2046⟩,⟨(R u43 Z3009 43),Z6798,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z618,(R Z4504 u124 124),(R Z7682 u88 88),Z618⟩,⟨Z1493,(R (R Z5145 u78 78) u124 124),Z1493,Z1493⟩,⟨(R u109 Z2315 109),Z5711,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,(R Z6953 u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,Z7211,(R u65 Z64 65)⟩,⟨Z990,(R Z4809 u86 86),Z990,Z990⟩,⟨(R u16 Z1633 16),Z5291,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2649,(R Z6124 u88 88),Z2649,Z2649⟩⟩,⟨⟨Z251,Z4066,(R Z7432 u88 88),Z251⟩,⟨Z1157,(R Z4954 u86 86),Z1157,Z1157⟩,⟨Z1889,(R Z5420 u86 86),Z1889,Z1889⟩,⟨Z2828,Z6572,Z2828,Z2828⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4312,(R Z7574 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1312,(R Z5078 u78 78),Z1312,Z1312⟩,⟨(R Z2100 u112 112),Z5547,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u109 Z3145 109),Z6830,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z732 16),Z4588,Z7777,(R u16 Z732 16)⟩,⟨Z1517,(R Z5171 u78 78),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5760,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3465,(R (R Z6976 u40 40) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7235 u88 88),(R u65 Z117 65)⟩,⟨(R u92 Z1029 92),Z4858,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1756,Z5329,Z1756,Z1756⟩,⟨(R Z2680 u124 124),Z6294,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4136 u78 78),Z7463,(R (R Z298 u78 78) u86 86)⟩,⟨Z1190,(R Z4981 u90 90),Z1190,Z1190⟩,⟨Z1973,(R Z5446 u86 86),Z1973,Z1973⟩,⟨Z2847,Z6716,Z2847,Z2847⟩⟩,⟨⟨Z478,(R Z4354 u86 86),Z7608,Z478⟩,⟨Z1378,(R (R Z5102 u78 78) u90 90),Z1378,Z1378⟩,⟨Z2201,(R (R Z5605 u90 90) u124 124),Z2201,Z2201⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6871 u40 40),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4741,(R Z7834 u40 40),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1573,Z5204,Z1573,Z1573⟩,⟨(R u113 Z2515 113),(R Z5832 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,Z7011,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7096,(R u1 Z14 1)⟩,⟨Z901,Z4768,Z901,Z901⟩,⟨Z1597,(R Z5235 u90 90),Z1597,Z1597⟩,⟨(R u113 Z2551 113),Z6012,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z179,Z3842,(R Z7399 u88 88),Z179⟩,⟨Z1097,(R Z4910 u78 78),Z1097,Z1097⟩,⟨(R u107 Z1828 107),Z5364,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2756 u62 62),Z6352,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z341,(R Z4194 u86 86),(R Z7503 u88 88),Z341⟩,⟨Z1212,(R Z5018 u124 124),Z1212,Z1212⟩,⟨(R (R Z2018 u40 40) u47 47),(R (R Z5478 u86 86) u124 124),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R u113 Z2934 113),Z6780,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4432 u90 90),(R Z7658 u88 88),(R u107 Z556 107)⟩,⟨(R u92 Z1456 92),(R Z5129 u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2239 107),Z5662,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u48 Z3284 48) 64),Z6935,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7191,Z35⟩,⟨Z960,Z4795,Z960,Z960⟩,⟨Z1614,Z5267,Z1614,Z1614⟩,⟨(R u113 Z2605 113),Z6072,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3996,Z7418,(R u1 Z206 1)⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨Z1876,Z5384,Z1876,Z1876⟩,⟨Z2811,Z6442,Z2811,Z2811⟩⟩,⟨⟨(R u16 Z361 16),(R Z4256 u86 86),Z7536,(R u16 Z361 16)⟩,⟨Z1276,(R Z5064 u78 78),Z1276,Z1276⟩,⟨Z2078,(R (R Z5518 u90 90) u124 124),Z2078,Z2078⟩,⟨(R u107 Z3042 107),Z6809,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4544 u124 124),(R Z7699 u40 40),(R u109 Z659 109)⟩,⟨Z1497,(R Z5150 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2320 109),(R Z5722 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z6959 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,Z7218,(R u65 Z68 65)⟩,⟨Z996,Z4822,Z996,Z996⟩,⟨(R u64 (R u16 Z1641 16) 64),(R Z5307 u124 124),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2653,Z6174,Z2653,Z2653⟩⟩,⟨⟨Z263,Z4074,(R Z7438 u40 40),Z263⟩,⟨Z1161,(R Z4962 u86 86),Z1161,Z1161⟩,⟨(R u109 Z1924 109),(R (R Z5428 u86 86) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2833,Z6584,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4320 u86 86) u90 90),(R Z7582 u40 40),(R u65 Z434 65)⟩,⟨Z1316,(R Z5087 u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5569 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z3189 126),Z6848,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z767,Z4672,(R Z7783 u40 40),Z767⟩,⟨Z1521,(R Z5182 u78 78),Z1521,Z1521⟩,⟨(R u49 Z2491 49),Z5767,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z6980 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7242 u40 40),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),(R Z4865 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1772,Z5339,Z1772,Z1772⟩,⟨(R u49 Z2693 49),(R Z6302 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z309,(R Z4144 u78 78),(R Z7474 u40 40),Z309⟩,⟨Z1194,(R Z4985 u90 90),Z1194,Z1194⟩,⟨Z1981,(R Z5453 u86 86),Z1981,Z1981⟩,⟨(R u64 Z2855 64),Z6722,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z489,(R (R Z4360 u86 86) u124 124),Z7623,Z489⟩,⟨(R Z1384 u28 28),(R Z5107 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2206,(R Z5613 u90 90),Z2206,Z2206⟩,⟨Z3250,Z6892,Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R Z4748 u124 124),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1577,(R (R Z5209 u86 86) u90 90),Z1577,Z1577⟩,⟨(R u113 Z2519 113),(R Z5861 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3546,Z7018,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R Z7114 u88 88),(R u65 Z21 65)⟩,⟨Z907,Z4773,Z907,Z907⟩,⟨Z1602,(R (R Z5244 u90 90) u124 124),Z1602,Z1602⟩,⟨(R u113 Z2555 113),Z6042,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z185,Z3859,Z7404,Z185⟩,⟨Z1101,(R Z4915 u78 78),Z1101,Z1101⟩,⟨Z1840,Z5369,Z1840,Z1840⟩,⟨(R u126 Z2768 126),(R Z6402 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z347,(R Z4204 u90 90),(R Z7508 u88 88),Z347⟩,⟨Z1217,(R Z5044 u124 124),Z1217,Z1217⟩,⟨Z2026,(R Z5487 u86 86),Z2026,Z2026⟩,⟨Z2956,Z6786,Z2956,Z2956⟩⟩,⟨⟨(R u16 Z576 16),(R Z4466 u90 90),(R (R Z7667 u40 40) u88 88),(R u16 Z576 16)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R Z5134 u78 78),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u107 Z2272 107),(R Z5677 u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3320,Z6941,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R Z7196 u40 40),(R u1 Z40 1)⟩,⟨Z971,(R (R Z4800 u86 86) u90 90),Z971,Z971⟩,⟨Z1618,Z5273,Z1618,Z1618⟩,⟨(R u113 Z2616 113),Z6084,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4048,(R Z7423 u88 88),(R u65 Z227 65)⟩,⟨Z1149,(R Z4937 u86 86),Z1149,Z1149⟩,⟨Z1881,(R Z5400 u124 124),Z1881,Z1881⟩,⟨Z2817,(R Z6464 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z370 16),Z4266,Z7557,(R u16 Z370 16)⟩,⟨Z1293,(R Z5069 u78 78),Z1293,Z1293⟩,⟨Z2085,Z5528,Z2085,Z2085⟩,⟨(R u64 Z3063 64),Z6815,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4560,Z7707,(R Z665 u78 78)⟩,⟨Z1501,(R Z5156 u78 78),Z1501,Z1501⟩,⟨(R u109 Z2324 109),(R Z5740 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,Z6964,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,Z3716,Z7225,Z87⟩,⟨Z1005,(R Z4834 u90 90),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5314 u86 86) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2666,(R Z6186 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z272,Z4084,Z7453,Z272⟩,⟨Z1166,Z4967,Z1166,Z1166⟩,⟨Z1943,(R (R Z5433 u86 86) u90 90),Z1943,Z1943⟩,⟨Z2837,Z6594,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z449 65),(R Z4328 u86 86),Z7597,(R u65 Z449 65)⟩,⟨Z1326,(R (R Z5091 u78 78) u86 86),Z1326,Z1326⟩,⟨Z2175,Z5583,Z2175,Z2175⟩,⟨(R u126 Z3202 126),Z6852,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4718,Z7791,(R Z775 u80 80)⟩,⟨Z1527,(R Z5193 u86 86),Z1527,Z1527⟩,⟨(R u113 Z2506 113),(R Z5776 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,Z6990,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z159,Z3799,Z7261,Z159⟩,⟨Z1063,Z4882,Z1063,Z1063⟩,⟨Z1778,(R Z5346 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2713 113),Z6314,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,(R Z4152 u78 78),Z7479,Z320⟩,⟨(R Z1198 u88 88),Z4994,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1985,(R (R Z5461 u86 86) u124 124),Z1985,Z1985⟩,⟨Z2872,Z6727,Z2872,Z2872⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4374,(R Z7635 u88 88),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 Z1389 92),(R (R Z5112 u78 78) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R Z5622 u90 90) u124 124),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R Z3260 u128 128),Z6904,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 Z798 16),(R (R Z4753 u78 78) u86 86),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1583,(R Z5213 u86 86),Z1583,Z1583⟩,⟨(R u49 Z2523 49),Z5962,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3553,Z7029,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z7139 u40 40),(R u65 Z25 65)⟩,⟨(R Z932 u86 86),(R Z4781 u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1606,Z5252,Z1606,Z1606⟩,⟨Z2575,Z6050,Z2575,Z2575⟩⟩,⟨⟨Z189,Z3868,Z7408,Z189⟩,⟨Z1105,Z4921,Z1105,Z1105⟩,⟨(R (R Z1858 u40 40) u44 44),Z5374,(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨(R u126 Z2777 126),Z6416,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z351,Z4214,Z7517,Z351⟩,⟨Z1224,(R Z5055 u124 124),Z1224,Z1224⟩,⟨Z2038,(R Z5498 u86 86),Z2038,Z2038⟩,⟨(R u126 Z2978 126),Z6791,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u92 Z605 92),Z4476,(R (R Z7675 u40 40) u88 88),(R u92 Z605 92)⟩,⟨Z1477,(R Z5139 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2310 45),(R Z5695 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,Z6946,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7200,(R u1 Z44 1)⟩,⟨Z985,(R Z4804 u86 86),Z985,Z985⟩,⟨Z1622,Z5284,Z1622,Z1622⟩,⟨Z2645,Z6094,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),(R Z4052 u78 78),(R (R Z7428 u40 40) u88 88),(R u65 Z237 65)⟩,⟨Z1153,(R Z4949 u124 124),Z1153,Z1153⟩,⟨Z1885,Z5414,Z1885,Z1885⟩,⟨Z2821,(R Z6476 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z392,Z4274,(R Z7570 u88 88),Z392⟩,⟨(R Z1302 u90 90),(R Z5074 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2094,Z5538,Z2094,Z2094⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z6823 u40 40) u88 88),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z688,Z4576,Z7769,Z688⟩,⟨Z1509,(R Z5165 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2328 109),(R Z5751 u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R Z6971 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7231 u88 88),(R u1 Z92 1)⟩,⟨Z1019,Z4848,Z1019,Z1019⟩,⟨Z1731,(R (R Z5324 u86 86) u124 124),Z1731,Z1731⟩,⟨(R Z2675 u124 124),Z6206,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4128 u78 78),Z7457,(R (R Z294 u78 78) u86 86)⟩,⟨Z1186,(R Z4976 u124 124),Z1186,Z1186⟩,⟨(R (R Z1965 u40 40) u46 46),(R (R Z5442 u86 86) u90 90),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨Z2841,Z6620,Z2841,Z2841⟩⟩,⟨⟨Z469,(R Z4338 u86 86),Z7601,Z469⟩,⟨(R Z1331 u28 28),(R (R Z5096 u78 78) u86 86),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R Z2179 u44 44),(R (R Z5595 u90 90) u124 124),(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R (R u126 Z3206 126) u128 128),Z6860,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u16 Z780 16),Z4734,Z7808,(R u16 Z780 16)⟩,⟨(R Z1541 u62 62),Z5197,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u113 Z2511 113),(R Z5787 u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,Z7005,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3813,Z7270,Z164⟩,⟨Z1083,Z4900,Z1083,Z1083⟩,⟨Z1782,Z5352,Z1782,Z1782⟩,⟨(R u113 Z2720 113),Z6330,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,(R Z4168 u78 78),(R Z7489 u88 88),Z330⟩,⟨Z1204,Z5001,Z1204,Z1204⟩,⟨Z1990,(R Z5466 u86 86),Z1990,Z1990⟩,⟨(R (R Z2890 u88 88) u128 128),Z6749,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4398,(R Z7639 u88 88),(R u43 Z522 43)⟩,⟨(R u92 Z1394 92),(R (R Z5117 u78 78) u90 90),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2229 107),(R (R Z5635 u90 90) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3269 64),Z6909,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4757 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1587,(R Z5221 u86 86),Z1587,Z1587⟩,⟨(R u49 Z2527 49),Z5978,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,Z7049,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7078,(R u1 Z8 1)⟩,⟨Z883,(R Z4764 u78 78),Z883,Z883⟩,⟨Z1592,Z5229,Z1592,Z1592⟩,⟨(R u49 Z2532 49),(R Z6006 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z173,Z3823,Z7283,Z173⟩,⟨(R Z1093 u86 86),(R Z4907 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1818 107),Z5359,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2744,Z6342,Z2744,Z2744⟩⟩,⟨⟨Z335,(R (R Z4180 u78 78) u124 124),Z7497,Z335⟩,⟨Z1209,Z5013,Z1209,Z1209⟩,⟨Z1995,(R Z5473 u86 86),Z1995,Z1995⟩,⟨(R u113 Z2921 113),Z6760,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4424 u90 90),(R Z7655 u88 88),(R u107 Z548 107)⟩,⟨(R u92 Z1444 92),(R (R Z5126 u78 78) u90 90),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2236 107),Z5657,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 (R u48 Z3281 48) 64),Z6932,(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7188,(R u65 Z31 65)⟩,⟨Z957,Z4788,Z957,Z957⟩,⟨Z1611,Z5262,Z1611,Z1611⟩,⟨(R u113 Z2602 113),Z6066,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,(R Z3980 u78 78),Z7415,Z194⟩,⟨Z1110,Z4926,Z1110,Z1110⟩,⟨Z1873,Z5381,Z1873,Z1873⟩,⟨Z2807,Z6434,Z2807,Z2807⟩⟩,⟨⟨Z356,(R Z4244 u124 124),(R Z7533 u40 40),Z356⟩,⟨Z1258,(R Z5061 u78 78),Z1258,Z1258⟩,⟨Z2047,(R Z5510 u90 90),Z2047,Z2047⟩,⟨(R u43 Z3018 43),(R Z6800 u40 40),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z628 45),Z4510,(R Z7683 u88 88),(R u45 Z628 45)⟩,⟨Z1494,(R Z5147 u78 78),Z1494,Z1494⟩,⟨(R u109 Z2316 109),Z5713,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z6954,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7213,(R u65 Z65 65)⟩,⟨Z992,(R (R Z4810 u86 86) u124 124),Z992,Z992⟩,⟨(R u64 Z1634 64),Z5299,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2650,Z6138,Z2650,Z2650⟩⟩,⟨⟨Z258,Z4068,Z7435,Z258⟩,⟨Z1158,(R Z4955 u86 86),Z1158,Z1158⟩,⟨(R u45 Z1892 45),(R Z5423 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2829,Z6574,Z2829,Z2829⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4314 u86 86),(R Z7576 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1313,(R Z5079 u78 78),Z1313,Z1313⟩,⟨(R Z2101 u112 112),(R Z5548 u124 124),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u109 Z3147 109),Z6832,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4612 u124 124),Z7778,(R Z750 u47 47)⟩,⟨Z1518,(R (R Z5175 u78 78) u124 124),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5762,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3467,(R Z6977 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z7236 u88 88),(R u65 Z125 65)⟩,⟨(R u92 Z1030 92),Z4860,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1768,Z5330,Z1768,Z1768⟩,⟨Z2681,Z6296,Z2681,Z2681⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4138 u78 78) u90 90),Z7464,(R (R Z299 u78 78) u86 86)⟩,⟨Z1191,(R Z4982 u90 90),Z1191,Z1191⟩,⟨Z1975,(R Z5448 u86 86),Z1975,Z1975⟩,⟨(R u64 Z2849 64),Z6717,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z479,(R (R Z4357 u86 86) u124 124),Z7610,Z479⟩,⟨(R Z1381 u28 28),(R Z5103 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2202,(R Z5607 u90 90),Z2202,Z2202⟩,⟨Z3211,(R Z6872 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z788 16),Z4743,(R Z7837 u40 40),(R u16 Z788 16)⟩,⟨Z1574,(R Z5205 u124 124),Z1574,Z1574⟩,⟨(R u113 Z2516 113),Z5834,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3521,Z7012,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7098,(R u1 Z18 1)⟩,⟨Z904,(R Z4769 u86 86),Z904,Z904⟩,⟨Z1599,(R Z5236 u90 90),Z1599,Z1599⟩,⟨(R u113 Z2552 113),Z6014,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z3847,Z7400,Z180⟩,⟨Z1098,(R Z4911 u78 78),Z1098,Z1098⟩,⟨(R u107 Z1830 107),Z5365,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2757,(R Z6356 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z343,(R Z4196 u86 86),(R Z7504 u88 88),Z343⟩,⟨Z1213,Z5020,Z1213,Z1213⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z5480 u86 86),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R u113 Z2937 113),(R Z6781 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4454 u90 90),(R (R Z7661 u40 40) u88 88),(R u107 Z557 107)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R Z5130 u78 78),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u107 Z2240 107),Z5668,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3317,Z6937,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7193,(R u1 Z36 1)⟩,⟨Z967,(R Z4796 u124 124),Z967,Z967⟩,⟨Z1615,Z5268,Z1615,Z1615⟩,⟨(R u113 Z2612 113),Z6074,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4000 u90 90),Z7419,(R u65 Z221 65)⟩,⟨Z1114,Z4933,Z1114,Z1114⟩,⟨Z1877,Z5389,Z1877,Z1877⟩,⟨Z2812,(R Z6458 u88 88),Z2812,Z2812⟩⟩,⟨⟨(R u16 Z364 16),Z4258,(R Z7540 u40 40),(R u16 Z364 16)⟩,⟨Z1279,(R Z5065 u78 78),Z1279,Z1279⟩,⟨Z2079,(R Z5520 u90 90),Z2079,Z2079⟩,⟨(R u107 Z3044 107),Z6810,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4550,Z7701,(R u109 Z660 109)⟩,⟨Z1498,(R Z5151 u78 78),Z1498,Z1498⟩,⟨(R u109 Z2321 109),Z5724,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,Z6960,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,Z7219,(R u65 Z69 65)⟩,⟨Z999,(R Z4823 u124 124),Z999,Z999⟩,⟨(R u64 (R u16 Z1645 16) 64),Z5309,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨Z2654,Z6176,Z2654,Z2654⟩⟩,⟨⟨Z267,Z4076,Z7439,Z267⟩,⟨Z1162,(R (R Z4963 u86 86) u124 124),Z1162,Z1162⟩,⟨(R u109 Z1925 109),(R Z5430 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2834,Z6585,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),(R Z4322 u86 86),Z7583,(R u65 Z437 65)⟩,⟨Z1317,(R (R Z5088 u78 78) u86 86),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5574 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z3191 126),Z6849,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4684 u124 124),(R Z7784 u40 40),(R Z772 u80 80)⟩,⟨Z1522,(R (R Z5187 u78 78) u124 124),Z1522,Z1522⟩,⟨(R u49 Z2495 49),(R Z5771 u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,Z6984,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,Z7244,(R u65 Z130 65)⟩,⟨Z1042,Z4867,Z1042,Z1042⟩,⟨Z1774,(R Z5340 u90 90),Z1774,Z1774⟩,⟨(R u49 Z2694 49),(R Z6304 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z310,(R Z4146 u78 78),(R Z7475 u40 40),Z310⟩,⟨(R Z1195 u88 88),(R Z4987 u90 90),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1982,(R Z5456 u86 86),Z1982,Z1982⟩,⟨(R u64 Z2858 64),Z6723,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z500,(R Z4366 u86 86),Z7628,Z500⟩,⟨(R Z1385 u28 28),(R Z5108 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2218 43),(R (R Z5614 u90 90) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3252,(R Z6895 u40 40),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4750,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1580,(R Z5210 u86 86),Z1580,Z1580⟩,⟨(R u113 Z2520 113),(R Z5870 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3547,(R Z7022 u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,Z7119,(R u65 Z22 65)⟩,⟨Z925,Z4774,Z925,Z925⟩,⟨Z1603,(R Z5246 u90 90),Z1603,Z1603⟩,⟨(R u113 Z2556 113),Z6044,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z186,Z3861,(R Z7405 u40 40),Z186⟩,⟨Z1102,(R Z4917 u78 78),Z1102,Z1102⟩,⟨Z1841,(R Z5370 u124 124),Z1841,Z1841⟩,⟨(R u126 Z2771 126),(R Z6404 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z348,Z4206,(R Z7510 u88 88),Z348⟩,⟨Z1218,Z5046,Z1218,Z1218⟩,⟨Z2028,(R (R Z5491 u86 86) u124 124),Z2028,Z2028⟩,⟨Z2962,(R Z6787 u40 40),Z2962,Z2962⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4468 u90 90),(R Z7669 u88 88),(R (R Z589 u28 28) u44 44)⟩,⟨Z1466,(R (R Z5135 u78 78) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z5679,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3322,Z6942,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,Z7197,(R u1 Z41 1)⟩,⟨Z980,(R Z4801 u86 86),Z980,Z980⟩,⟨Z1619,(R Z5274 u124 124),Z1619,Z1619⟩,⟨(R u113 Z2617 113),Z6086,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4049 u78 78),(R Z7425 u88 88),(R u65 Z231 65)⟩,⟨Z1150,Z4938,Z1150,Z1150⟩,⟨Z1882,Z5402,Z1882,Z1882⟩,⟨Z2818,(R Z6466 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z380,Z4268,Z7561,Z380⟩,⟨Z1296,(R (R Z5070 u78 78) u124 124),Z1296,Z1296⟩,⟨Z2087,(R Z5529 u124 124),Z2087,Z2087⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6818 u88 88),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u16 Z682 16),Z4564,Z7708,(R u16 Z682 16)⟩,⟨Z1503,(R Z5161 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z5742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,Z6966,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7227 u88 88),Z88⟩,⟨Z1008,(R (R Z4835 u90 90) u124 124),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2667,(R Z6188 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z273,(R Z4112 u124 124),Z7454,Z273⟩,⟨Z1167,Z4968,Z1167,Z1167⟩,⟨Z1950,(R (R Z5435 u86 86) u90 90),Z1950,Z1950⟩,⟨Z2838,Z6596,Z2838,Z2838⟩⟩,⟨⟨Z455,(R Z4330 u86 86),Z7598,Z455⟩,⟨Z1327,(R (R Z5092 u78 78) u86 86),Z1327,Z1327⟩,⟨(R (R Z2176 u44 44) u46 46),(R Z5585 u124 124),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R u126 Z3203 126),Z6853,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z776,Z4720,Z7792,Z776⟩,⟨Z1530,Z5194,Z1530,Z1530⟩,⟨(R u113 Z2507 113),Z5778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z7002,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3800,Z7263,Z160⟩,⟨Z1064,(R Z4891 u124 124),Z1064,Z1064⟩,⟨Z1779,(R Z5348 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2714 113),Z6316,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,(R Z4156 u78 78),Z7481,Z321⟩,⟨(R Z1199 u88 88),Z4996,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1986,(R Z5463 u86 86),Z1986,Z1986⟩,⟨Z2878,(R Z6736 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4376,(R Z7636 u88 88),(R (R Z511 u78 78) u90 90)⟩,⟨(R u92 Z1390 92),(R Z5114 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2226 107),(R Z5624 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3261 u128 128),(R Z6905 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4754 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,(R Z5216 u86 86),Z1584,Z1584⟩,⟨(R u49 Z2524 49),Z5970,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,Z7031,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,Z7140,(R u65 Z27 65)⟩,⟨(R (R Z934 u86 86) u90 90),Z4783,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1607,Z5254,Z1607,Z1607⟩,⟨(R u49 Z2576 49),Z6052,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,Z3875,Z7409,Z190⟩,⟨Z1106,(R Z4922 u86 86),Z1106,Z1106⟩,⟨(R (R Z1862 u40 40) u44 44),Z5375,(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨(R Z2783 u86 86),Z6418,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z352,Z4216,Z7518,Z352⟩,⟨Z1225,(R Z5057 u78 78),Z1225,Z1225⟩,⟨Z2041,(R (R Z5503 u86 86) u124 124),Z2041,Z2041⟩,⟨(R u126 Z2989 126),Z6793,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u92 Z607 92),Z4498,(R (R Z7676 u40 40) u88 88),(R u92 Z607 92)⟩,⟨Z1487,(R Z5140 u78 78),Z1487,Z1487⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z5702 u124 124),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3339,(R Z6947 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7203 u88 88),(R u1 Z45 1)⟩,⟨Z986,(R Z4805 u86 86),Z986,Z986⟩,⟨Z1624,Z5286,Z1624,Z1624⟩,⟨Z2646,Z6110,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z239 65),Z4056,(R Z7429 u88 88),(R u65 Z239 65)⟩,⟨Z1154,Z4951,Z1154,Z1154⟩,⟨Z1886,(R Z5416 u124 124),Z1886,Z1886⟩,⟨Z2822,(R Z6478 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4276,(R Z7571 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1304 u90 90),(R (R Z5075 u78 78) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2096 u112 112),(R Z5539 u124 124),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6824 u88 88),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4578 u124 124),Z7772,(R Z696 u46 46)⟩,⟨Z1510,(R Z5166 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2360 109),Z5755,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R Z6973 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R (R Z7232 u40 40) u88 88),(R u1 Z100 1)⟩,⟨(R u92 Z1023 92),Z4851,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1742,(R Z5326 u86 86),Z1742,Z1742⟩,⟨(R Z2676 u124 124),Z6214,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4130 u78 78) u86 86),Z7458,(R Z295 u78 78)⟩,⟨Z1187,Z4978,Z1187,Z1187⟩,⟨(R (R Z1967 u40 40) u46 46),(R Z5443 u86 86),(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨(R u64 Z2842 64),Z6692,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z471,(R Z4339 u86 86),Z7602,Z471⟩,⟨(R Z1333 u28 28),(R (R Z5098 u78 78) u86 86),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2195,(R Z5597 u90 90),Z2195,Z2195⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z6863 u40 40),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z4735,Z7815,(R u48 (R u16 Z781 16) 48)⟩,⟨(R u126 Z1549 126),Z5198,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u113 Z2512 113),(R Z5815 u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,Z7006,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z165,Z3817,(R Z7272 u40 40),Z165⟩,⟨Z1084,(R Z4902 u124 124),Z1084,Z1084⟩,⟨Z1784,Z5354,Z1784,Z1784⟩,⟨(R u113 Z2725 113),Z6332,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,(R Z4174 u78 78),Z7490,Z331⟩,⟨Z1205,Z5006,Z1205,Z1205⟩,⟨Z1991,(R Z5467 u86 86),Z1991,Z1991⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6752 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4410 u124 124),(R Z7641 u88 88),(R u43 Z531 43)⟩,⟨(R u92 Z1395 92),(R (R Z5118 u78 78) u90 90),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2230 107),(R (R Z5640 u90 90) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 (R u48 Z3270 48) 64),Z6910,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4758 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,(R Z5222 u90 90),Z1588,Z1588⟩,⟨(R u49 Z2528 49),(R Z5982 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3569,Z7068,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34939 ok34939)
