import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s39012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621122665) (lf 7674728318260832927758) (lf 57349)) (node (lf 1946361873) (lf 3178861) (lf 1946361873) (lf 1946361873)) (node (lf 4362592313) (lf 1117009263874179100) (lf 4362592313) (lf 4362592313)) (node (lf 6241755165) (lf 1004406080392364044) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205143287027277830) (lf 9335178535360133824700) (lf 1062939679261130788) (lf 9740205143287027277830)) (node (lf 15906218155) (lf 1335342) (lf 15906218155) (lf 15906218155)) (node (lf 114912455598217) (lf 1409082) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 950357389318963242) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124972175) (lf 3293449) (lf 846774590507515954) (lf 113810124972175)) (node (lf 31339638464533) (lf 105562780467216) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967695) (lf 864791188308705334) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 1098994320709419076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 3391803) (lf 8781587031169715273788) (lf 1237015)) (node (lf 67624059232307) (lf 116558433779736) (lf 67624059232307) (lf 67624059232307)) (node (lf 974919) (lf 138551887888456) (lf 974919) (lf 974919)) (node (lf 16175177937) (lf 8560226073697495678984) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1204363) (lf 136905641238745) (lf 801722101290909716) (lf 1204363)) (node (lf 1315106070263537698) (lf 3228021) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1663171) (lf 819741997224280094) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1004407180038225934) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 140204578824383) (lf 9003056033251550101540) (lf 1138699)) (node (lf 34637770711055) (lf 13087801408) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 864790088797028398) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044872) (lf 1153044111562899498) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1140957193) (lf 3277077) (lf 8560145031993947045938) (lf 1140957193)) (node (lf 103915996881045) (lf 138548129792016) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843434513) (lf 136351656640566) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856929839) (lf 1153051261139943532) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 31337759301641) (lf 3195205) (lf 8560226106682844512324) (lf 31337759301641)) (node (lf 68723570810909) (lf 1409052) (lf 68723570810909) (lf 68723570810909)) (node (lf 1630359) (lf 139652204838996) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 9445498654650347634700) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 4630814725) (lf 17114816755) (lf 9445579723841686962196) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 3473789) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 1080950779504181278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1071972719723921428) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 70926889525313) (lf 8781496947082539794470) (lf 42333143932939)) (node (lf 16174817425) (lf 17047249022) (lf 16174817425) (lf 16174817425)) (node (lf 100344827939109294114947084) (lf 13825065006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 122609505796152) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422724115) (lf 3260709) (lf 1071960072789655608) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 94568200912920) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 941365585509941392) (lf 16643981370) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1080995317913796814) (lf 8707529810309797806088) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3959660571) (lf 3490125) (lf 9445831971600308535400) (lf 3959660571)) (node (lf 35738356244527) (lf 864791188308672540) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117012018828214424) (lf 950349690455752712) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 139104664576181) (lf 8781496932788888633356) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2617368583) (lf 141304224768245) (lf 8781415881189735350308) (lf 2617368583)) (node (lf 1400875) (lf 286748) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 100067101294638) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1099000915631702052) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401546) (lf 1157564758855909568) (lf 7231970447087142141994) (lf 918828891648401546)) (node (lf 1089970077883973778) (lf 94567664140304) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8117504253868195217548) (lf 105565196386356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 1071960072789942332) (lf 15772246187) (lf 15772246187))) (node (node (lf 83417800140907063963435012) (lf 3162419) (lf 1153049056546455608) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 7379517368183718068248) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1062924286098341896) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86441664369572064459407374) (lf 3391835) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672815) (lf 927847081589604380) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827027) (lf 1062972116733624328) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 801718802756026382) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155655) (lf 70926621024313) (lf 9445777878926756741134) (lf 155655)) (node (lf 10625612833327407104016) (lf 3342701) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 8657575997) (lf 16912449564) (lf 8657575997) (lf 8657575997)) (node (lf 16980353229) (lf 1044951121422778380) (lf 16980353229) (lf 16980353229))) (node (node (lf 10268778631) (lf 115457138711704186634747998) (lf 7674692301558441803812) (lf 10268778631)) (node (lf 12684992653) (lf 12080930868) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443769540) (lf 13423181896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 950363986388828202) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600770206283894702214) (lf 3244301) (lf 1062947375842525234) (lf 7600770206283894702214)) (node (lf 64325524299813) (lf 7527172381168909221904) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405532684431) (lf 7527136373262611120182) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 1062965524495695952) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 3178813) (lf 8781695117560772362300) (lf 3691241495)) (node (lf 94905178124558541550665754) (lf 139648178307096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 116561923440716) (lf 1777875) (lf 1777875)) (node (lf 17248952529) (lf 9445669789237164769288) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 1597587) (lf 1153058410315284696) (lf 9445534687845413175316) (lf 1597587)) (node (lf 12148121765) (lf 3375481) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 10603577374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1071979316391034894) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 9445881521099197104318) (lf 9445831934216913190948) (lf 5033517067)) (node (lf 11142328842320922066958) (lf 13691543628) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772246155) (lf 12214255662) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915977) (lf 950367285460631602) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389073414974177288) (lf 3490077) (lf 9002947954557074407474) (lf 10035389073414974177288)) (node (lf 846776247694688404) (lf 810731499300290584) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 62127843385361) (lf 900825483422728250) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438094895) (lf 1153055659991761012) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3825410057) (lf 3342661) (lf 9003056050843736145988) (lf 3825410057)) (node (lf 106115557138605) (lf 105557411610652) (lf 106115557138605) (lf 106115557138605)) (node (lf 5973385289) (lf 138554572243056) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 7674647252368028483596) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 13221568645) (lf 70926889558125) (lf 9445669795834234535956) (lf 13221568645)) (node (lf 15503646887) (lf 3383707) (lf 15503646887) (lf 15503646887)) (node (lf 5302198343) (lf 105563719991326) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 950357388916310052) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000833945388945089052676) (lf 141304359002305) (lf 9445795906519405789222) (lf 81000833945388945089052676)) (node (lf 32439150206995) (lf 9150269686876188377104) (lf 32439150206995) (lf 32439150206995)) (node (lf 130305886871749) (lf 16643981358) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 134154579509304) (lf 7315742795) (lf 7315742795))) (node (node (lf 10134659219) (lf 3211559) (lf 936853181466918968) (lf 10134659219)) (node (lf 105015642841239) (lf 954857689203769368) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080978823225868432) (lf 8855337980866691924032) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 9445471630853560107016) (lf 1974385) (lf 1974385))) (node (node (lf 10671579275) (lf 3457359) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211743) (lf 12214255644) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 116007603994632) (lf 761883) (lf 761883)) (node (lf 136905641205973) (lf 8560226075896518934540) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10134610055) (lf 141304224719085) (lf 6936777502612443775012) (lf 10134610055)) (node (lf 10994736881380318601250) (lf 10940039198) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 99135754527527676485877828) (lf 113261241024558) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 122606687027238) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3195139) (lf 8781496949281563050026) (lf 25840603766799)) (node (lf 31339638579237) (lf 864770297587679248) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 9150485879449511854132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722712141) (lf 1098981670956818492) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516071190675) (lf 3391797) (lf 7674701321951836094524) (lf 99516071190675)) (node (lf 35737953542169) (lf 900803493190123544) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704738771093) (lf 139650862661696) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 7231970428395444469768) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014031999119) (lf 3514795) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 1135012667535654940) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 1153037512211431432) (lf 1728715) (lf 1728715)) (node (lf 16712130803) (lf 9002812826777043746830) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 1138821) (lf 113643491687329514818043960) (lf 738671706507608084) (lf 1138821)) (node (lf 352291) (lf 3375473) (lf 352291) (lf 352291)) (node (lf 141300197744829) (lf 1135043453861691420) (lf 141300197744829) (lf 141300197744829)) (node (lf 1827023) (lf 1098994316951322636) (lf 1827023) (lf 1827023))) (node (node (lf 10268778629) (lf 115457101795695841518534718) (lf 9002857874867945439268) (lf 10268778629)) (node (lf 130303739076749) (lf 12215148598) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 14228488276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 1004417077522071594) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3244303) (lf 7010609522600271380530) (lf 927828394254614662)) (node (lf 93091568025198314593337364) (lf 7600977371862391160848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125265038) (lf 9298023804341949300790) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 1062977069569114216) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282175639) (lf 3350935) (lf 9003074060844199149628) (lf 12282175639)) (node (lf 35738222026781) (lf 864777994168942620) (lf 35738222026781) (lf 35738222026781)) (node (lf 1777815) (lf 139651667968076) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 9445831918823750402056) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 1062930883168108564) (lf 1409359877)) (node (lf 15369412773) (lf 3473785) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 819741997492781086) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 950352989795991572) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 70927023841401) (lf 9002812839971183280166) (lf 13624254603)) (node (lf 1417361) (lf 14228676692) (lf 1417361) (lf 1417361)) (node (lf 59928820162629) (lf 136347495383086) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 1098994319501459506) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956873) (lf 3440927) (lf 9003074055346641010738) (lf 9731956873)) (node (lf 1499191) (lf 927825091356753944) (lf 1499191) (lf 1499191)) (node (lf 132505178595529) (lf 12885426234) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 9445363544462503018504) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84122707067016) (lf 3424585) (lf 9445804930211334963268) (lf 84122707067016)) (node (lf 105565801316524) (lf 139646432821276) (lf 105565801316524) (lf 105565801316524)) (node (lf 5973286937) (lf 139654889193596) (lf 5973286937) (lf 5973286937)) (node (lf 112434676557187077582389300) (lf 855760899175546892) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 11074183301) (lf 68727329366077) (lf 9445804903823055896596) (lf 11074183301)) (node (lf 1368201) (lf 3506559) (lf 1368201) (lf 1368201)) (node (lf 13893181639) (lf 9150539910550412492830) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 950362886474530852) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 141304224751857) (lf 846770192461004842) (lf 112709673787531)) (node (lf 92487031319406406334308386) (lf 864770297587531792) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724033677) (lf 7527091336166825705524) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 950363987596787772) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 3326247) (lf 1098982770468175928) (lf 12013756563)) (node (lf 855784546461073558) (lf 864774695634190360) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745107) (lf 9150503900445091135552) (lf 1745107) (lf 1745107)) (node (lf 70926084202601) (lf 7231889363602151653384) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1946329101) (lf 3424597) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956063) (lf 109955995090972) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 1004407179635572744) (lf 1007691) (lf 1007691)) (node (lf 139104664461493) (lf 9445831921022773657612) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13356032135) (lf 141304224522429) (lf 8560090981101837107236) (lf 13356032135)) (node (lf 94569476931722) (lf 112161730093132) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912455614661) (lf 98967589699636) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 950367284655325222) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81604190059559036492267526) (lf 3293443) (lf 8560172049193664806954) (lf 81604190059559036492267526)) (node (lf 33538661834773) (lf 6715425569931664982032) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465358) (lf 8855392017465150701620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314408036) (lf 950367286265937982) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 117110136316053) (lf 3408183) (lf 9445588753031174275132) (lf 117110136316053)) (node (lf 11511056563710617616408) (lf 1116976278525132824) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8117540287063797563540) (lf 9372062987713613070400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 8781496930589865377800) (lf 16175194345) (lf 16175194345))) (node (node (lf 999903581552427150) (lf 3309923) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105565935550622) (lf 1135017065582231580) (lf 105565935550622) (lf 105565935550622)) (node (lf 1663131) (lf 1004384090159480844) (lf 1663131) (lf 1663131)) (node (lf 17114783987) (lf 7010609502809062080526) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1138823) (lf 136905775554793) (lf 9002749779680795328532) (lf 1138823)) (node (lf 1400995) (lf 3482023) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 864785697058848798) (lf 565315) (lf 565315)) (node (lf 876645) (lf 950352989393338382) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 141304358953199) (lf 8560226089090658467876) (lf 110511187435657)) (node (lf 61026049810471) (lf 927847081589628992) (lf 61026049810471) (lf 61026049810471)) (node (lf 7181279307) (lf 17047060606) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642313) (lf 1071972721200316458) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898509) (lf 3424531) (lf 8707709977384637136946) (lf 44531361898509)) (node (lf 134702859460787) (lf 8855364976076177129488) (lf 134702859460787) (lf 134702859460787)) (node (lf 62127843434573) (lf 113261912113206) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 1099005866588143720) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12282224791) (lf 3473729) (lf 9445831947411052724284) (lf 12282224791)) (node (lf 68723570860061) (lf 11543101468) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827015) (lf 139651802185806) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 9002749775282748817420) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 8255266875) (lf 7674692292762348781588) (lf 2483134469)) (node (lf 30239724199943) (lf 3375485) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377247941) (lf 864777994169171998) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 950367283447365652) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 70927023808577) (lf 7231970444888118886438) (lf 11476885643)) (node (lf 16174653585) (lf 16644595832) (lf 16174653585) (lf 16174653585)) (node (lf 59928551661581) (lf 1135012667535654958) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 122608163455032) (lf 15638241481) (lf 15638241481))) (node (node (lf 14026940557) (lf 3211553) (lf 855787287454646328) (lf 14026940557)) (node (lf 34638441930791) (lf 1134990677302804504) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912724066449) (lf 1135019264605519930) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485263) (lf 9445372551661757775880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118757524684936) (lf 3375437) (lf 9445795929609149972560) (lf 118757524684936)) (node (lf 138551150149804) (lf 918833285130780700) (lf 138551150149804) (lf 138551150149804)) (node (lf 14564368537) (lf 950336496316022792) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028083) (lf 7010609501709550452748) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1105927) (lf 114852675792889672658288700) (lf 9445480653445977653284) (lf 1105927)) (node (lf 1908901) (lf 13087408144) (lf 1908901) (lf 1908901)) (node (lf 13893165191) (lf 138549069316126) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 1004417077119418404) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 1157564759124410608) (lf 1071950177184972842) (lf 112711552835717)) (node (lf 133602945163411) (lf 774706006990241808) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960629957) (lf 12080070708) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 1044951124644003900) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 3309867) (lf 1062963868517138488) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 98966247473176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1744981) (lf 9298086860234290741312) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 7674647250169005228040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51131384569869) (lf 3359063) (lf 51131384569869) (lf 51131384569869)) (node (lf 34638576082975) (lf 136347495383068) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810643) (lf 936823495659749384) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618382004) (lf 9445471634152094990350) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 9739988966106397196292) (lf 9445872513900345131228) (lf 9445534696641506197540) (lf 9739988966106397196292)) (node (lf 128654337392778) (lf 1597612) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912455614601) (lf 12081004596) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1062972118746890278) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 3178761) (lf 9445777894319919530026) (lf 87420906365067)) (node (lf 64324987412501) (lf 7084369458605781860368) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967755) (lf 139650057355316) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314358860) (lf 1153044112905076798) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 954862087250813074) (lf 3178809) (lf 8781532987974186729532) (lf 954862087250813074)) (node (lf 34638710399027) (lf 7527172385566955733016) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 113263120072776) (lf 729159) (lf 729159)) (node (lf 141303419347177) (lf 8560145008904202862600) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 4362330141) (lf 3228009) (lf 4362330141) (lf 4362330141)) (node (lf 1144019871287656606) (lf 13825064988) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 950357387305697292) (lf 6241820749) (lf 6241820749)) (node (lf 16577781943) (lf 8707709957593427836942) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90117) (lf 70926621122617) (lf 8560226076996030562318) (lf 90117)) (node (lf 4362313753) (lf 3195245) (lf 4362313753) (lf 4362313753)) (node (lf 70922862583865) (lf 1135023662652096540) (lf 70922862583865) (lf 70922862583865)) (node (lf 8389369885) (lf 1004407179904008204) (lf 8389369885) (lf 8389369885))) (node (node (lf 9740205143287027277828) (lf 9445872510601273245884) (lf 1071946878650089508) (lf 9740205143287027277828)) (node (lf 12684992677) (lf 1597486) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 139649520484410) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 116009885696042) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3326217) (lf 855781789896474674) (lf 113810124955787)) (node (lf 64325255864357) (lf 8855301925681393827856) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405532717255) (lf 12214288438) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091621) (lf 1153037516237963332) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3440955) (lf 9002947960054632546364) (lf 2080579607)) (node (lf 34638576115755) (lf 131951596797976) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 139651399532616) (lf 581655) (lf 581655)) (node (lf 141303419314385) (lf 8707800026287440527368) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335435) (lf 141303956185305) (lf 6936777493816350752788) (lf 1335435)) (node (lf 1315106069256880132) (lf 3277173) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1613893) (lf 86865311285278) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1004417075643023374) (lf 942147) (lf 942147))) (node (node (lf 1006739467) (lf 140204310388927) (lf 9445777891021384646692) (lf 1006739467)) (node (lf 61027123585063) (lf 1080971125838446656) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 12080021550) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860028488) (lf 116010422566962) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 44531361882121) (lf 3293461) (lf 9002866889763781591090) (lf 44531361882121)) (node (lf 134702859460773) (lf 139647641436176) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843418185) (lf 138550679928886) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 1153051261945249900) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1677893641) (lf 3227973) (lf 8707800059272789360708) (lf 1677893641)) (node (lf 11658630518499585720348) (lf 98959536537628) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 2023575) (lf 9150666041026793046100) (lf 2023575) (lf 2023575)) (node (lf 64329148440629) (lf 801717703244398604) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 9463472261) (lf 17114816747) (lf 9445615752638705991700) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 3506557) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 1116979577060016158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 1098994317488193556) (lf 1597603) (lf 1597603))) (node (node (lf 42333143965709) (lf 70926621089857) (lf 9445579733737291612198) (lf 42333143965709)) (node (lf 131954281644176) (lf 684626310076760080) (lf 131954281644176) (lf 131954281644176)) (node (lf 100344827939109294114897932) (lf 1080977167783411758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 127557509644344) (lf 1925227) (lf 1925227))) (node (node (lf 3422740499) (lf 3309861) (lf 1098981670956531768) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 810742501127651352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855378520966094717072) (lf 16912449594) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144046262788374734) (lf 6567779555349635563528) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3959676955) (lf 3359055) (lf 9445804952201567518828) (lf 3959676955)) (node (lf 35738356244511) (lf 900819985864507420) (lf 35738356244511) (lf 35738356244511)) (node (lf 761939) (lf 950350789967396872) (lf 761939) (lf 761939)) (node (lf 139104933028069) (lf 9445579719443640451084) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 9597689991) (lf 141304224768189) (lf 9002776810074652622884) (lf 9597689991)) (node (lf 32438747488267) (lf 1335324) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535120437257) (lf 11543199790) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1153044111160246308) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 1157563659344281792) (lf 7674692304856976687146) (lf 918828891447050372)) (node (lf 1089971177395601554) (lf 11543904272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8707800064226900869260) (lf 9150449850652492824628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 1071979319478042684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 3195187) (lf 1099008059235991608) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 7527091320773662916632) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 131954281152576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577380161132323242064) (lf 1098953083654176776) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 87421577519247) (lf 3440987) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216672799) (lf 12885426204) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 1071972718918615048) (lf 1827019) (lf 1827019)) (node (lf 8523817079) (lf 6936777490517815869454) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 155659) (lf 113643749955258445950943320) (lf 9445795893325266255886) (lf 155659)) (node (lf 1297071879068254224) (lf 3162479) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 8657575993) (lf 17046683676) (lf 8657575993) (lf 8657575993)) (node (lf 778319) (lf 1062965519932293132) (lf 778319) (lf 778319))) (node (node (lf 110511187370119) (lf 115457138711704186634616894) (lf 8560136017098110894116) (lf 110511187370119)) (node (lf 15906349229) (lf 13087703092) (lf 15906349229) (lf 15906349229)) (node (lf 7969930299079227113608) (lf 13691617356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1004407181917274154) (lf 16040911015) (lf 16040911015))) (node (node (lf 927820697673220230) (lf 3293453) (lf 1071954575231483954) (lf 927820697673220230)) (node (lf 64325524299797) (lf 7600959357463881646096) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092566125297862) (lf 7600923349557583544374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 1071972723750453328) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893331) (lf 3195197) (lf 9003056046445689634876) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 86864505847836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827033) (lf 131955086458956) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 9445777875628221857800) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 1121531563521933528) (lf 846758097833099284) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 3408249) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 1080950779504082974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1153044109683851278) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 9445881518900173848766) (lf 6936741474914936373286) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 13691805772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 1116992771199516718) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 950373882530496562) (lf 16712016103) (lf 16712016103))) (node (node (lf 79724190736521) (lf 3522845) (lf 9445669812326908952626) (lf 79724190736521)) (node (lf 1098981675319574692) (lf 864774695634042904) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 114912858317001) (lf 918839882200645690) (lf 114912858317001) (lf 114912858317001)) (node (lf 110621361578709332567834702) (lf 6567671468958578475016) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 84628054252196339615170568) (lf 3293511) (lf 9445777908613570691140) (lf 84628054252196339615170568)) (node (lf 139101174472885) (lf 113254932529180) (lf 139101174472885) (lf 139101174472885)) (node (lf 8120901717) (lf 139654083887216) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 9002812825677532119052) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 10000375941) (lf 70926889558077) (lf 9003056024455457079316) (lf 10000375941)) (node (lf 15503515783) (lf 3408255) (lf 15503515783) (lf 15503515783)) (node (lf 6912811079) (lf 109961766567966) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 1004400584444756004) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797105876965343236) (lf 141304358969585) (lf 801734195918815274) (lf 9887797105876965343236)) (node (lf 32439284424723) (lf 94567663894544) (lf 32439284424723) (lf 32439284424723)) (node (lf 130305886871693) (lf 16912449582) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 134155384815672) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 3227943) (lf 1044939574134423608) (lf 10403094675)) (node (lf 135802505322675) (lf 11543969816) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 6936723444023752441864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86871821664394) (lf 3490127) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823350956087) (lf 1116992771199516700) (lf 69823350956087) (lf 69823350956087)) (node (lf 778315) (lf 950362884595482632) (lf 778315) (lf 778315)) (node (lf 136905641205941) (lf 9445669791436188024844) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11208351879) (lf 141304224719069) (lf 7010564478907416199204) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 13087522846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754491495030974873608) (lf 1409070) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547845) (lf 950362886608748582) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3219847) (lf 9445579735936314867754) (lf 43432789811215)) (node (lf 31339638579221) (lf 9664053264) (lf 31339638579221) (lf 31339638579221)) (node (lf 1695823) (lf 9150503893848021368884) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 1099000917242314812) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108257235091) (lf 3424565) (lf 8560145037491505184828) (lf 117108257235091)) (node (lf 66524816023605) (lf 918817891968040984) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510330671253) (lf 9298239982621621616704) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 7674692286165279014920) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 999886538786652302) (lf 3162467) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117047) (lf 1144019866924613660) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 1153044109281198088) (lf 2056403) (lf 2056403)) (node (lf 17114800375) (lf 846754799298215950) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1204357) (lf 113643749955258445145505848) (lf 6936714443421567451156) (lf 1204357)) (node (lf 417827) (lf 3408241) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 94568603566110) (lf 17248559295) (lf 17248559295)) (node (lf 2089183) (lf 1153037512479866892) (lf 2089183) (lf 2089183))) (node (node (lf 110511187370117) (lf 141304358985975) (lf 9445579732637779984420) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 13087719478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 16107536496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 1044951123436044330) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3293455) (lf 7231970451485188653106) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 112159850332176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092016033906830) (lf 7527172402059630149686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 1062977070374420584) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671546515) (lf 3375425) (lf 9445795918614033694780) (lf 10671546515)) (node (lf 68723839311931) (lf 927828389891653660) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728711) (lf 116562057658446) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 6936615359831718608908) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 8523849851) (lf 1071938082557067284) (lf 2483101701)) (node (lf 99517413499013) (lf 3506553) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 7084369466302363254814) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 950357387842568212) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 70927023841393) (lf 846767993437749286) (lf 10403045515)) (node (lf 1974445) (lf 16107462768) (lf 1974445) (lf 1974445)) (node (lf 44535388872717) (lf 927847081589604398) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 1099000916571226162) (lf 16175145189) (lf 16175145189))) (node (node (lf 114908697059465) (lf 3473695) (lf 9445795913116475555890) (lf 114908697059465)) (node (lf 34638441930803) (lf 10200776728) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858284177) (lf 1135012667535654970) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 6936615357632695353352) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972861642219094152) (lf 3457353) (lf 8781695128555888640080) (lf 972861642219094152)) (node (lf 1135012671898681516) (lf 819754091852234780) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8120901657) (lf 9298276037806919712880) (lf 8120901657) (lf 8120901657)) (node (lf 112434528969722038816768052) (lf 936825693676175372) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 13221666949) (lf 68726792364093) (lf 9445831925420820168724) (lf 13221666949)) (node (lf 1908903) (lf 3539327) (lf 1908903) (lf 1908903)) (node (lf 15503794375) (lf 9298113863140357341214) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1004406082002976804) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 141304224751809) (lf 855777391849963562) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 9663905808) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960662733) (lf 100067638165556) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 1004407183125233724) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 3162411) (lf 1153025966801928248) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 10200924184) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728707) (lf 9298077853035035983936) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 7674611221371986198536) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 4093878293) (lf 3473749) (lf 4093878293) (lf 4093878293)) (node (lf 34638576148527) (lf 112155286781980) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007643) (lf 950367282642059272) (lf 1007643) (lf 1007643)) (node (lf 139104664330421) (lf 7674512145478718750734) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 7305658333200028598407) (lf 139104664527069) (lf 8707664933691781955620) (lf 7305658333200028598407)) (node (lf 128654404575394) (lf 1409059) (lf 128654404575394) (lf 128654404575394)) (node (lf 128106595147973) (lf 864790096044884020) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 950373881725190182) (lf 1892455) (lf 1892455))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 9445615764733333897258) (lf 81605370651179753903570950)) (node (lf 64325524299827) (lf 7084360451406527102992) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929432590) (lf 131953475846196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 1004417078864248894) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117110136283269) (lf 3424567) (lf 7674728343549600366652) (lf 117110136283269)) (node (lf 11511308769138242404404) (lf 105563317338136) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9003002018649834406036) (lf 7600977402648716738632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 9445579717244617195528) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8191210140077751713934) (lf 3342691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650863194294) (lf 13690830876) (lf 139650863194294) (lf 139650863194294)) (node (lf 2056347) (lf 950349690724188172) (lf 2056347) (lf 2056347)) (node (lf 16577880247) (lf 7231970431693979353102) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204359) (lf 141303956300009) (lf 9445471637450629873684) (lf 1204359)) (node (lf 1466531) (lf 3506545) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 11544018974) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1004396184921784334) (lf 942181) (lf 942181))) (node (node (lf 13490069641) (lf 141304358953151) (lf 8707800041680603316260) (lf 13490069641)) (node (lf 34637770743823) (lf 12885426211) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302214667) (lf 1144050656337707128) (lf 5302214667) (lf 5302214667)) (node (lf 13282196226605860044900) (lf 1071979318270083114) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1140973577) (lf 3522835) (lf 8781496953679609561138) (lf 1140973577)) (node (lf 99517816152213) (lf 116557896908816) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523155985) (lf 9150512902146787754038) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007367613317292) (lf 1153049062116687976) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159239) (lf 3522881) (lf 7674728344649111994430) (lf 12282159239)) (node (lf 35738221977629) (lf 105564659515420) (lf 35738221977629) (lf 35738221977629)) (node (lf 2023647) (lf 131955623329876) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 9445471633052583362572) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 17114833147) (lf 8560136008302017871892) (lf 4630618117)) (node (lf 56628540203047) (lf 3391869) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 927828389891883038) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 950373880517230612) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 70927023743041) (lf 7674692302657953431590) (lf 13624500363)) (node (lf 1581201) (lf 16912769148) (lf 1581201) (lf 1581201)) (node (lf 59929625468941) (lf 1144019866924613678) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803273) (lf 122608297689144) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026940553) (lf 3178789) (lf 936852081955274808) (lf 14026940553)) (node (lf 31339772698647) (lf 774706007527112728) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579089) (lf 14227767354) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 6936642379230459625480) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118757524668552) (lf 3391821) (lf 9445804936808404729936) (lf 118757524668552)) (node (lf 1135012671898681516) (lf 12080021532) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16711885001) (lf 1004379691844468744) (lf 16711885001) (lf 16711885001)) (node (lf 136905641320661) (lf 7674692288364302270476) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1006706695) (lf 114852675792889672121417788) (lf 6567806592340562624548) (lf 1006706695)) (node (lf 15637717129) (lf 10939990040) (lf 15637717129) (lf 15637717129)) (node (lf 15503777927) (lf 139648580960286) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 1044951123033391140) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 9482770506747171700928) (lf 1098971775351849002) (lf 774698310208405636)) (node (lf 819754100241744018) (lf 7084261372214724771856) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 130305886822541) (lf 1116991671687921716) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1062965523153518652) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 3326251) (lf 1071971067906097208) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 8855247886883911794712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610181) (lf 9371873836529263165504) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186193) (lf 9002812823478508863496) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85837127663780156267462668) (lf 3424599) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705583) (lf 138546787074076) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810635) (lf 1004417075240370184) (lf 1810635) (lf 1810635)) (node (lf 9150688575524852891828) (lf 6936723447322287325198) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 79791760533807327459983364) (lf 9445872513900345131196) (lf 846766893926121508) (lf 79791760533807327459983364)) (node (lf 11611234469) (lf 105557613084718) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 1116991675178090548) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 1071972720931880998) (lf 7986798631) (lf 7986798631))) (node (node (lf 113809185431691) (lf 3211529) (lf 8781713122063677227050) (lf 113809185431691)) (node (lf 33538930286629) (lf 100065222246416) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300559) (lf 9150666023434607001652) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091627) (lf 950373883738456132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230218758660702340) (lf 3211577) (lf 9445615774628938547260) (lf 7822230218758660702340)) (node (lf 34638710399019) (lf 109961363914776) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 8855365006862502707272) (lf 974937) (lf 974937)) (node (lf 16175177961) (lf 7674728314962298044424) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080579601) (lf 3260777) (lf 2080579601) (lf 2080579601)) (node (lf 139650796011678) (lf 1144027563506122780) (lf 139650796011678) (lf 139650796011678)) (node (lf 8389369941) (lf 116007872430092) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363702) (lf 8781496933888400261134) (lf 9372063017957968363702) (lf 9372063017957968363702)))))) (node (node (node (node (node (lf 155653) (lf 66528306077753) (lf 8707800029585975410702) (lf 155653)) (node (lf 4362313745) (lf 3244397) (lf 4362313745) (lf 4362313745)) (node (lf 4362575929) (lf 16107044892) (lf 4362575929) (lf 4362575929)) (node (lf 14832804045) (lf 950367282910494732) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 2089087) (lf 1098968476816965668) (lf 84122371432583)) (node (lf 11611185293) (lf 139651063988270) (lf 11611185293) (lf 11611185293)) (node (lf 119310502109321) (lf 12886310976) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 122606955462698) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955783) (lf 3178765) (lf 936846584397103154) (lf 113810124955783)) (node (lf 64325255864341) (lf 9298023783451228373008) (lf 64325255864341) (lf 64325255864341)) (node (lf 113813078204559) (lf 1116992771199549494) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091597) (lf 1044951125986181200) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3691192343) (lf 3506491) (lf 9445669817824467091516) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 136349643374616) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974871) (lf 113263388508236) (lf 974871) (lf 974871)) (node (lf 17248952553) (lf 8781587002582412951560) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 1597579) (lf 9445854497302812360920) (lf 7674647256766074994708) (lf 1597579)) (node (lf 10773348927598900822020) (lf 3309941) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 864777994169073694) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1044957718626762766) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 9445881521099734106334) (lf 9003074047650059616292) (lf 2885787659)) (node (lf 61026049777679) (lf 1116998268757762112) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772278987) (lf 100059450884142) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 122607492333618) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 3408153) (lf 8560172053591711318066) (lf 5435957261)) (node (lf 134702859460757) (lf 94568200765464) (lf 134702859460757) (lf 134702859460757)) (node (lf 44535388905489) (lf 139650191573046) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574767) (lf 1153052361456877678) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410069) (lf 3260741) (lf 9445669822222513602628) (lf 3825410069)) (node (lf 11658900736126696767540) (lf 100059182383132) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9076798002143725928598) (lf 9298239993616737894484) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867093) (lf 6936777489418304241676) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 10000343173) (lf 1144052860663513322) (lf 8560226080294565445652) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 3539325) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1144001175226892318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 950350791846445092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932933) (lf 141304359002361) (lf 9445588740936546369574) (lf 42333143932933)) (node (lf 1466419) (lf 7084234350616960499728) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 14227767342) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 129756532932664) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422773267) (lf 3326245) (lf 1153024867290284088) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 94568201011224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080978823360118928) (lf 17046683706) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1144046262788341966) (lf 6936714436824497684488) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3959644179) (lf 3408207) (lf 9445831973799331790956) (lf 3959644179)) (node (lf 69823350956091) (lf 918834384642424860) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 950352988990685192) (lf 761931) (lf 761931)) (node (lf 139104933028053) (lf 7674728317161321299980) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 10134560903) (lf 139105067245805) (lf 9445498667844487168036) (lf 10134560903)) (node (lf 58827831894059) (lf 548892) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259970569) (lf 105564659515438) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 950352991003951142) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401540) (lf 3162371) (lf 8560136020396645777450) (lf 918828891648401540)) (node (lf 1482805) (lf 1080958478233501712) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 9298023803242437673012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1098981670956720188) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 3227955) (lf 1153051255569743928) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 100065759117336) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771141) (lf 136352327729216) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577380161132323209296) (lf 1152996279987929096) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 105014032031895) (lf 3490139) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216607263) (lf 1080969471201902620) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056415) (lf 1071979315988381704) (lf 2056415) (lf 2056415)) (node (lf 8121147447) (lf 7674647253467540111374) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 77978150488493595035746308) (lf 113643749955258445950943288) (lf 9445804900524521013262) (lf 77978150488493595035746308)) (node (lf 303139) (lf 3285391) (lf 303139) (lf 303139)) (node (lf 11806492703664705601592) (lf 1117024657037197340) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1040479) (lf 1062972117002059788) (lf 1040479) (lf 1040479))) (node (node (lf 13490004103) (lf 115457138711704186097745982) (lf 8707709969688055742500) (lf 13490004103)) (node (lf 15906218125) (lf 864791194952532022) (lf 15906218125) (lf 15906218125)) (node (lf 8560226109437932765320) (lf 13825835086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 950367284923760682) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764490) (lf 3326221) (lf 1098976173398360114) (lf 927828394321764490)) (node (lf 64324987297813) (lf 109960827043856) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191291231262545068174) (lf 105565330604086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 1071979320820219984) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562903) (lf 3244349) (lf 9445777904215524180028) (lf 10671562903)) (node (lf 1548349) (lf 810734797835190300) (lf 1548349) (lf 1548349)) (node (lf 1777863) (lf 136353133035596) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 9445795890026731372552) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1089541) (lf 1153058410315186392) (lf 855765297222058004) (lf 1089541)) (node (lf 15369347237) (lf 3424633) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 1116979577059917854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 950349691261059092) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 9408965512754617893054) (lf 801731996895559718) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 13826023502) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 105557411708974) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 1044951123972915250) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956877) (lf 3359007) (lf 9003056040948131495986) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 900803493189877784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178595533) (lf 927847081589604410) (lf 132505178595533) (lf 132505178595533)) (node (lf 110620845065368920025317422) (lf 6936606350433440595976) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84122774184073) (lf 3375433) (lf 8781713136357328388164) (lf 84122774184073)) (node (lf 139101174472877) (lf 376860) (lf 139101174472877) (lf 139101174472877)) (node (lf 5973385241) (lf 138555109113976) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 9445534683447366664204) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11074117765) (lf 70926889492573) (lf 9445777882225291624468) (lf 11074117765)) (node (lf 1035927981061849222) (lf 3441023) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528711) (lf 112160789856286) (lf 4899528711) (lf 4899528711)) (node (lf 7047258181) (lf 116009483042852) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797112474035109892) (lf 141304358969537) (lf 6936777505910978658346) (lf 9887797112474035109892)) (node (lf 63225878470707) (lf 79167924437008) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510062301381) (lf 17046683694) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960491) (lf 140751649374264) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 3260711) (lf 1062953972912341048) (lf 12013707411)) (node (lf 100617327796375) (lf 1080958478770372632) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 9298059838636526469184) (lf 696403) (lf 696403)) (node (lf 70926084202605) (lf 7674593206973476683784) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4093878299) (lf 3375445) (lf 4093878299) (lf 4093878299)) (node (lf 35738356146207) (lf 1144014369366392860) (lf 35738356146207) (lf 35738356146207)) (node (lf 680011) (lf 1004406080123928584) (lf 680011) (lf 680011)) (node (lf 136905641074869) (lf 9445777877827245113356) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13355835527) (lf 141304224719037) (lf 7231925407792333471780) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 1080971123556745246) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877768) (lf 131952938975278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 1004406082137194534) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863553039) (lf 3252619) (lf 8560145027595900534826) (lf 43433863553039)) (node (lf 64325255864371) (lf 1080943082922688528) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028331806735) (lf 113261777895476) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722662989) (lf 1153037515701092412) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 99516071190661) (lf 3506485) (lf 8707718990081450033212) (lf 99516071190661)) (node (lf 66524279119897) (lf 954846689523875864) (lf 66524279119897) (lf 66524279119897)) (node (lf 134704470204565) (lf 9372026958916594040896) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 8560136001704948105224) (lf 16175194349) (lf 16175194349))) (node (node (lf 999903581552459926) (lf 3195235) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117023) (lf 954873077803057180) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 1004380791624548364) (lf 1728667) (lf 1728667)) (node (lf 16712130791) (lf 936826793187803150) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1335429) (lf 113643749955257345633878072) (lf 7674584206371291693076) (lf 1335429)) (node (lf 1351843) (lf 3441009) (lf 1351843) (lf 1351843)) (node (lf 17248559293) (lf 819749700785061918) (lf 17248559293) (lf 17248559293)) (node (lf 1826975) (lf 1153044109549633548) (lf 1826975) (lf 1826975))) (node (node (lf 13490004101) (lf 141304358985967) (lf 9002866882067200196644) (lf 13490004101)) (node (lf 34637770743847) (lf 1335354) (lf 34637770743847) (lf 34637770743847)) (node (lf 1663051) (lf 16644407416) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 1044957720505810986) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9346855575561) (lf 3375377) (lf 7674692309255023198258) (lf 9346855575561)) (node (lf 103915996995749) (lf 8855355968876922372112) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 109963377180726) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 1071984262045827155) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12282159251) (lf 3408193) (lf 9003083068043453907004) (lf 12282159251)) (node (lf 33539064504349) (lf 10603446300) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023635) (lf 131955220676686) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 9445399575458545303564) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 8389615675) (lf 1098959680723943444) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 3187075) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 100066161770526) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 950362885400789012) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 70927023841345) (lf 936839987327336486) (lf 11476787339)) (node (lf 12953428113) (lf 16107724912) (lf 12953428113) (lf 12953428113)) (node (lf 59928820162573) (lf 12885426222) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 1153044112099770418) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940559) (lf 3490079) (lf 9003083062545895768114) (lf 14026940559)) (node (lf 31339772796967) (lf 1080947480969052184) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595473) (lf 13422362682) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058063) (lf 7231763262812585050120) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118757524684948) (lf 3490121) (lf 9003056057440805912656) (lf 118757524684948)) (node (lf 138551351550132) (lf 98959939239964) (lf 138551351550132) (lf 138551351550132)) (node (lf 14564368585) (lf 9372063014101892137072) (lf 14564368585) (lf 14564368585)) (node (lf 112434676543674628493180980) (lf 1098955282677432332) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13221798021) (lf 114852675792889672658419804) (lf 6567788577942053109796) (lf 13221798021)) (node (lf 15637733513) (lf 10939924496) (lf 15637733513) (lf 15637733513)) (node (lf 13490512007) (lf 131951999451166) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1004407181514620964) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787525) (lf 141304224686273) (lf 936842186350592042) (lf 112709673787525)) (node (lf 100617462112403) (lf 1080943082922541072) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510062301325) (lf 9150404814656219037748) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 950367286131720252) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3195179) (lf 1153029265336860728) (lf 1220629)) (node (lf 1107989974220161174) (lf 7084360455804573614104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990867) (lf 113262583201856) (lf 1990867) (lf 1990867)) (node (lf 70926084202577) (lf 8560054936911655288840) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 4093878285) (lf 3490133) (lf 4093878285) (lf 4093878285)) (node (lf 34638576148511) (lf 116553870163996) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 936823494854443016) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 6567779558648170446862) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1122313) (lf 139104664527037) (lf 8781451909986754379812) (lf 1122313)) (node (lf 1053936882281627786) (lf 1409187) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 110514274869385) (lf 918833291573428276) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 1044951123167608870) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370723237347941498886) (lf 3350935) (lf 8560226092389193351210) (lf 81605370723237347941498886)) (node (lf 29140480991253) (lf 98965710602256) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644899552838074382) (lf 136351522422836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788193594314408012) (lf 1062972120357503038) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 810731505810817156) (lf 3506487) (lf 8560172059089269456956) (lf 810731505810817156)) (node (lf 11511308765289750364184) (lf 8855301930079440338968) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9002984002601856041108) (lf 112163608428616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952559) (lf 7231979435594699227144) (lf 17248952559) (lf 17248952559))) (node (node (lf 2080612377) (lf 3178857) (lf 2080612377) (lf 2080612377)) (node (lf 1144019871287656606) (lf 1080976068271767580) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9224371956932425629850) (lf 950350790235832332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 7674692289463813898254) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1335431) (lf 141303956283625) (lf 8781415872393642328084) (lf 1335431)) (node (lf 1351717) (lf 3178869) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1116987276192055326) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 122605076414478) (lf 876647) (lf 876647))) (node (node (lf 13490135177) (lf 141304358887615) (lf 9002947946860493013028) (lf 13490135177)) (node (lf 61027123585067) (lf 12886237248) (lf 61027123585067) (lf 61027123585067)) (node (lf 99740291179273090748661770) (lf 819754091852234798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 1098994318964588586) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361898505) (lf 3178773) (lf 9002857882564526833714) (lf 44531361898505)) (node (lf 134702322573477) (lf 131951059927056) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434569) (lf 116560447045686) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 1099008065611399276) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 3547567) (lf 8560172060188781084734) (lf 6715326495144419672198)) (node (lf 68723839311925) (lf 112161729380380) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826967) (lf 136353669906516) (lf 1826967) (lf 1826967)) (node (lf 66528306159701) (lf 6936723446222775697420) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 2483200005) (lf 16980599027) (lf 8707709960891962720276) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 3416479) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 954849988058759198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1044951121959649300) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 70926889590897) (lf 8560136018197622521894) (lf 7453250302387237781643)) (node (lf 1974465) (lf 16913031292) (lf 1974465) (lf 1974465)) (node (lf 100344827939109294114947140) (lf 13422362670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712081641) (lf 116011630624824) (lf 16712081641) (lf 16712081641))) (node (node (lf 936828446616682632) (lf 3195173) (lf 1044938474622779448) (lf 936828446616682632)) (node (lf 65424767508519) (lf 86871619387416) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178546321) (lf 1135023662652096570) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017742) (lf 7010429355525432049672) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269787) (lf 3440973) (lf 9445831958406169002064) (lf 1269787)) (node (lf 1564735) (lf 1116991671687872540) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1004380791356112904) (lf 14564270233) (lf 14564270233)) (node (lf 136905641320629) (lf 8560136003903971360780) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 2617319431) (lf 114852565098911132447113276) (lf 765702100364902436) (lf 2617319431)) (node (lf 1908873) (lf 13087473688) (lf 1908873) (lf 1908873)) (node (lf 8486430125394151096454) (lf 9298275992726942973982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 1062972118612672548) (lf 15906709733) (lf 15906709733))) (node (node (lf 918813498284261508) (lf 1157564759124410560) (lf 1153014971685601322) (lf 918813498284261508)) (node (lf 1089971177462849698) (lf 86871082516496) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 130306960629901) (lf 7527136372163099492404) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1062972120223285308) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 3359023) (lf 1098992666072973368) (lf 46732801155093)) (node (lf 35737953558581) (lf 9150395792063801491480) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084153425) (lf 846751500763332616) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 139646432919580) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 1044951121154342920) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 8781397854696597929998) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9740205138888510980100) (lf 9445872513900345000124) (lf 855774093315080228) (lf 9740205138888510980100)) (node (lf 12684992683) (lf 112163272884270) (lf 12684992683) (lf 12684992683)) (node (lf 119311039013061) (lf 12215222326) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 1071979318001647654) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 3227913) (lf 9445795908718429044778) (lf 87420906365063)) (node (lf 33538930286613) (lf 864770297587777552) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405666967751) (lf 9298239976024551850036) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639757) (lf 1044951125180874820) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087049461892) (lf 3277113) (lf 8560226102284798001212) (lf 954862087049461892)) (node (lf 67624193466427) (lf 8855337958876459368472) (lf 67624193466427) (lf 67624193466427)) (node (lf 729111) (lf 116561655005256) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 8781532959386884407304) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362330137) (lf 3309929) (lf 4362330137) (lf 4362330137)) (node (lf 1581121) (lf 14227767324) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 122604942196748) (lf 6241820701) (lf 6241820701)) (node (lf 2039929) (lf 9445579720543152078862) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 90119) (lf 66528305946681) (lf 8781587005880947834894) (lf 90119)) (node (lf 4362280977) (lf 3309933) (lf 4362280977) (lf 4362280977)) (node (lf 70922862567481) (lf 16643981340) (lf 70922862567481) (lf 70922862567481)) (node (lf 16980353237) (lf 950373879980359692) (lf 16980353237) (lf 16980353237))) (node (node (lf 110510650499207) (lf 70927023726655) (lf 1153011673150717988) (lf 110510650499207)) (node (lf 15906218149) (lf 12080021539) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 1116998272247857216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 950362886877184042) (lf 16577847527) (lf 16577847527))) (node (node (lf 711647915559436422) (lf 3195149) (lf 1044932977064607794) (lf 711647915559436422)) (node (lf 33538661720085) (lf 9371810759746200797200) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405532717199) (lf 1135007169977466934) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 1044957723055947856) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691175955) (lf 3522875) (lf 8707908141265799938108) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 138548666662936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038938879508502) (lf 8855365009061525962828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16175145169) (lf 9002947931467330224136) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1335443) (lf 1153058410315284712) (lf 9002812830075578630164) (lf 1335443)) (node (lf 10773348927598900822020) (lf 3252619) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734143692805) (lf 927828389891784734) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 1062972117136277518) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 9445881521099733975230) (lf 9445804912619148918820) (lf 2885804043)) (node (lf 61027123585039) (lf 13423370312) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893197963) (lf 864791188308672558) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 950362887414054962) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957257) (lf 3391773) (lf 9002893911361545863218) (lf 5435957257)) (node (lf 134702322458773) (lf 83565970948120) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 9372062982216054931510) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856700463) (lf 1153055659186454644) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759285257) (lf 3293509) (lf 8707908145663846449220) (lf 31337759285257)) (node (lf 11658900736126696718364) (lf 3892690972) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1777753) (lf 136355548954736) (lf 1777753) (lf 1777753)) (node (lf 68727597867061) (lf 7010564465713276665868) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 11074084997) (lf 2072701) (lf 9002947938064399990804) (lf 11074084997)) (node (lf 12282290311) (lf 3359103) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 7600923336363444011038) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 950352990869733412) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 141304359002353) (lf 8560226090190170095654) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 83572547584016) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724082829) (lf 16107044910) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255283307) (lf 130856849883192) (lf 8255283307) (lf 8255283307))) (node (node (lf 82814444134824463330082835) (lf 3162407) (lf 882809985133166648) (lf 82814444134824463330082835)) (node (lf 105015642841255) (lf 864785696656195608) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080978823360086160) (lf 109964048269376) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1144045712696983758) (lf 7674584199774221926408) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671579283) (lf 3440975) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211759) (lf 954863182198259740) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007709) (lf 950357387037261832) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 9445615748240659480588) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 13355786375) (lf 139105067245757) (lf 801730897383931940) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 1597468) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 112161729380398) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 1004396186532397094) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3187075) (lf 8707709972986590625834) (lf 1171471)) (node (lf 33538930286643) (lf 79168729890832) (lf 33538930286643) (lf 33538930286643)) (node (lf 8707854107422429315212) (lf 109963242962996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 1098994320172548156) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980840616371656237060) (lf 3375413) (lf 1153055653616320568) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311307415701) (lf 138551351017536) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577380161132188991568) (lf 7010609499510527197192) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 105014032031887) (lf 3318163) (lf 105014032031887) (lf 105014032031887)) (node (lf 96114251527134608856891422) (lf 1116998268757737500) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1826971) (lf 1098994316682887176) (lf 1826971) (lf 1826971)) (node (lf 8523800631) (lf 8781451897892126474254) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1106053) (lf 113643749955258445950812216) (lf 6567779561946705330196) (lf 1106053)) (node (lf 319523) (lf 3342703) (lf 319523) (lf 319523)) (node (lf 12953575613) (lf 1144046255204073500) (lf 12953575613) (lf 12953575613)) (node (lf 778271) (lf 1071972719187050508) (lf 778271) (lf 778271))) (node (node (lf 84122371432581) (lf 115457138711701987074490430) (lf 8781496945983028166692) (lf 84122371432581)) (node (lf 103915460010125) (lf 878307492667850806) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262138234951729288) (lf 1117005968829251662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 950373881993625642) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764486) (lf 3162383) (lf 1153019369732112434) (lf 927828394321764486)) (node (lf 93089501971846011145191444) (lf 8855337954478412857360) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092566125297806) (lf 9150449851752004452406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 1153044114113036368) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893319) (lf 3162431) (lf 8781713131959281877052) (lf 10268893319)) (node (lf 35738222026805) (lf 86865311154204) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023641) (lf 138552156323916) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 9445804897225986129928) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 1153058410180968664) (lf 936830091722686484) (lf 872488965)) (node (lf 12148056197) (lf 3449251) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 98966650126366) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 950350790772703252) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 2105473) (lf 6936777503711955402790) (lf 11476770955)) (node (lf 1581229) (lf 14228414548) (lf 1581229) (lf 1581229)) (node (lf 59928551710733) (lf 475182) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 1062965522482430002) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114908697059469) (lf 3408159) (lf 9445777898717966041138) (lf 114908697059469)) (node (lf 1098981675319459988) (lf 918817891967795224) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 114912858316945) (lf 954868679756480570) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735787) (lf 7674476113383164837896) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307280490633) (lf 3408201) (lf 9445795923012080205892) (lf 119307280490633)) (node (lf 139100905971885) (lf 131948911902748) (lf 139100905971885) (lf 139100905971885)) (node (lf 8120901705) (lf 139654620758136) (lf 8120901705) (lf 8120901705)) (node (lf 68727329169461) (lf 846753699786588172) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13221601413) (lf 70926889492541) (lf 9445795896623801139220) (lf 13221601413)) (node (lf 1368229) (lf 3473791) (lf 1368229) (lf 1368229)) (node (lf 98531217785703672605851654) (lf 116558836432926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 122606552809508) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797112474236461060) (lf 141304358904001) (lf 9002812842170206535722) (lf 9887797112474236461060)) (node (lf 92484965266054652776169490) (lf 79168729743376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306155323589) (lf 819754092120686644) (lf 130306155323589) (lf 130306155323589)) (node (lf 7181262891) (lf 140752454680632) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013723795) (lf 3309863) (lf 1071961172301299768) (lf 12013723795)) (node (lf 135801968418983) (lf 1116987275789402136) (lf 135801968418983) (lf 135801968418983)) (node (lf 679955) (lf 112163071557696) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 6936741458422261956616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537051025421) (lf 3391829) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823350956079) (lf 105557411708956) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007699) (lf 950363984107126792) (lf 1007699) (lf 1007699)) (node (lf 139104664461525) (lf 9445795892225754628108) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11208417415) (lf 141304224653501) (lf 7674647265562168016932) (lf 11208417415)) (node (lf 129204227498123) (lf 107215270019136) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527527676485861384) (lf 139649520484398) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 1004407181648838694) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3285391) (lf 7674728333653995716650) (lf 43433863667727)) (node (lf 33538661834789) (lf 1116971880478523408) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929465414) (lf 116560312827956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 1153044112770859068) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108257235077) (lf 3359031) (lf 8781505966376422457404) (lf 117108257235077)) (node (lf 66524816023577) (lf 10201022488) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002018649834406084) (lf 9298276011418640646208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 8707709954294892953608) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999903581552459918) (lf 3228003) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551833759) (lf 13422362652) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 950340894631034892) (lf 2056395) (lf 2056395)) (node (lf 16712130743) (lf 1071934784022183950) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1597573) (lf 141303956300021) (lf 8560027921910960783380) (lf 1597573)) (node (lf 1368227) (lf 3457393) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 94568603664414) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 1004393985898496014) (lf 843877) (lf 843877))) (node (node (lf 10268844169) (lf 141304358985919) (lf 7674728330355460833316) (lf 10268844169)) (node (lf 25841409253391) (lf 1597498) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 16912842876) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 1062965521945559082) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 3440913) (lf 8560136024794692288562) (lf 1140973581)) (node (lf 103915996995733) (lf 113259361976336) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523156041) (lf 9298077847537477845046) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 1071984269629177960) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546503) (lf 3440961) (lf 9445804925813288452156) (lf 10671546503)) (node (lf 68723570860085) (lf 1116979577059786780) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728663) (lf 136353267253326) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 6567779557548658819084) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1409392645) (lf 8523833403) (lf 1153002877057695764) (lf 1409392645)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 9371765731446508404766) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 1004407180440879124) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 70927023808625) (lf 7010609516003201613862) (lf 13624270987)) (node (lf 16174817453) (lf 16644333688) (lf 16174817453) (lf 16174817453)) (node (lf 51132458639373) (lf 1080969471201902638) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016101) (lf 116011093688376) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731940489) (lf 3178785) (lf 9445831941913494585394) (lf 9731940489)) (node (lf 31339772796951) (lf 1116976278524887064) (lf 31339772796951) (lf 31339772796951)) (node (lf 132505178579145) (lf 1135017065582231610) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 7674485120582419595272) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972861642219094152) (lf 3244363) (lf 9445777915210640457808) (lf 972861642219094152)) (node (lf 138551351550124) (lf 864790088797028380) (lf 138551351550124) (lf 138551351550124)) (node (lf 16711885013) (lf 116009886015530) (lf 16711885013) (lf 16711885013)) (node (lf 112434676557187076642734132) (lf 1152998479011184652) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 7231862348606289805445) (lf 114852675792889672658419772) (lf 6936723459416915230756) (lf 7231862348606289805445)) (node (lf 1351817) (lf 9664225296) (lf 1351817) (lf 1351817)) (node (lf 15503843527) (lf 136350046027806) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 950373881590972452) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 141303956250817) (lf 1062942977796014122) (lf 112711552868493)) (node (lf 133602945179827) (lf 1143993478645252112) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306155323533) (lf 864790088797077556) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 950373883201585212) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 3244331) (lf 1044949469739221048) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 7379508360984463310872) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728659) (lf 8855365002464456196160) (lf 1728659) (lf 1728659)) (node (lf 70926084186217) (lf 9445498652451324379144) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 33537050976269) (lf 3539285) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 475164) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 950373879711924232) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 6936714440123032567822) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 40133852274697) (lf 139104664395965) (lf 9002812838871671652388) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 1409091) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 954862088592457780) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 1062965521677123622) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370723245044522893318) (lf 3514795) (lf 9445669807928862441514) (lf 81605370723245044522893318)) (node (lf 64324987412517) (lf 819734300911386640) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300615) (lf 138550545711156) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845590604) (lf 1071979319612260414) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 954846693886673028) (lf 3522871) (lf 8707746011679214305340) (lf 954846693886673028)) (node (lf 11511308769138242387992) (lf 9150449835259330035736) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9003002017000365523092) (lf 8855355999663247949896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194321) (lf 7674701293364533772296) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080612369) (lf 3211625) (lf 2080612369) (lf 2080612369)) (node (lf 139650863194270) (lf 1135019264605519900) (lf 139650863194270) (lf 139650863194270)) (node (lf 1810525) (lf 950352989259120652) (lf 1810525) (lf 1810525)) (node (lf 17114783927) (lf 8560136005003482988558) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1597575) (lf 141303956283609) (lf 9445498659048394145812) (lf 1597575)) (node (lf 1315079680977813508) (lf 3195253) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1630403) (lf 1144008873956327454) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1004406080526581774) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 140204578889919) (lf 9445669804630327558180) (lf 7379382255801213173892)) (node (lf 61026049810447) (lf 12885450816) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 98959939239982) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 1153037514493132842) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5435957263) (lf 3195157) (lf 9445579740334361378866) (lf 5435957263)) (node (lf 134702322573461) (lf 136349106503696) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523123217) (lf 131953610063926) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856929871) (lf 1099008066416705644) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1253401) (lf 3178821) (lf 8560226103384309628990) (lf 1253401)) (node (lf 68723839311901) (lf 116559775957020) (lf 68723839311901) (lf 68723839311901)) (node (lf 2023623) (lf 138552693194836) (lf 2023623) (lf 2023623)) (node (lf 66528306159669) (lf 6936741460621285212172) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 4630683653) (lf 16980599019) (lf 9002857866071852417044) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 3441021) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7822338331541218279556) (lf 10603675678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1062965520469164052) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 70926889590849) (lf 8707709970787567370278) (lf 1155085)) (node (lf 1974417) (lf 17046986878) (lf 1974417) (lf 1974417)) (node (lf 100344827885064449117683724) (lf 13690830894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016073) (lf 116012436029496) (lf 16712016073) (lf 16712016073))) (node (node (lf 1204243) (lf 3227941) (lf 1062952873400696888) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 9371657641756916432920) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080978823360118984) (lf 16107044922) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1144046262788374758) (lf 7674512142180183867400) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080612379) (lf 3457357) (lf 9445804950002544263272) (lf 2080612379)) (node (lf 35738356244535) (lf 100059450884124) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711884953) (lf 950340894362599432) (lf 16711884953) (lf 16711884953)) (node (lf 139104664576213) (lf 8707709956493916209164) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4764803079) (lf 114852675792886373586534460) (lf 6936741473815424745508) (lf 4764803079)) (node (lf 127554490237064) (lf 1080971123154092056) (lf 127554490237064) (lf 127554490237064)) (node (lf 1646665) (lf 98967589650478) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1098994318561935396) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 1157564759124345024) (lf 7010609518202224869418) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 94567664042000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 7822284277342989189172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 1071960072789844028) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801187861) (lf 3457327) (lf 1153035862406725688) (lf 46732801187861)) (node (lf 31339772813337) (lf 819738698957897752) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762974726248130400632900) (lf 9150539929242110165056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279995991999184976) (lf 936823494652919816) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 4228112399) (lf 3359067) (lf 4228112399) (lf 4228112399)) (node (lf 34638307647519) (lf 918839882200645660) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810587) (lf 1062965519663857672) (lf 1810587) (lf 1810587)) (node (lf 9298276040562678857908) (lf 6936741461720796839950) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9740205143286557491204) (lf 9445872513899808129212) (lf 936838887815708708) (lf 9740205143286557491204)) (node (lf 11611234445) (lf 116561319460910) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035269) (lf 105564659515450) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 1153044111294464038) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 3260681) (lf 9445804915917683802154) (lf 113809185431687)) (node (lf 64325524332597) (lf 9664151568) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858267791) (lf 9298276004821570879540) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 1062965523690389572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087250813060) (lf 3359035) (lf 8707800054874742849596) (lf 954862087250813060)) (node (lf 33539064487979) (lf 9371864807339775852568) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 131954818023496) (lf 680007) (lf 680007)) (node (lf 17248952557) (lf 9445615746041636225032) (lf 17248952557) (lf 17248952557))) (node (node (lf 4362330129) (lf 3342697) (lf 4362330129) (lf 4362330129)) (node (lf 35738356260921) (lf 1080980466318344220) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369933) (lf 950362884863918092) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393785) (lf 9002866869972572291086) (lf 66528440393785) (lf 66528440393785)))))))
set_option maxRecDepth 524288 in
private def p39012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211c0b2839f1ed60c541dd4c7792223cfc01f8423083209647c0867704663d7c402864b041e33ac4738947047e26244bd88eb1342287c2158c770f6d26264c48f5e98ef08cc7af880514423d643cd89111bae211c6b98f8310a23dac18a8c7b18ee16dc2ba4d738cd21c5436886d71ef933ae20c864b133e27d450e842d0d361edc25586ef108e1c647c14cd18162058a5dcca3512a52e8e36b827694433d7c19a820f0f1a244479f814105a62584473897904b23e04402898981620dd2488c2331ebe085402889111f0619a411a824f04b20b94190831b064e3d347c08f6b1eb23e1c1078677066a192c3c68989108e212c7c4877f0e2a1b4436b8f851ea60a641bf823f05a2252451b896292232ee448849898f1a084c5108f5e92232624797805104663d7c10a82350c56198c336824f1f023e1c7a68cd11ea624441768f59029a472c0be8175032216e40dc49118cee33ac06d8113057604b479b80a7052e018458a8ba31942252c0fc88ed122203c2675c0ab1e6e0a5c62f4cd1846608548e789891e5e02bc13a49898dca01441198215017e2ee411a8d770c56198c337866d049e3dec27184b91ae63e1c7af8f81100a33ac7a68f59066a26246684bb99ebe0b94190831b064e3dac7ac8f8710a2084c3c686511443093c12c8f4d1f020cd440287b1143a239c4a389610926002416949898fde0d5c2c8882a923b006413a44e98b220d62271c4e90bb6138a119c28705060a1413d8f831ed63cbc7a986cb014a08cc5dc8f7b0cde24741278259055e3d347af8f810cee262479f922902fa192420e85590ada3e1c42882ff100a1edc50f8a2111d623b44fb8a050d3e1bdc22f84ab088148a6108813f029a3d641bf833504da255c51382e712ca0b3a594c4a309c926267c086491ebe10747978f6b02aa075c01b82fd131212ac22084450b6a12442d091f301622ca24c4c0a50d96084406689051216239c4798953140e09b437b8393176d24765dc8f7b0cde0a1c7c182831ed60a14797827b1ea608cc05286cb05ca262479f891d1eb20c747c386511f0e214479f803703ae02943658dd7245248b637b80cd140e48ae4f3890aa453075c20e84ab088211142da85730c0e3022913c40517d1247601b81d7083a0294108837f028209b44a988e7120a2474066816509561564222498985ca1b2c108831b064e3d7c7ac8f8706fe1944428878d04da254c4ab88e711da262450e8965074a1ec41b282d097730a14797827b1ea602941438f830d9608441418f6b0ca612e401d8bb9244a3d641bf826d12a6239c4828a01019a1bdc0eb88511e7e0c9c7c352258076106418d831d1e7e3e1c0eb855d019a10b4911c9091347289c4d14bb9850a3cbc01d82871f0612e4329841905063dac13d8f53046602943658215049e09641588f4d1ebe3e0433b8bb911ce24144bc899f1402033421684290dee1bcc0eb8559073e0e8434c8f3f06ee067c0bf4bb99f063cbc25c86530846106405286cb04223dac4a3895313d62c54135826d0c4a3cdc14c837f0f163e147ac82e1003600840a6810b1e7e141c0eb82fd09c62ee2119c0a50d96084410a8013005a015411980511ef63cfc20c86530972075c06689051212239c4768953134609b4216837f0aba3d64910d2131f0d487e0538f37014a3cbc09680a118cf0a1402680da94e3319c5388299054a3d4c79b80b504e14876502921b944e24fa90cc655242f00f411352158dc202ec13b52138f260b826bbcd771e7e3d7c908c2eb060a3d647c3920f8cda35ee3c982e1002608d26bbc051046a18ac3368f5f1f0e0bb47ac8d73829a0b824f7c8ed13de189258ccf371f0a02d436e82748e370b6c16e80130c5608d238cc7190c521c6a58ac21100c20a5c120492d949224b2588c6610d81043e3338878821b043400c810e961f1e4c18e87da96172c2c58a8b110a46145c58c4b0b9ae62c445878519161535ce6b98d770a3635ea6b9c5270a4235ca6c3cf6b1f12101c7af4b158a52149428f8d8696232c4458a851d1611405e90790170616422a907c309061a40ea906cf871f063e464008f90a417017433b82409f231d5c4248db29ecb1e4c32f87d49ec73e447b288011ec53e4640488051f2148262c58589016602dc2fa5207816a1b5c13c5205945a28bc4cb5203946226ce50c89b29efb480c14c8f8508c23df2901cf5308c23d42900c0af04fe036a241c48308e616928ffc6dd0e8147f6171863904f147ee36f8274a3f3478c0f991f7839200aa249c67704851236249858d091947d620e856d0cd6111236dc6db0db217d28f9c5bd036d47c62de81b88d4728f44e746a18d46185c35049cb842a085c12f48f791ee272a8f7c171036d47b63088451093e14ac28651eb893e137a8f4c79705c11d1636e82788e871d143188742a3cf16fc0dc41bb83820e541c441b1837616440d851e58d961bc28f1c193038e07ca8f0c7390215477e32f86c08dfb1bf43858644a3bb1bfc3868644a3b70d741df91d9858e0d0a8ebc59f0b1e027424751d5858e0e3c18851d38b660d9c40751d18ea61d3c8c34d0f83da071c0ba4cd5a3a23354687835f19c547465bb8b6706ba2d7266ac36906c63352058cf3f034a3d7a056c0ad016217d28e7c63d0c52014411a51cd84220a741bd8268a397053416f51c9841a088a8e3c04b01b9) (ReplayFast.packedGroup 6 0x8405a82e31e6e0cc40308242a4b322747c248ed8aba23b213bc27f04ed23ae3a588eaa4a308cc7a386590e921dd43bf9250a4af11540155255814a0332929c84b1f1149467c28f8310a223aa927c74103ba13ac07b524d843618c431c824d00360b8a8e6c6cd2399492e00c8021049a18cc1715245829a473e10d82e09af719941198f47005a010401e80391ef63cfc797841d0ada35ea4b2c20d0cb20c2411048ed9ef6013c8e748eb8d8a1bc230dc0a504663d1c7bb820d0c3609ac13386cb06f63e0c1458f6a8c37255c47689650c363d344aa88eb129224ec1198f4700723ddc1198f47041a472430b823f06723d7a91dc5b50b49186e49d82331e8e00e47bb821724763e04342861b1eb2490c92291c8a4930534923c0530ada05f2922c2e504663d1c32386550cb2196c7c18f871ef61e4c20e91dd0fba15b47af83011e7d490e1198f472483083410f461b927608cc7a38039041a0e0c91f82270c360b441998f5ea47f08cc7a382e91ebd48f636586550de148ee49d82331e8e48e601c92378c9e47228fac05323e9209e413858f105d27e651389f8a46b1b4438a52338422251c4a98241000e09aa483ca37120d48c6304887ca45f255c48f8b14a45302c41b852258c721cfa472c8e500191dbe33f876f1685487e107833505a148460f48106a41f1b7c2fa51cf8ab215747bd8f7d883a35ee26d84448caf106432b855d08590c8610a8051064208d226cc4d9099217d24b0ca3512c135ce44e83f29a3717bc27248838956346a43dc87b0bba220a68dc5590aba31de2228f7a98eb10742224b4780e216925a1c89d0e7d2c660ea83a694e328345114a09816a1d124f9c215241d23d647a8a0892c728d44a3494b8ca2106401d84b9085a1ebc37b491f91da252a488c62511ea27ca474c41f00da1424344845c91cf1b4c36a85f491b7236c7c4471b83360d62249c02105c10eee10a866d0f2608d400982de862b21b440e87d6846708541198f5f12223cfc18a82e524210c8e4a48a3712a90c5612789111e7e08cc7af82151e9a083c18a8f870cda0eec7bb833909263dac191823504b200440098f810cee1c6c311823f129223ac4b188e724263d62473c141059d188e14a86231ea51c6e9098f590706247a249c3bb1eee0c547c3866d0466085424983791eb20c746bd449384663d341dd871b1ea6244479f84931e5e075c10a8f771732188e15182a11631124e7a682331ebe0eec7bb8339062a3e1c336820f12223cfc10a804d015e08d412c831d1f023d6433b8141059e258c4758949047e0a8c13a86dd1f090eee18a8f871e9a083c4888f3f04663d7c1dd8f8316863dac2498f530c4600b402680551e5e3dec27181d7014a194c25c8c75244a03347ac890502820cd41bf88e712c20b3a311c3151f0e0eec5a18f6b1f06124c7a986cb0cda3d3410789111e7e08cc7af8215046a0c747ac8141066a0dfc167896511da255c90f826c89270c547c383bb0cda3d3410789111e7e08cc7af821514e208d412c831d1f023d640a0833504e2028405a80af1e6e3cbc03080370926252447588e912c6003431182d294e33e0c10a8011009a015413a8f2f1ef6138c36e84b914e23e125a1cf830cda08cc10a8323046a013402a8f2f1ef6138c512c4b918e9247e1388f5287770c547c38233123e3dac1918875081e0eea510c0b102c126264b08a3512f1247e11982150e363d4c479c6d704e51c6e18a8f87122208cc05881b116860c747ac837f16890c567a68989062a09647c04315846628847ac83311ebe0ce47bb83151ed6244438d884b1f12104c477cf5f016206c42028b468e3708cc5108f59066223bc18ac215062a1c6a477cf5f100a192c4888f3f0cee247c34f845f18ee1edc51288f31246288c47789a50d361e6c7b58d1b1aee35cc7bd4d77883a015433784409ae7244479f845f18ee08cc7af88050f36375c2118c910aee15d430385b703a6304268dc9111e7e12ac68d8f7b083200fc2164d1b9ed63d7c19c8f7712223cfc6eb841d00aa19bc22186050ae616dc6688f8309b63cbc01b81d719d702c40b34cd18e921d5c3a58f891f0a104c63dc89d11c131de2ac855d1ef6262e20e80550cde110a48fc2331ebe20143258a211eb2244479f821513ee23ac483891f1316280c50f87b70f6215642ae86211ef6107402a866f088a08d4255831518ee1bdc7c14c779ed612ac26d8f2f03ae0e9c7b581d7006e3d7c1fe83631b0e05843bf800b0192287608982c293133d344888f3f1ebe09647c0864b100a19dc50e85590aba3dec20e80550cde110c22f869f13f623bc4be8988943b3d3412c8f810cee08cc7af88050c9628847ac879b041e244479f82151bae31dc7bd841d00aa19bc11a83151ed631ec34d869f08be110c22086050ae616342c785b7143a0dcc4bc897b11ce23ac4a3891f092600040048cd0943b1d247b5841d1e9a3e0433b8f5f100a192c3cd820f1bb60ff46c383ff11c623847bb8847112e22743db88811f0a1a4450e84c90dfa239c28582d7128e346c393823e98f72014325820f13ea27dc4fd88e711d623bc4a3891f143e25f424987b706e60004004839f02c931de12c8f810cee08cc7af88050c9628847ac820f12223cfc01f8c770e920af434d89f513ee27ec47388eb11de251c48f8a1f12fa124c3db83730012)) (q (ReplayFast.packedGroup 6 0x86c797829300721974921893d146e25ec1b988031f0e0ac43c98645003e009454783ef020d49e67af82331e8e083436682990cf22f9411f8a35129224ec51b895504d6000c05292431e5e0bec1448f6a99430abc11b8245046649e46508f850edf1dbc12f4ca19ebe08cc7a3834f1ea60834366829917ca28d449d8ca116a210141ae8f6b04420a2c935c6551f0532867af82331e8e08341af836301620884650831f24d549e67c482af06623d7c932835f06ce02c4939c14d043608cc7a382e305b61e2c3c983171f0e3dac32c89651096250453887b0a4cb3d7c2058b72a4c3079c1f8525b8cfe1cfa914cf5f04360dcc1b8880301623e1c608c14d11b70c7c9094567841a193c404822106e624f451b897a848b0d3c7a98f5f04663d1c10686c30ace3cbc14682891f063dac32a82fb11b63d34110893b146a251c4a982451eee2f947c28c11055e0cc431c9228a467029c14b826aa45308cc7a3820d0caa3d7c17d8221127e289c502893d146e25ec10d840506e60dc43fe80b1029a0b8418f8f8710a2200c8f28f890e9231ea608c5671e5e0a347c18289182133ae7af840504663d1c17d820d04da0e941d1800b10a2248c7c3831f24c12f9614c8be4982308cc7a3820d1ebe3dac32a82fb0442250450689210c72303610d82e3027e05344914be58cf248ca491c2331e8e3cfc01e8f5f05f602c493242458672091246dcf5f04663d1c2b38f2f05123dac17d828d1f0619541a78f53041a08841448f6b127628d44a98883127e289c4c6893d146e25ec49d8a3512a63d7c1198f4705123dac17d828d1f0618c410d80a1014e3cdc035812d049a0abc1598331068e3ddc1ff91cd06f60e941b98f85108e213c3fe91e111b5220e36182331e8e0834136837b11063dda2b3c6c3069e3d4c7af82331e8e083401c80a50ace3e0c14586d11ed63e1417d9243127628d44a9826b239a0a647bb8f4d11070d1c9264567869e08cc05f86e50526159c491863904360b8418b8882967320141b94923829a220e0e88f3e8acf08cc05f834f0dca0a4c7a38655007218e47af821b041a159c2ac888305c204fc0a68f3f0602248c0b24a21924228344a048838ab208cc7a38039041a0b9418b82271e7e2504506892119d5159e11980bf069e1b941498f470caa3d4c05280390d8618ec31c86291ebe086c1068883095612e45108f7b0026014c21e8f3f0602089c49d8941146a28344a38953124209ac17082e306320ebc1d485671f0a2f9459c8be906de31dc6084be59f0e3d7c42486ef1f121dd45f28b3518ee0dbc6064c778fde242e2dd86bf1055159e7af82331e8e3cfc180829d0ace3dda441c2331e8e195401c86c30c7218a410680cd1212242c51389e7127e281c11386f705ca0c0c42387dd1f0d0d3e7af821b04663d1c106827d050209fc7b58f831e5e0bec32a8039044e24fc4a08a27141a2814490834f1e7e075c441844505c60b740108013005204fc19782790e8a059431486c31f0a156451086f70de6211c427874b0faa3e2440e8f80944312ac25c8c769107075c1198f47041a195401c8f5f05f6089c4a08a0d144624fc5138909043618ac31c863f0f161e4c13c8f870022028442887b511060332222c33104fe3cbc13e8f6b1e7e075c1198f47041a0a047c1865500723d7c17d8227127e289c484893b146a251c10d8dd71bb628840088025014209bc24980cd065e12ac25c8f7b0cd6111422086450aca19cc3fc845309221694342867f06923d347c2927d1eed2886198827f1e5e09f47b58f3f03ae3d7c1198f47041a0a047c1865500720bec113893b146a251c4a08a0d124224f451b897b04361d147c285671eee0ffc9148f5e8acf0cc479f82331e8e00e410683471e9a19e4121800914410d3e7af82331e8e08341408f830caa09fc797803904fa3dac17d8227127628d44a38941141a288c49f8a27140a086c0a69279063e3e1c428927b069e3ddc2398f4d0ace0cc416b925b04f21d1431d8f85005619e402c8242a4b73d7c1198f47041a0a047c1865504fe3cbc01c827d1ed60bec113893f144e281449d8a35128e086c012826f24b619cc30e86770c8a1bdc7c084b90cc23dea2b3c14d1ebe08cc7a382fb04360b8c3c587b50ab205da239c21b068e0b8c8fe8633003209321a7c851029a08cc7a3820d0caa00e47af82fb044e250c4f389a712822834511893f144e2634502893b146a251c10d8dd91bae37546ed83ff074a0e9c1be81c103b205dc2ac92730f6e1ed47bd8803100a1e2c310861f083a159c7c082e30dee1bc43308331095612bc22085d508e6278451e8a130eca49f47a6834d069e169293ec20d054608fa93dc2331e8e195400880531ef612e437b86c304f149e60a6827d1ed60a047c1827f1e5e08cc7a3820d0caa00e47af82fb044e25045068a2304360b8490986390f163e1c42887b50ab205ec0088278a4ef02d413a5275928e254c1225273883212e42165271977224ea937c9e7134d494e42387130c4e199439f8f87113a494a936c113018d49ae32c8f86a4d3258c49d526783aa031a565c1171595248e491822713ce250a932c1d302c1498e36580a50c362ee4135526183a6075479f8f2f029a497e025817484d302bc36b8276848b0a541bd826904ce18740038244a4bb1b2c37b525b843608cc7a3820d04f2) (q (ReplayFast.packedGroup 6 0xe9c20782531e9a088c49d893f128628d451389e70ede28144d38f850ee219fc1a484451ef612e437b8847076a0c6418b8f870cae3cfa222c6610926120c25586f7108e1b041da85bf062e06da1d3c1d904fa3d4c7af896504cf094c7a6422783b2091410d858f0b461e540db814d062e0b820ecc2451ebe08cc7a3820d1ed60bec1338f53050209fc7c18f2f0caa00e4113893f144e28144c681d91f0a1b141d38f8710a223ac37886f71f021d3425584b91f123dec58c8f5f1bae376c1fe83ff1eee11142498349831a0d241f844938cc21074241843d088216e402981b6888b1a043ca834b1136206c3fd43a78f2608cc7a3820d1ebe3dac17d82671ea60a047c1865504fe3cbc01c8227128228344908245033e086c1be8f3f088a075c0b0813f05c50df610d8c1083b3099c7a982811f0609fc7978245033e1b740ec837d09263e1a1d2c66b0fad0df61198f47041a3d7c7b582fb0caa00e4113893f144e2634502893d146e25ec42886f10dee12ec257837d1f12361c401837686fb1d2438e8f5f04663d1c17d8dd91baa376c45788db1eee0ffc1d383a503820df42ea89e1147a284c3b2880506ed07661338f530dba1c747af82331e8e08347b582fb05023e0c32a827f1e5e00e41138941141a288c49f8a27131a28146ec8dd51bb6188436386c90d863e243ba88db1eee0ffc2498f8710a20e9c1d287b10f6a07040ec81d7100a201c2ea89e113be28f45248a13139a1d942b084b90df1124e3c982671ea6086c13c802109260b8c18f844491b71b7410d889d04f21cfc3a180b501761a2428646c384663d1c1068f5f05f6195401c822712822834511893f144e263410d8407109e0e9c0eb8f3f029a186c46d8f868c37200c3d842679ebe08cc7a38f6b05f609140cf8dd71bb6099c7a6896512aa087c79b893b127a28d451b897b055e0acc12f876f1f0a19fc30d8f891b0e0dc41bb83310ffa200c9308f87131e1b0c365873f0e823e0c4508507151e17d24c7c2670466097c7a68f5f1e8e3dac17d821f127628d43b78f850c363e24122819f127a28dc4bd8d8706ee200c7c3865f0f260dc4198867f056224fc5138a0512aa3cdc130821b131e0a4c368864500520b8a547c65f10e61c4c3028f64931f08cc7a3821b051a02ac7c18655109e1bdc25580dd00260b8a3b7c6cd17c9186e15982af1ed63d7c1198f4705f6099c7a6821f127a28dc4bd8965048a067c202889d06ee1ff447042679ed6303413343e78d9a0a7c053826a84cf09140cf8f6b1ebe08cc7a382fb043e24f451b897b07ce24ec51a890f12a6094c7c082b3055e086c126801b00b201ac79b82671eee186c14f8f851ebe08cc7a38f6b05f6086c17183f305b61e4c44e832f1f123d8c939461b814e08cc7a3820d04d61b0c36683f1249e3e12133c0a7077a0a6c13343e79ebe08cc7a382fb06620d1c1b883ff1eed091610d876f1e9a186c03582451ed60abc1f3834f981a0932122c245069e3d4c1449243014a3cba1f3c2450ede3d341a78f531ebe0d1c7bb8a8f1ed60ffc1bd8cac848b086c3b78f4d0c3601ac122834f1ea63d7c1198f4716723dac17d821f127624f449f8a35146e289c4c7897b131a0acc606824d06620d1c7bb83ff06f60a741b883a31f0a1cfc44281f507cd30367af82331e8e0bec10f8941141a248431982491819483610d82e296730d3c7a982891e5e02941198f4700720a2c7c186cb0caa1dbc7a6861b00d63d7c10d820d044624ec49e8a35146e254c4bd826d241a3ddc1e9829d07823e14345824d069a0ac41298f8124a6498c9098f8706062ce2931cf5f05ca0c641b988051f0d494e6ed802102a207b4083520d869e3d4c1458f830d96282c3b78f4d0c3601ac10d8347081e09341f982b104a618cc339868b110a3e041718f850e96008439584eb0215186e3b78f4d048a0d3c7a9821b1bb63cdc30d829b053e3ddc7c283470d16093415782b304a6006c038873f0e823e04286889d1142176c24f8f8924a63dac14582e305b61e4c1d788272419494e7af8f8910120e3420392531f0621fc4278d6b8eae35aa929cf5f04663d1c17d821f127e289c4c68407051a494c79783a703ae49cc79f461b869e3d4c053876f1e9a09147af821b04663d1c10692431ed60bec1338347043e24ec51a8953121e09ac36586cd1f063e143b6868b0e82093427582af00b203dc0ee83f0843f08cc7a3820d043d099e1198f47041a3ddc1bd826712ae254c5138a35127e186c1108f2f0caa0a347c15243869e3d4c1198f47041a0a2c1448f831e5e1954365803904d6255c513893f04451dbe1a78f531ebe08cc7a389650ede3cdc4aa922185ca0c041818f3f1f0e32863c9924492ab018414b820d12aa090430b861d044249c49194955841a251c4a48a35146e24ec4aa82210c3248ca4b2c2331e8e08347bb829506722a3c7b582fb24ea28d449d821f8442259410f86551f0e35ec7c14a8f84663d1c106828b05123e0c9318f2e8edf3d7c1198f47046e09141a78f53043608341578ca124f23e143b78f89151e0a2c1448f831e5e195401c8223127a28dc4bd9265081602c4914814d062e0c0c9104a8f9f1209147af82331e8e08347b58d8705f6159c7c087710cfe1cfc547828d1f061954110893d146e25ec9144a8f84663d1c7af8f6b05f6159c7c08245069e) (ReplayFast.packedGroup 6 0x7641d88f5f0632124c7c3893d100628dc4bd80b19ebe02c4205837681c7086c0ec8209088a3d4c11382331e8e038c7c2834f01563cdc4aa8f4d068e100a071c209043607642228f5301c63dac207822704663d1c25d8f4d12aa3cdc09682c30ee2097a25dc209043607642228f5301c63dac207822704663d1c106834704a61a2c1f98f81049a2274327834900363e24110927305c6250479f862b0f161e4c5068f8714461ec43d9884911da3e0a1a7c21b03b211147a980e31ed6089c1198f47041a0d3c79b83e7053e255c62f8a27127e124a1a7c1d9025a0d3c00780da869f082410d81d9088a3d4c0718f6b081e04b416187490d9a089c1198f47041a042c275834f1f061954110893b146a282c5f28f4d068e0fcc442872b0ce609321a7c209081e07647af877f0ef63e247c0840b101231cc6438319104d038e0718f83044e087c49e8a3712f624ec51a838d0412086c25d84dd1f0a1b345f28f4d068e01ac1a744dd815604b4113820903b208cc368876d05860ff42098f8924520cc426e810707da1cfc345867f04bd137610d800f0036037c17184dd0c561e5c3c9887d0e2912ee0718f83044e087c49d8a3512a608240ec821b04663d1c1068ddb1e6e029c4aa8f4d068e220c1f38f850d161db41268741003601c4171850d0c56132c38b44038436492a071c227043e24ec51a89530412086c1198f47041a1b2c0718019014202ac201826a81c7076407186cb04663d1c32a8227043e24fc5138a050412076425586f7109e21447c48f8708260df447744039e6e0a7c14b8f851e9a1a2c1a3824c8767199443e40e381c6012c79f80b1036203960e98b2481c3038400880e48747067c1bb42a7831a099e2df81b6848b1a2c36e891d049908267bb81d91ebe086c1198ddb048a099c12f82091ed60ffc1538c7f14de0dec7a9827304e231949268019002202d41ec834d23f23062153c2270436087c49f8a27131a3d7c1ff81d905760a9c7c188f31ea60dec5a283a304022b82153c227043e25045068921127e289c4c6893b146a254c1538f5306f61b2c67542a7857a099c7c081d9043609cc13886dd016a3e1479b874b054e31b2104c2331e8e3ddc1338f81048a089c0ec8f5f0412317c63883d30782159c25d8c728413089c1198f471f02193c1d9893d146e25ec7af8319062e3e1c402820907fa02c41bb42099ebe3e0418c8f87100a0c5c79f822704663d1c32783b312822834511893f144e242449e8a3713ee24e44bd81d90d8e08243618f89104e100c643420984663d1c79f803d03b20b0c3118f2f1ebe044c0968f37016210040ef82088d8f20141198f470c9e0edc42387b702b60ddc1ba83c716811b0e1198f470c9e1d243ba869b0cea3e12311c1d90c463d4c0528a1d018d188e0ec821b04e20b0c050926c876708cc7a3820d09260894016803d1e7e05340ba4267844e07647af821b04663d1c1298f4d0672188c13386c31ed60ecc7c4840324510ece10d82331e8e08341d9893b146a251c4a9823f047a187433c800700c209ac7c28f3714123d4a1d9c22703b208cc7a3820d092608841d9926a8d87086c0ec86231ebe0ce411382331e8e083410f893b146a251c93a823f1ea619e47c286dd04e5195e43783b68767105443783b2897710547c4449384663d1c1068319062e3e1c79f8659242d091610d82451ed63d7c7bb83ff033e089c0ec821f127624f451a8a3712a625ec1b884bb06620ce47a98f4d06f647346318f8505361a2c79b806b049909167bb82451f063d7c0ec84931e9a195c7c48403033e089c10d82331e8e1b0c4be897b141a28dc4a08a1f0d8e06c40a6831706fa0b847c3862b0c721e2c32c88030f62211c15e87148d8f076432b82270d8e16fc12986c88edf168c0db46c984663d1c1068f81105e193c6bd82248d8f089c0ec82331e8e08341298f810c9e0d241128ce3007a0c5c79f4657882a195a361cf5f08060ddc3fe880910063e047c3865d06321e4c43a87d68caf21bc1d98317036118862df87eb1055124e0cf822703b23d7c10d82331e8e0ce4311849304cf08344bc897d146a28344a38941047e08f430b80010449091611382331e8e083432a824512fa28344a08220848b09147c0819f044e3ddc7af84930672099a25dc19f044e3ddc0ec8f5f0436376c1388273003200440108025016a18e436e82e31e6e3e141988191054e0dc48fc8c630786304a249c40106e111160578270848b08cc7a38655033e089c1068221127a28dc4bd824503610d267af8809100a3e247c3831910da0eca122cf5f044e086c0a6831706fa0b6c7c38331100a0dd2113cf5f046648847a341d99ebe08cc7a3820d048a067c0ec827d05160a247a98f831e5e19543658039014a088c49d893d146a28dc4a9897b04d609b41138f7707a60f049108370844f076413e8f5305123cbc1198f47041a0a2c7c180390caa089c7c08223127e289c502840f06920e9c47591e51f0a1d5c7c4889d07e60d1c12f43a7908e0ed21a4c24503b209f47a982891e5e08cc7a3820d05163e0c01c86551ebe089c7c08223081e0d2449f8a27140a24f451b89f712f6067c1728319062e3e1c0db88050b7e0dd4668833123ca1a6c1f988490cea49647c44227844e076413e8f5305123cbc1198f4700720a2c7c186cb0caa09141068dd71bb6)))) (q (q (ReplayFast.packedGroup 6 0x10944e0856113aa27444f48a2f148626f442d81d50985270630181d303a2216c2618a4313d227024a9c54d0c060e844a949bba55a290a492c92513754b960c881b692a721640af8952a5c71fac414882d0f7a20ba493c92708d14b8693c8810a5bf03e407e802aa5bb02cc0e552db8b42124296cc7e3116220cc30183a10f4e28ec42c52d79456202a96ac17125054816902840c8d931b2420652d3907e20f432252d18bbe17cc44049b1945e26c2967c6450efe1fa441252cd876244e2495c99d12554b2e0fc8c1a948f204c5148a490c1a291c44552c98fde4b1e3e38828930320dc30683d70fce222a476c8ed13014b163f7882ca58720dc1eb9228a5831f1c4134c7f8ebe13bc3728c7ea57f184c39b88a511521fdc1f84d878c2a11442998d86a57b1f9440952218b7248821a7c61507de0d3a7c2c6150e6e0404452859f1f09035606a802aa57715342b0446d889211b24afca1912be0ab295cc767145a28bc50a4f5f8b6e3d7a638cc7110f54ade41686830b494ad646292b38fd620a2478c42508d1003600689e711e148863e992208ae715443038572a56315340aa8562a55f16840d952ad93d227524e1ca4913854aae3e3887ca55318343f192a8974708645d152a98e4a1d944478a0914214a9e4128dd5105d3d7e2a88f5ea54b15342d5815f0f5617f42b14cd18aa2334226ec55109b9285e50c8a16a54716442d18828a543182438288788d4b1fb435288248adf182443c4435886a15ba94fc613118a1fac4534f5f8f8a3d7a94ec203169548862a8860724414a660c6861503d606e40da80f925314a6e304887ea53305a493a52979432257a94ac551244128ee407835386a628ea949c96513294a4693c880ea51f181c440528d893e17d2945c5f109cd4a263df864490ab17ec42a4353947a28aa1a8c3510b460d4a42ac8330fc615342d587a510a94a1e41a87a7250b0e5c42c4f839f06202a91fc7f7247d4a0e0c892818b7206d291fc613119248fa93fc54d0f4a158a93ec49f0a9149ee280810c9447177c2eb8a22939f02648f848558ac6273c4ea8a3d13d228ac5258a43101622243a58854a4f31a8c5155275811e02140155273837206d40228f62a4db1f8c48e526b8386498a932c5bd0369498e1a19261871225c64b89259947a2602929c54d084a157a928c833134d25be524896ea49f282451449d9949227642c3524d8fe21fd432245738b7215ca4cdc99d1335492e52789c994322722921c53b09c948fe41d88a6a47b1f4c303887ca3b31f941b091d8a4530b1c0dd522182e215ca90bc5af0d32204a8e6c0ad00553e1e41e887c9f0b14d42884f838b0211b27c0c7ef10513dee35786451ecb1bec41f88789ec718541f48f6300c607c27b1c61507d229bc31181c700553d7e303857292e728bc4b94f4d8fda1fa43224f3f949225bc1a146c98d92291a6edc61307da229c2f981ec9bb3210c42086449bab155442087989b0f04042864d7b8aa218142b94ceb8aa215ca668c42f0add321e297849f09c131fe24a84e698e715442b74c718c12087e3688769043d31960a682da98bf065c60cc4550b4920be357882e98230384606c0c31f852f96163911e97371ef43e586449633232c3f586130f721f0c41d8b18968b197c3ee4b41906a0e4c42c4b39858e444258cc8a515c31cbc3998644951f16fc0da4a6f8c2a0fa4511c19903d9287e2df87fa943b072407c81ea92ef26744bb4a0b8b761aec4164a099492291a4d7c6090e0a21fa361c39f0d85269e30687e707c6222a4c7c7e7079624724c6c4510921259651e8a3a92a728fc4918562928f274442c8a2f147d24fe1638310926b11bc493c9cf124b28f44d748db8b7e236a491ca2f13a124763068833116a1b0c44588ef947623b651e8a4a91d7273c51e892491b706340da48838cfe2292417c7eb0c261a9432288430e5e22923fdc19103691ede2a887c90db619123bfc7b90f8619123bdc9e912691cae51e89268d9329244c946c783221fdc1aa46c3916a1a3e41988588caf16dc4144623839207b2111c04104451376302842f0ae112ee4a38a3511f111ce347868d0b490e9e36e873e869f1fdc45343498c96200434d42e18c7218f40a882e085c702c491f8f58844f0b941d3421f8cba1c5a0ecc12d01b5038e19c867924f902c611383491ed6087c49d893d146a28dc4a3897b03b23d4c0718f891b0e02c419892288163086c1a48f6b043e24ec51a894703b23d4c0718f89128228344908f5f0162200c7c3879306fa0b8c09f892281630d247b5821f127628d449e8a37128e07647a980e31f1225ec93980b0841320243a8869a83b308240ec821b04663d1c106827104e6008405a86390dba0b8c2398f371f0a0cc47a682a500c208f2071c20908260d247b5821f127e289c502893b146a254c0718f2f03b208cc7a3820d014a12ec9288775069e3e1c7c2837d0d9a3cfc13681d707262e6a25dc0e31e5e0294104841306923dac10f893f144e24241198f4700720764161811324cd100e345873e869f08cc7a387490efe48f47c14349841207642078349062e0ec21a4c209081e08cc7a380e31e5e00e41068f3f069e3e242018f83243224f449f8a37144e27dc484834903a2188a249c0b90be90d26104840f03b21e147c083490d85100e104840f03b2195a1a7c209081e) (ReplayFast.packedGroup 6 0x62492887e70b0e29329d1c6330fad2916335843c930f0e244c38a44a743128c273539f8f221f5a9c1c6070f8a4e0a9cec0ab01b54e6e1b0880ea73311442855397832206e29cac9d113a94e4e044818f03654e464f189b124654e3e044818f04cd4e3604c81b08df71c0c37d476f8b1e1dba9c5c5f109c94e2635e92c0a70f013c9c2c66b08854e0e2df86a4a70311248fc537f8b7e1af4416537d8886199c27246a591a21a929bdc06b04994de69a58880a3d714b48f5537791964dd63f5882ca6e7025c0d85371918a20ec9b7c7eb11494db60aa936b80ea06c29b4c09703714abe2c692aea6cf1adc3224f839362278c7c153658cde31d29b1c5a303714d860c681b8a6bf1fa416e535d88a215129adc6d10e2d4d66211879b18e54d5e1f781eca6ab17bc4404935884a17e449a92baa5234a442b15353809e11029a8c4ef249622229a7c5fb02ba1ebc2b1534d83321fdc1f78354a69717bc27353498092027a9a3c7f707de22b29a2c063013d4cee3f1933aa68727244994c1980d230629a0d2d30be94ac63cd92b0a67f1c94446533d8b0a203a99dc72311114ce62cf882ca66f012c06d53358dfa128426f42d78fe60b5c3cc45d18ba22222398c645094a1cc428553339496259497153318b660db496c532f8d8a192434e86f313ca27da996c8330fc62222995c045013d4ca6010817482a706540a953278dba09d295ec36725794c96228850ca6474b4c43e5321809210fa7c1c7a50d323e0a98fc6650e2928be0cd8a2e897b109495d84bd137f26fc4e94f6183463d8298ec4f324962232493c5f9084a249c95d48f791ee286a98dc469124a12f298cc14b03d54c5e0c9802aa62b1f8c989c83311154c46377876282a70b540a9530f8cd61102986c49f0a151f7e39384f28fb31f7c31587d8a617064c0a953098d160932983c6db0e81003600689dea60b20dc44553038fee229a976c66108814b9e2da8ceaa5c7180c41a839910b11c6e123871aa46748cc40552bf8d3211ba954c0550cde08d2919c58108d1486641d88a4a3fb4bb445251f9892e13ba8f7c5d110b547566398f8580a611027b1c49f0a19343e39283e1111d31fe3f7882a98bf11442444a49808a01242b84a3d833628de03385a4946b10e46394a2f832a00aa516c84725cd289e3058c7e8f6f1eec3db49d58b72275250ec5bf25c528667c292be941f22dc9544a0d83323d8a501c61523f127fe30a8d0e90ab22dc42a482f919620ba4f8c21b23f927b61ae91d493d70c2c50e42238cb6088a361c6030d8527a630a8c5e91e7085c479444584fe11124f3c21911e509de10c8276933b083c919424584320912169c20d24310b462dc91ee847b083c11e421384260b4a167c21305a109ae10982ce8483083c120423f841e08fa108c21104d509b6108826c88531064214442b883210aa216c4190859088610682208ac715342b1455f8a9a157a445c60d1115078630781e0911b183444648898c1a2222448c60d112113d630584f489e7182c27944ef8c1613ba278c60b09e108961068224828f26740a34987933a261a4edc9e913b5246e4f4891a925327a449449b593d226d247eca2711f9277651b89dc934328dc4d0493d946e24f24f2ca37140526fe50c89be8b0f28bc2c34919945e24624f1ca2f145925ae517896a935728f44d54969947a25a24dbca49136d25fe524897e92bb29244ae49919322283a4f0c99113fd26a64c889a8889f279c227491393ce244a480c9e7120125f6506897c924328344904625946a1892472ca3511c9243e51a890e8c4b27ac31249df93e218924eec9ed0c4917564f185d493b727942ea49b793be17524d5c9e10ba9161e4ed8586923727742c3449d936e1272227c9ab089d051e48d8146923324640a353018cee090e1078242862b197c18a52ff8042473a668c5b50c0a3342962c18d03d9223e306888ea3a71f948e944358c0e10d2441c613110549de2df92c48c4718543114c65843631921f3c21107cd484e10c9276a40f08649034b0f8cda2c3a8fdc21b242527ce18e89f287770c741dd51e98d1647fa7acc21923f53d1e10d91e88e8b08643a24235842a08d221ec41d0879110e20e84428f3315543cc41538aae054a126c217049909c610c82708aef15442bb45718aa215c22bac5510ae910fe20e843e88831074220450d8c22143222ec41f08b909e610c827884e708641394275843209d2287c6110a1d142e308850a8a23184428845138c22144a456c6131159229630988a49153184c454423384663d1a058c0b11eb10b7e10d82de85b7086c16d42dd84360b728e5c21b23954bf60c891e683e318540f841eb8c2a07aa0f6c61503d9229e30988a69157184c455529f90764a7a91fc3eb247d37563f88dd484d308641345215843248528f1c61523c53dee0c581b28d4b20a441386a50fd23dea97dc84310821ccc4178b9b104d07ce30a81f2a5f316dc3e28828a5ef114c2d252f588a214cc24852f3803605ea978c49f09c91aee35d882483df18540f752ef830a0d1221ac5510f9e10d2441c7f511054bb63e787bf15c11bee37d924ca5d7168c0da52e98c2211442d252e7915e221441988df10b21aec3cd882a943b0c14186907a93ab06d40dc816b24e9274630a8a1c92a71ebc4a949c1813226f60c691f08ac316a42a686030dde)) (q (ReplayFast.packedGroup 6 0x17412154f1917e36c2a77cedd1c3e1954a739269044153b633a869ca9d7044c06e54e98f8e2382a73c061054a536a77cc6110c261d0c3a4877523ca213c77c54e58c2618541fb54e38c22184c3b68742a9c304b408654df8cfe184430986d10ed21cf2a6ec1a900f1536e33c824095b71c043224ad195b607d456847738ee61d0aa6cc0b50e89535e4f08950a9ab00e492054d38c22185405a806b0221305e2df882c8b0b0bf4180909086830f6c1f28c16867f0d042c2833e833b06b40ce54d1865615b419454cf807610a491180c8a99b00cc8e4407180e201ac28654cb8caa531ca64d21d0de51dae368868b0ed614043a054c780724722a62c6170c3a1bcaa61c9a912055306a609021060e419aa60c2f105de40424b8c35f12e152fe46992c6a97b1ca444648898fc622dc44454bb8f260b7a812d025205e41fc17a9104a8eb010c0959474a04b52ec812830120dd52ee17482eb202952e628c851d1ae952de3688712a96b142c28981330a9152ce824909f0602457aa58c5b70c0e1f1463947358e6a115c285531591624c529a0c609268152be24386610092110a9d4c5a9275152b632e8665104952ae0a580b300554f2e41b93caa8db01aca3654a983320fa40f853918b5e1a649c854a78d6e20aaa52c78d243d528e0248661090e1102a20cc572882301aa50c6070c1231d2a4fd06b03be3f52a4ec6670cd621eaa4dc01301b94f7e36e93dea9331824385887ea92f0cbca4ac14d2419524e09681390a195246008802102ed523e11887d10655523655c8699154d522e00e801f2499522655a8aa70a3a2ab2a43d15722be1d5c8ac50ed9f5e20247e14383a1da0e0c1bc90e4a1db45ac1bf90ec9fc323247f08416821f181c3e7810f18e55216048808900553f861d68c811fc20eb41d5923f18fa0b1c63c548399ea35041638d209fc323241d6883b11523f84a35c6dd04e53f867f083ad253e3252856c02102f93f8691f83ab119251ac1d6883b1152520c88190cb18d60a5414d90ad26f63f82a41cc7906c231f2a40d481290641dc182900ea9070c0c1809026a9034434810830d20cd51fe3d592e0a8fb012c0be537b8d164deaa3dc05300551c0e30387030f9e21e2982c7e3260951e60828103005551de027947581560372a39c05100aa15c2a38c6350c761d02a37c6290e8151b612687f50d1622b28fec87f23fa21f2a34cc7328d233aaa35c2dd0f2e1e54453546980a605d2a33d2d3273d519622885010921518e239824ca3c7478ca3181f3140617c422c850ca8c716840cb850d28c3129c015545f8be207ca26ec5b509b951762da8490a8b718c436054598096013c2b852dfa8924b7a8fec83b0df647f296fd2df23ef51240f881ef032e47da4efd24d11550a4602682908b9b20d442c444f8156042a02fc5cd092e12644ec89df00be113aa2bc69d28ab27844a254538bde137aa28c5910b42123aa27c5390919513607f850ca89749a412053fb8c721f6a4bbc98112ee4feaa24c1c7032607b2a23d3b908514c2e0e3930aa88b070c1cb883524c125d61ea81892842070c4ba877b03c1510e407835310bd51060fa8b84a87f1824a1ec71110fd0c46952815f072a0b1c188543b8d3a01f4a1cc90113f950de96188ed130150d60e385f4a86714042a2543180860372a17c49709e14c5e0cb93168ac3148c2b05261858e0f549309420a85b163c2c88dda946728cc409542b87da229a970c5ab25c2158aa14c8350dde216aa10c1892841509e31c8716a84b0b1c1ea83972221508e07793e3a7c607829d4c5f9084a4ea2a10c3d523b1276e4ed8a4292db158c188c96d0621507e90d8908a83b25b449f4a3b8f4e28ea979c7a70f4a33ba0cec1490339349e31987da9a0b003c9794cb180a232ae3368234988b1a645074c2d985a341469383db195530b66228cb107aa30b2622c3df07a60f84622541b9712316c0fd8b22a833014c63a54178d061a042d254158bf213044df8562a7cf197c9f35413858e2bea148c6690521504661f8b6f03f62bfa148c2910469503e08081eaa81b185430983faa803500458f540b8f5617e494854099e4621447945407884a4aeaa02c9bb0d1d3ffe0748ffea8071f8c3f28d24a8032e140fd8c56a7ff2e1c0fd8c5892ef25dc52953fd8b561e942fd929092db4ab44b653fb87ae476249fc397127d28ee51d928692e3061416383d70fce4b0c4b88342a7f302740c891f0a3d71c148f553f790660f7497188ef11154fd639b930ca7e70f8c1f28c6082ff182438284de82f305fc0098178a7e31e9440752fb8fd6229c97d88aaa7df004404f53ed8b5212f29f5c725111d4fa6392876493df02d4015449d93de12729f3c65d10f54f964198952a7c74d0c27953e1906e0f6c44553df815e09d29eec4210be94f6e53a8b18a7b3235c50553d78e6e142a9eac7af25094f4e24f84e6a7a31fbc46693bf07d620b445388ab0f964f3e33f8dd8a79b19fc32f8644a7970f6c99f53c99bb222929e3c8b719314f160268234a7871ab435c8644a7831b4432253bf919a4aca942c835250910c635c843109114ef635f882ca77722f464b53b9935225129dbc73b0e7219129dacceb18e621e40b793b38cce11029d8c02b275f072408181eaa75b11742d253ab82be41029d4c55f137e130a9d3d279101528ce48d8a32a74b) (q (ReplayFast.packedGroup 6 0x389620e841f0b7a123a710c2b514f1387e53381f714b138760fa8a6a9c37035c70bc20114b1385652e820114cd383649581da9bd71fdc6f5417f8a5a1074210817e9c07107420f80990b7a122a700c421083e4f5a6fec5bf259137c62db85709bdb16fc2a9841f0fde37ae0c885a49bc306641ac4dd18b764ef260fc64518d22ae460f8aa111762b043f586131542154c20f8dcd0b7e16940c68c9a9b9b29746dec20314cd365e3e385bf2569326ea928a66983f307c3224c8f991e326c84182ef2281326e17482e7211d323e83a910b05f6446a641c2af046931be8a08335218131b615d8a5898d3230c5508c1f855e29e213bc0af04ed3076114832a81f703ec253850c982b232c9b7485fa96e1c4c36988a48ba7149c98843878ada110a1c2c3870ba60e1242bc6ab26cd1b6633f86d90c89171e42b85c710bd303e05a932697f707dc5d04b2598362b7e5a58acb83ea2e822b3c1f516950fee007801901bd0d0602786671ef909d61a0827529fe2b2c2b38adf07f62c945fd94e31c5209747158e1d0c22166c309858b1c4a20b44048cc91b5e1ca46cb4bfb9c56387c2f285d710fe389c4278c96964b0fec70e859d0b162c946de4adfa9fe16742c58bfb15be37b46fe94f7164a36ea5fdc59d0b16387c75c94f71b9a2c960dc81a916952b7ea7f81d517412b2e2ce858b1da63aec71094f707f6374470181b903aa386a46ccccd199222dc663427584ea545ca7f8c8511b2104c63580e70c22166c309858b15962b7c14f8e171d0a3a84129882d1d2a2024647872919352b7e74d82971cfa094c7638f250c22166c30a858b1e2e20b44048c8f01de3072565c6110c262b2a46cd4ff2a2e321413a8e8b1da6236472a8adf052e093c7374adf8c22184c30a8c69182631bc0758adf05821d0c5fd48d9a9fe236477a86cb014e545c64286110c26185432a8b2518d2304c637821101d6256c56f88f505823be45fdd40918d92c96a7f9517190a1844309829f1dee2b2e15e874291b3538c46c829f1ded09d6a7f89e704e92366a718ef70c22184c6348c6f09da1c8c779878118d909d646c8de104ea105a1a0d4ff0c2618541a08c1318de0f746314341a9fe184c30a8acb0682307a565d4ff0c260f941ec8c8291b309d4a7f859d0b1637ac46c81b5159638047698ebb1c6e37c40d28b249597378413a94ff0c26185460794d318d60aec565941106820f6460f48d99bc209d42f2859b0c2616742eb858b17f6303c1aa831f11020af412988d897f737ac6f0827529fe0af415d86150c2204345658bfb18292b2e7018ed31c4207545654bfb8c22184c3a181df27e637b470f8e2918de07545fd4c158c26185460f8c1307c23052700c6130c2a31f463583df07c2307a6f5d4ff2a4137962ce858b26d13786a7f95171909212e05a82708acf184c30a841307ed0fee308861529c109d6a0682752a32162c2cd84130b3a095c0dc824f29fe17942eb835713ce0c7443f884a84eb184c30a82751cce111417282750c22184c15e87430c2a0aec0868e690bae104ca7f85e50b3a162c4f383fb10fe0cc42b3825d037238546f08e011c1a213ca814de1a9fe37847718e1b1bc937862eb85e510fe53fc17295031bc237aca778e6c9bc3175c2f2887f2a0607546f08e1b83522c9270ace151dde38ac7928e7f03aa0a945d6456785ca184430987430c2a0434734859b0b16097c4168ec11e0e159c7918e148acf386c2b34f078c22178c2eb848109ce151270dcf071c3539a66fe8e691d8d386e30886130e863c5c3aa8e1a9e0f1d744048da68acf545c17285669d83545c17286110bc6175c2a384e516163c3c2b3cf071cb2159c760427584a2094c78f82bd08260aec2228275068e503213ac59d0b1606e4a7f85e506520caca2086650dae09d438a8011004248f40bb54418bae162c2cd882d0b3a06e42f2887f2882014c335856d02ee1f54010863904e951062c5859b105a16740dc86110bc6166430a85d709ce123c2a28b0b1e1e3c1c76088092881111610c84449e3f16742c582510372545c78f55278dc61912a92c1f914d5482e107920a9097212ca815523a8aa1a6aa90c0af04e1547e0fc8c5aaa3b0744599551b84062cf2a8cc6130c2a093c7335517a9fe1854a8ad2cb1741399e73383f8aa27543c4a1551182c22884a6a550f920201e2a86c9011285542e31887169be307540e98df0aa07302430a8c5903ea2e1aa04c7231ded3c7ea818be31dd707d45b94e798d960842733c59b0b3a53941ac4e1b8c2636ac70d8729198d386e3088d949c2f385c15282991c35385e70b829f1ccd303e2cd859d06b12fee308861317f61c9c6074cc18e463302661c6110c2a2bb461580eb1985397636286f29ca722d46664deb9bd6398a6f0cde11b9937ae729884f1cb937866f0884f1bd5212e4258eeb1dde212476e484ba812213c4258f1e9cdb39b473f884f1cf153fe15794fe9dc707547715509822a016c03c48d990562362a83c45f0a7d39a67278e1d1cd25354a82d26929cd53fea7f950317c616742c581f703ea2c049b48b72aa07185462454ff8c2a0ac4a7e94ff2a03081456e54ffa9fa18545ca54fd83fe07e456954fb8cb21e343d84f239e1e398c7918f25096a1d3c36294caa9f30174a6d54f78c221854098810ca9eb0a6c05382109b6322ec4608db0a9e7) (ReplayFast.packedGroup 6 0xdac0fc8bfd179216ac1e495a3101d170ea7e958d03f207f45f985c30a76566c3d3836b17922ccc1e495a3101e20342d7959cab470e7490245c386d6170c3d383fd0ffa238cad145c3a9fa56340fc8bf32b36170cacb55a5a88a2f222e1c5b9073a1e9c1b581f90c1e2f2460287e5079206242e19205101a485cacec6932b39170e302836b0a2a14bc29c8bf90b862fbaad1c7d922cd567e2d786990892153451945c38b5e1a642248815146628fc2e785c32949566eacd959eab434814406559f8ffa1f641ce87a706d60ff41da9142ab3b2fbc21780990919566eacb94fd2b3316e495e559783fa07e459955958bde1774668842f273e199426f559387362f6aac8c76511ee13ca99ec57d2679563e27e85a4ab1b56240fc836b17ae30241e18393106a17fcac5d29329490e962b883a519d556260fc8bbaab0f168c4e7558591d21692ac1c4b908d1205634c85af13c620542c09216aafb148cabe558183fa2ccaabfc6ef1809555e0fc8c08a5e7555c979557d8bf2109434c9232a5e716ac2fc855e9b3f367c9798cf6a5ef1fe497b557b88461a4c9ae5579871e0b1c16e910110da443aabbc667087948ce2d792329433231c50c55759076231c1f888a6a5274a4c206557388a214cc9a74d9f85ca4bcc3d58d9eaae31f443e08644a2ab10948aa556f91061b02ab6c91f121123c629188f0a467157c4e986a3136628ac9194da5936211a267ec6270e8133c66d28cf119f9495e20f9256a80f17e434c9407124e1a8c2c08a2b242d556e969955aa6b3241c47d481593c626c440a935908d134f62128d3caad715fc4d555698fee2292ab3c15d128d203e3f28365101d559632e86c0aac7125c98855618f4a2162aafc7cf19d5557634c85230ec94ae628c80ef25714d0e28c80ef03c24d0c95c555b90fe21f43df91dcaab31a4c34c8d470a6616d4228809b0921555e4e489d2aaab125c4e189b72aa715fc8fc43d1aaa634c41e88d44aaa70f0c1ee8d68aaa319043eb53a38c4e4e8aaa7d143060e4212a60d4c120f6440417a902aa50b261c942554d8c5a18fc3eb5451a8a206ca6d2ccf10f563692aa5c24d08ae1a2c28955498c5a18d43605547a82e1b02714c635083e18ec2108e28a52316ac948554581565502aa1d4451a3955060318106aa7f0d641a887f3239d4d9602a9364926b06940d4893496db10945b645d58b0e1752a4bd49d0879509e114832e9ec3525c1954ec78156041a05dc0bb04f1171622a8ec6898718aca1344bf897e17142614f419e823d82a9ec699236d493e9279216a5db11fc976553b8b5649fa27dc4fb0be91c4e33386d50e2554662c8858f06ae4d9ca8c55398f222112981c3eb260554de31486390fa93d060d281a91e8106561a88359032a473aa9ac66b009e31d2a99c7f7115554c62c585f4a0631e4ca774f619ec240c2a97c5ab0b5e35f21f2d52f07ba0f94657552f9a8a0f64666552d8cca1f52a95c4590a2554a641d887eaa4b18442288ec6aa33091c01544e98b1e13a2a8bc3dd26094d76247935d0919540e3339418a9ff114407d539b8fca4e6aa7bc25106b153be33687d6a9c7143c28984510a9133c63d287a719e1538650493e0a7f718a49fd423184620cbaa69ca49036526661e08727081a1d9450b8998a94b0e743d38858a91b1c9c95c88f70ec551862938727257223dc2e952b98e4e50ba86bc00f0022041a376d2b91025171e3d386ef0b8d1ba637686e913b9339689f90d706fe442266fcce50f4e1e9466f4ce599ca1eac6b05441883e154c2d254298c261544303883b01593dee2dc816b1ef55046a7e8b94a81345548b284b91f6d4f5e2c4859703654e262c4859703694bae2c792eaa6cf086c10b8356a6af16542aa91cf06ad3a160c88e8503714d4622a8072a69f1244245866118e944ae87b912b06fe4612993c5270a322c5a992ca4b24b20e22988c54d0bf226aa041c17126e50206040800101052036406857b102924d629186991269223e447924b285d4af60c89368a4c30cbc19487932419429629190a4a47714cc99251638fc620dc3919350a14b17e421285b3242e1a645158a310d4626cc95d81a308dd2f361e283bf1799420e2fc94069efb081c5694f25967a07fc5634f238bfe50a278fc1c324c124d62d48934924f16a44934a1d91962872408c5b310213bae0fc8eea9e2f0bb4a524d0f8fce343a787c19303d53c1e32782208b0b0c142c24ef38b664af22a7c8d12711051e2a781469233153c48c4ea191723bca74ac6131d410e1e1d58e94833b19ac1c3406580ca067277cc19926ad3bde2d6934e8447083411148f3850223ca4f3c28113cd3bd63ca86390c661d043cb88ac90ab183442a4cb1864e32c221ac5b508693bce41b83c51dc71f8c4454ed38a22143c22c94609d8f154491d4ec180ce11d422e4ebb865e0ca43c987d490231f941b388109d7306340dc89d124e93a862a9841f0b7e1fac2d24e9b872650a274ac8d31d171f1c43d4e7f9cfe3a2c17f830921013a2e89f919106064232742c58f06ad39fe8b190a505f6464273ec59b0be9251e3d789470ac539be52589650d1d39b63d291c09cd31fac4668c169c0714e47014e67883a18fc31685b90ae231cc0b887d69cab16fc9df4e37835a1692715d481206a0ba480c4e298e7e144a542c7270e462a12713d48d1569))))) (q (q (q (ReplayFast.packedGroup 6 0x485a1e8d427012e020ca1380ff24420d143049559057e358c34c93732b5e05a42e28a9d1542117c1e8818f0372163465a95d11aaa127ca2645c58a5e355428a95cf196910c69d38562868b55641a284310b8a33846868d5d0f5616ac9cd8a2b0d464a945f1443181fe571c29c94271c0616f404c95590106576c54e881502da10c240ad38d284d10c66f289cf0b2e16840c78491086200ac35684a301a24d04059813c87a300ac25180d126f90d16a1380ff2ab2020cae38e03153a429207fd5591a9e205407f83452ab20f446708d631aba1eacabe4815aab256e23cec597031e47321a2d5591a9e1e7407f8a1901065564a1389770b72181c5f18d631a1a06fc2918361102a24c450a8cb50fca16bc34c8813145225bc0c483df03c20d14152955c8f3b28640419559284e25dc686818924761e746b4523baab2020c50c8d0d01fe16bc22f942712ee16e4303883b118e4ed43cd939b148f28a44b794211a612866acc942692f3115c2d24977a442338207fd55901fe35a41e88ce10b8a34340c4879d92ee34c22e2d4272ab2576225ec053091503fe1e895591a9e351c6708be3097a34343f2836101fe35742d5815f281503feaac81dd0106509c1e88d4f17c612f49478d631a1a06240df809919c22a7455086071ef610d402b80ff005650a469883d512ea039c09e85332bb903fe0c48613196a0f7c9a18d5501fe48ec0c785c5094a522a307c47f027912f6aea942687a3183caac8d4f284e020c9108d5d097a16bc9b98155210627345048d6907a24c1469846e9906e291a25ed427012e5564a138083244235743078d4f057e358c291869917c612f4212845f0ffa4dccad7815502d210fc49384491aaa4d8c198883b03ba34c41ea83f1233a22b439d86c10c56483464283af291d12f69b98d0d0fee353c9108d5d0c022a7c54d85af05ca067c0aa9083139a270c50c8d630d32148cabe9407124e1ea43ce844b06e225e44bd86250dd2126425e4a199076231c50c88a52b8a3552307d42701064884aac95952aea571c04c85bd272e06fc3078d4f07a235746b48d311a1a20dc4c0818914962944988877b2bad55d6aca81bf284e020c91095592b8e02642de93972aea353c6b18d0d031256bcab98d55196a0f7c9a155dd9aaa4d0c65a55db831605a40d95575a84e02642de9397010648840ee853d2aea16f42cf876f02da4d3aae3d5591a8d570e41d88c7135d56ce0ad8562ab5700540138174a84f3bacaca5335875e509a50cc83b1431429630485390136334421787bf091a1ab499a93c2926b24d485255a78cce31d2acad55917c54e4e2dc93930ae210ec015558780661954112555983f24b62aa8c9630481513e1b2836f16c9510e44191dea7eb481490b4ca580a60672123c24700e50f261e48ca4a7e3163428653638b1e4d8a4c8c99112a14d462b8930f19d5291e3f18a46a5eb182406b87112b4d4b9e1d78ba085af0b5c37e888096db2db45b552d985622e8202bc5bd02de015a95cc93d04494a8610d821706b54a3eac39574a4ff07e45f75203848e4d42519c60725cd27663e9928e8b9f231c41d92a08b8f11a4901921681074fc46b3955927e2020cae185ab0f4a17ec69892e314864ab4ad5927e81074fc4aac8d5d0b8e4fc43fe860f0c0a276495c95c30c0656646a385af010633846868d630f4e0e841b081890fca4e6c34c944314561b944b28c8510b2035c2e78a330892569c6aa52b98a724ae24ecc5c727e21ff4307853b2b324ae4ae186031a8e16bc0418ce11a1a1e9c1d0836125b206243f2939b1ad228a4515896510b2173c4ec844708924fd46aa52b989ba05bc0b88cd1289e4ae432f9550a57316e4302855109ba10bc04c959502d6122c2cc9257015a128cad945c7ab8e4fc42e38b732b86353c6ae86030f4a16ac15f8d632afa351c04c85bd2bb634343f281b102aa49fc4e686a3138628ac65a880b25721a4c97a8d54abb71e946b1957d2bb3351caeac191139d5566ae393f11dd62caa2e3d5c727e257645b995c31a9e33842dc83a10f4e57546b185c7147228fc4e189e3257a34341b0880d2ab2355495c8cb4abb3570c0418eeaabaf078424a849701ce48ec6aa55d5a7e256e2ae9c6670cca31caae8c51d2b9f112407795cd8e4e5642ae5c04b02ed56de28e844901de56daae4c0d71909571e0fa95c2ab8b1c749c055c3a7e22f8aae0c52f1ec556fe1588c84ab7b18c438a55bb83120782adcc2b91909251e2fd8946ab6f0f6439393e2ab6b1c9c15547df88921f7aab3c5fb2acd56ce29c842f09c1555e3c288e2a80f148ca0353fd80c600aa9f8c5c32aad2d062d593f08b87565c5a081f903ba50445e487e506ca170c5fe93fd2b5705549b94d3d87262f5a2e1c1f90b86077404194109683170cacb92d503f207745a0937328212d06ad58bfd124617ec3d28a3f16822f5a69cc03304492fde6018bf1084a2fda69bcd371a7a34e29bed37d09c156c67839269260156be04895ad82da06c207dc52f01f556ae0aa953b17f956a63d28b40994b0f3465255a7893e14bc27255a38c9e0892acec5a1037156260358106a5e7109497993809493516406e4057886e2924a2c947300ad4e0628b9380aa7717eca9d544f885e0264a274d059a0a4caa2e1d58903f2170c604559b8a3a1d92ac6c5930be9170e2e1959b0f4e) (ReplayFast.packedGroup 6 0x59848e8917d0e9645fab30d18123121d648c7565f825a07aaa9dc5b70c0e20a2a54c101295126ee3d292e3137654ea98cc18d03723ae40989318ac8b1dc4b2249bd813a26f2b2ec1c903d5596eb2d88091006462ab2dd199100a4632acac67f0da2307aaa7d23f292927aeaca89eb2a9d0c26184906685e70bcc8865659acb20bb41819068acb341ec17b9100acaf0abc6354f4787d61fdc3638f47114d4f8e224851f01d64f8ab2acc170cbe3952b29c5bf277926261ba89892c6910ae018864b08ca157421585c50d3d468e01994f324d2472284dc655298d425e8d1909b0ca6425a8d1c65b0caa468ab28c7ef06a9593e0c88354ac9b234c960564b943e4bf4022817c91df23bc79154238892508aafec3ed031a4b14afe81f0abf357e40f85325858e4c944c046fb8df61db490c5649906a0e640e08388ac8f103c20a9152a67f20cc99f55ff869e15fe2f98ef889eb26ac4e4857f09e9573eaff95ceac8b20bc4208c14930f20d44c38858a50b20d416383972509590e97e8a1f032216fc3f588c5256a49dc1be825506ad20a643e882710521a049695641831e58fe04591f0ac7b1974413563b81a6036401546e987b61ba21a4c757069148be917899cac731fac4555637913a1d0a254c4a90dc617cc05e55278aa615542f485eb2a4d58466b18d691166359ab06c6610885541625884630851540609c80e0916f5844b06960f116e35a2a0dc6cb04d950466658cc9117e32d2848d5050449170e45f85c286170c2c813d4fd17c607dc580430b86165404624430ba8222e4217cc2f9283658dc18482ef204d0be6b1c830b21220be4834430b85e20c2c83b5639a01e404c1799018ac6f506c81182f7207d506e186830705ea44729ffd3ff164622c459053ffa83622c49ff5043a59632124d2c041007a410a0b2c9a502c958d63c68212ac671964186803d0449581601a960500f9580619a9600ac6309040038210ac5f0664ae885f303e558b645a940aac5716f492b802b0116122a2e9c8b30ba549d6a2492df24ea56b2b14c3ed1fc1589e0c780fd03d55896563820516e5588e57a820519c126964d2842ca05340a418082f5221d40a681b82e9205158860a08160a6bb58649ae8548a8272bfca098af49e4b3c945b9561f9ee611948bd561d88a6123a06fc023002a037ab0dc31f239558662dd8548ac2f197c40c87d6ac2b006c010810aac274dec345810d28e21d0c3a0834f0c523762b08cd651b4e22ec6d7560f9ac6583645c88c31b55383670689d6ac170b6c632814f036558260a581caac0f12e4a6545d18e461742b02d50d0445580e05a8278ac03258c4b094f30c3e084aa61c64d08ca0204a618428abff57dc0f64ddb831a23343f58ddaabfb376cafdc58f2bed57e62df95f7837206d40318045295557d62ab855102f957ce31f8017239e05f49758354a9a716e40b794d2abe31e4c16e55ef838606241ea81e0a51320ec463834e8e07181c381928910f157b602d802f022a01f2af5c6490cee119c3ac869cabd3193490584292bcf26844a455e580c6027ca10c01102154a562dc9294a21b508483b911d05f64432a10d42121220ba48a1542185ce0bbc8424c83842a508464145d1938628242e855e387d2105aaf0c50b0a1e116408355df8b7e20a26f8c7dd1be21f5aaeec0a30195404680882f92109576e23993ac84e71b7c1394e8b875e3a2a62fc52b18bd5766303883b10f1414e8299167060242a2aebc5510aaa1f729f5c3cf27d557561f995ceaba31fdc45645d189e613c42c085d0ab9f06340f855c9805e192425c95c788ca10a2ae2cd470a52358aacad02b206a0c24808558da5fa097493b5299a532071c75c50838fd6232c9bf491d8af624727bec25103712c663b888a4941b06448f8809314192a3654686b583221fbc9b345cf9632173a354c6b50d523762787c01d0046041a51ac7c90b6e28d274dc2031ef91c4e4608e9a8993132438946e18b52420a2e5c1c71e1d02ee37080ba80bf172c02f557d8a421d927c1c5a91f054ed630393b4a5f7232c97d53a58c1a4e9274dc5ff1d3555d63548824aab31284371552b8f8a3342a7fc5b711a61f147c053398b1a4ce2a45c737274d1e0ea578049088619ac415477990561e0c3bc84e2a8a31c2429b84e4a89b0da41af8d10a84f1fb44165421802e1912a05c83310b50b7e2ab855505bd501e22b850ca7bb127ca954a2d941616ec5164d7b8b6e35ea9d3c611093e14b4ac6930ca73702749cd46b18a6653fa353c6b10d4d4afe21292bea73716f4a28538d87b23402353c6a70c890b5e16b87c10c8a1f4416b53558aa64f72988c6890e814c1634c875ea51f139c271849f0a8d4a362aa87daa4f314bc24f850ea4771c4444051cd8f564e6a852c4e309ca15b49aa49a5924226926f2c5570aaa4832523c49f2b1a144a50cc611251925de8c28851237120568f686c08b8b26844fb43d18f4a202a1a2c49f0a564e620cec7f707d622aa07fc7ab254a49e44064083aab2509c07f83d119c217146ae87ab068a0afc6b186990b5e117c041860926e605545f185fd254a10c44e689d30d4616044e18a171456203465a95c9102a014c221817d033a1984337814d21420ba48964815902a321c6aa48158a3a1c9c51345c5868a509caac82bf1ac60f4467085b9257a34343f28361148e)) (q (ReplayFast.packedGroup 6 0x2b2c64988c3190a31ac074893185762b8a2e7c4f3192e48fca8a41839902306c0e184f3192e29e453a929f26e20ef449887c30f7231ac9db8c8d0b9e4f6c6499343030606245a5964318f9173e64585cf1741002e01a800a8b9f29e453a84f3192e173c649860912621f0c9b887b9276e3234635871d253e0ef43f587611902306c0e1883b115e07d45a58c172b2a21fc1d8923f18fa062435f8c890a3a508a498c7eb183622bcaef8ade8ec3306c2798c970ec2365c56f476189e6325c41d8a7914ea22bc96588a50ec21cbc3998ba12ae2410c2798c9714ea29e445783ab0df621ea3b0c8af09e6325c41d92cb114e0ef44528c951836324c4618c8518d64f8c3b093bb19151d862798c97107622bc4618c85075648fc63e87e503121c7464081c314f229d4304949910fe21f437287c1276e323407781e1126224cc4b99297142e0aec57185210ec20aac404834306fe3faa9f1cc9509e6325c41d88af1926230c64283ab183631ac96588a514f229d49dd8c8b0c12526443e87c1276e0aec08653bb89e6325c91f8c7d03120eac64988af1076229c1de88a51902070c53c8a7509564d0c646873b0e7255c443d935b098608c4aa7948ea597306c2c785a31742159c77bc1f726d22b8a5cdc72f0dc52b2e5d092cb109b0af464244f3908e21342798b4b2db232149dd8c9314170b04b70451f8f5e057477b835f283913ce45784f3256621345a588470a3e5b6c642942d1595147e45784f32dce209a279c84d16961fac45793e315c613cc03b8dd1191113ce2798847109a2d2c9f18ae32dd2081c6428a7914ea1fac45796eb114e210c420851f191a4edc32f882d285a5b9228fc7eb115e13ac0fd8741183619fca16882c89e75ba438e93e315c621345a58c6b14f229d43f588af14161ccc39b872f19122e6c64685b118f21124076851f09e627144e386a313623bdc2368c910d2616dc41656e9909a2d2c9f18ae3115e58e410396e916955baeb6d96e9990a0fb4b72c1fb18354f8e42382bb190a0afcb6d484dadca22bc53c8a750fd6577c60b865f0d5637649b7871d2ca6322442396e92db63214afe8c1b279e0fac63e81891902070c64983bd0d261e6c63582bb04ba2b8c0d880e90a524f8c0aa95ef191a24bc49993b70d46285c3dd8761192221342d48562add35b943f588af182e5b9e53c8a752c895b96b6c8c85115e29d453c95fd18365b945fdcbfb15c55b9642393bb19265b641608c84a79f1facb1c93cf114d5b8e26793b2adc32b8c1008ba092e325c463c56df83e207bc2d185f328555b764c18973067d4d56012802903964d524ffc2c128fd23ae0af88ea886f16d46398ceb086e27faa3fc20115c523ae2fe947e835723ac0d54b39877e2ce2935c2c724d525c664c8b4b18fa2e844b88c8095972b2c60d56db992e230464953bba77632529e3cc95278e324a8fec607107647f2a8ad51519095b6645f8c94adaf325c45a8c98adab1eec57053db94f24f6ab69cb4b04062e82b68cc9911723252b67c65d0ed21c52b1ac2ed2c6903c614b8061162a03c4489894ea63f1b443b6931ead9b1b443b68716ad97578408656c989a24bb2b63c13909a20382b62c759100a1a8623386a0a00319dc030829720015b0e0d3803100fd535e33b869d29ae2c52b60c5b918e55afe9758c16ad7b1e2447156bb808604dc9ce560192c627f448194f30d3e0d9c03f4141828258029a9c45f09a24d4a0ecc0ab03b15ae630988e0ad6f01249d94b098966048c58456b58d3e50e403f56b38b8a1a82b58c45f013d5abe04b91e6a76356bc0154543831a56bcb3781b9036a150c044816927615ab64629374a77b16ec3f793bca7734ee411156ab9186020ab54c253104d5a9e1018bbaad4b08045ac56a39df217cc9a356a1a62e1692b4fc7f706b15a76224851f09e54c76394931ca54f1fac953569b82b64aea9dfc5b70f9a4efaad9c5fd2b655a663e68d7aad2f010c04f801901b95a5635f9680ad27181c2fa4a478c12291a93ed27d0a255a462df9298ad1f1fb43f491dcad1b02440db568b8f9a4a52b44c5bb10595a1e3308824ad0b062c547568387b61ca441b8890a6f318243889378ad0316ec248567f89a251dab3ec5010e8511ee2d2847b0371571e10d821706a1002e32695c6800f002c0038335042659ee30f82428007001c001967982425372933c12124cd58c633c86cd053258c2b3bc96317722c5430e899caceb439485e82971fed400612094d70d353cde8018f3708ca4002877d0ef08ca3d4ab39c605085e137ab38d19721d60a64861498985da2622948c7ab252149b62fd87a524d9170e42385c2acdf02748f8566d831605a4547566b8f560db49485669858e0d7c16e9100accf15146688546a2630ba489855cd803a008c0855195a32246543a5918aab7b1b2c91752238aaa473a6f5c25d036136ce0c681ea98bb03b4ae64c53816e042a628cc5318ba1ebc6284c538f4e1eac6294c21879236cc61883c1184136ce1df83c71845368e91180cc9abf184c6f54a37831e28da1e4c3c30791338e44d85a499bf189cade447999be35bc6af87af19c5019e23c806708b933ee32c8d3899e333c46d98cfb0f5e368ab32ccad184a0f5465353118b4a1b6c9885663832206341f8479d83161e72b30c789058513ee0f384fa84e709cca3588a4a3a3) (q (ReplayFast.packedGroup 6 0x42455e883507323f7455886051c2e2af420e84210c7618b478684df09c2035c38a4f0d8c062ad428a85391c4e2a9c7868f2381ae29e2786c44918d2107421084e70dca216c51c8a411386285c70f8a269113297453381c1156a31a43058aab092e146430088891582387455e883507323c8c51c95551c3f1c9c54148898c1620dc4444e1d94ce58a470e4a7f8c8629fc5338a5d04020b0452c4b41ac523c32542c5b50c0e107400b80290ae252046394a7f8c860b04321863f0052296470f8b41158229fc9068a85152529fe70f8a7f0c852d06012801f119e2d02736c3ed25892d061f6810b2dbd29fe1f4955c86a70d4cad446439542190c96b8a67040629740fc89c114d50d4e1a98b409333081458d488d8b7a357a3eac8bb1119190e0848ab90faa2664303841d14fe16e4639879b0ae2055491081091542404432195491c4e2a2c8df836b204220345498a2b1b9b25a44f64a7f9b9a2a82321c63b0c7e190c31a862d14fb307c55a4999a0222ad48088999291214fc73681092a922ab47f38727154e107434c91a114fa109453f4fe78212522429f9549154e1a64a3891b29333299c3ea86091542404473681092a922ab431d863f0c8618d431683911c4e522455a8c1f237e184c41d93551fce2a4c1b28999150546fe31f86430c5a18ec31a8ab5183e2ab4560873d11c21c8c8df4e6d82122ae23eac109157218fc321862d0c7618d40848aa12022238cab58ab5183e1f54aa48e27157a39b4558556b956a042455c863f0c8618b431d8635183e0424aa4956b2882389c52e836f22c155ae31f86430c5a18ec31a8c1f0212552429f94891c4e46daa40c7d302e9276e41a860b092e276a96bd2d7154151063028e66a5af29641028a66a043154c20f85b91abd40465508a67040a0afc52c4fef857220027f3c63b0c6a1d04b514fdd82b626ea786c83b26a93a460e195b69c570fbcb174e2590b2259496b4e218e4e401a70ac6992af92a160898aad0c76009431a801f2cae03b43948747021609347484109821238545424c9b86be0b1c8104c6d9c56520417682f720212a1664d8c6d154104267108a59150a38946ed80290c7e0424198920d1c422ab431d80250c6a007cb2b824d02161d1c0768e910e522b02748cfe71fde0cd47ee4e259c42387e70f8a6a8613443466183092cb1330e88682ff2cb12a1664d8aa08213326c5508e210b7e2ab431d8553083e009431a801f1526357c6f687ef288255ac08482790e8e330c2a394891509330e04e86bf1c492a167868e231d222a1414f8cc2aad7235c9bf555d804a007c0c6810b03e1553e46696389c43326c7108aa09b7b17cc43c4c9b993636f452e8a67285a081452c488d878a2232a99c18d1d29223641b8723111954561f7929ea9e30b1c1df9102a10b1f3484253bb8b7215c2842c5b9277538aea408e2b05d60bd484254418fde18540cc9440a93317ac2f285a4a92b33341e08d44a8f751ec6d7548f84fa09c2a3dd4f11ad150d63038c72a8431fbc3fb88e099f70c0c67d4081824e119c04052dba3e216f496d5133a2ca0b9c899449d8892112c24e51638c16125c4db916287a316a434c83d0a66705f40079420a62b22c498a87a526654a060b89280a0570d848a24f3ba86a40ac0d48f3aa86b06940d18f5ca85b0634b574b3b8c12286256ccb3b04022b62a11c1590bfa59aaa0ec52927b54f8e27e8742a7b70f3c62253c78be2137a9ddc1710ae947e602992ec91ef112428b87272aba23dc8fc52f982e25a62965c18d258702748f3516393721302444c72322c622224edc9db1e4549a651c8f22a46306341f981eca2c7458cab58a4aa3b749a4a66485582b62152883c3ef2a6532ae3688cfd26b5318ea398caa95bf2d1caed48ed8aae50d2400cc631002060c45791db24624f1c2df88ed297e4b0412e936291db441c63e818319322b7c63c818324622e84649910718fa32646358725190222463f38837258623b44484bfb97f6306a918c2bd23b547ae7f08c1aa3b7441c63e81831932318c64296d111760f2c649854f18f20d745d0839b07e64b32883c801030632644579107190a5b4445d92770d7a324a8ebc357046e0ab28e3c1f71835441e4008183115e563415e93c6a08718248f54fe183ee2b8a79ec7932c3536961cc8c8098c7325c0c18c991166324cb6b884c9417063c0dc49ff8b46475c04e91f523e520064008c971742060c64c88b319262d2cb6b89ff1909200640096d3190925c64b791da900320041988183141625c256fc3e107ae318a505cb4b141620040c188af07560cc49e387c7070e209c2618acb292a09641974acb84b20caa261c83d2462130a400cadf115e31f460d8801138f0eacaf1480196962004a7f818314164f1a499c0ab238d20065d08b4b18f205641f48199030632640bc81f1190231ac1ed902d0352080479e813115c51a9630385b70f8a1a92188c7ab06c20c422e7c099139e59040d8818b28f513ce2078fe0830713cc4578c970b9e32543f5818325f232420c1c4f3192e173c64a883b115e060c1a78c7d2c523214640880118f20e3c1ae82c712662e824bad1090eae441a499c15f07624404632902a9003365cb694761938e20046d245cf89e6325c0c19629190a230c6498ba1040a0afc5714183830632543b08c790b9e31f46408c1b12ea) (ReplayFast.packedGroup 6 0x59e230bc04900a63714718805d0242565216fc2cf1bee00e474782df0092014c6e28e3100ba048caca42df9d1e37dc4a289e1128624042f485510bb20b7c74986770c2e117c30fd37d087d185e34e869f0e921d743ac8753100a3a7c74b8e991d3a21b4332828b24690b7e2a894af2c1a371422f805d29850b3e4a289e1128624042a8804f05be3a3c1678e93295e58346e2845f006601740d4807e85bf013c2a896c909a23a4ca9a843f0cee3a7422f88050d3d0b3e2a883411d2e013c33b87590d3a1a6c22f8805270a3a72135c2210aa20b3a109c2370aa216542cb8359047a084c4a4893d04d60b3e32d86551d1a3a5c1a094d51bed09ae109894d12fa252449e85950b2e08dc1ac823d1d120ce42a88557044a00b401e8e3108020dc411fc19f02ed084e2ca8597046e0d6411e8e89067215441098961127608fc98082431d26185c112804100663a34a578dc4847f1544000805d044a568c6e2865b1d2652bc746423d85ca0ba416f8e8084273a240718e99067216542cb823706b217b42f585e90bb2084c11f94f30542371470c813114fe480c93d8df71d1e049457d421384d63a1c74483390b2a165c11b83590bda17ac2f485d90c3e0b3c7408213243e002411e83db07820f64ad48415114e29fc61b55a98bda165c0f68c32859f16542cb823706b23792135ce89067216542cb823706b215542ab82fb241a3a041bc826b059e0024b3d53fd8086154c2ab80ab27f954c62c49530ab2b00cc18081a72a2608924c8c60509c91cb633c94e713221cb2ac6c14111f1560627694e7129e244c07a54578cea00cc2339457239144c61819130aafb1e242a4557989723beaab5c6652bad557631386290e7d251e2d4839d128d555625a8efea8f71ff4a3d95491162359a929c5a924a546be6ba8527161940fe81f8fc7234a12d48d74b0988c62c22aa6c6110b2614142fa5549a8f622e445a8daca07f40fc8dc84b31f9d40fe25884b91f95406605a81069b1f363c45f8d4e93d70fc4ab483f68b0b27ac80c858520260c0c81f510d9a9a10946b042f385e65964886554583220d5a184c01b0042041a179c2f3061154fe9478548a03327ac2c282fb05fe4062a86c0332482543403f551b91ea1bda8d1c679234554261118b7f22ed0c8e3668299064554163668299014a0c8ea7c8323042153ee01794c3824601f2a52c8e111be2074440548d829a05daa44d47116e62c041008be2a8e33a6cb128b32a8c3118470a545d9fea438c85d89552111510621e8a452d0d4fb69db9370a7d70dcc198920c825f02ac097850100d6042a9ecc77728651bee46386faa7ab3084b3253b5806a57a29d9c03529854e4e10b96129fcf148c7f34e15808238529b5c02f2a110426301810891230f5c4484b9b90862e6a9abc1912d3d4d561fe96aaa67f16b4b4d42738fee09ca99dc6532a094cb617b94faa5af1facb2a52bf8caa497295cc8bb27d53c362ab8f0c9c3b196c70e52698da25b3a925c12f2cfd480e0959544a39b16b4ad942d3860e0b4a8dfc8b1265946ce3c7961686eb066c1ba4e299c52007a51ac60514693806700801e82ff05fc00f405f8836017a516d3d914594296172957885af182416b50118c0a4e4a806c60721493f9e2d592be886316ac2184fdd8a3252327c1c0ed28c13c8e45e8f829e2b16e49da4f0d8b2e4d5a775c8bf2949389e2fc93ec9c3f16ac8e6497b8bf64f521bac08d24050016402864b13120dd400292b912f53876020842c9c37492cb4e4b47a81a09340378b468d0b1fb43428c169c2f069c03f426d8d9602944cf926f13522ee4503890d04da1bdc1cc80cc9c2b196ca2382229c0716fc4714c69809e0d0426d945d27652dfe32a91c896d72daca0f909a96d700e425a811901952d0644e967c955b0c64555c15123f50b8617086da954f2c841008c0895172c745c1820118092a1657a96a5177529fe30a85f50b2e07b252ecb63165e2daca1b8b7e944f1954a664093812606ca4edc1992a7d263e0d28370915322a4775958117c522a65ca951b1891222646083cf267d1cf641d88c71151190e2df93608c7746dc8dc874b237518b6041830a803f007c54b446daa9a05d42bb41a1873e263a084c39f2c59007e084801f157104463098b40803f29fc5568ab51c3e299c00f8abd0732180c41a81a1038229fc55a8c6902122ab430581111562510455585192aaa49a2088ca67003e2af41cc86030342070453f8ab518d20424556854d0b561e944dd89db25c605545558a43136a18b47139489154e4dac236401f834229fc55a8c6914ce190c556801f15821cf441b872326762ac452785b92442285c545943715264af452c8e1527f22a9a00fcab5155a18ec0128635003e2324b148a6b0e822a0c088872701de403239eca670bfa15340d081c10c7629fc55a8c6902122ab4305841d0c6a1cf456088370e464cec5258a4f1356272450b84971556182431695491c4e522455391b30892151c7918a268c5b380c52c81f7137a29aa0d0ca670c7629fc55a8c690c860424556841d0c6a29742d988890c5a387439e8ac1106e1f8c391933b1496293435181a1150a2ac4a1195b315161e6c1d58a791c364de20d0c9b113c616cc55a8c69155a182caa48e2729122a9c78a846d102611240d085868c5b2ab43218a7f111229745338ab518d2)))) (q (q (ReplayFast.packedGroup 6 0x24ec33a864f047a1c740028e87041a17b42f585e90b2a165c2ec858906e206e420281a90666104c4568a7f167d0cce33a871d0bd615542ab8595066622b41d18cb314f6309438f862507de329c906837919590e8e38e85950bd622b42aa85570e421c9c54c8c470c4a0fbc685920d1a5a0de61668e8086e3084c6e280332b4625144f0864f000a08742a885970b121a6c34e880508be119c2328e9d1d1e3a343c49385148a329402784cf1c6206dc14981a716990cce33a8cbb1ab61c9c6b6869d0f12119c74742df83520dc211ec23d0e3a001474380071cca17a42c985970b1208fc74f82df0a161e2420282511b8a06e40d48b510e4a2dd216fc23d047e3a7c0038e6505be3a4c33a837907461c8c128864f000a084c10e85510b2e16246e280332b4625144f0869b0d3a201422f846708ca3a747478e8d0f124e145228ca5066632da1d1c0051d0e1014659437985be3a4c33a864f000a084c0038e65043a15442cb85890e521c941288dc50066568c4a289e10d361a74402845f08ce119474e8e8f1d1a1e249c28a45194a355c199c04f099e06dc1b78293169908fe0028e87080e22bc0038e650b2a16241298e93105a20246b2423d8426001c732823d1d12104c74f82531d26193c40486750ea21a6c4fb8251127a34e46e2423d8e3a17b42cb83bd110e3a7c0f6823d07b608fc613872318560adc609423f800a3a1c0038e650bd2164c289850b026a56240558df7055e07545cc423d8e3a17a42c98c230e521c9461d8c410f12142a06dce8907fe16542cb8e8106aa0de41998d00800b0e8c2a88557047e012c0bb828903b208f41928e9d062e17b42f585950b2e001420a840f03d63a7caef8e89114e0d544018c2c800b08fc1d1804b051215442ab8177085a036c00c819f047a0c9474e8659062e3a0410980071cca0b0c12882530e9237147498cfb100a00144a2833113c20934339869a885b165c2c4813703710e8e11f823d000e39942f6859727120e8c216965f115110b60038e65047a08fc9c48e31034a09446e283a3007a0a2410985950b12094c74995a3128624040408e8f2cc23a7c416840b10122dda1d1c5ed0bd616542cb8589075610542078e9f114e07b415d93ff04a620b4a00423f847a084c2cb85891bee00e411f8dc505be3a4cad18943120210b471881b7034e37dc9b58e191c620744090808107462b0a216ce931b8a16542cb8589064a3a74415880504d638640dc81210352020456483a3826a3a3a16fc00704a63992135c1a926d508fe00382511cc908f60038e65047a09446e2423d847e38c410980071cca165c2c48075034e06dc11e82531d3a16542c48e93105620145ae423d8426162411f859700ea06dc71881a7007a001c73281451d2e561c4a18901047a37dc1358e1900b60b3e08d807884d701d410b85530aae164c2c4806b015600ac0278e8d04a63a4c247846516ad08f610981451d2e162411f859700ea06dc71881a7000e399405f823d056609ac1298b5b0cd63a4c3ab95d710da3a7a135ce8d0cb6084c6fb8039044a250c93780071cca3a5cae482531d2508fe2a881790b2e16242ab817d008a06e211ec1451d2e37dc2f485d910023a7c43695d70cd63a342738a2484271554172830105d238c49228e80828b21d4ab54007846e001c1728f0d0479001e2a8826b12862404003865b0caa19643278e8d1d2e3a747498341295e37dc6e2803900ba048403e807908be069c6528e30800f15542ab800706620cd49068e808287135c2a4412b9d3e16542c48e93105a20241d1940081bf104c6b94007800e37dc135823f1d1a01044a189011276258c10981431d0e037c12e8dc500ba53cc33c8e99081e0a243b882c3022604e403e84631d1d037e2f685eb0b2a165c2ec8e930cee4c04a79805900c2371470c80ab27fa04ac0859367081e0a241f980df29160b0a0a1c0071bee09ac4a0897d0aa2155c202814506e238c40cf95ca800f09ac11f8e8d0082250c915894114e225f4490893b12c2258c109821d059e050c0038e8105be0cc42a88405028a0dc4718819f008a523216fc21d042609ac49d896312c2250c915823f1d1a01041678941124229c40a180071bca3a020a2c405131d001e0ea8335046e16542cb82c506ae05147188045000e15442ab80cd178e05dc04e8425178505161c6855702aa075c9308bb2828749bc74381431d3a0b7c74081451c6206940e89620828b011419295f482873a1c1de82371b6e152c2ca85970c2e38c44a683571d020cd4b1a878d1e2e050c0048145048619e433e842d0cf63a642ad891b130a0e2c41a861b1d3e10446b9442d885a12b425b87b50f6620d43ff88070ba925362aa8557062e473a30bc1a503a215740b342df8aaa155c18c91ce859f09ac11f8e8d0082250c480894d1b8908fe4a289e11286240410e85510aae0b3c6fb80390c2e0b7c5a18dc500ba0484aca8079047e38c25a1c5550aa252bc749867716863a3c30f845f0d3a1a7c3ae87590ffa201474f8e971d3a21a4a96461f8bd215442ec861e96873a1c2f585510bb2120421f9385099e3a7474b8293069322044288c9685bf250c48082cf1bee185c4a289e10426154416f8c371b8a52bc24093211d264e1422184cf0cee3a7431386291d2e20141a4869b1d3e1d243a58b431d3130de01c894d80ba) (q (ReplayFast.packedGroup 6 0xe7444b87b5223e102c88047b58be63be41639413285a2d92391c5c510760ff41da88a914d229ac391867d112e1752391c39d07fa210416e8c3507e22ce21e4c5f307923be439183fd11511ece415825b0b091c8e1e483bd0b8a1c8c33e87b30b8607e45ec47b3877a0f2433e87230be63be42e28b8f0c0617cc77c81910fee210441d88310bba310c7758a43255a4a9461e878d248a0d52391c5f307923be42e2839d10760ff41da88410bba0f0c3919245143e1e343ec8c510802450a3c6c5b907491c8e1e483bd0d8d0f261de83c9078220ec1fe83b50b8a0e7442082dd167232a21e4c3c9078e32ba1e4c3c9077a2efc618872104062d7a390c5f3258919f642085bf0c2f064436392450369171630b85c50cf91c7e450889522e119f641d861c8cf70a5c14f90c08c3b07e462c45c58b8a20ec6a145c58c2e21042f98ef905ba20ec2e283fd076a18741638d228c3b17cc77c883b0c3a348a312c89703d91876421883b10620d741df92292222260c450897322360cfc665861b854a0a647f196032199185e41d8c088bab2104421885724ed17161c795928ab70e7c1c98bb48aa7155c911454b95be0d6225bc35d072612b61639100885b05e49d5442b96921e945a74321864255e4784440789024c821ffce3f1e3a157477f43bb90a23c621d1c5e90aa217649b2898b08fe13921bcc5550aa64f321b9c8511e4d0d269388e78806f00e401b8e2c866715442c985892b4e55dc0248490864312ccaaa42df90a2372a109c5c50d3908260dc812a83bf165c2c481b882f715442c98589091e12442689364806306e40bd40038006391c2aa855703be37140188285050637dc743824f056208a47328e83239e3c3474082e7066a0484578403183be37140018e47041232c47188031049e09647328e831d26017433b82131d1a119470b88f912c6090c198833507763a02109c05d0006391c6588e31006215444c592a908be0b9418e8e172b1a3a02104c1df0006391c2f585510b2616542ec85891d3a082412782591cca3a0c749882b0c9620141099365131619bc2488321099e3a1c1a48e9684273a4c33b8dc500ba000c72385930b123a34247803508ca1a7c4fa89fd12c62404121807f06be0cd4674831b1d01082674181df1b8a38c401880031c8e15440d3824f04b23994749805d0cee192c402842b1d1a262c22f96b483bf000c12b8e46825715442ab8176800b19fc002400380063a0a06dd47b2a923592003c465276900162aa85530cba4f02001c213000e399410b85550aa604ac74c868b04a2371401980db07fa000c36886450c8e197433282251d263a744a0880512fa06a41bb4003800e39941298005000e39941288dc50066036c74382132482250c915890100062504538897d1d2e0ff40ef85550aae3a4c1048e8d05be3a744028851265a4fac74040039d0e37dc001926685bf15442c49535009e13444c693848413001c732812b1d3209446e28033042649044a1926f1d2e1194ae4933b1bee3a3c0978e1900b6046cb0240db800a3a1c20280071cca04ac74c82511b8a1a2c10b85550aa6164c2ca858901b61b44322865d0cca199c7498e9d10563a34247880508ca352a06dc0071cca04ac74c82511b8a00cc0028e870426087474b9241190a25044a1829312fa240410482531d260b7c19987591d1e04bc70c805b01b61a641b8c11b00f9036e2aa855706e64fac1988d7301b50cce0038e6504a2371401982132482251447a865506e2187437842df8b2608740028e87190a0a4c0038e6502563a641288dc504121dd41298e930066084c920894511ea250c9378e970aa216244288e9d05be0dc4a6284ab2a6a3a3424784651a910b7e2a887590dde3a3c0058e8d09a254d2104ce971d0e17ac2ec8e9f10fe213c12982b31ad63a4a0efc0071cca04ac74c868b000a3a1c0ef8e9f080e0b3c40082af05620822167c76d047b1b443a042099d3e3a1c2f585d91d2e21fc4278cb91ab22c1415980ed272638620efc0071cca04ac74c82511b8a00cc34580051d0e084c2aa85570eea1d0c3a0889d1d120ffc920894112fa077c10480db241a0cc416f42098bda17ac2f485510b2e17642c488c9119a29fc7be953728023a7412988051d25077e15d95be8257077c095820903ba00147438213000e399412882531b8a3a4c01986752b460dc44a187530e9648ac4808e8f1d2e08f470c805b047f06a4167423d826a5984ac4828d0142499c6fb41df825608240ee80051d0e001c73285970b12104c74481df1c32094415d8dc5037256240d480ab1bee07540908ac28257001c73282531d3e08fc0028e87080e08240ee82131d26193c33a88090ea21a6c4fd82bb12fa04aa104c71d000a3a1c0038e650bd616542c4823d04a63a4c1048e9f114a20b420388090ea236d415e8d708413001c73285930bd21c74104851304a63a4c33a850b026a08f40028e870bd616542cb858904a237141b8874b1d2e0ccc45684132cc206e41468405035237dc0908ac48667001c73285930bd2144c28582511b8a04d40028e87066659841468df70242101458343339b8a17b42f585e90b2e17642c48413037229fc0d48b3e8413084c0038e6504a2094c6e28e930066193c33a95a3128a278419982091d3d0cce0038e6504a63a4c10982511b8a00ccad1894513c2) (ReplayFast.packedGroup 6 0x17cc7368c2f03ee2bd415a8c7888f3369c68f944518a90f2620b819d0b86210441d83b50cae20bc25783c906620b7444b8399058e44441e983310be64b149ea43c988f212bc44b8657079219f468644af88f2195c1e484af151a1ffc68644af905e11e432b883b076a105c0ce85c307320f24420833105ba213c2df87eb031a0cc42f992c5108617ac30988a1095d213e0ce85c310820cc416e883b076a20bc1e48c4907e250923ffc6130ffd195e32b83c90be6213a42cc6ef1ac5195e420833105ba105c0ce85c310760ed441783c90732195c5b944798792338442c8479079221042f982dd0662213a42cc47910760ed420b819d0b860e641e485f3109e0b1c32b910106c22dda427c8a91df2343230dc011265111e623c85dd107621043c692450b7220bc1da8417033a170c1e4861b061635946248083117a56e46b1461b8732210c2f985eb0c26063477c92c51142227c257c4731a1a32d4163911b0c3642ba23cc82f10760ed420b819d0b860e640e083c9108217cc2f788310bba11e43ec8ee91dca12bc77c82dd0fae4472257c30b1aca312430180831aba22f40af92a51ac627344eb8923136e24ac51f81db10ba02fc37284af2486363a417c3c919c11f5e1638d0c8e3f22f494345c3879234c42e18d3f082e1c7c160820115fd1c7e5b785f31cda30fc16081f715fd170e1e48d31152a2a5c38f85c3082e210442181f512362dba2e1c4170e3e0f2441d8d31187e23341f68ddb16de08042e18afe8e3f0f246988cd9033a105c2f9871f1cda30fc0fb82bb15fd1c7e1d086030be620c46a087a7117a216451f89e30e3e2dbc8e98d031df230fa38fc1f516dd105e20b8bd68c2f20bc73444178be6213c20b8e6d1082185c5dd819d10861c7c7348a6714c6215a38fcc072b4a2e5220bc4171665185e20b8b33109e0fac3fb8bbb033a21042f787b50322147c33e88af112a0d542c685bd0b7249140d880750c2e301c5fe8bef12f628fc79185150a3a142c5fc4617909e0fac3da88cf180917261f587b48a3f21041f58616882f2eec0ce83c9082e2f3c1cb883b076a067c42085f311523be4b348bc0882f2eec0ce884117ae0e5c20b82dd0b92147a32bc35f095917265e4835f058e103c880451f882e17245dd8bd7119a1fac0ce86132c72299c5318bc90cae147c5fe44178b92233441d83eb082d17265dd884f0b920af460245c9975a1c7c6038bd7033a17cc41888bd0b923be45e445c9872e0db42d98185058e1f941e98a3b0b92498a38fc84f033a210441d8c07172a2f5c1b69445072e2f244b987d70cbe19944c68c05117a232438f498f83f62b4a38fc3eb0e3e452c8a6874b229d1c7eb23871e931b0adc5d04973909e301c5ca836d033a2f5c603944517920fac3d3915111930f645d6484f87922f8a390c5f30bba07b4a24859128d118961b6815d0f5640d22eac8412c7239a496b86d88b8b0c241ec8ffe8ab70b1c1b09102833b20ec60485f3109e0674736884f033a06342f986250ab60f2441d8d33072a0ed4427819d031a17144208843106217ac309910705ba3444163911b0baa0ef444f81bb1972186c4c190af12e611cc19f85bf06c235ba2eac19d0e42213a0cec84f0b8a156c1e4883b1192359c420883b106206744498897119a17540c88355248a07dc0d88097164106764208843107620c40ce85d5157a2aec48dc8571cd1232641d8c58910f198432f8c72909f221c427883b03ea3162443c84f0ab60f2441d8887076a34cc1ca883b1a6621042f98ef905ba3444a2684ac910f156c2e2884f107617cc41883ed2a9e350c6d6839503820db477c81ed1996348c0c083d3058e1f94931484f90762e1a32bc5f30bba16dc32b882d0cfe1eda2e2c5c5112a2284401c83b082f105c15783b88bab350c62c8dad0baa348a3dad3571e8e1b1c0a68251036117561ca8f1e8b8b0f2441d8d668b87105c15a83b88ab720ec67b43c990760f2467b83c919461ed42e183c90ab620ec1fe83b51006213c2ea85f3258a06342e2871f07fa210c41d85f30bd6184c44b889f232e07acb1196032c4e0404b38824d19da11cca1693a30e4e31e42dc9199057233c2427c3c91775200e45f88c107921ed4679908319e91ed61e48b5907925a9a2e2c3c1078e333a2e1c5f31df217141e487b5177a170c5c647b5879217560fc8c2e8b8b17141fe85f31df2200c45445c587fa17cc44b8ef90cfa22a2239c473168d0f261e485c5073a20ec1fe83b50baa22fc1b5884f2271175641d83fd076a17141e485d50f6a221c42085f31df20b745ec84b71795221e42085f31df20b741ce88431062221c46492c5114233246a08d2129060d74914911b0c365b72464c3fd19aa44041018b71058e2d9a443c39d0c0620c4443484f912e45123dac3c90b8a0e7441887b50c06213c443c8bf06d6562a427c5d50f6a201e0fc8c568f6b17542e28c070e47170c5ca45d58b8a0e7441d83fd076a210439187b517ae22a42ea867d05ba2ce45e445d594ce298c1fe88a9112e17541f847b58e462f5c42085f31df20b7439185c510760ff41da84b717911c8e40381dd0e461ed2403c1f90e4630fa401c6130d6a1ffe6f685d48f6b080c1028b6f285a2bfa391c5c5073a20ec1fe83b5108217cc3918ef905ba080c3da8b39258a2d923dac203040a21042f98ef905ba))) (q (ReplayFast.packedGroup 6 0x4d4098880300a606cc016855126ca044c90d88fd105e01ec21e86290562484a03dc55126ca117c24882530f1a0174449807a905f37046ef8dbf05a607446e5827d1739200e2a8934f0c3d089e08981350262000c417812d10ba02942a89365100637046ef803901962424486921b11ea089a401c113026215449b28003026a04b442e882f014a00bc0658909121a486c47e88f5112a200c12986611c8a10f4a0c805d08be01ee71681a300f5200e72b84911006396a44ac1350262044c2a882271e12224c73b825309223c44401c4671005224e02e807d2392117c323843c844f195495f822704492176001855126ca20bc1498c8a905f02942a895a72aee540c1998015005a117c0d98253000a032c484890511fa2ee43c687ff1bc6017403e47ff8d9a0a64108478d9b8638bc0d181d1165d12ce15a8c8a879b0aec1e644af8c4e542a1e6c5a5079a04d409685e90bb213841588c8a879b04c409a85a5079a375c77d82bf105e04b42f485d909c2122c0738551064212e425784b31a8e1e343ff8cbd1af232ac7ee828b08123b5a3c6c5e90a163c2c6bc8727197912ce90380030aa211942128f05155e094c0028e731e160a6466244af9afe10946cd43cd8b4a0afc417812d026a17a42ec84e10262122c3c688030966374c2338efd079a0c8428b85231b2a2acc002850a879b04c46e984671dfa04b409a85e90bb213846c594b91a9e2aa46c2850b020232fc0028c4d1dfe0f343ad8ef1095e3c0a259c135026204b42f485d909c212cc23184611bba362c09681350bd2176427081312972353c5548d850a16040465f8005189a377c1e6875b1b9e12bc6f4478d856a169415f882f025a04d42f485d909c204c4245878d1ba6200478184151daa06e475e81d503522cb4597852316691e3609884b30f1a35d42308ddd04a621746f48d8b15521d6c3aa8ddf000a378a42ecdc3082610546e78dcb06b237240ea8339178920be09681350bd2176427081310916381c6dc8e0508c6200c15a8c88900735fc6a394b91af21ffe080927f18951e362318d748e43184c30887428e3f1ee43cc46d98c121392354c12d089d1a0e65a8cc71186332233ec5b70885185e4608cca8bab1fbc1f945c98c0a28622e2c5b70b49170e2c485970372522226cc67f0da21cfc45188a129be19842e181e908da435c05985f509b25284a5b45c38cc2120c2d286c10b6e110cabb90d703ce13622b3c60525e112be209889d07ed11b60349210882f182427043c99f9604847c44197880a457a06ec87f0c1203720c0d46902f105661e4819702b20facae34159832e2a240c081972b56105c2e18a5b0436056464d8a90881f103c59e43a58b0a49141794197832e0f240c0841705760abc2b38ad8833b0bcc542419783020f24420883b0be60fb42e288951126233420a81ed289216848e7819727461c840bc82bb150a0be412c824f0d21065e1e483ed0b8a2104a2485f303da065c2c88ef9119a060441d85dd049a067423683a50e4237640ba94ef0cbe10ae022825e833b0f242e283ed0b86105c0ce8399082a2104a2491cf1086233444a84af030220ec3ec817905760abc5458a8505f2320c12c866904ae465479d842a8b8b0f241f688028a3f4e74007844e895f0af41e4446d8052005c20e846c88f307d4207c1f7158d07861008adc8307057c4b64181895e0f240c088cf0bba17cc73685c3082e0674420883b030605540af840f03c21e343ec87ff1b3a0fac1608f470f4e33142e28b1a881f17742f98e6d108220ec5358a69189e185c3c6418383020f242f98e6d0b86105c0ce8841030629ac5348617119e17cc7368c57081e172461a440f8f4e17cc736883106c224fc4b3897f24520c4e1e98c28830706041e48417033a170c1cc883103063c7c0fb81e105822c7a0f0c8cf0fd64dfa0c1c3c90302233c2e483c90302105c0fb82c115f506061e48417033a170c4208843106212bc23c871f119a395473485bf0f36147c16e8183030219f41898a911526215a0c0c5bf0a3e210416e8183119a4b5c41d8e550f3639a42ee8843106206040aa8df103621074024825b03c22a4442b41e182aa0e640e08603058e0f540e8838912fe28e442e875b204a5b247d2840f1f4d060e73485f31cda21044218a6b14d2215a0c0ce550f36233496b85bf1cd21fac0e088410bde20c42f5861306262a4454985d50d52376436c83bd1a2a32a495b868303023a4468c851301ce078449792592c9207dca0982b503050c4e1cc81c10c060b1c1ea81f70712260c4c2897f12d624a43bd8a390626076caf7885d0072028c377909b0f6b507c065471f833a105c2e183c9095e11e42ee85f31cda210441d87b50a3e0b74417878d02aa1c7c62b81f7109f2c7c15a8c948e3f180c3d3871f147e25ac4278c3506c224fa427c1f7288a0aec57d482f8fb21ffc3d7815f105e22f44dd482f8732520c62b911d03ee0ee415a8b1e8f6b17cc73686031062169c2dc87b50ffe1ebc0af89530ac622f44e694831a42315c4bf83d52c911ffe6ce9543189d1ed62dc85a70b22163c1cc81c10c060fac1aa87b5058a22bc4a98d9d189e1e9c4c383d9198911e62f98e6d10621ffc23c83eb0a3e1ed42d385b9115e254c6cd47ff95662ad44208843123519f60aa81b12052096c32bd08705d641e2257c4170792) (q (ReplayFast.packedGroup 6 0x2e02557c7e3257123de0c88c4f198a34ec1c88aaf1b1227044618d7d171a23dc9ed8d931b420404558c3ef03e12abe69d83c1155e2ac44618b67257a4fe42d38d7d0d323054677836b0dd256846d08d9f07de2d6c9664c15a57a16349b9809703222744ad7816925be5464015834701fa01ca609c1f914252f1e41d88e294272d9c6ae44f18ec6284450989c312ca47bc2784b8196ce35741018b80978b112462e4bbd894a1b8a5d9c5bd013255ca5cec5bf297e025c9b14b999bda24a2491c92314952e3e04795ac971b148c6be4b7d9496293c4d589c92aa513d630684970e5252f452584f5149d2dee3f5885fa95a217a5bbd4e30a892dd62ed85ef10f92dc60ac930290530eac30487c7070e1c2c4144b6d8a5a410ca4e873496d35a0c39480ed1c352d9e1578c9096bf14a46224b5d8c2a1ad46f6969096b71c441f7818d01ae3be40f885f1026a1b625abc7ef11a24dfa5a8c5dd0bde13825a7c1551129244635e92768dcf1b9c4884b4d8c1220ec1d592aa9693056460a4b47831a188c9d84b438a26007a06ac7eb1159034606880d4938f06641f487ef06b2594453781c711a6271c8fd96a892d7232c97d896a967f025c9b0406d80da164c2fa954d18a52ce69dc8e1c966b005400e85bf0b76027a598c77f10f52cbe86882971fd52cb666688b919911aee35d910f20f20c0c89b46bb8d76421c17b9166964f017433b943a960f16342c786908a6b108429a4b05883e1084285801e815f02bc1348f5910fd2bc6640839517412bbe163910e8bf317e49294adf96da2da2561c607107a1efc43e4535883e14d400f43e595860f9461483db18b51e6630595628e6b17bc39a92d28c831544b4942d98c821fcc01582d90f3114d629a850c95b30054013817c835f06bcafa8e3695a3006c007817c9593057c2fe8e0d25492b0e1f28c3e956b2a44b0444bf8a46109425f4aa9817207aa2bbc6070aed2a661b68aee8ed31b443b4925a95272a4c64f83d719392a4e1ed83e1199d0d2605283492135195e814865720352a4600890ac951b0bb47244a89a0a62a24181830520352a2681b830d210d29fe8a8902d061a41f253dc5bf1f01175e2eb85e510f129ae3f5968894d311fc6524a4592024daa51dc8410f1e22b2512c021293527ee2f985df2879246e30286150392034c251891b0bea1c443809538936f18cc9124987906639bc77149858c1248ea4b9c1c1130d25ae3f58159114d254e2f788a10a2524fe29c871109c524be3888609251d24ae076931c91df26041cc88ee92530634afc92c492474964b24491b8c0a4e822bac4410ae9233e16e95f10f2a577a464d6152665227e41d88c510fd2256a4281b0912706340d9485da6da3f9a417cadf06ad200e34c85290ec91ed63da839b071e2f623dacbbd0722336a3c6c35d29e11aee17482ed2151051679281450d7607ec62446bb9e4a081c0a2461f972a4d5460244bb82f2523419544b398424f5425983d307be30e2259d38d18650f365c28203180d0cce38584e68633181caaf42278b761fac46586ba8413215c41341a38b7e4b1a0a2cf2515a207f456e413380c61404099807a82831d2c72e412b8ca600ec21440e58e964cba03dc0b5021500de4568775114d00b612b84cf00f500162d28551026a04c409682bf079a00b4002807b1be5001609681311b7204d42f485510aae176401b80050c3e200c072845f0922139414582531bfe37d40bb805d1bde068c183950c800b04b40988db9026a044c00a80531bde068c09580051c1605046dc8e07092238243ac846716f9050632a82531bea0174aca8dfa800b0014199412b825a04c46dc80531bde068c2ec8015026a381c08985e909ca10cc0028e0908ce2dea002d207000600cc12980051bea383c02e829900f212eca7c40e5825a04c46dc8033026a044c2f485d90c3e200c22f849109ca094c6fa805d00fa23e447d893d025637bc0d196331c2205040728dfe828305146fd82e5063205046fc4037826206e2016c3cd057e1694098802d006e014c10440378aa204d4098807b036600da03dc98b04b2124201bc5d9025a04d42f484e5240e000c05284ab0262044c01b807b04a6089c4178e2d1c7a1ed491b4227806e02946e08dbf1bba032c484921b2b460b94183830d1b9605146f3407b806e176409681350bd213949038003014a12ac098811300f637046df8dc303a2032c484890524362ee43ff8de3044e48dc6ee422794c6001203dc5d9025a04d42f484e5240e000c098811300f6089c30f84910cfe0b3c08082bb1151089e9038003095600542198005044e01744178037014a38ec71e846701964d64a7d42279c5e39cc73a81a303a2119c596407b89564c3403d8e7b1c5e21740d1822680f7017401b80a50196242448288fd17721ffc72081a300f100b61e685a5026a04b40988803002a00b402981b300f604c409a81130f1a000c05284b30666094c002885d018e2ccc4848905243623f45dc88930346378c3ff8dc2912715449b28dbf1c5a224c717485d83a236fc72095051c5d12ce098813509651e360988135240e12ce259878d105f068ca8e478d9c7e12d471d44b39bae12d46ef4227966a2c9c3938b3080f716941e682bf096604b409a81311006014c01680110226089c03d8909019e07440ea948f1c6901ee1139207025a) (ReplayFast.packedGroup 6 0x582c632862b013235ec2ba4a53831a1ed410283fd285a2c8c57d8af5151e1b0c6328aff184a12de1da84b6945b313c4ead42d163525ce30189729337454483e82f722051f261b48cd2844f1fac4658b490f92089a4c4cb2111822c723e4c6af2da91ed62df87cd02e24be484281b125d61ed2357c5b70f921abc412495f8dc655642ed91d519d52476302955915b6318a488c7272b35239e3498bc4905f50dc5ac47b5a94620aa2a5c7ef0b6e154463b854a8f331ad46f689d48f07143400f46c38b6e1f1495a45a791ce1c52278c59103d50b265049312840710948bd408f811e13c41fe8205163e080c7f788b68407023c1028b1f1992327c04786c30f0633d46a094371a42081458f83cd04060f1441b815f0f6a17f49e58a4b14a64964351899b037610341648989257a169c2b1439f873e0caa3c1c08f194e023c403808f156e2ae43c18c1507991e0e04784f107fa2ae455b8205079a201c58f818d13a20fcc93a46c3811e13c46d741a187fa0afc185408f811e0ff418582bf0341023e0d084f112be1b0c102808e8ef30f3c1e58ca8811f023c65f877911a224441fe8af7119e0fcca098afb15ea0d74881408f8ef215640c685bf036a4d84047817d005220ba3bcc8d10b7e4b2461d46c392be13c436182050ab21de455e882f16411de66768c33123a50b457a46c3840a257c3618abd15765a4459046c3957e257c6438837038230cc622818d0b7e18540d084f10bfa156445a966d151e4d840aa816d18761fbc35a8b5d1bda2bac4448b17297a292c39589650f32076c3618a2d162602fc3cd87830ef122260c68615275e2e34444802a98770634547816d0b7e4d84b3683fd07e607c431180631876040452c8a55005530ee61d810a990f321c57f47798fde16fc3bc8a7a958317b40f94abf89e2257c5608abf2d2232e261dc5bf1975257e0d083fd12be51c2619c3cf078a32ba4afc2b9253906860d0895f13da0814a168b1c92bf33540d0c4f1186206844af8c332a3e16fc1fe81f9061630bc1cd89cf257a30d24e7c3cf1176273a619cc3312bf068461884f1187633b439283cf1176063430a8559198a1fbc35a8ded0c3a0814b258a1f15fe071c0a693cb03d60d5c52780e7046e257a662c8bb0ab20ff41f9820528923314677caf515f650dc57f4ced840a32fea168b229877333445d8a830ab2328c6578a81286e32a465f861d831a18542df8eb90c3a071ca0749cf9a1e0d7436441a19862068427883fd139e30ec1854ce98fde593a4e7c2052cda16fc0fc8c1d11761f1c67483cf285a2bfc0e08391106e4f2c525925907122b8c16289ce99d32a04541969115d5336e029948c99ab080c5c149ff8d7e27fcb294ccf87220e6c66c4cc5831a16fc41781b5002e05f2643ca95152e5a4260ecb23157e2b0475c8c5a95ef0f2c1e28af6810b063c04281b8939f0ebc60e49718c12321a4b3d2fd03221fbc1e2925912ca592436182c50f360d5c12a882a911325c451b439fa5620ca20d0c39f09e2273c0d08c2512ce0ff446f8a7b0f3632e43618a391412222465fc20515d532e61028b228343273c278839f184a0ff446f85bf0bfa0ff4102830b16462bec0c681a103721e6c625c25d104d30961028b20939f0ff41cf9470905f06342df8a8f15b24c6230ec18d0b7e1fbc5ae8a1f2c9627042ab814d105d0e7e612861d139e13c41fe88df184a07e4a16839f1971273e2788c2503f250b462d439f8322287c4e781550bfa0ff446f8cad18b2316c6258a7b073e16a43cd8cb2923b22d41cf85fd0f5e24749f24cbb82624d8265cc5bf0bfa30d40d0879b25464da2659d4050ac532b66d88da9116a36aa653c205163d327e64a82b91b4d32760c887f726ce0fbc0f88101003e305256dc70f15b513c62788205163e0ac464a4c9b82da5a322bfc6a30dc100de3fb83ef0afe00da641c10128be361a639c25318bb1fdc1f78de0978f1fdc1f788ab91562f1c4564c4da4321bfc92644f189e2420c6264aa98e8a53645544c5798aa0b6a263c4c709aa17d262ac01b03164eb2626c2051899314ea91822098a32d641ae8b6492d7232c3f5819907de4a84883896b0e6e007a626c4f104060afc5634c278c66309a61ecdd926dd13c661e84f112cf081458e44f1987a30c41fe84f1061616fc3f5818d12ce0fbc363835904a60944415837d0361259e2df83fd0bfa0814b118aff15f6057c1cd835d12ce1e6c3d792b5164113c661e8c3107fa13c41854c47a43a4afa278cd970fd654cc1028b2115fe3114460883515d62b8c0c68a8f02da29542df81b92cda17f42ac966f01122c343c1802b0ac24ebc0e48b130a8e2c5c0f580d30e4e147407384e30dca13c2622c391073e350a4f6c1f918a925c62f681ea92cf0b1c4f6896d12ce15f42bd8970988742f43ab90be9883094c1ab461da85a187261ecc31285a30ee0fc8c378562306a619c1f9185130c66128c2d87fa5222615c5bb1049309e31c87408adf1c442b74c2585624a72611c10124f1308608095c0982704040f84b2788ce2c9a5c6d3af020a00aa5c0cd9d1172368247bc8f71b352df624b85190c021c9430681c1279620dc5be4b5b8e4e2666076969c91ef36745098999142623dc6628b81118634740fc8c4f078e0d943f28d3b072210344cb89e3242e27046be48f7942626646098a1311ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c1c8837595860b7488f40579256081400e8c8519c231246b48d650fc634c402b8d5d254a273450493e11969015e00e8ce10c0e16e42a8801d1ad234c4a1b8d0d106e07046b287e3031a18545508a9d196a0f6c9f08a4b149a293c92c89e3139206ec1c582610736358c47082c91a8e10d402b92f725a60e7c6a78b7d1aaa54943f98645094a19040e481c7005604141ba439f886a4b4c30380570aa21c442b784dd085e1efc0b5891b0c8a58acaac852b0e850e6e30385b90aa21f8c0c68615003a2a8454e94d3079a351c21a92f70736353c2988d550e520e7a298c5310e6254921e6c5b9031a2a8454e92bd26c24a0c580808902d60f3401593af1aa91ca6394851b01da223a495c01d110b2dcc1578b4a8af7057c3d5869908610b262d792170d320bb44054205803a08146428c970c0632645a58c1b031a32040e087d507d220bc5379449144607c431182c919290c466a28cf91a4a0c446d745358c061a3a102c5350af60abc102482f87d2571c30a8b988593571c0c887fd05922d9c0148b4f167d0b262dc8e672bed08160c8801d1ace32d46708a9d18922a846b48d31106618541ed82c9040a35746b285510b6e1fbc2d2844725fa287c022816b1d7222245808d55125614841598d628af700745b98b8916de2e1c5ac8b3d16a60f6c164819907d208145b38b850b6e5944162964912e649643cd8a4b1f024f2c46b8b8285934f944bd857b059228e229ac2af0a69204e5c48b65105e2dba3bcc2b515b914d600e8ce11a1a35a4216d4371a610e7e15c8b008723104c89c42058f4e06f20fcc42d16cd06f63018986811f0d8457b40378fca0d94409401d83f200741028c3715b9007601b8885186206f43bc808f072206344e88183183a007460a4391803e040429a8e28811f00dc6188205037a1de4619808f031a2b8c57f8391038220dc7508a4b24b21a8c1c482c504524b54b378b1b2a5e17f4936839f075e2c823bcc3fd110a0fcc3bc81bd040a063452c89d103e2512407e8101003e307252cc08f11722bec57f83650722296260ed5af00560ac453a41bd837a30cc102808f0fc622e460e82b118f20dac57b959919213076667808f11722bd457f8b6b86d629663648ea0837b081404788b9110a0ff41f98cef011e22e466792c5037a0ac43eacc7d18f22664640418382d20b549854109862223da01bcc31031a042410287d527f22dac1f787f71df25a8c95081f128920d5438d85ed11d2357c2dc803711ee060c64e8a59168d060e162944907fa333c8e781831dea0404b114b6b99320ac459147d5831a023c5b583910faa59bc15f82b1100231ac63e8c9319120f043f2836527e91f565b58391040a06340478afb0faa2b8c3f283652cde2c341598b1d11864fd25b5c20519020ac457f4b638c0a4a52522ca451285060e2fe808f0b560dac0c14b61918622fc6d44761a5e61d849c04839907209941c541838f56060a5aec3fd169b0ac4a44478d85b61e325a4cb61084a2d8a5a1c69327d12cfe2d587a51965203e1b29205101d2c5e290869917892bde2fe815f25212b9e34c916095c3127c37d934086a717ec1a94999906e266255fcb051da51f2e3e594a6957b234c5a641418c920502199c609066524fe06b893e9573028c5b54ab7826a4f62529ccad2c21291e0199236825712e4095471f8fd21c7a51bc31d206128b62fe933e93db013cb6441098ffa04224eac13524f5150e59f8542805300a4af9449d86ba429220dc41b0939273e1ea926a88f716f423d479d8f8a54ea1a9c8bf06a5173e20e85ce8b3b16743ce44fb8c2213ea4ccc3d726492646619949487a322f41e840f1814e03c2261c4c310f525e63088a4692d716b4ab340e58cea03924b3d0af1fc60a9488d4807a07607447de40ad815a2922398c59f0fe61cc2396c4ed054a1cb23eac3bf078e2b9a399c18d25011c16a8d89448aeb117400c81ca811f081404743cd8e5226621cdc7050a6e15d4b39408f82122c7c0848807079a023c084839b1b391bee30887f912f11abe27f85a48aeb128c26e842f0a6e05acb1543cd82120f3227ac6fb0f02380225bc8c723f90e6e55c8ab7031a4e52113c41f08422d0a0d0d14121a20a7c7f54109896e023c35781a10b7e081430a818d13aa1544113942d14aa296457583cf15fe070441b839b15f61fbc50f92fd0b4a1a940b7816b146e111c61288890056180c45a8b17039252f40f58a4b01ce113c05b896509ea4c740848b130a2a1b944c8439b906e07041e782050f6a2bd41cd8a5914aa4c9445a93831849089e3da85510c2a16fc102942d1646295452c87eb12d62d2411385750e6e1ccc62b4575919615d495346af896e0ff415f94708aeb232c3f586af0f9a1eec5708b48896f023c0fc820507fa30c42df8a2d0faa0c2c95e81f90f6a1f54617839b13da30d425b8c5b139e30a225bc1f90faa1ed43618c59186a30bc1fe830b26e605bc61f8575096d1f562a885bf040a18540c68a53157a1fbc35a8ded143e4bf42d2816f02d628f422388891d7200ac58b8aeb18662c7457f81c90faa22ec41b81eb14962df4073896716264c74612952b0a3a2c3255eca530f6a50b41028afb163a2bd41cd89cf15d5294e30a85510b7e07e41028a530fde1ad46f68a1f25fa05bc0b58a3d183a00ac0e48ef88aeb1ed42df82dd2be2) (ReplayFast.packedGroup 6 0x268433c820d0832010470e89dd212215643d1878b05ca2d148cc45cf89a2173c8c2872d1ff9271e84882e5228a0c0c17483012332447c65090408b9f013c0ec4241a32609048c685cf138e276e12b8f72938f173c8cb81fb095605045008963049e430c90594e72ce23ff413d884a8b9f465c0fd84ab0282281490d8a011772258c8498a471ee6271c87582510b9d272601c9254938f07ec2558141140a486c8498a471ee628044b189c72186426ca738fc31ffa09fcb5d49c7a126291c1288f72848309648c9824110b309747b94241a12619541208fc3006607ec25594cd128648ac42c42418caa465c4e38253218659c402e867923b609024e3c65504fe094c86194cd1276258ca73898d90963ff24c3d46122f525eea73956d019125ce01780a32bda4d64064496ba4724632495c139051a0382491d21b2135246e07082852126289c4a289e112762ee44b1865504fe43aca3b8ab722f6465c48d96310a92430c22f8253124646321b8c05b06e1248e3a594ec92371d243c38777231a465c23294ec911f57b4a1c869c90bf09ec607485d8076368c21448598242033a427c461085120e609d85488fab029405187d521d5204e0908fc28fe7464c87586cb04ba095c128918d0526430ca3a8677245e3ff23ebc0a3022a031a2a1c25704b2150a3e4c64f18a50d8e62883630f911f569038ffc8ef314048ff47319a9e35742128d4683f72e8415981fa87971cc45e68bdd07962efa398cbcf17d60f5c5e0457b81da2f821e3c57b078e2e9c1df8ba48af72f3c5d483d317810eb61d6857b07820f3c5ee457b974e0f145d84543ac3e46321e3c3c1078e2efa0fdd2d9180a2fcc5698527230a15242bd94890b7a298c5eb8a6703f64fe42a1809d17922eecb058be48dd30a1414690932326289c3a5893b231a258c5dc82530b9d1b5ea5c8d790a463612316c5231625080e10187251981080e6cc8727199907ee5ca81fb04062f8c0fc8c070c5a1fbc9bf959681d71f5c69840e981d203ac5d54203931a07ee10181fb11510ad614b90c283f7080c5ca8b3303f60ad45d045b38dae124e05d849304f10eb65d48bcf07b62faa101c5b30af60eb45f98bd7172a2f8c1e1917107ea1a9460385bf0fde29ec3e28bfd277a2fbca2082028d4b07e45ca462d89660fc48b845b38af60eb42d9929f2c860fc22d9c57b0bfe2e522bdc2af1741152e4f390ea875b0eb4157854a875b2e542bd83ad081e464c2d985ff83f2301a1f2c3e51acd173eb1890c28b6716fc5bd457b972a22a42a58b3303f60ad615a8ad28a971c641e691928a631facb0c885e89bb17fca05443784a6430a216cad70e4a2b32209c0bb241d0f361e68c96881f3024abf8bf287cb21646a743cd99261bbc64543ad87ee0f948b841e183c2103a1cdc98107ae248a0f0c1f503c10e4684682e922310b260c69272805300a40fa802905920e445a5839b0b7e07dc95e8ae287370e441cd42c9859200a41c88c9918f22d2c64a8c810736545c0c88a4b0d464a945b385b91ded0e7e42e86e087230abc164431188264512164c029003a2dcc16485bf003a35a467081dd061634c4a1b92bd1a190b2600e8029040b35940fcc1dd0c5902b62a880ac8377173c245415f82be1b82014c1bb00520abc63c4029805206ec1888029040a06ec1578c9907220fa40fc839f059245c21cfc029040a06ec1578c99072207e41f488d3192a0db489c82c9859232020fcc3e90332067c64089c7144632542d9836d03f22d9c1cf83e90592454a1cfcc8111aa21b4649843719121a643748c6a872306ec157839a866f067ca4442b7893e59ca102c0290376081463c82b5033e2a12102c0290376081464b82b5154d081615b802903760814188cc1b04021de2102c205106625ac5b382af04022b8c30a839b03320fa43f78355295251248fd854a85930f6c63542059932080410242b7805206ec10082b7192e0ad459042b784020adc998884e856f3264102c2b5164507e63f19422837700a400e8057990a007410082b1160100a6102802900ae06ec1578c1b105e0e6a0ddc029040a015c00e8ce1153a31245508d69031a07e468687ef056e357430e85fd02be2c046988b571ac632d441b81c127960f6c3928a4b149e1cac92c929703b606ec08b82c523ad0ade3f7818d0c2a2a8454e85bf0aa23d7ca5887c50d4a05ac4158d311ac632d475c869309064f2c58095c5149e285c9f441f9803a35a42168ce080af00745b98b591696234c1d681f929fe204a014c2051256015c01482af183500a60c682c916ce17f415b83e9057a571c0148a0d055e326463c8c95192632243f1857a856f0b245b3818d07220e6c18894030c1a2d9c2d585fd0a9a0e7c6518cd9150e2a4c66993e1038220dc5258a4d24b21a8c4d589e310720e2c1c48263059a0adc679966f19ce1a645af921710162bd419b87a926e6161c0aa86e108350e7e952808f139a340ca708ca8859306342dc82c907d251247be89da85930e44164839b993232040e087d4872336bc6a08cf5286e3482164c2b7031a0b246798cf919462a4c15a8cef16be59bc67342c9a8060adc0c6839105920e6ca1b966f1a290e6e0c6966f1a690b261cd8837286e347c65493cb07b6292c526925913c60b240dd439b995e340c69f8361249e343a1c8c3ad1a8a333469283d306c2)) (q (ReplayFast.packedGroup 6 0x2c825ccccc9117a332a4cfc99f1aca23046d6499f9186267a5c5d0bb21c60a648c04b89982e4d1412f4abb953a230455d4b878606460a5c2c529235d2e0e5c1917f0eae45f25c1c75b0eba461a5becb7d23021d348bf4b7d8eaa1d6c8c7407b80d601ea11ac66f00aa0acc11a4b7b893e01c25b7d3392d292d3e7a782951ecd2cf65a78b3c916b22d46a34a859e9e2a147b84b658c2a05125b0cf6b1e5a04647994b5990124002354c06b0d512d4e5a79175167b119c7b44b1b967a2c6a5a7c46108c63db2597cb2f21652d162058b00967f1924327908c967b2cf47ed82951fbd2cf6150829b21552cb6593906905d6404a593c2e90602408a58dcff1216e0a5c86f4affa0be415c14b8fd695f74624872829f1fed2bde08b81211e652bd67e08f9d05323e7a56ec67515452b5e33b864f0d365154a634aa79e9a20b245acd81116a360a551c64f2a46291a549cf4f1ee20a7c7994a87996a394c6654a8585323d2a2e2c5510b890a76542829d21820a548744a85a1be45bc14c90b6853b0a8c14e90aa94db0a4c4004a5f9f3a04647ed4a5994b24304855829f1fb5296652c867b05323fea52cd0e9054a3f7a511c6770d35224e2de889294032f8c4fecc071172302a4efc2190dba2cc245fcbe3180e22fc60449dd9546297c0fe8a6c93b72cb465a49cf8cfe1a1c41649a9a17612c485c499f917a359a4c3c6152d4110a6343874684e710a4580424584e609124bdcd6316c2369a4b9ca2f06ad240e5c580e91599217e026805509cd213e2ca85eb114920964218dd913be09241f8472d8312273a366c02f00f919362c6858f0d224f222e7d1f5104911b605a846c8abb3b9c76a855d1c69150e5dc963088532c8445f8b1e84831954a648a2683f7117c22040dd8226041a067d2d301b903260d48fea804b033c0128259231a095c7b981fb095600d47e187d5005e093c861805d0482133c8c2812308ce03249ac807c848307ec25580cf004a095c7b98259231a00d47e187d522f6587c3268121299d00d612b8f730956136c12c917b231a093c2a1864d006a002c8619145133e49bc4d4805d0cee5802012d093019e07ec25580251ee6217c87582411f8600e44e4890924364724327825d2319090612890c3212609047fe825d231a19dc39695e71629090614696ba804b424c06781fb095601d401986cd218625cc8c2802521d609047e189c9121223f442791448483017401984ab09b645ec32d8463085226a4481812700f90096067824103f63bb477782190502481c1348ba3242a3ff47e180250172173c32e867f268249a24b9d093019e07ec25584cf09ae45ec7e1865b10be43ac4e4941f2999217e4f380ce8d9b424c0678253231a23cc36690ea819f25cc4ed81fb0482464c067918d10b23f0c324802f12f6430c42f91850eb2048c593485f819e46344bd90c30cee07ec120919310b23f0c01789730956217c7fe80a3022a0324484891f162a43ac13d946a90bf09043bb81fb2326033c8c688591f8600bc4b984ab1dda3bbc4ea967d10be43ac92a8909123e268c905800b052a45ec8b884c5099a079c45085f492f7093c4b9d09303f609048c980cf231a21647e180390956426c4a1922b1392033487580a181421d1242cc8592126276c42c9093050a0134255824f218625ec8c28973228925ee13b90eb095613448bd8007052e07647fe497380ba19dcaf5846713ea27dc4fe896313422404a79800b2d860cd48bd9041223e0c6c954485984ee43ac36584ab10b23dcc12890c30cee09dc87586cb0c9248bc7fe80630d5214048c287590de628045028963243627e45bf82210d360004815930090b319242558a471286251493788f500161bcc8bd875909a24612067c0cf04b2424a067c1fb0482094c86184371f8619fc3b89193095600e484d89432456272406780cd21d6028c8ff8ffd0a02159c8c284e3024652bc7b94437a3260964849827721d6195421b8ffd2cee24ec5138858886f09648498437230a451442c896b806653344a18901109f01743ebc12729b910de0968259212619fc3b884ab1dda3bbc268967d09aa14044ea917b003e57343a08e150c521b6c22f81e7279e1b0213bc6dd04ed09060fd84ab232e090421b82571ee61f5c8c6884f2186084c7e187d5005e25ac7fe92072ce2001ca7c917b1292133c4839185024603224b5c02f022a25ea109c6751ee612ac26b84db230a45ecb0f87530c9a084c005484f849e10da3ebc259086d1cb632784ab09ae136c8c2917b0082213a2e7d18d03f612ac7b9811512e6119cb0f84cf230903d602d811d01e910de849824103f612ac21b918d0c9e173c875872d1f861e8e4e4941f298d1cb625584d709b6261c8c246cd83f612ac5238943245649bc4e4800b0e59173e84984370b9e1b34120472da2f6136c7e146cda126463432781fb095609a45d18fc3014200e406689092436472221bd093048207ec21b90eb232e09741298f73218659c4a8294f91f86252426d893d044645ea21bc25d0482424c9038ffd232e3dcc01986cd1f861f5c484891f29ce10da366c241240e3ff402d81fb09ae136c8c2917b023a118cb0245cf8482465c0fd84ab051a0a047e190eb0faa1b344e48909120a486c5dc82112ce2094c4b5441980c2195436284ab29b6252420c917b0b9e13443a791848833) (q (ReplayFast.packedGroup 6 0x2e0c09c813b04be2e943398cb126e61ae43ab8fbf207a3d0420581d116551ae67b688070352102c595467390f6209c4cf42a18002027e15d82bf183900065a28001197601fc6678bbf29b22efc161827b04ee2e0c339897b230e3efc7fc908d0cee2cfc03082a10072531c8b6893b128625144b1922b1202278498088a306623dbc89f88090d3e117c3a2854907e6006400888a1013e50fc35c899e92f72efc161827b04ee2e0c3ab8ff71f7a422c051909b0072250c915890111463db44bd8117019525ee25584b9107212048ba48a381460454af680cb08be12ac2a44673977e2a0c341861713be19cc45191871f7e3fe48468b3f00c2512ca6348a38eae3fdc7de908b00c2512c84d46b9982e1fb445183a6800332ec03f800119a62e0c5df8501156e151c3a18a6b168a0b0c4cf80f7907650fa078c0f1052a3e7c09190e281e345a40918fb880032d140008a6d04ae01fc07b8bab0d72461c8738fbf1ff23dbc33b8115204e03c235cca6d04ae1d5c35c8ff71f7a045456640f7800229b412b8cbb15aa03dc7df8ff9022a3dba07bccbb15aa0004536825700fe1ae45d79675165e19dc32488090d3627dc4f280f71f263f7c3658cee81ef045414b8f9e80032d1400080ab18ce32ec03f80f7211a30745c18bbf12a3492c2808ab719e245da07bc07f1976000407b8757183903de0558c67211603dc5c18bbf24962adc2808cf122e903de660913c800332ec03f80011ff22d1487391870cee2c544a489a101ee095c1428f6f01c212ac00591772d8e2e0c8bf811d15a903de87391870cee2c544a889e1129e244c14b8061167e2ebc5c180f708be1a7c3fe868281ef439c053854709d6409c07b4001968a32ec000828505851ae67b687570d71000665d807f000226a43ab86770c920b0c5d78aff144e2a8c4a287fd2c1e27844bd883b198a1a74a1f8cf5158b117c2a449a9a1ca3fdc679908a800326a43ab86770c922ebc57f8b2f10121a6c4fa89f712c624f48e4822100024c041ae8d6293533db48728ff72cea422c0218955227a0b94180830305d22ebc341903b2316445c30b814d0f8a05f235ccf6d1e9e3ccc5ac8f5c80ff01fc067c2b1100101fe03f825d168a1ae456280cf058609fc6228b7d190e30bc56a40cf80fe2d1435c8ac504b2415c12e8f4b217e29b485588010d9631140678c87048212aca3b89a8988b01fc85f8b45158a30743a690c0958b42cc12e8f4b0f0e2b1485d4b45855e200235cc07f04ba3d2c7ed805b04b2415c85990bf023606a467c407f80fe09747b786b91f7e048403f8801055e0ac45a2913e984b048456a4ae9854a2baa135c90104d51ae612e807f1ede017412c908d006644fc40082b3055e0ac413f90e70d723fe4562917f13da033ca84918f127619e414c9550958b102c612475b824e45fa35cd08d12aa59dc14b8e7f12762ebc34186170f8a542435f9386847f240411f407f84ba096465d8801055e0ac4669875b0e9a1ae45368ae900ba2b1403f880116fa0ac4157825d19952df633f877880ff096412e8cbb10020abc158875b0e9a29b4574805d00fd2b16536874d16fa2bdc064908f20f60c2c20581a9188a2b12064ca2712862404915803319f201f4064845f0a9212acaee81a91f5d2df63ad807e95d33d147968f6b1ee2426c33f91ff12761de4275890f1e6601840518af70616077407946b999a61d343ad880105620abc65d825d04b209fc5748d0116fa332c067c0ab05620abc33f8ab70a02036400f85472b9a1afc35c80cf133d332e185948926c606348f388b72432267a5bec05d0eb6200415882af1976097412c807fa27642245138943120200cc5be867f061606a403f845f291206348f38ccb133d34067a28f6b1ee227b455b85011ed233c6255854708be3852574c75b15d233c267cc0332a26289a574c75b19ea017467c88010616046c7eb8feb1fbe032432a8033144e102c3658943128a240447a807f08be152425580d901a61bdc423899f15662a84a44931723cd2b36574801d159933e602e8d010066289c67c89430192543a680d07b15fe102c5744cf980ba00cc513893b128659dc48094dd21a133d68718ff5211233ceb3b893b144d33c67a28f331e9e3dacb3b89ed1276088c7b44cef8de6030c6024ced95ee2b5266accd51f7604547fa4cd5824604747c94cd390020abc667ccbb1839332e8ef887a996f3fd414b90e2975f2ebc00e8cb6998b049c58e8c4f980a0aec627451f8272140428f4cc18816358a56acad5197f00745814cbb8566200265cc01d15a532b6003917a96b319245ac4ca790122a8a057c0af01c1328e2ef93c68d9b01743664c9f83a2410257bcaf71f26046c7964b999732331a648cc5310fd321e85f875b217531de0928c63a1da369a62dc1271e5931662db85bb1315315e2ee8d1a98a717749a54c5197063072627c01d1ac531160c68aa898772f8c4608c08986f177c9c54c33831a07ca618c01d1a6130be7ce8f4b024642ea614c123160130960938b00815f18240574c1d9ac62aee00e8c0495672aec559499f933e25ea60acbad181f007465a4be58a8e4f742a446178c2e32d22e7d6190b9e4d725d5cbab18852f367358eb7066a3a9a5dfcba31763461c3a69188975759d43ab90e7052e3fe25d2d13f0eae44f25d1c7510eae463a45ecb1f117a) (ReplayFast.packedGroup 6 0x1d7463b40f181e22d3a3d8d0bb21c60a548b44783a2fa3dac23291728eab135c9ae866726b51c5eae084ae8df300043b680ae884307ac0a2441f883e10843c146e98c2e1c52057c00113ce02ba373cb1d160222ec59146d59a9e364445c8d8c8da700649f746b9803a3552324c1b1158d0a4696082908a63007445d8c0a87f3318c7de43a7917a2c72057c001015e0a1c400429d960200745004241804e072a0cec01d153902be0678b4507f20e9c65d80010586090457a80af033a2acc4cf853126de1c3c3808841183a307c31a86ab0c91067665d82c3048229641fc8af5015e0a741d3884f000220ec90c87110dfe1c34ab485a30fe21fd42a285490d72307c10d8f0f09f621ccb378f6103391ae658e81210df22a121fcc3a71976000414683f926e24dbc30b86d30e290fe665d8001051a0b0c1d383f90156038426584d72d960fb4b14829d17310fe665d8001051a0fe416143a799762d141d343f994b2595a1d3c0010586090452988b7051a1c4452c829d15ea02bc2a493bd07f207a49619488815f00045828b8b074e049405746a18eba1d548c443b396ee1a142ed85ef0765130e3dc84c28d0b1c5c36a8b768c9b0974245956489eb276ca088a8109e919263f5825f0c2e20b459a864c8c2f1994b1e451f89ae24aa21bc70d18990e9e0928b0084ff1dfc9914241998e1a0c30b9371041f32d445d8ccc815f02bc386898883b3230459040af963a230445d8b2114aa313459140018002093c057909303b20004107868b04820abc15e8245074d0906057919303b2083c13b8fc3000209447b98025003a201c64282b129b210dc7fe420f815e0004129918d2326465c362874b048202bc0008253231a464c8cb874b114107660ec824f000107660579093041e1d248c9800104a609448c68f730e961d648cb918504fe0abc15d81d91f8610dc7fe8501272509fe057800104a23dcc8c98253231a083c3a591970eb24614012801d190a0a4c158812f1ffa046c580420f8002093c10780af232643ac3658001212609060128251055e0aec15e8f7315ca09042558c10841f02bc45040c987b635a2057c001015e093c12982511976083c13b91e90d1613ac1d3824505620abca6c80c9211a461c7b7830b1f7e3fe4523805b03ba028c08a893b121e03ca064c001015e083c65d868b074e0914158827704a2094c127827f0eae2e0c7de8f6d1fee422c02d8115019109fe00080af041e32ec34583a7048a0abc158827704a233b2107ccbb0002094c5df8c4f000202bc10782af04a62efc4258001015e32ec157952104a209fa20cccd516c10dc6568938e867318a413c40af800202bc1278a6c84ff2bdc58e423f8d7244f2057c001015e08fc09b81391ede45fc12982bf1706331211fc0af00022004142908d04a609441599187227e3dbc52388090066250c4a2890113c208fc13f812f1ff20dc422f84650a9213448bb427fa30e2e0c350917e847f461c8c78bbf15b902be5a280af0002083c65d823f025e314211fccbb00020944057824f183a1d5c5d2908b1eda3fdc0198a2700b608fc4a1424381b65a0445a420f815e2efc6674141a4ee1a1412640af84a60002026ccb916010006026800123260abc057918d041e43ac0a0874b28d6465a107d0c30cee0abc15e81410e961d648cb9185228a56f47fe967d13aa31741f69171052a0ce463041d990b203820a0c2af057a324a057c04d05760abc15e80012186464c12c825d21263dcc8a2814121d602bc7e184371319050632a8cf3144e3ff449d896b12c62ee48c29631232e147cb3e89d51f860fb41a4829522e102be8c993df01c202bc8cb884b1ffa0a9420c404d8002464c13f918d0c92430c33b820f004a00740268fc30282095c84991452136321449d8941128a0acc149896314e230743a58759232e46140998ffd00c2090c1988335223e1d1401082db241a0b943c587932332209cb2d8aa50dce1ec20a0c001009a3f0c861827f231a19dc012801d23263dcc0a0914503b21d243a58759232e461437490eb2b7a32147fe82b104522754280967d2c2a317416d911f066a048457c46e9804a007437441d983b23dca374c27b19090766012801d190a0acc1588c24828300040268fc304fe4634012801d2326424c84d8c85128a0acc158829311ea10dc7fe94d9232e1d2c0a080c315a90136000827f231a009400e9193009a04dc0219201190a0acc3f98859232e59c43a58bae809b463432490c304be0a1402681d91ffa1ba448d874b0eb2465c8c288592a01246e33b94d70d3a43ac4fa827712c6539c8cb46e99ee6587c23396c7230909fe00090c3004a00748c9825904ba424c7b991450caa09fc7e18c8505660ac414984371ffa02d4614918516fa465c8d18331066a447c4f8814d193d10de84d8943120248ac0198ab91146461213fc001218625ec3a489a1025a10dc875827f058510de00090c312f62684096919304b2424c32a914504ba3dcc012801d190a25ac8c286e9086e246a4d0c259212609747b98033232619547fe8cf321d609dc4e3919692f70004450cc1d100f009400e82b3190910de21b91968df3027454546f58dea186437c4673885e2c42150c8a52ab24932000cb450001002e23296b3001501fe14293c48003000465d807f18863072000c07f00020afc15d82b10542)))) (q (q (ReplayFast.packedGroup 6 0x20b440088b705620a3438886e72c3208fa067c6d10d161cfc1f5937a80e32d4c3c1404d8da2100a005c00704a203e406780070002094c038804d033a1d241598781057a13d4139841907f609a454981a11012002a0cec04d01f22d144cf404d80e2089c0038253042e000430b819d057a01349b793770be613c4412404d833a0af40008781000e094c99c807101f22a1c121804d04d231a45498afb08ca0822026c19d00021e0420c82bd0099067600382532672000430b8071044e03e40678217043e0674535936f2c7218c44a987150a8e0abc1468419002d087e07c8b4514a501c6003825301f2033c00086d10d161db4167873f043e2e641d3899f055e1c5438c82450cce127c8f682c3028601c4aa583eb07f61a1c8718ff5053645a21fdcff71eda04748be42c3800203e43b6821f019e12ba10fc0010da21db407c80cf0c2e1c54157828d15ee005a07cc001026e03e40678007042e00042058253051a0b0c20b82270842087c91f92190d1a1fc412686fd07f5087e13488d915262bec0d08809043e002e00580e0882f0a3416186d10d161d0439f923f0a3e03845bd9308881703e40678b45118103e600080f9026f1c1c40040f9968a033c00080f9051a0b0a07ccb45019e001c10b8001082e130c20f84190dce4dc4368868b0e8203e4205813689872d1420b80cf000e085c00084c30585132e10b86d10d160b3c9db873e89871c4438686ff26ba586420e8aa6895f2bdc1d3404d819e0132210c4d70765105e129800688171dfc5ba4137826e14321fcd08f1fae0a7c82f400b8956136c0058208843f1a843a89180841345e47f9829f21c1076600e89fc833b185c61e412d8986215c09641378b1a167ca56412d8efe209a057c51b1aa9001e05780070eda000207cc41f0e824b3c3bf85c2802b06745314007968a000405786d1000e267c00a828d0dd103c661d8c04802b08245a28007133e1fac00080af002a03e4096801701e208fa096c001133e1b4415886e881f31b4409a85010e82151c33f8a6a802b08245a28007133e1fac00080af002a03e400b841901e3097407840f98da20ac438c87150c4e52b4167858d1ec500560578209168a001c4cf8001002a005c42c87eb01e3305ca444017963a076458040158da20ac420b4007968a000400a828d000e04b4161400780022d1400a828d000e04dc161400780022d1400a828d058600040578b45002a005c13b80f10956136c07c821f217645f42108f6b000e45ca10fcc1d0eba59d460a40f9841220ec00a80f10c1221f400084cb0e1602bc5a28017083e0a3433f82cf23da524cab285a109864fb43e391e72b563cec52d40f1800202bc5a28017051a09dcb668cab043e199c3328b75292616342cf94ad0d0659d431a8420802f0a3409c82c2802b2d1410480af000203c400a80f905860a1c388870d156e097c00b884b0fe645f47dd913b1012102c6a880c317cd005e3f596ad104e29ac60b8b350f722e24af2801727d90a06425823f900e049462d40f9802a04c409a82b1022603c4104883b168a02bc000825f139619a49ad84ab0c1221f46589373115203f407c810113e6007c985802b00aa0a0431a823e850345f47b59173227606a49d9401581e22d1410480af0002033c1618281050e1c443868015095e1934341884b165e59d42108aff1012297c3ae8ad707f1193620f87eb2d5a209c5358c17166a16dc3dc87c7276e34145859039211251742e7c301227512be00a8001168a033c161828101e2106456684af15a900560008b45019e0b0c3888549002a0a4604e9488802b02bc0008b45019e0b0c388854504121cec07888c10e22152438687eb0b9e4d741488f5f083a31d43dc801523b918d63ae848d0c69170e5ba93f08a0f0a5c00344d9ad9a19a412f427f8d32351a078cb45015e000412e867f059e09fc9038501019e2084341884b185e03c412e85c30cfe559416785070a12140426c864d117b16f4a444821968a033c12e820910761fac45e887d10425224461d361061522f600088732bbe522213fc001015e19fc167825d0cba082441d8b45117a0b0c38888c3168a082400080af0da2106420f884b121e295413f490f8bb621cc286858d2565230e2a486bf11832bdc42548bd8cfe197436882b1043e182424f91ed0a5e21f4ab2841f0f8a09fc00a937c916b00744618c06909f35fc6c585171b29212e58e8b0111862c7a3d8cb7306ce343238bcd650df3007460346878eba18d659e8d7e895f59d43ae8421996e42ea20bc7190e2a14bc67e42918fd630aa107c14f05b5082642586f9000202bc36884210ed21d0c39f955d0d0e08241588131025a1c542578971105a316412f4209815e1be400086d108421cfc34386370c6a1d0c283967d136e55743b4884b041e0abc1048dd10e2a12bc43987c50f8e0a4420b884f26fa012412f42918522097c0218b88841f1be45298001015e10841618711050e1b9c368873f0d0e1d0c283967d0ed2481c4258827105a097c43288730b764824a98954103ce30741078b850f6110865a280af0df20004368873f0d0e1a243a187691096294c38b828705621c444168c170b2216ec12f88390a1a17c421047178e2e0b0a450ca5314fa09fa42cc25d15ed213e954841726b5212e37c8841968a22da403cfbb02423daa3f9c1251f7a) (ReplayFast.packedGroup 6 0x3e62df80f1143e03e41928a7b0822237a0b3c01d17ad03c6167801d02ce03c45318a67143a2ccc1fe820704622b4a078c0f1059e0ff41db801d172a0d4e15894fc81e30d4c0b382cf003a0ff45998c1d01e200745338a632d222b4c0c685bf0fd6326c547966d26c24b0c192888917de2eb44158bf90a52239a1a9c2cf07fa0edc0cf8b5c82cf0b3c00e8167180d0b3e0ff8353059e39a472a83251bd50d4e0ff816706a6359454e8aa114390d4e1a983b705620c2a1a9c353196a07fca998a9d2d222c046b187eb0b7e063464d966d151e06e496183251112351cae295df1056355445788e6881722740f744038b6e31fa1a9c1671ac90af61d4880083ff0af45a683b682cf1ff416784030816059c3fb819126ce007445f8a6706a62b4c0ff841917290d4e00e8c9d0d49059e00e8ba1003a30245e48bd7078e1f941b2835317fa05c40b396632501102e201801d17422d74201c7fd059e3214205840315422a743fe841918920c2c20b81f888331fdc1f781830e362d1a20bc2b9133d102e20187fd059e321420582b3133d102e6988d0d0fca359c41a8be30c060e340fc8c49031a4a04b378d5d1a8e54bc3d28e250d320acc60e44038ffa0b3c5a68c8487f70fec6b34167833e0b94114907d205a00f40b38a2124810fee00e8c0887671c8c5f143a7803a0c8e0fc8c48859f0ea415e8c97059e2e82161c79b0f4a0b0a167c3a9192a0b3c1d4880114ea320453c8c1b06120fb40c683178c46512444a42cf8752325416783a9100232049b9830982aa05c44dd8b66859f0ea47f042c396c62d9a15ec3a917420aec1d4947f16950a061f595c727a1023e3f2808e84e72bcc1008b5484d3189c693424d884a16a42248760812706440b68092810322cc04042459efe3cc425c8f8c84871fbcaa2424183862f3a118c2b9076d089e45881bc844b1f8c5b4421f906e0e2a109c6991785082657e801d159d03e63f780f8833b1eb43d0854d0b52106c9d240f98ff6064407c414399ba0d7c6844141837e30e209bc62928b504b6305959e82231f9497740f9862e0d52067d205006d020637784dc80f314842e8404d942a1d9a01ac5ab0f4a17ec65940258bf65582000c00b000e3dcc012801d0002013408980791ffa00d404091852b8a048c2468fc309b651da040c00700023dcc026851f102500d60038f73009a00d40939184806b001c7b980791ffa094c8618001240e43ac28f8fc32a0a465c280803480f3001c03c8000809b001c0058025003a2c04003800b004a0074adf401792021f5a005c2bd0016001c7b982bb055e094c8c6801701f201348cb80811025013615782bb000e0004368876b26f601340679185247e1fdc091931f0e2a229c7e1815901564cdc11840f9855e24c200bc0071ee600047fe801700f3047408a91850a3e3f0a00bc0071ffa3dcc005824f2126094c8c682bb0002005c8cb807911e643aa03cc64f000e0a7c03c80f915d9005e0038ffd0016094c8c6824f2126193c15782bb1ee60004368868b009a1d0412290eb00f2005c5758b7b053609341f5917080f300cc00380010a3e3f0ca63894324562404451400b857a002a01ac67f059d002e00390c31ee60004005920705760abc8758079231a00d48cb80811f861f5419140f98ea64612040c0070002084c0704035800e3dcc0058079231a000415782bb004a007407c9185002e12ac8a2825f024e06a401a808127663f0c47f917b03a225f4954904105ca32c4b2d837681f359f493d85012c52337c1674079800e000490390eb055e0aec861805d1dda451403c91972ce253e4a82894f1f86240405580e1266e136c26b904122f6461423196c280f31974b6692690cfe1da4304962910760b3c50c830925b9002e00390c31ee600047fe82bb0016461408e8aeb052e152a00bc007230a3dcc00096cd01c2199c7e1917b091a2c22005c00b055e0aec0038ffd21863dcc0008017231a01e48cb82a502220ecc38c4079800e3dcc86182bb055e002c00b918d1ffa000403c84ab099e279c8bd850721d501e615784d8802f001c7fe805d0002197412c9145212600cc00b91970d0a0a94a7c84d7099e25244a78fc322f624f448081150cb6089454c8078802f1974b66867f102a0b3a005c2bb000e3ff48618f730016461408e8017231a2dbc2338b0c802f0aec0038ffd1dda000400b86ab083e185c15786d12d9a1da493482cf107658a4487812d1432008c120400b8002185c0039145055e0aec7fe90c31ee6002c8c6825f104e32c482081a701f2465c34282a5022312ac2678cac81f3001c8c68f7300025b343aa84ab099e3f0c8bd81152765002e00391450576017400082590d7e424c2a4814309a6133c7e1917b022a196caca90410016005e574919680171aac15786d10ed249a4088812d157a52c456c4007800e094465d8b4501f2267c52987eb0c26001c005825300d6000441686170282162400b936f0bba17cc5a685a6802f00045a280f9133e001c0058253104e1dac98f82b1051a08fc00b40f9800204dc5a2800b0002001c07c819d116e20ecab4876b10020ac41468280833b001c07c8249168a002c000825300d6085c41381410c2e1ee44328873033a4dc445086ff1001067610b86d10e7e132c60f834f13b903e60038b4500160004129806b26f609343469219116e)) (q (ReplayFast.packedGroup 6 0x129c2fa80b9063222041d783532d822afc32284390562152218cc7cf0f7e21a4254864484e319342a885b91abe116441d86690c0e408428484ff0a0a5534a5580b32bc215cc18c93510f7e21a497a864504e21b8a2bacbc707de23a4501456fa3f615ca15ec5510b72357c334845d0c261fdc51e9396821f40843348081107648fc30385510b72357c3fb8613069e486408786db0e724fe415e8574896f3b040d8410f8e8211442dc810f0c8a2b0c3df83af0ade3c52040c83b247e4a244638081096e1cbc1d787070e0519c630387cf110e10e4338467fa43a0b4a334c7f90c660644910824906ae4914941466599c20e54698465d8c0e21a438884412d811936303819129a50b262dc9021059118fe3a186e287ab0f54605462d837e56ea20dc41b161a18b458e4635abe23e1c16e43dba9820f6c17e82e7201d03a648180e901da2e4a292d27b0d21136e303955a87d317ac2f2941725a5007e0cc83e90c4607c4a24801f14dd0ade29582b6803f007c26d8b8c872f1e9c1cb441b883635fc2928d8a872f0db41cb91428827104c13c461f8d56509a30ec0891415185e197814d0655182e1898c3f062632bc1ef8d02848f0e3412345ff8b1a56722fdc5eb25a61a244c345d18dfe47747a6957487b3001c8c643d5906e1742189c313186a0f64654431387aa0c4a2e8c7e70e5917266048bd7072e2eea2e1c5c31a860e5467b45c387420e6466c45ad975a1c9460245a78b5a158a2a5c007005111e61d0802883c3078423c898f166507860f08b9481f3061c07c43a7abbe5a3c43d41a39bfa1f1c0d187e9074e1272023c047008a0cba28fd1ed176506ee22886b1037508be01d80ca82db05b4117451782e21f3484292f91aee0cba283c3ab11c60002165c18d1d2a16fc1f786b5076d0b0e0c689d10c2a0b2c6f682c289eb074c0ea8f9489e302ec2fa44dda97e1f1c3f482570939136e0c683e902da4baca7b81b089b315442e44157803a354c1cc8d2a81f3055c07c44d3907623149b8887d18e2209a117c22f065d132e3cd8155065d093628b824c8987513c3d844af8b5223c20bfc17f135d12760788f60883f03c493041c5883e478a07cc1c501f104461b3811088e71b5c427441b82262e121fdc11329110f6e17d8b26848f03c4014419b8336091a1e8c0f129a10ee607889d8876b03c491e431581e20c52196c0f106590cbe078832e865703c4195432981e20ca21d8c0f107710ebe07883b0875703c41da43a9907a1c7a13ac0f104e90d66318891c86a718a44af432591a620a2191c01d0c3d0c5ea06847285c303c456542d781e20b5a16cc33109390b2e0c8879885871ad430e417f82fe2db215ec55718a906be02281ae806b00d475d42318aa60b82113c5291789087e31f82d880db1664036402d805a4d92003c8af000d03c601a80f125cd08161ed821e83ff168cb3188a681e300d41d5801d075e3212049c5bd0125036e07695b4819f06449b340a986ca033a040c8c7107627ac39e4035806a0fec161803581e200d4165803501e208146b4403583fe00d40408227010203c40ff803501b602a20dec3231ac9020601a8421006a07fc1c681bd180e2f8c1e2926d17fa02043999488837b00d40ff81bd003a30541ed8733095d06f601a9489010302041188035857a0ea41a98bfb06a60ea40ff8325031a1ccc5b3803514ea29e45d08c9506120c5c98a4035831a0e3454a8a971a822f5c01a87a502aa06f418bc3bd062d0c961d496e1169507fe1ac81ff07a20c2a0ffc35903fe16fc04080f107ea0c941f98015076f0634ae74325943e0c941db43d186b20f421faca67003a2a821eecd0d003a2f221acc1ff06b202021e8c23101010ede2df86bd18fd0d6646b8358874f4a8c12d826686b31af460b8827064a4baa00fc01f021601ac1ac43538582020604083fb01020b0e1d48c96810303c404082c31ad20b2e00e8c0a8587020407882058752326207cc2cb123102a600e83a71ac90206040842107a202040788a53033a02a42ff801d040902a60548081076e2f8c1e88353033902a600e80a907a2020407888df14a606741ee80f907ea34348a987e707360cd49fb90c50f36577c413825526c5089e1d98c06833b312400e8b9481530f4445480818752324c1d483d10152106c64083a9174222cc1d4838d183632541ee9517044e292c1618965010102a61d483d1083603e464083a917421ed45b385fb0a9a22cc1d488330c1a0e340e08c1b14ea29cc53c93f318fa1f9c92888ef27ee07dc5258a51191659b4571925913561dec10f95ef01521b3c073819d19120264b20853901a204f220dc3a907a22c92040c08119150f461e88c1d07a2106a208c5df25150f461e881ff0822108460a88b327960f6c52589650e6620cc1c684af003a2ff40128c06895f2f8c6ae93151ac910866188bd6882307fc07883d111be06342df8a8f26c20c9462543d183fe0ea43998b6708220f421acd5c72bf60d621e8cc810bf622cc419838d07a2558464a43d1916628e451f8a0913c64f2c2108cc915022a0c50687e307a232f2208c1ff0752320446d832502aa20bc2df873316ce17ec1d488b3071a10845258a4f0e56285c5d08a7514f231ac0e0929912521c940ed8ae30822209c34981250ec910869e589811951106e1d48c92882f2d2c167c2011261) (q (ReplayFast.packedGroup 6 0x189ca3741a38bba514a0b8c0b7043227ba09ec37d248a1e5c440410f81de338207dc0ef01f302cc67040ef803a2eea070c10b0b95033e44e8512817311847bc40b787ea02ce157800a812f102400340859a5e34a42128d2a808f0a4c005401f871e1eac407400b90022e8400e8c85003e021453a8047048e033c014800b192e02dc0878ba1003a321400f808514ea20040238247019e00a40058c97016e306c04b80b318fa07d497e8b4a8167025c0598ba1003a321400f808514ea20040238247019e00a40058c97016e306c0df8c991066180c21191eb07c6269c5928a4b14a216fc0d893630e561a8c4b2877b02aa076c95d868f0c5a02fc2d4879b01ce3224307882a812f2e8400e8c85003e021453a8801008e091c06780290016325c05b8c1b03ea2d2c04b8ba1003a321400f808514ea20040238247019e00a40058c97016e47aa005c8d32c9a0384a57800a816f32045d0860301722b8c4008047019e00a464c8085003e02dc63e89810736292c16289650b9a1e6c195820116961ed4965898a816f02e45718ba1003e0074642882f016d02e605c8ba0819f20045d08047048e29d4042801f003a321406780e11b4a325a070c41d11a652743ce40cf95e231e44008ba1008e091c53a8085003e00746428c810732325c469949d070e59343e38341019e13d466d82e0819f5934469841d0b7e068c1929418810b0214023cba1003a321400f88cd14f2320406780f101c2325c1cc800b008e0fac140825109d1011e06780f117420074642801f119a32040708c970732002c41a93bf016617f40e08a7514f2200463e80470f36173451c8a43125a25fc95691cd169657f47348c1b062631ac12a862d056a0e2a023d3bf01e2233472a8827008e096c30b84bb083d038607887c709a5033e00f8ba1003a321464088cd0fd620040ac8c7916e250ac5788c7d18360b1c0fa8b4b119e447c27983b0810b2e84400808501f231e2042c01f174200746428a7514f2038460d8b2503ee59b42df8ae3058202145c78c930056033c95e8c7c819f2e8400e8c85019e326400f81f715c62e7464b8833171e02cc2a6880107c64944528877b0c5a039c63580ef191a147c64485a90ac24e94645844701f5038600f8ba1003a32140678c991002091c53a8a79016617f407085bf2d2224a4321882f11b6595c6408ae3077a137463e81550382260464b8a4b149e0e641cd872b12ca4a5c0ed8535058a045c3cd832b0622096c19a8827055a235c3928c92819f007c5d0801d190a52c406787b5082d043e3da8b24819f325c09e8ba0803f2e84067801f174200746428801021e05c463e8c79247e03e20b8c01f174205c4087801f18f2306c64b801f17420074642880107da31f464a8a750f4e32041d892e314864ab495280b3059251245a5839723f64d32087cc95021e325c5d0801d190a007c198817118f20e841b08c1b07da512464083b105b612b20b8cc97027b200423c8c78821f007c5d0801d190a200463c8c1b2c5203e65788028803f325400f80e196962e8400e82cf1909007e00f8c7d17420074642819f01e2200464081c1027a02cc2a685fd0b5605c464b810f03ba0634b14966f19323224306883713020f5c6358a4b149a1cac92c86a3135603e4118820504c60384571820b26e624e40aa890703b64aec370822e81c32e8400e8c851002044c5af82711926322c07088d5181909c653a8b5f044a324c64688d502fd08c600e8c8518d60634b378c892c5232642d585fd03a64aec3708423084e322c1188b5f044a324c8218c8c846356bc0c681dd14ea29cc53b8a79033e2b8c105929913a24dcc49b858d02d230840158c8d00b2126c472410f821e2e820b8cc8117420074642813d016616ac2fe87e5100220d41cc83090f4a00947128a430d264ab42af84232736322434c884d192504f65d0817126e62b8c39991c6821f033c60d401f9742007464289311742007464280cf183629d453c81130402007c5a540cf83ee2b8c05cc01d0576321205bc201169502ce059801d173d02ce5b38c84810302043fb80ce810319a430385510b72357c3fb819104e2549404083ef016e02ccb0484b70ae102ce04083ef247e0c2c2a885b91abe09c430390210cd2043c05b80b901022274059942906325b0423887f703225494760813c816f043c040889d0fee064413895250b724084334883b0c9a181c2a88d5f0c26190405d823124ae50a405b83192d823b049cb42bd9a9e00745f942318cd2181c0c885b902d615c476081b681031fdc13881912a4a408433480811076574433492210c0e184c3a082310d8d09c608788c50b7240843348081107648fc32692210c0e15446af861303220af422c857504e2227427e85030bea1b1c1a981510add0d4e30985511076181c2fa922102d65824a1491fb248a5b043158f850c0e139421c865d190a00745d04271821e0af40c890210aa216e46af864d247e19a404088c508b215d4138883b0c0e184c941816b00562afca1484a70bea02e418c96c12dc6181c8108669021e0af40c885510b72357c326923f0102231422c857504e24a0c0b5802b2852184c41d84a70bea02e418c96c1157e0d4c3158f850a5e0c2a1a9d23f0c9a15442dc8d5f057a11648108669021e064404088c50aea09c4941816b005650a4309883b0c0e) (ReplayFast.packedGroup 6 0x3f52383c5012cce2322381c47f056209742a38f430a0200bc7ea811501951bde04f8cc3051641cc063829b0576029414081250a82032c01786d184ba3d0a2a0c09f19860a2c83980c705360aec36590770ca202cc203c90d11ea1c2437b41ad813e330c145907305360aec36580a5035a0d2483a87710ac1031e63684ab0972031a0d6d0770ca231b44ab895b134623d4379894b03590d263ff825320a90a6e13e8cc2835b12ac063c4b520da47e4140409f99860c0c1748703013e031c13e90ce818f0b04661828b22620ba41818c6d0462031c7ad829b1fd206b409d8ab9225106b605980450616172ca4481ad03d60724044802a85370d243a482e90606097412885410da242c489a87590eae0a5489491371682448a063c121014a0a2c8988a27128648ac1a4803905d20c0c06380cb095612e425a91272252014c97686d10eae1d2c89b9135156e3fa414d9123113a091a04fc7030582330c14591310caa02cc174830318da09f415d809f1fd2101c3838f5b144e251447a870da3ca1c2642383aa8e0f02cc174830302620acc12e825116061b44858836b15ad101e17483030462101a2a0c25106920a64858440782260c2ca4481130d96049409091291eb60114b0394cb224e12ac203848102d613cc2a0409f851644c408b809f05d20c0c05280390caa02cca6383491572250c14f9129245644d40638777197d1c0e1448cc28daf1b5c18182e91d651b5e73082ed1c950b0616086d685ef3b2c17b8e4e8e031c0414582f28e03442483382f3051209f47d182bb007212d495f80a5140e48ac09280ca8dff3fb408b8fb28db7184c36d936e8dfb02cc374c2b106151b9e0cc820e8daf3e5c1768f988da30ba4181912c8d8f02cc18546a182b20d3a30cc5231a8d140e2a9830887fb1e5492243c38b76140a1c4c8b50ac1084601c8210861b1844ac74211814a2724484890524362ee48e4861904210c161869015213a0c1483f430d861a411c181902e861b0c04186915c86a302cc1d543239602149c2b043199aaa148458041fd8632007435041c3812200aa0b3c32302ce070c1e1835103ba00741fe838d07ba0eac60a81fd18160fdc41b959719d20b145ab83890ac2496445d8a4b279507f619183fd07560d441ee801d03fa590c599432386461be21a8c6c70d6a0d7400e838d06a11b3e0b5802a837714cc0dd46c7803a07741918c070d8e0ff41d546c786620ff41f8929e864753f40ee82b906451ad607880fa8d6316dc415856d091d157e944855e89e3225c27846a7976a007466b45c98d4e302469e8be28b87170c2e446a7803a34c41cc8d668d4b194c92e46a197f214745f7468d88b617122a5c01d0cca152a343c63109420faa2e2c4a70b891a1634883868d0700746b340d18c2a23b410a802b01a20154270465d800e3bb226dc5bf059231fc9af400b89b6002a281c50300151936a28800a89eb13d400543a7874e002a07bc0f7001512de25b800a886f10dc0054645a87e002a321d2f50015190649f800a8c5b24bc005460fa66a002a306d379001517ee745800a87170e2c00545dd8e02002a143c287001508ae115800a85170a2c00542838506002a147c28f00150a16142800a85130a24005428d851a002a06cc0d9001509ee13d800a84fb09f4005426f84de002a069c0d3001508a6114800a85670acc00545d58e12002a2e8c70f00151736386800a845b08b400545a9930a002a2cec7110015035e06b800a8aeb001c8a2456f800e43aa281c70d0a0515860598c1c8abf4d1c1f7818d289207c40808c27239e1b1a158c2b10015150eb2e802a8a6b0fb4297c4a71055147e47b8bff18021a645f6451b97ae0b1c5e44509a27e20148c342bb8576416c83182ed20b914164b1854287d3001c8c940b7816e0fa226dc0b709b5140e05b85d089ff02dc2fd44f5816e58ea279c0b728f10e9e05b83a6876f02dc1db4419816e1062150c0b7054113a605b897289bb02dc4c34359816e0d62269c0b715c112f605b8888896f02dc56d4437816e10da068c0b701a112b605b8b30895302dc39a44a7816e3d3224dc0b72ae110e605b9316884f02dcb22441d816e167220bc0b70d4d0b5e05b82d6881f02dc8084409816e54621fac0b7145d0fb605b885687d702dc9a043e5816e519a1f1c0b725bd0f6e05b91f687af02dc9e143d5816e4eda1e6c0b725a50ec605b877e875f02dc3db43a1816e49321cdc0b71bb10e5e05b86fc871702dc8ee4387816e1912015c0b700550d6e0c5924686a72274aae435187aa2f5a1a0c17502f2014ca1a4325864a2e1c844432585f60bfc84e42af879a103c157801d07c90c666a38d550a3a358a189c24906a10b6e16d8ece8623571458043098612393476482f71d450c261848a8d1cbd0c2617483031d610b867678e6305d23ad216dce6306063ca2167c19111510b262df882a85830b047da82f71f450b0617483031f55010632d804108c2511cad142bb8576436c17490ce85770c0c17b90ca85730ae400542b59a8e00745f742939cae39642fa4281a0de4274176907e84e309c46ca82810a36362a140cb1d04e34c9c1388521162509c69938d8484b7011425e42558fd617520fac3c503e908c60598014845f1fdc10b821b07de06641ad420b93f6002a102c781008d07d645c838f16d5076e1ed8b2c837f))))) (q (q (q (ReplayFast.packedGroup 6 0x157414284e7016609ec00180fd10a2055c7028e391d7a075c913415786a62fdc212815681fb384438480fd1e0105762a98030828700c40788552825700c42a8802d1316155c09583ff063a47ea095c5510aae0216028831b02f900c61418031050a1c3476d8eaf1d8a1544016898b1dfe17a42ec84e706fe02cc20280848063093c01840fd81661b2c329803b097249545ef8bd3121a0e4ca8d40318aa2155c2cb858901fa014412b812b01e200c2095c25701fa17a42ec8551005a262c14284e70bd609ec0018143110204ac7028dff1bf21c3c1bf8d36828701442a885570b2e16241938030825717ac13d80030b2a165c1ab85e90bb21544016898b09ce220409581431daa1cb475e41438b2a165c1ab803b0972050c5e68d16825717ac13d8551005a262c00185e90bb2139c440812b05be1c442ec85ed08ca09640d64143814a02cc0ab9255120a24345dc88f528361a941bf88511d6103f612b85e90bb21544016898b050a139c2f685eb27ae09ec141800301fa38146fd8dff1bde37e4140837f034e2b7a07ec2850bd217642a8802d1316139c14180fd27ae16542cb835702ba050c71c8dd3034e3af20a1c27b00060a0c0598551005a262c25c822904b205ec1b1814282bb02cc9eb815d04521c0a0bdcebd1b923adc761846504d9057633685d927ae16542cb83570bd21544016898b09ce17ac2aa82e52bae1f6c43f889f115e207452e815d09723af20aec15d06be0a3c0bd8df8851f0bac19a8e2e82f71544016898b1d52371c75684b908ca2de20aec551005a262c0bd828f02ba0bac5a48ea8851f1544016898b1c7238f46df84b908ca344a0bdc551005a262c7028def02ba2d2207ec5d90aa200b44c585eb0bd2139c44080b304f6000c07e817b0e2a1c6c77387091d620dfc5e9417b8aa23b6c38c8eaf07fe0dfc5ea40fd8aa200b44c5817b003a354c6b08d33221a03f20bdc551005a262c6018bf717b603f62ae837f1d5103462c985950e3d00b606888470e0e15449b2866f0aaa164c2ca8589016600b412c8257092214dc14182290fba242c471899f00020dcc79040d18aae154407e80f10e0e01540be9365051e17a42ec828b01a2139207ec70705fe05ec38384810b2e0e8c19380fc87471c1c2ab92470e0e0346059855126ca12042cb91f301a10bfe2a893650bd2164c2ec8589005a0bfa0bdc17b0e4617642a8870726ca17a424082ff850a13920bdc2590b2a162441587230bd6176444080b30aa21c1c9b285e90b2605ec24883a30c9a5af44cf80011e363c9c40282ff045233fa391c5930aa21624016870681fb47cc383855101fa4d921d1cec51d9202cc2a8870726ca17a42ca85d90b120e8c326882b1d863e444718ecc85bf0b7c6f3412b816616542cb835702563b5475b8ea71bfe39ac32980a509720cd442e801d1a1104ae2ca859706ae09b439188510e5a04ac6fc872b1be91cb67548e710e570dfc19a8d068e473c040958e1084db37ec75e812b8076194c25c826d02551c7e34895268e37154438a88510aba362238cce0b1db6075c71f47158e1e12e4388cf0110a23b52387cdff10a23842386c27b00051c2e05994888e13390c70881d71dcd1c1e2c9858904ae096424740fd816603462f685eb0bd2165c2ec9489115214e44e881eb01fa0342381c0ef16a91bde36d8617029a0bcc07d46f3805e419a196c0072331080e101856085f30cb417c80fa8db70cbc2c280fa8da3512427983da8d632b4c2908bf88d0f03bc5db404b8086012c0d846718dc226fc25f4651918a03da31ec8c526e24ad44e78739076115ee5f78bfd146630221a4c2170691157e42186da8a8318a4343452f9076157a28ec2310a5d0e9617283a481d3044c0744419845e106214dc36b0535134e3858670896b14743ef43e584620f9215dc217057511e610d8793070d0d6631e8358880f184426943bb8af62ea21b4c2e508f10d4e5f8801d1a990d26b0a82ba835b17ac2f481ad07763b62160c59d09c50aee055806b00550a6e00e835d17950a066dc8dbb0be906b67898f110be903ce3f782c8818f0dac1b08d0c813f00741b58369166d00be661802f05120b02017c09f19860a2c83980c720e200bc83a874b01970acc2b0402f813e41dc0639071100a330c145829b057641cc328802f0e921dd43bb86bb050221240d691e4805f027c83b80c720e22014661828b20e60a6c15d86cb0ca231b4172802f01963f540798281096a1bcc0d6ca0513f25b145118f4304a24152079c1350e0d032e1459073200241541288f4301660454065936b11f6279438640cb81660da41588b02805f027c063907105360aec0528cc3051641cc63687590eae0a0483c802f095612e455b906d1faa032c4ab895911fa244c0d68549107214fc7c281131e8613ac1a9805b293e03ca0d6c45f090257b47a140cb80a62adc7ea86cb01662674a7a905520d6094444e835318f64f8c2208c7504aa1ac2017ccc3013e0a2c14d82bb018e41c48398759050200bc36590770ca202cc63682e5080e032a017d073005e00ec7a1906d0276094424090550a8e19dc28095bd1fa9032e05280ca818f330c145829b0576027c8398c6d05ca031c0d687490dee0d2483a85410e050d26052834912ae247c1299055053253e43684703814a1c0c836803b0197032c0898707022e) (ReplayFast.packedGroup 6 0x2cc0ff908722ca43747db86550f4612ac8fa940883ff09741be86b505363a1404f41e583b20d44147828b03021ad407886bb05b631941fe92450c5618cc3cb88790c0e05e40c882ec83b302cc0ff8d6506a202cc0ff828f01e207940c081d9108e1ad400e816707122e5c350948318ca0a6c3808787220907fe145818103ca0d4407881d902b221e42fb95d9051e055405986b5071a1a4c37e86a1018e07fc00e83050f5616ac28d896c83ff02cc35a80f10d42031c68687e505661ad45f188eb11ed05060ff81c1028107fe1208b9083b30d4405981d91a6228040e088b703ca0a2c0c082311aca35a4107827110f23d940ff883d0952105c15c8d551a8e276c112829c84e3076445b8a010d6a0e3430386091aba1b5456480c304b70afc002420f81661e1c45b41ff81661acc45b41e5851202cc161820f0bce17b41a888670cbe0a3c0c080f10462220c0ff825b07420e1c90c88a70f7e1dc40f2817908f6477a12dc20f051e0d440ff81c901e206043508867110609f443b828b0be2052c92384e701661ad49fd8b9b0dc61ce42b4838923be359412982b104ba031c138854509160b8c22a91e083ff219c0c0888304fa17c432f828b016603c41188ab52c121efc30d838703fe2e6cb3791de841f0d4414782eb10ce0604441827d10ee197c14580f104620acc8ef82b104ba083c12d921905420e845de854484b7184c32f823104b61ce427c83790be9096e9838c270aa21f6a107c20f05ee184c118825b091657d48fa8b3b260e0a8217bc6130b42167c2c9845126224862176c55308f60acc360416f82de1b3a147c35105da060435a828f151231b417b838902ce00740c080f1172a1a8416e87950ee24862182c01d17f90bde059828f0516060417695d91aba02cc6b2828f0d6a18940598deb16e50bb614781810d6a2a24175c0b305850a3e05980f10cbe0a3c3c995f10fb64a0c0ee42cf85725222147c1810d6a02cc147865705870acc45b428f8166060407886b5051e57c432b82c310ce220c15980b323be0ac412e830b11265222161c65f030203c49cf91b31632267a147c18101e202cc35086e8843f09748f3419399a2050a0c0c21f03021e4c18a4181830202ccaab80b305060ac410f828f117a064cb379488851f0604175828f0c661e14360428f81660ac410f80f1248a37aca44421f81660a0c0c0821f10da1e140ee828f0d6a00bc078825306c60d4a147c0b30f0a0a3c1298362851f02cc0c0878511c2087c35a828310da31b40aa82f7061221c417582c3031a0a3cb6085b92a8e120c44d899b06e60f1a161c0b3043e21b414186b506be12cc4cd421f81660604aab420f8b7a16d40bc41818f0a06020c9c14f01e2064c1078191068106060c080b30dd206340ee418181660eac0c0881b1046207414180b310e2218c37482cf0d7e1aac07886150b4a0bb40a6924518ca0d04161821f00da07aa10fc3550392116410f809103710bb616786150b4a1afc355823103ba4e3c0db942d08ba02441768151039200aa176c6b50bea2cec27b841b0609060640d881d050602cc45781810756231407886b5071a00a462083cb05da0fcc4cd43558c3a1172176c6b505da00bc17483f306aa0f2c84a4181903a1ad41418c6d104602cc07886fd030221c41d542cf8d6a03c428141938d6a31b407882ce8303064c0c681808747151c59d8548813f027c5f3836d16550b3e10786e7059d0dce00e86b51aca34342108cb507a6156a14dc29b17ce0d845e04363832250841ab403b8076194c25c922c85ef1b5c17b40ff8d6a007407f8d6485ef0bdc7524353818e520a175c2eb0cbe0c9c33080b30d6e555c43896c10f0a198c315835302aa02cc14742eb864e02cc0c88785284218ac078825d04a60d5c92281b0851f22bc35a828f17c62ff460387ab05d50d7e05983f086a71ad407882dd18d90c9e05981dc864302cc45442e385c6435485a907f1fda33cc8ac431d8d62007418c42ed86060bb4379431b8f9e1efc334838685d72f2435a8e1f14563734210428f8d6a007447b8d65011e343202bc53100ae2f8a121c5bf0c3d015e02b81dd8562522202bc28f00ae07740ce818d05d616fc45792770636094c121431b86fa09740db42eb851e00743a48a5300ae35a41ee801d0f8e0c6a02bc015003a35a43a48a53051e22bc02b8a7b05d60f7418dcce11a620c6c4484057803a015a18dc7251969015e02b8b7285ff0ac458042f58bb617bc5ba828b10f10bae07883a683bb077437e42df897e2494257428f8e9222da126c24d0e9a4c6a140c5b7146a574c524804684db1e441f286690fb5076e4308844815f2c0405782bc835b00d43ec417b865603ea0aec09d04bd055e0ed94c0825704ac0ab8e33060e39220abc2f105de38b20a1c61302b202b2095cea71ca20bd471a40fd80c600aa042c4a70591001665c80b31601000e2a8800316ce0a142f685970b12164c2ca85e1005a15444c58287000617a42ec84e71b12021407e8549000a07ac41c81df115103f62a885e90bb2139c6c480850bd616542c487770f121e1c452882d01fa04ac5c08d5c82573c8425c8f0281fb16242ca882d0aa237ec7098e0910123672042c3211c0a382c2588e06806323dc5fe4003850e15442ab8031010a04ac0188551005a262c2f585e90bb2050c0ae831d1102)) (q (ReplayFast.packedGroup 6 0x42347df806100b601f47b780b3005204541588253217e0a94566407d84ba016e014807d22ee461c8468fbf01463dbc08a805b08ca5812051c251005242348c38fbf007242fca738949127a48da03ec029211a461c3278fbf0072028c158913f03b23dbc08a805b14ae069c81e820d00fa117c1078ca523210836014908d1f7e00e410688f911f6239449e813f2b460b949238e7e834f00e418081a7148a568a107c029227e33ec135894283cb117c65241d9805244fc846848104a242fc84883011cfe0466652903c80c300a47fc8fbf014645fc08c81d91ede01840eec251217d07660148ff922fe3efc08c80a303b2461c014917f00523fe403081ae83b3193c33a875308ce223a003c029000d06be12990be80c30184152958082f7197c23c414187e245b2084c029028103c61649488812f00a436d406d80520bcc0bd403b812e00a6141806d005206bc0ec402985620a2c059806d005200ec41382b3133e015caec830b0052209c036805707121ad407886a11aca34345f18109084100ee15886c703ba06bc0f2828b016600a407886a12be20acc01480f10d4201b435a83891a1a35941b0803b12ea15820eec1af01660b0c03641af816607720c0c46521f101b61588005050601b41448029030e02cc145948906160d444238181022e049409083c91f1a3ce40d78923140906be036828b00523e3432a827d1eae1b2c95f86f1095609143a48ab70a9211fc7c7874b1f1506060c6828b00da00a40c3827d1e623e847e781270d9619547e58a27128a23d495f86f109561d248f8854880db0a2412b806d00523edc35a80f11f360c0c18082e91fa23e546508fac82cf47ec32b40fd808602ac07e406d80da02cc158825700521ad4078818105c2195c363820f0cd632942b684752912059c0d7878f0fb5083e12b86b50052060405982b12912059c159806d04fa02fc14580f1071a0d441078877000a049404e953f207e427c11290f683030ac4363806d01e257c40368aad0562095c078819903da07ac2a9837d23f6585401486b506a2001443b8867024a13eca59406d851602cc158825700521ad407883510302175c54486bb06160114922814d07fa1b9c0f58797291205f40d7860700d9089684b87a2843f166434483ae83bb059c0ee4213a09e41443a5904c83eb18cc31583cd0b5107ce047810a83bf10ac27441958f260654af841bd8c3e0ec20c9c2131a3d061e7cd81211e91015e02b85608303177c6de416782ce00a46f596be82cf06040b38350830300a441392a3043d059e07887c51522059c0a5817d008a02cc0c0942d2c1106062df88c282cf21dc433828910ea00a412180f104620ec40b384a109ce329402996532bea39f20b3c8770f8a219c0788ad110ea00a4121823107621ad44ff816704b21af412e88190326117429f8473030e0604149855f129a3aac1748ebe8327184425281df0be9061e01489ff048611740c0827d0c7d06062df85e90bc616940c686fc82cf00a443b87c50b7e219c12180f104620ec493b882d2d5a168c2ca859b0bea129405986fd07e607cc15888c88283172400340b981723ddc8cd8465233d02e605c8f7508ce467205cc463017103fe3df87cf070d01ae0358ec681d705bc2dc861c811f1844357403b81d61ad2018c3190ac100be44c958480530d44078838d115e105401d802f118a00a45f1402f82ce00ec0a084151aca21c443686b501e20e34457818d01fe34340c38029011e231c6ae80312d8216e46328423082a050401d86b5115e023c6ae855108420b1c1c680f10052231c2b087e5005e18540c082b1182a0f4c0c98d4706221a641129121088e338a0c9c03b082a05045808551071a03c44578029118e158430a828910e221b466882bd0a4e030c0c98ce31f4d061e01d841517c503fe01d841517c600ec20a8d65005e03c41c688af0052231c04085611aba061c07f402f8076050420a88630d6a0e34457802f1aca031c1b68b7305620acc58088e10ac202049a3871d17c623dc21092a50382274c5648a17024a1d940c3d3f904fd00be01d8283082a21b40c086b501e20e3445788c500522f3c0ee80f309b63434163802e8077059c01d88c503e900ee35a803b06d61be201dc4150076029621083c1182900ee0de88c7082a059c0a08abb118a0074144828304fa21bc43688470d6a03c41c688af081a264c4ca899712de25fc4b489e30076301c28d83dd14ca29842108c15070a0cfc3f291d91c3e08e411d826504c6485c2be8187267a15ec5f780370c961e7c0aa8c65013a0034187803300723caa01dc8470d6a03c404083ef1f6245344cd8a7f21a60294365803b029a05f40299146837b07d40b3c2b1051d05060a0801d02ce2e520a0c41510da060435a838d115e05040de88c504e203cc123829d179d091e0de88c5115e091a0dec415115e06f214ecbeb13322f020fac01d082a21b40c086b5071a22bc2108c0b078a07d460380f307ba0d74364898083eb0074605842103ea1ad2147c415291100c64368573006109c620a88a88483231c1fb40c9932232d40648d30844b1a642d785c6832703c4668819308e20af40618fa883ff154494641e58dfa0a2413e8253071a03c435a81810166076414781e506fa07fc107c01d005235949a6842107ba031c57741ff851606040ec828f03ca) (q (ReplayFast.packedGroup 6 0x22bc2b0801509ea02ac0708d0d1aca1f946ae8be30bfa10c434c963f1a8d038600e8ad3180e2fe4b208c15162e2fba055c10507aa4f72053c0b3002a00a4304859d01661f1c470887f107e17ac10580d900b6063418f861501a613d424d80890496097ca0b84092461028e014859d016621ec2d4883f107620f4470807d046212741f680f280fb00a4059859d008e035ca44407b80521674023806b81ae1b1a02ec83f0bca05f492f85b909a6063c34683cc8083006c02e40278052052c2ab859d008e034c06b80b3004e20ec59d80410615017622785ca8083006c070402780521824059859d008e035c069814b0d8e017401385570c2a1504159802902920534013801b017e015c2b088e110fe21ec41885ef0f22172ca2480e7089e0ef41f9804100ea094412e81df0b3e1f843fc873f0936142c2a586870a2a323c2168129122a28244458c0a808300a4470887b00860f5c02040438052000443d856100ae097c02182490a961a1c39f9133191e1d2c85182fb22c10176014859d008e035c3638029029a0ea40a580270aae18542a081490036167402380d901a6035c05986090b965124227825507e6127c1f681df049209441f583b123ce0a0425d405ba90205da02ccbd9174e2f745e88b5f0411010e10b8249093501068ef82530d020d5a00bc3c7003a343460a83d30841002605980290012463c1f48017008245b444e82b10eea23843a183f328420fdca44819926ce4ebc2df92fd143e0944048825d04ae12f40a681de808300a4200913e802f0bfc0598016807b1ddcb3e40178052005c01e8f6e802f00a400b81211f7d00f6014803d1ff2005c004918f008204cc12b8046808300a400b8fbf024a45fa01ec029002e045c7df4017805200248c780170eea0fa200bc029002e42fc01e8f6f00b245fc08f8ff904ba461c33b8285211a193c15880631d8e44fc0518f07128a27840209177008614a42b040438052461c8bf811f1ff2010c158869f0a1246441489345270e1ccc67340418c9e118402085270d39016601482850012463c13b90e7056201647fc8029211a59dc4aa913f127639fc1808223207a45dc2408ca480b3018c280844e807b00a4142908d0012463c1588127023645fc7fc877712a100ce22f8546802f00a4004918f04a23dbc00b8777049e00cc08d8ff8806700a4345812f0ef2011a00bc02904a21d6c7b74009801209ec01490e70052005c7b780090562093c85f82990066046c0908ff91f7e02ac633403381660ac4566401784ae002600480290cf219d40194009805200f47df8017211a01648c38253217e44fc0048949127a53541118e7f060245dc534903c801300a489f805b007a011c05a8fbf00123dbc15894f306620cd488c89f1029a04840d4864880b300a4059805b007a011c05a8fbf00123dbc00b908d05623b6c76e864f148e24ec4a2896313c20174551869f0ea2117c232919322ee55f42668059082600a47b782b103c6522409091e7163d016601480b505624064ac48059217e536c98082a30662050202ec02900123dbc8468a471286240405980290d2600f40238fbf00123dbc00b805b0e3a0fa43c4805d217e048436680618d32158202ec02907d21ff4b5e878911c220ec05a82b11db6562403d8bc70a1251b48c8886b09f500f601480091ede005c02d908d0e3a0ac476d80b300c2111449d894521ce278428290bf04a61aa403591870c9e19d4159913f007a464c02e869f0ffa14248c896bd11c221ac4308bc709f651b202ec02905621194b3f9176807b00a45d18ca6801300a402d825d230e19d401e913f014642343e480091012464a01ec02900fa00a438e8ba323260026014908d0c9e016c89f80a30166018c00b82b1044224ec4a0896312c2248412890bf0a0a038c873916d016a111480c846d03ce3efc01e8039001240f201ec029016a018c1588edb1dba01140b8813f029a446419a96352322104c43596bd103e205c0f9400982aa06940e881610d0e04fc00483292b620cc44f84033835e461a00bc017005203d200bc0290066423402e903d007a016c00b8f6f227e028c031917f0e3a0ac48c391d10c9e19d4ad180fb12822514197892113c21a7422f846122ee01243358443269205c42ac819f027e058a019c029211a017481e803d0462016c00b8f6f227e028c8bf871d0562011c02180fd027e00cc8c391d10c9e19d4ad180fb12822514197892113c21a7422f8461268a45dc0cf866b088615640b14033814e24ec019405d805201748c380f5802e09747b740a780522ee44b190e704a658c485f405d8052016c00b8f6f227e028c8bf908d0d26193c33a8753014e25144f0869b0d3a142402e9190814f00a4110908c814700a4031908d07220c04118903d008a05340b880fd008d0176014845f08c232948bb4033805244fc8468223246e49048bb91871cfe0c042438118802f00a48bf908d0066028c12990bf227e25ac32d865922ee464400b924105ca0e4418092492079005e014805d211a00cc00b8942814700a48bf871d230e4744327945680c300a45238223230e27b48bb405b8052016c7fc80611ede111487383e712ae247ca7381dc80fb09748c340618052016c7fc908d0052111487380a7053e0f9c4ab89592436244c5239187044645dc4f6917f09da03d202dc0291ff2) (ReplayFast.packedGroup 6 0x37543d4800d058a051a18fc0b31a8e353c0e9867082b702cc01d8d5d115e0c241268be30ac2353c30c8d47063220ec38e874d114a167c18f93a90ce21e6c0aa815b05ea2dcca5a876e863f02cc01d8be303aa001a16fc92703ae0b7a126c0b30076353c18e8be30c0215846b28d470d3216bc30c8d55092e112418f8d5d0e62093218fc0b300762f8c18483191076001c45783b50cc90c76059803b1a8e0c2418c8d4f0ac2001c4578be30cca02cc5f186c31aba17ec6cb86e516e6056c33880c305fd0c660598056862b08c431e8308861f0a048e5806a861302cc0844301a3fe011a0d5c1ab0b4d0be60bc815681c70024071874b03bd07d617c8300810b0fb40424029805207d2038c02900e10c160148c90840b00a4102430180522ec217cc02917450bde014832c85e700a42ba42ed80520f62095c02902550bae01486f685c700a4a9442e18052194216dc0290c890b66014865c85af00a42a542d580521832169c0290b5104f6014813c858700a419242bf805218d215dc02907490ae60148374854700a45c5400180520002150c0291635068601481a0853f00a41fc423f805208fa14ec02915ed03de01480f6852700a496842918052259a147c02915850a2e01484ac851300a444f4283805219ea140c02905e509fe01487b284fb00a4a52427780524742139c029201909c6014897682af00a40ab426b8052525a132c02919c9098e014912a84ab00a4647424b805231ba123c029293909160148382848300a49f342398052405a112c02920ad088e0149182843700a443e4217805245aa107c02911010836014887a841700a443f420980523fd20fec0291dbd07ce014918083bf00a48cb41dd80523fea0ecc0292281074601490c0835f00a477041a98052423a023c029008d069e0148ea6834b00a488a419580523b5a0bfc02922d105de014903882c700a47684161805245f20a9c029231505160149142828300a485d413380523eea097c029211104960148f6a823f00a4859411b805244ea08cc0291fad045e01490e2820f00a47f540fd805244e207ac0292309038e014918c81c300a48a240d180524662055c02922e1029e01483cd072e4a6a051c1fd0ac1020613f8d6480fb4cac12f405b893e501a005c0290082002c2ce804701ae02cc02d407ba892085c15d83da80b75224185818d289207c400a80fd0361010e014805b0b3a4b44020800b008e036406980d705f2086c02186c680d700a42c2405b8052016c020800b0b3a011c05982b300d601f447080d301ae1f1c40b938f046206c427a810704a20654985406b80521674005804701ae02cc035808100f6055c34380ef04e50206014806b0b3a010402380d70166086c0a280d907b501ae014859d00b6002c035804680f7016c15980b329d101ae159886101b202cc3048231083a2a3c470405d81ae1c2a02dc0290b3a082c020804701b2034c06b80b304620c2c021c43903d90106014859d008e035c0599489005202cc02080f70b3a0fcc02d805d0c1221fc41f806b04a60d1c128804280d700a400580b3008203dc2ce83f30462011c02d805d0ac2015c43d820b0c1221fc0d8808904ba13d493b8153021e09b4aae8213182a00a4b38830700d50176014823102fd016e01486090b3a010443f883f10f603dc02380d901a6035c059805b08521d1c1fb87430c4e18dc3bb84ff0346159445e938680b702cc60a80290166010407b859d008e016c268800b01b2035c255884700f6020414f829900ba00a402380a7014601ac1a48fd88147269405140a7a1920d2480540a3a57e281490d8b7e810300a426880f70b3a12ac42380812362429c8e1919720a219fc35240818166017203dc02901ee002c2ce80b30956211c2b7807b21fe407483090fb00ae0b4c3a4894511ea1bd203dc0290ade167402384d101ee002c05984ab108e0174832901f21e643f416986530d8a1c1202dc0290b3a010407b800b008e035c05984ab00b60c74065406ba14e416414c906480b702cc423805b00bb0acc02b405b805243dc8c2909f2372017482440418052002c2ce804701ae01ac03d805b10760fbc194841f1bca071c59d804080b700a403d805b0016167402380d70166238446d948880d700a42ce804700d600a4118800b0b3a011c06c80d301ae10e404080b3151e5222040c05b001602cc4708029016620ec1f7810f0b5257c40ab405b8052002c2ce804701ae02cc30487750482016c07d858510c2055c8fd81c7274e010202dc00b065200a405995c30b3a0fcca7287850eea002c023821b05aa0d1c1a584f50db621843e8955905ae0344583805a80df1dd463d405d988e0b4a02dc45b0b4a01bc34840598eea58da013c029004e41fc17e9088804f00a418385ce801700a42ce8047004e016c0058029046213d406c817d0f8a01742d4400b856600a4304805b0b3a02cc03d8047004e043c06c817d24be16e4269823109ea034c21c80d70112028c1c4800b107602042d483dd08421efc16c400b8052007411880b30ac223841d6887f10f6002c00080b7248e58741c78058814700a4304859d027a02cc0878559095610845f1854b072a20ec04085a91a1a491c1639113167241a202dc2b3005201ec01381550b3a011c06c80d70166028c3cd805b0fa61f1c3e887c1063e063405380f7269a)))) (q (q (ReplayFast.packedGroup 6 0x10415881471602003458b821b0622017c5188a170eca1c743b386e50b5e02ecb018445026e0184052850b1f921b642239583014502960dd8549074618b47048423024211ba030c0b3056602bc4629603026e001c0068561028e35940dd8b01162e086c18886991076010402f8a31142e1d9c37280170eca1c7422281050bbe071c0f181e702e222b48cf858f291254fc02981b480bf02cc0068561028e06ec5808b17043634343f285af0d323bcc90b880b16e6031c3cd810f02da08c427982290c2d010605982b3015e23145e380071aca06ec2b08699001a010404c821b08921c741f7819903e2039cac840418166001c02083ef033203146098b00808302cc0038147056602bc4628bc7037635942b0800d008207e2025c50103e10106059871d039e2c044018a1112ba2c5c10d83ef045e066462e82370e3a07c436880e70a02024402582ad05520dec11f4007816602bc46282b3001a07e40dd801d018201842b08bfd0d32001c02083dd03322f1c02f8b33039e2b4c29480a5182a2c5c5fc81f10a0231cc8cf405f81660acc05788c5037607e4060801d00c22ff4003804107ba2f1c0cc819f0b82184c0f8818903d901060598561003a00343f2836500822ccc103818515a604b45fc8643126a0af2020c0b306620074a24805f182a02cc2b086990b5e003401b8a31142e005400e891117f256bc3684007816603040dd82b30ac21a6400e806117fa16bc057800d107607e41de83ef113a0f7460a87e5006e001c5158a3101de1a8c4d98a1712222fe40548b33073e0af43048c23093e0b4c2ce82292b5e01049c2920109cd02a60598e9b126a308c15e40618166038403081bb018216bc159800d014a03f41f780a907b903f605980c100c20384052821718e60f741b280fc81c302cc065806101820acc006883b03f206ec1c780ef0fa60b4c15e85230166488400e8b3306de005441d83b90dca1f4c2d78c2d0ece1bb450d85810fca26d423483dd08460fbc2bb817307c5018606082b300c206ea057c0b30566003441d81f903760d3c05786c30c0e0ed411d810f057e090400e80c1071e0bb407082b8848302cc0068d0d0ac235941638699225d02be05982b3108e09040578d650562093417080a2849b02cc188800d095609ac2a487312349090641d834f056600340dd87fd0482007412686990326147c1b280f704d645545fa424d816600743fe823b0376003407b826b23560af42128bfc84830acc3fe823b001a20ec0dd85610d320b6c059826b0e6246aa11dc83b048255ba070c2c70325007e1b280e0800f007c1c78006843702cc35c8be083f302cc21041c38a5254f2081c0b31829030615886f901820b2c61640c1816602bc06083930841030665c80b30df200745e480070fd606ec2108207077e2ccc2df818d018215842948bad02c6069c0818546834f03d40ca889d062e0a8c4f3844504ee097411f41038166007437c8015018206342df87eb0a9207540e1808f020a040c2ab8de5034e00ac28d95af01dd07563f5889d05b20c320e1c0b3002a16fc9ee8db3038e07240e1936082c706342df87eb02c605fc2a3830d011e03542f98c3283a71c9c0f940af803a301c059801d03761fac60488c526e2108405782b115a6081c59985bf031a03046cb856101de14a41c780f505b20c342a341cf993a14ba0e6d66d09e5066e22c8089033506ee05982b4836f0e4c9498712835702cc28341898bda00ba0adc27f036d051e0598cb4821302cc3418be8818b02cc1fd40c3a25e0bc482640c18462030446587eb084e20b2060c0b30b7e0b3a057c007001a0e3c2a780fa814702cc15e40998166028a02fc0b30f1a1a1a01dc0b303f10036059803b133e22dc45780f70019015e10a8219001500ee0598109016600341708056801b00ec059800d00ae017c6b285bb062a02cc006805f1aca0c2402b937117c622bc11880070842309c1ca8ce10bf61f1c1e1405f81662f8c6a7860115361584057879b0ffa0c2402b883b001a117c00388af03a6075404c834f1a1a1f94210839519c20ed447b85ab196a005c2b189cd0d4625bc51580c116e6130c0c28111102206ac1a1823b0d2a1d743ab82cd00be5052060c9bd00190266059800717c607346a78561153a003462488a9061616f404c93971a1a062465a83df268606ec6aa40af81661ba40598be30ac2353c54e800703aa07343fe830900ae20ec457821b0c0e23dc2a685f70bb2083437282f5001a0d3c2108017018a16f40c689c1018202bc0618d54818b02cc68687e516e6522426181851b0e355428c849722c613041c08f3f1371030e0598497153a015c41d88af043617dc10686e517c61ff442580c3098226e44e184370e3a50bc0768cb481834ba43f887f507150036059803b06120c644578a9d049a0034147860705c610dc39d838a801b02cc2b0803b063a35946a386991a9e18641848319107622bc1358731001a1b9410682b10a92510c8d0400d8166056c01d87311aba22bc184826b049a353c18e8be30c0215846b28d470d32186454e8319000e0b7c2c18581089a112c18f81d7039e03140608e270932003421b91ac801b02cc6b28d470b5e4aec4eb85610d322a7c54d8a9d000e22bc39c873b001a1e6c8ef849b25c2469c67082e70b9a11e4892400d841a55941c591a90f16) (q (ReplayFast.packedGroup 6 0x745fc41ef8a6e06ea095c83b041d000e0018553025507b63be811081ab03540884119874204620f4c18d03a9078e0b481b083bb005c04180c680e3123403881ba83ab172c2a141d388ca06ea0a0c5bf028216920e8c28709c5073e13c8046816702bc01884f30165073622881ba82bb1a4c34c815d03750676b3781ba815f067405740b3806247b40c4406f816601ba0e4c0b316c902060598080819302cc064409f8166027a0e0c0b3053506be05983ba835302cc34341a78166303a0d0c0b32d79067e05982d6833b02cc191419381661a9a018c0b3006106260598310830b02cc1d94173816622aa0b8c0b31c0505b6059827c82c702cca10415b81665ae20a0c0b32cc504de05995d4810702cc041412d81662f82090c0b311c5047e0598be2823302cc46e41118166237a087c0b311c1041e05983f2820302cc5d440fd81663122078c271237903be0b5860502de13d459440e18fa60832067c5bb0cf900b62a8802d1315031e059819c818302cc6b440af8166353a052c13b01e9026624681ba80f7176c2f7820a808302740dd402f893e4e640dd401f81660f72003c2b3000d005e0598716802b1cdcb5140078166001c2e480b3000e005406087fd11c657fc0598007002a03043fe81ab11c6003400f801d0326018200ac147000e04242b0802f014a005402086e50dde028c00b83ef1c563174127807a802f02cc2b08007001a042400a804105620c4458086ef0146029404c87eb021e00bc0fc8d0d002e0b1c385818d02c616fc0d38547093e07545f2954b015e1a4c3f58163182e188444e95f1052102be05981f9002a043c68682c7002e1584003800d05620c4458080a501321fac01781bb019e089c5b9821b031a058c2df81a703aa0a4463295f102b5010605980a5021e00bc003810903f206ec17f80b3001220d42b0800d0a522f8c4f382870c06070442d8a41142e1d8c38e8e2b03420a7c686801706064a1200ac0b3014a00bc0fc8007001a042441a856103760ac4580831101321fac0578009002a2f8c301885b147229044e18a1716b61d8c3b3821b0e3a1a4c0208e2b0b1a168499c84570f9620ac1cd87bd01aa12dcabe81a6815f001c08485610dde028c11486e50562029401787fd0fd602bc03d889d00021c2c12e8c1680f707bc0e48745008e0a8406c807a815f02cc00381090ac21bbc05182290dd60ac417280a5005e07e40dd8e2b1a1a005c0578041093e4f74223954b018e033c0708221128225f41bb8107054a047a070c119054a0892067c0b3066d031e0d781fd03b207740d4824b03a20a0c110833d06760e144a0898312fa161c2d88376815f02cc18885610436151c0e940a58166001c2e44041a4fa1442017c0b300820404a4480b3001a001c08481f9008204045808561062202a400a80990fd600bc0c685bf00be0564052934701aa15240d340a981661722052c0b317c60704301810f02b24d1c06a8d0d002e079c94284d90f5e357204cc0b30ac2238c04081ab00c30974176405f831a16fc64d81cc805f02cc020850129b204045808311001a001c30981bb022e03d40ca88e3113a05fc00b82950332050401782510b7e049403b8b72808302cc07381f9000e003408485610376026410d8727096a27144b28be30b924b8c3cd82b11602151c58b822701ea07cc6b28693113203c2003c0b303760acc05788c5000e15846b28041028e01844d689b3138628c405280e700be12d4080821a814b02cc00380af118a35940dd82b30ac21a640208d0d001a01844d98a311de62dcc6d980b3015e23140038d65008234343f282b3001a06ec2d785610d3201844d98a3110161e6c7798b73242e031c087816d046206344d88a15028e17c40e381c9052600ac372808903e217fc0678561001a026410d87270ebd01860598007028e06ec05788c51aca16bc15985610d3200341588b0106222c5c10d8061014a086405d80a9038e07243a2850f0a26538c5f2844709ea11a4211862c815320ec0f7889d12f2538a052c0b300c2001c159800d0ac2051c05788c51aca06ec1588b01162e086c18880410d3220ec30980a501521b9420589790a92538c28885db0bd216342d0845908ae083ca3191df21ea431c14b9002815302cc0308007056600342b080af118a35940dd82b10622010468687e50b5e1a6437683671b662dca052c0b300c2001c159800d0ac2051c05788c51aca06ec1588b01162e086c18880411a1a1f942d786990be2071c0e480a50dca21a43768367018e08c45b9810f02da00ac22c850d0b3a1522052c5f10bbe06ec2d78699001a0a4c3cd880b1462285c3b2871d0a1e538c5f280570016217c01540618166001c159856105620c4402081f9002e02bc4628d6503761a64006883b00be28c450b87650ece1c743728061014a071c0f38293115a28ec3fa920d23be091489040a580c220ec15982b1014a15241d1800300150296059806103f20acc05788c5000e15846b281bb0d32010415881471602003458b821b0622017c5188a170eca1c743b386e514561a8c514896f014a094c12c82a30016011c5128933083e2f8c1ca810e814b02cc0a380171a1a23146b285610d3220ec78290f5233e2cec14c889b03d2028c08890c716e60c5c5f1839f0b7223da030c0b310760acc05788c5000e15846b281bb0d32) (ReplayFast.packedGroup 6 0x5ce3c881da82df1674139400385ca000a0b2c007034d057e2ce86d88287117c21e414188be110a09bc45f087d04c624881ba825712240dd40fd8a5606ea07cc47f037503b624081ba81c310bc0dd40c9886606ea063c539037502ce23881ba815f1ab40dd40ab88ee06ea052c47d037502762da81ba812711540dd408388a606ea03ec5bb037501e61188386808718e41ac40318c2613c2012c057080d00761228f88800f007400380fd000e1b1c02180250322003404196af002d00960038320802b1d2409040078086066401881f30462009403c80150fee001c1f7951508a2320c0b987390e1622342de809d0aaa08fc1eb946480f30acc0cf82b1000a00742b080c10e4a009400681f901924f2c5278a1700f201f40dd818916be4fa43b180170d261b943e385fb052607aa03ec04305620664b37870a80f3003400e80c10ac2009402181f92796293c50b929701920ac43928231006207cc0738105055a08dc03c870b0306024c2794079800a0034021801d037606245af93e9002e1a4c3e380f30c1e08a403e4025815a0074021803103e60acc03c80950182005c08485610e4a46fc5278a171066003452580250ba6200c05181bb056e0d142da842f0ed2317a04ac1212bfd01e600e82b30ac200c40f9800d0c2a010c3f780790a2a02a404a80c10222032439282d90156077c27e8141014a1c2a04ac7ef0332001c1f784510b764ba42958533293208fca19934680f302a402187ef003a0acc118803103e60664158807908a216ec97496950aae065404a80b280f3003400e80070312044407a402592ca00745098109001a005c054802480630acc02184eb0562007401880c704061d0c002856101c2058c08780af01da003406280c1033e01e43e382c914222d0a070c005001a46ec2a393f90189031e05782b1000a010c41d80e1069e07dc06340e18ac2010c3fb80af0562001400684eb118a005c58b81bb01c204340cc83ef1df2188c2f6810b13d216f406240e18562001402180c50d8e064455840af85621b1c15884eb008618540cc85610e4e02a405787f72bfe001c1f78ef90242188c0f885ed0b763064085403b807603f2057c00d0e8604440ef40818d7e06ea021c0cb064e1bf4120801f0086005c3f2800d0e920074060810f1a1e1c945268a4f13c6285c07080af037608bc04085af260a202c37282af0f360832057c01d0dfa03840518601001a007c0608d0f149e285c52586a30086005c3928749064e06342de809d033e27041689265015e284c0aa87650b5655ec95d40e1801a007c37e801d0182343c52689e314961a8c021801701c226f444291d30f3633445098855145a042438584230c81038600f801d0182010c00b83e103762d7c0564043801a007c37e801d025603046878a4b0d46038402180f9003a028c0dd819f0262284c37084cb0bf104c600e8517110a080405640f9803a028c0dd8d7701f252c41148a1302be03ea07cc00d003a04241b4822901f1010e09580430452067a021c01f0dfa003400e812b0182343c1f08a4b149e4a5c50b80e112ca0ac43a481890e4a1d8c37293e90d26010c02382610556039c09b870a80870074060800d088a010c08481110c06209c3cd80a90d1d04ae37e800701c30ac400292cb018902f611e8300815b0ac4002409b8c121674095408d846642d486a915b2a0a3eca043c32700da021c0d8408b8c261fd42d24087a6ca35dc2da861d042a4d940b791f500aa19bca508d770b6a01b41428087050e083a043d36312164d842ff82150bde17cc41f883d079a0f5c96d80870a7a0772043c27b049e149405e406d810e01b404e8d76804f009c045901505f605da036c087009201b404e930e8117009c817406d810e01240369221013a10fa036c08700da0274b5b406d8462021c024806d011a022c175802a811b0124220862b057603ea036c049004202340be8607027a01b2046c06b01f5021e024825701c2023463a843f0c5619ac043817925fe31b407d40878e1608c4043802b026207d2046c09b0092095c15882b30c0e09ac24081c9011a10d423a8485000a0384a5181e1008e02b40a1943128ea28942f7883f0ac2186c286946923f6059411d886102ae2104131819283c3181c0e48551046209c48fa82750056104c0e381e084eb1efc97f815701f509c63038551052633ac30d841284d7026c12b804908825a5c3698629039d038604d8257009209d4070930f26420a4c2a8860705625a5c3698413008d038612b804901c231d43e8832b291a0cba070c475090a09d404d82572946154421a80e107721f4c41f883b107a08c41e88165093a0f3497b87f9069a1a443ba810e81375adc04d870a82cb1f1428e403f807e0592126d0ef08c2119c7a8424ba1ea43c42318f54848b46dc23291a48387070c00b4241831a59bc003423f8b2e2b0211dc5210a4e3612117c1bb0a46028a0f5c1eb000e16442d1882b021d074e7e28f2f1f9212340e940a582220034052820a8077003401d4109981200740844227801a2a22112c1eb06410036159800c8443044c363421b8b7a06ea10bcf7b0641077600681dc83eb172c19041d9891a06ec79b846708c23cd205cc0b9013104960ec903305e2442a071c1f501c50476092811d0411082e0888000823b047408a813283fb123c0dd41f38436))) (q (ReplayFast.packedGroup 6 0x2a440bc8ad100a617a42f184a1031e16fc01583b1102e07940c581e0801300142ce823105b6083441f8c5703461f143e183b101b251f40f28179019e129c0c580f8800b0acc0b28057001606a401280050042167400482db01ee210432b806703ca0162033c00900ae0b6c41e8025000a167406480e100b31114629400982ca158402b8017001606a4012879b000a098401085150c12167425588af10c21114056809d021e019c07e80090156016438e80b7077a036c1b5812d0e4e040206dc80d145225740f980db020502de456858f0b4602dc0dc80c4816f0014304859d01da02ec273405982ca22bc2b080170eca095450a805923fe278c18981c1101902ae0b2815b0352039412a81bf0dba07fc2494009801202ac83982e7210102ae00482fb05de442204ec165001606a4010815681273dec207405780ae2344049405782ca00943e1802107521f1400581a900ae090c17c409382ca0094170800b03520014010844502ae02b403380fd04061d0c12a40678c12167401981e527a5014602080c48087086c2dc8140804b05940d480210502002e13d80058b3a08c400580050052026c169820d107e08b405682b3024a043a002c59d0c12002c00280250cda08ac0a080ad050a0acc273849f0065009601285b9064d0096005859d004a026c169820d286a20fc33782b304b21474087402582ca001419381a900160acc12b825902ca1f1400b85610d3206e40c681910c160d7c0e0914a800b002c2ce800503de00940708043050a05da021c1dd021e056c062809d01c250d4430800b0c12069c2a8859d046201040b5805101fe010c250889909ce024c27a4051810602bc0fe402d8136043c1064025805a07bc07e800b0c1216740128051016e19b4055861305121f6c13481ff0f1e04f42d28067037205e209ec14902f902ae00580fd03de02dc336814f05b61674118810f027a002c07e81ef016e19b40a782db021e205c304859d02da020c055414f846220fc41e883b02e606f43ed40b780161674118802901360b4c106810f107e08c41168534804b07bc002800b0462009405b802901360b4c087883f045a049604280c4816f02dc005866d03de1f6c2b080fd0042309c0b281a9002e001c1b5812502061c9c0f940b7800a009443081ef01fa167411882e1016e04f61d887432ab102de041881d102e0b8407e800b0157093c3b98690804b002c2ce82db041a20f433680570fb6090c06240218c12167411880ab0042009416d813d107e069c05b800b161e01f40de40b7815600948fd814f05b620fc30482bf00421e4c2ce8231016e03243f7828b01f3020ca4c40c98b3a01ec3ed8247088a0cca05bc021005902ce10d80c4804b0084012802d843603140024025804a002c222859d0c1200b42738025013f02ec005408b8462053c1fa94ba805b02ac010879301c2032433580b301da1f6c40b85530f264bfc11884dd0c12167409e95f103b60c82012c0ab050a0094555802c804b0a1401280ab0cda00840f787930c12167411884c50942128c1c38083046209ec04f810f161e022c10a857107ea3cf204fc81d04ae07f2016c025015619b4430802103de1e4c304859d0462139c2fa80b301f2166c127827b0e42556434240258c1216742f4802d09cd00860558aab02ca054405586090b3a08c40b185eb107e20ec0b9813d2be247ec0a781a9004205dc06b82b3001a158401986fb004a0ec40bd866d002e1a64176904d060e428a010c16502c606a405591fb029e004c01095f1107e20ec0b985e50bd6054400682310cd6050405b87c50636005c04f818915ce15820c4c609046a06220b1c55302c62cec01980ac8313104c00541638f120b6a0a8c0ab0f2614543048589045e058c43081890fb616e411981512a622cec24a8237018a067a11bc1650352027c00b879b001a158434c880d1452270c0f98561089213bc3938102846747ec05541898156162c2c487930cda002c97f8aab0c12104a0b1c22f0f2618242ce82bf02c6091c3368177088a002a0b1c2db0b3a1f6c0c4856502c508be2ce881f0f8a1f0c2df91fb002605040b1c05d02ed02ae0b2859d046200a404d820d239e004c0d480ab045e1e2408780cf05aa0a1415d40ab846200a48e7814f0b3a0b4c2f282dd0aa6083404d8233000a07bc08781630b4a02ac07980c4846718242ce813d19d608c401491cf0026006c16e822f02820b5406b823325ca0312119c7fb022508be010822d05a620fc13c800a82a708e40a9904b060e428210ad47328b2011a107d1f50361080622282850015063e2ed85ef041d024e0c780928377145429481bb023b14840f940b183f204740588dd706fe17d405d8f5283ef04741c98399020206bc710812c83eb1fac310882b022601f20f5d0d906fe442a0ebc0830261047e26781fa800f040c003811e833300e418381d72a21012e0cc83ef00965a8a0f0c0830b49077607094b083b716fc97241d981ae057a0e4c66b0281024e04985a48377073428841b780fa073409841a7813a03842b8411382265ac2086c113158900ce08980328217044c08540c782260432002c0c70009035e06b8004833f14ec0024135826a001209cc139000904ee09d8004832b0f040db41939e6e0262042c23101090626136939e814f1a4c0ec405780ae029a0bbc6090609) (q (ReplayFast.packedGroup 6 0x46c470a90a680631a4c07e852d0ac21a6400b85bf26e90046008810a805b02b42558087005a1a5c0358fc708ca3cc2016d0f303023d5a014c405000d008e01d81d0803717642f484e0803302ec0234013a6c20882001c6fd000602b407680a526c20312001c2b30006005c014803b0ac21a64016801303f64bb43358022802700b404e8003002e158434c8013043216bc00c80290a2a00ec21184cd00fe02b4018809900ea01dc00d805901260722018c0070ac2005c00689ad136226cc5048a15146200c43b280370212007c033809500d2015a016c003002e1584014800d0a2a00ec2118049015e133c21d801b0f3601340168005015a56bc0624031800e0b8c0fc8ea100ad00b600b85610d32003408481ab10a648cc02d401b805a0684113801a8047054c00d4013803200ec011804f0025006e19780fa8007006401d80030046013c102801a80470274023813909a253aa00dc0290006006c01d804f0092011c33384cf021a541c0a181350b6e3d7c67594b70992177c28985a1255e089200dc03b0cd64d4c009c047040a133c0574003803200a400180130aae0acc13c87450c521b7c0fd8141099a5a647af85c3003600041058217004e071c018401b8026006c09d96850225000e0018049005202140564003800600ec01480190116086401581cb08722aa4011408b84b61e2404f82790c520504b4c809b01f5008e056810d006604149ee4003803200a401d802301f6000c04d808b0e9202b4086803304f2133436f8a18813700340b3822680330064056402380c60cba00cc2b30022027401d810d09a2011c05a80230022006406080c480ff0484087807f013500a615980ab014e00ec029809d016e134402380b504de008c00c81e5015a030c002820d013600a408783ed093a03cc2019490818702a414e8113018307a411040b7856602be08680ac8157014c266856b026d029e01d8053013a02b404f84d1008e086413c87450c521b7c0a08551056600cc50c814b2c1200ac27993dc813f04340fd94eb0672081204ec667023d021e7e69009022a3e2a03fc66b039207ec3e9800480f3051c39280c080c71f340e44055816a018c085404d8d324e44026403b864e0154114803b04ae479c1ad81b080ab0acc114803b010e0964021403b8452021c08480fb002e1e9c02a812100760bdc1ce800680770154114808700761f6202ac229046900ee2b6803b01c21584006822901f6021c00b8a3727460484339869904ae030c00040098012139425080788087209c3108110807719bc02a81fb0082010c9b082290cde015402181fb00824e5c043810901f6027400b807f0f4e06c48fa8145073a00ea04ec04101024d8c10782c8810f0014043409988d615e4237408d894e0462045c7890ac102160d880c481070264126824a807f059401f407f82ca070203dc165042101ae0b287a280d305942d6406782ca0612032c1650199016e0b28bfc80b30594599405782ca302a013c0d50241002e7cd8f490246427a004c1650c66189c00280270fba18149d185b70fda1aacaeb82b30ac208c40d48109015a0164a2c80d30016137402b800901c204aa004c16504621fb42db84dd01d214a400440578c62189c308805b0b8a01a406e400984621fb42db84dd0c62189c00480c70b8a015c80183f503ca0194053400b82ca116c22b86890106042c13b8529001501660b28005056615840568109035218cc31380270fba18149d186ab2bae08c461b84e309ca159c21d80e10ada178c251852900ae116c10f810b04ee002e005839d035d015e0b281a90b6e1fb431886270462171426e808b018e03a47f2820905e23f4a013c16500b2138c06c81a900ce189c03f802702ca06a4140805700d5019e0b28633046218c41f680af00b2138c1598561000a06a408480170f4e035c29485c3044501660b282b30ac218cc31880050462016405783ed00ce06a408480170f4e02b429482c322b9019e12c805982ca0acc2b086310c4e001402c81a90212019c12b80ad0a3a075c29480170d321e9c8da40678212158462c8017001a04843d380f123821d648e2405982ca06a403581650352009c029828100af08c40a6817502fa03bc044825e804f18cc124830e804b0e3c08d400982ca185406380e91c4500161598165004a02b400480170352158400286090b3a08c410082c102be4bc425084a3031e19ac013821d00aa09ec127825700ae09a43ed8b0f0e821e3c274827703f207040f582650e9e023202bc2c101c205bc34c852922ae058417e9044804f05942ce80050402057c0c782c1004a02b4004801703521584013826901c205bc34c8529213205841839044804f05940028201058216740af818f0cd6128405681a90ac211e4013852903ca4092013c1650b3a0014100815f031e128411880ff058219ac23c81a902ae491c0bc814903390096002820104b2027c0af40218a520794013400ba00e400c3a5900480130c9c0b285610012002c3e18f5f0352001417086090b3a08c41b885bf004217bc250807b02da0ec40128057004e14a405640578456050414282c0804b01040eb40219ebe18242ce815f09be036427a814103160104133400b82ca06a4002859d046200a4169818f107e07641f680c509b6021411682808013080400480050b3a08c40b782c102be) (ReplayFast.packedGroup 6 0x1c056822103f2001408180c5031a00048f385bf04620edc02081b502aa002400f80450c3a0754001800d020e2314084801d005607cc1ae805f01f50026001800d03f20fbc02b8009003600bca588a4b0afe016a000c005018a000c008800d23ce0104000819701e900160018011001a005c0058057000a1f8c11080c5031a040c014802700420f3c527821b002a1ca450b869303e6008c0078041039a042437281b303fa004c106400b800600440818221018a07e41e0800b07de00b40bf838f083203ea005c221018a002c00080188017005c00f83650206088406281f9078206341038003002208c40068025045256bc8a4811b22be41fc037915b001607cc9d780310dfe3ecc279813f02d206648174025803e0d9401280fa805b012c0164001800201540654031800253aa017c00100d900ae0ca80ca805301240654027955e032a011c5d301950086a0e80ca803b3e0c065401ba796032a00aca0f0195004e00091f48023149c065400f8ec6032a005c7270195002601b80ca800b00c40654003814600060658009000a000c006800b064e003c017930d00021684009400f864e02b4005800f018e0634002800d023a0044009d1e70029003e0028109001200a400180ad03f206ec0fb400b864e003400480410016000605685290052000400184ab0c763f2c8db802313ce1a5c84f806b21ed002e00180ad008214a4110818d0122022400280090052000400a8037007a1fac0fa800b004e4d1c00784e300360c5c009822913ce02a40148003095604cc0978117054601ea009c029000a000c07d85c32be2046c0d2802305d204ba007c003015a00ec010806301f5002e014800316a2018c0ac40098002001405680090016005401b802b11320c9c02082c90442063454792c503ca004a005c003001a002c00091b700523f2c2558023213e00e4327923900d6250c87b922b01420192005c009015a14a40284009801a00a40008003015a12ac0078009001600740198f311f16193c3ac8f8d13ce01ac7ab4033803a049c056401d801a0024008c0ad0052000c1e44009801e002400280ad002a03141538220801f00a40018022801300a4000800500060024007801500fa06dc0eb8058801f00240008003015a003c0e680b30261003e001800d005202b408e83c8801302b4294800d0052000c1e48009000a00ac00780110052014c0a086670069003e002802b015a000c0088053028218bc02681c5044100260568529001a011c0148001000a000c2a88605007e28d42db804f0462010c3dd81e500121384019801d0bba12dc251849f018e003c046868909b9013e30280ad2d160312021c0ad0002001402180c4807f02b40068001000a000c00a81c2806700a40008003015a2d44270819303a617c408a80b0802300a4000800309c602e44f38032801f003c00840338006000403881f906f6020a015c89d006d00a60658003015a0884062828d000a04240008231005200dc01e81f9076e2274003839304ed00a6056802b0a52000c146800d000203d40149486805702b411080190189004e2ef802a8003001c0fc825d064e001408483930006000405680cb001a03d401e80128003001408481f9072602b4065825d0a52000404080148057000c2f88ca3051a1382002c0030b3a182410084e50946128401181ce80070014030800d01b2034c05680cb000600cc0628231007e05a401580890152013a01fc015002e042407d87a701d61f64003839d01a100ce05680c5006608c4001800501a603aa019c0ad0442001c30a800302aa00140308109001a036406980ad018a08c40c685bf00b6479c30e83b7008200ac0ea81e70aae05a426380fb1062251a001c0ad0442000c0d8805c800702b4062800501b2034c1188439050a025c12880ad0196097403a80610212003426b84d5017e000c28a84ab00824eec0da8089151e00cc0d6803d0056075400b87d90c8e04fc073850102ba0b9409482132356245c791803e80c30804002405d80ba001202cc7490179010e3a4804280ab1d2408640338e9200ca013c749004d013e3a481aa809b1d240df40498e9201a2000c7490001011e3a48720807b1d240b840378e920442018c749021d001601880050ba200d6314822d2c06011a018c003000a174420880ad018a36cc1104005800a02b4016c0c504420acc0198019843601049b04005815a0314110818d000a14b400c80912b5e479c2e181aa8033000c00280ad04420314118801901fa14b42b0802d031a1b442798557006e041c01e803100c2170c12b805f250205a401a403d913605c40474037831a479c0d581e30b8500b60c68615001a02b46d981f10bbe17b42f984110b6601240ea845901124f7403980df04a6093c0168186803302b40628221031a08c4002800d003200dc296803d033607a4024c0912b5e170c14e403d831a4ebc28081050092060c01e40498222158407d85c30002077c179825d00f20dac93b8016807b56bc0154037815a0884062818d003200140018037082236cc01e805526c2086c1598032807b011c159803d04b208a42b081110b86038a01bc0050baa07b414380368033000cb5183ef1df231740f8876b08210016001859d0c12139c0028229003100de001800d015a12ac10180330e86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39012 : (runProg 6 (evenMask 217) (s39012,get4 s39012 0) p39012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6591 := (m.poolC false [29, 54] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3063,Z7152,(R u1 Z3 1)⟩,⟨(R u16 Z788 16),Z3810,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u16 Z1631 16),(R Z5180 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2338 45),Z6068,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3209,(R Z7449 u92 92),(R Z166 u20 20)⟩,⟨(R u88 Z1125 88),(R (R (R Z4402 u48 48) u87 87) u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1876,(R (R (R (R Z5459 u22 22) u48 48) u93 93) u112 112),Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6406,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z335,Z3357,(R Z7688 u92 92),Z335⟩,⟨Z1321,(R (R Z4863 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2032,(R Z5653 u93 93),Z2032,Z2032⟩,⟨Z2770,Z6646,Z2770,Z2770⟩⟩,⟨⟨Z512,Z3591,Z7784,Z512⟩,⟨Z1473,(R (R Z5042 u48 48) u112 112),Z1473,Z1473⟩,⟨(R u43 Z2222 43),(R (R Z5809 u48 48) u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u88 Z2882 88),Z6869,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3092,(R Z7238 u92 92),(R u65 Z28 65)⟩,⟨(R (R Z905 u20 20) u22 22),Z3845,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5223 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),Z6140,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z194,Z3252,Z7481,Z194⟩,⟨Z1165,(R (R Z4572 u48 48) u112 112),Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R Z5511 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u20 20),Z6448,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u16 Z364 16),Z3417,Z7707,(R u16 Z364 16)⟩,⟨Z1350,(R (R Z4896 u48 48) u112 112),Z1350,Z1350⟩,⟨Z2059,(R (R Z5699 u48 48) u112 112),Z2059,Z2059⟩,⟨Z2791,Z6698,Z2791,Z2791⟩⟩,⟨⟨Z573,Z3633,Z7818,Z573⟩,⟨Z1538,(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),Z1538,Z1538⟩,⟨(R u107 Z2239 107),(R (R Z5856 u48 48) u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,Z6970,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3143 109),Z7264,(R u1 Z45 1)⟩,⟨(R Z959 u20 20),Z3877,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1780,(R Z5264 u93 93),Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z6222,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z256,Z3279,Z7536,Z256⟩,⟨(R u88 Z1247 88),(R (R Z4708 u48 48) u112 112),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1967,(R (R (R Z5567 u48 48) u87 87) u112 112),Z1967,Z1967⟩,⟨Z2675,(R Z6548 u92 92),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z414 1),Z3493,(R Z7738 u92 92),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z4952 u22 22) u87 87),Z1382,Z1382⟩,⟨(R Z2097 u112 112),(R (R (R Z5744 u48 48) u93 93) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2836 u87 87),Z6760,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u45 Z628 45),Z3677,Z7848,(R u45 Z628 45)⟩,⟨Z1574,(R Z5128 u78 78),Z1574,Z1574⟩,⟨(R Z2294 u112 112),Z5970,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z2979,Z7006,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3185,Z7420,(R u1 Z100 1)⟩,⟨Z1042,(R (R (R Z4169 u48 48) u78 78) u112 112),Z1042,Z1042⟩,⟨Z1849,(R (R Z5419 u22 22) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6344,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3315 u112 112),Z7598,(R Z297 u78 78)⟩,⟨(R Z1305 u93 93),(R (R Z4802 u22 22) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z1991,(R (R Z5612 u48 48) u112 112),Z1991,Z1991⟩,⟨(R u113 Z2726 113),Z6591,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z480,Z3553,(R Z7762 u92 92),Z480⟩,⟨Z1417,Z4993,Z1417,Z1417⟩,⟨Z2177,Z5777,Z2177,Z2177⟩,⟨(R Z2863 u24 24),(R Z6844 u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z750,Z3735,Z750,Z750⟩,⟨Z1590,(R Z5150 u78 78),Z1590,Z1590⟩,⟨(R u109 Z2318 109),Z6016,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,(R Z7118 u92 92),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3070,Z7166,(R u1 Z9 1)⟩,⟨(R u16 Z798 16),Z3817,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u16 Z1641 16),(R (R (R Z5185 u48 48) u78 78) u112 112),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 Z2363 109),Z6082,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3232,Z7455,(R u84 Z175 84)⟩,⟨(R u88 Z1135 88),(R (R Z4450 u48 48) u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1884,(R (R (R Z5476 u22 22) u48 48) u112 112),Z1884,Z1884⟩,⟨(R u113 Z2613 113),Z6418,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z348,Z3375,(R Z7693 u92 92),Z348⟩,⟨Z1325,Z4868,Z1325,Z1325⟩,⟨Z2041,Z5664,Z2041,Z2041⟩,⟨Z2776,Z6658,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z531 43),Z3598,Z7788,(R u43 Z531 43)⟩,⟨Z1489,(R (R Z5050 u48 48) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2226 107),(R (R Z5823 u48 48) u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2886 88),Z6873,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3101 u92 92),Z7247,(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z3858,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1754,(R (R (R Z5230 u48 48) u87 87) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z6160,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3261,Z7488,(R u1 Z213 1)⟩,⟨(R Z1171 u24 24),(R (R Z4630 u48 48) u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1936 109),(R (R (R Z5527 u48 48) u87 87) u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2662,Z6506,Z2662,Z2662⟩⟩,⟨⟨(R Z376 u24 24),Z3456,Z7721,(R Z376 u24 24)⟩,⟨(R Z1354 u92 92),(R Z4908 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2068,(R Z5708 u93 93),Z2068,Z2068⟩,⟨Z2807,Z6712,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z582 16),Z3641,Z7825,(R u16 Z582 16)⟩,⟨Z1556,(R (R Z5105 u78 78) u87 87),Z1556,Z1556⟩,⟨(R u43 Z2244 43),(R (R Z5864 u48 48) u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,Z6986,Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3169,Z7282,(R u65 Z65 65)⟩,⟨(R u84 Z971 84),Z3881,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u43 Z1789 43),(R (R Z5272 u48 48) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z6306,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z269,Z3294,Z7563,Z269⟩,⟨Z1260,Z4748,Z1260,Z1260⟩,⟨Z1975,(R (R (R Z5578 u48 48) u87 87) u112 112),Z1975,Z1975⟩,⟨(R u49 Z2687 49),(R Z6562 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3500,(R Z7742 u92 92),(R u65 Z434 65)⟩,⟨Z1398,(R Z4960 u22 22),Z1398,Z1398⟩,⟨(R Z2101 u112 112),Z5757,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2840,Z6792,Z2840,Z2840⟩⟩,⟨⟨(R u109 Z659 109),Z3684,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1578,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2301 45),(R Z5990 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2986,Z7022,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3195,Z7435,(R u65 Z125 65)⟩,⟨(R Z1064 u22 22),(R (R Z4234 u48 48) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1858,(R (R Z5424 u22 22) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z6364 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3319,Z7602,Z308⟩,⟨Z1309,(R Z4816 u87 87),Z1309,Z1309⟩,⟨Z1995,Z5622,Z1995,Z1995⟩,⟨Z2737,Z6595,Z2737,Z2737⟩⟩,⟨⟨Z488,Z3564,Z7770,Z488⟩,⟨Z1425,(R Z5003 u93 93),Z1425,Z1425⟩,⟨Z2197,(R (R Z5782 u48 48) u112 112),Z2197,Z2197⟩,⟨Z2867,Z6849,Z2867,Z2867⟩⟩,⟨⟨Z767,Z3763,Z767,Z767⟩,⟨Z1604,(R Z5155 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z6026,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3028 107),Z7126,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3076,(R Z7192 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3826,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1655,(R Z5190 u78 78),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6094,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3237,Z7459,(R u84 Z181 84)⟩,⟨Z1140,(R (R Z4494 u48 48) u112 112),Z1140,Z1140⟩,⟨Z1888,(R (R (R Z5494 u22 22) u48 48) u112 112),Z1888,Z1888⟩,⟨Z2626,Z6428,Z2626,Z2626⟩⟩,⟨⟨(R Z352 u87 87),Z3385,Z7697,(R Z352 u87 87)⟩,⟨Z1330,Z4876,Z1330,Z1330⟩,⟨Z2047,Z5670,Z2047,Z2047⟩,⟨Z2780,Z6674,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z548 107),Z3613,Z7792,(R u107 Z548 107)⟩,⟨Z1522,(R Z5063 u78 78),Z1522,Z1522⟩,⟨(R u107 Z2230 107),(R (R Z5831 u48 48) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),Z6883,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,(R Z7253 u92 92),(R u1 Z37 1)⟩,⟨(R u84 Z924 84),Z3862,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1769,(R Z5247 u93 93),Z1769,Z1769⟩,⟨(R u113 Z2511 113),Z6182,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3265,Z7520,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z4676 u48 48) u112 112),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1955,(R (R Z5539 u87 87) u93 93),Z1955,Z1955⟩,⟨Z2666,Z6526,Z2666,Z2666⟩⟩,⟨⟨(R u88 Z385 88),Z3463,Z7728,(R u88 Z385 88)⟩,⟨Z1360,(R Z4914 u78 78),Z1360,Z1360⟩,⟨Z2081,(R (R (R Z5712 u48 48) u93 93) u112 112),Z2081,Z2081⟩,⟨Z2816,Z6730,Z2816,Z2816⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3654,Z7831,(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5114 u78 78) u87 87),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u43 Z2251 43),(R (R Z5868 u48 48) u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2968,(R Z6993 u92 92),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3176,Z7291,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z3885,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u107 Z1815 107),Z5300,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6314,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3301,(R Z7588 u92 92),Z277⟩,⟨Z1276,(R Z4758 u78 78),Z1276,Z1276⟩,⟨Z1982,Z5590,Z1982,Z1982⟩,⟨(R u113 Z2708 113),Z6570,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3506,(R Z7746 u92 92),(R u65 Z449 65)⟩,⟨(R Z1407 u92 92),(R Z4969 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5765,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2845,Z6811,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z682 16),Z3710,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1582,(R (R Z5139 u78 78) u93 93),Z1582,Z1582⟩,⟨(R u45 Z2309 45),Z6000,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2990,Z7036,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3200,Z7439,(R u65 Z130 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4338 u22 22),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1864,(R (R Z5432 u22 22) u93 93),Z1864,Z1864⟩,⟨Z2574,Z6374,Z2574,Z2574⟩⟩,⟨⟨Z321,Z3325,Z7613,Z321⟩,⟨Z1313,Z4826,Z1313,Z1313⟩,⟨Z2020,Z5639,Z2020,Z2020⟩,⟨(R Z2756 u22 22),Z6602,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z501,Z3574,Z7775,Z501⟩,⟨(R Z1434 u20 20),(R Z5009 u93 93),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2203,Z5787,Z2203,Z2203⟩,⟨(R u88 Z2873 88),Z6853,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z775 u80 80),Z3773,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5163 u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3037 107),Z7137,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3080,Z7200,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3830,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5212 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),Z6118,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3242,Z7474,Z185⟩,⟨Z1161,Z4563,Z1161,Z1161⟩,⟨(R u45 Z1898 45),(R (R (R Z5502 u22 22) u48 48) u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2645,Z6438,Z2645,Z2645⟩⟩,⟨⟨Z357,Z3405,Z7701,Z357⟩,⟨Z1340,Z4885,Z1340,Z1340⟩,⟨Z2052,(R (R Z5688 u48 48) u112 112),Z2052,Z2052⟩,⟨Z2784,Z6682,Z2784,Z2784⟩⟩,⟨⟨(R u107 Z557 107),Z3617,Z7796,(R u107 Z557 107)⟩,⟨Z1529,(R (R (R Z5088 u22 22) u78 78) u87 87),Z1529,Z1529⟩,⟨(R u107 Z2235 107),(R (R Z5846 u48 48) u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,Z6944,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3125 45),Z7259,(R u1 Z41 1)⟩,⟨Z953,Z3873,Z953,Z953⟩,⟨Z1774,(R Z5258 u93 93),Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z6206,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3271,Z7532,(R u65 Z237 65)⟩,⟨(R u88 Z1243 88),(R (R Z4700 u48 48) u112 112),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1962,(R Z5549 u87 87),Z1962,Z1962⟩,⟨(R u84 Z2670 84),(R Z6536 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u88 Z395 88),Z3470,(R Z7733 u92 92),(R u88 Z395 88)⟩,⟨Z1365,(R Z4919 u78 78),Z1365,Z1365⟩,⟨Z2088,(R Z5730 u93 93),Z2088,Z2088⟩,⟨Z2827,Z6747,Z2827,Z2827⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3671,Z7839,(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5119 u78 78),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u107 Z2272 107),Z5954,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2973,Z7001,Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z88,Z3181,Z7410,Z88⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4032 u48 48) u112 112),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u107 Z1828 107),(R (R Z5305 u48 48) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6328,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,(R Z3311 u112 112),(R Z7594 u92 92),Z292⟩,⟨Z1296,(R Z4769 u22 22),Z1296,Z1296⟩,⟨Z1986,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1986,Z1986⟩,⟨(R u113 Z2718 113),Z6582,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z471,Z3524,(R Z7755 u92 92),Z471⟩,⟨(R Z1411 u92 92),(R (R Z4986 u48 48) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2155,Z5772,Z2155,Z2155⟩,⟨Z2852,Z6833,Z2852,Z2852⟩⟩,⟨⟨Z691,Z3716,Z691,Z691⟩,⟨Z1586,(R (R Z5145 u78 78) u93 93),Z1586,Z1586⟩,⟨(R u109 Z2314 109),Z6007,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2995,Z7081,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3205,Z7443,(R Z162 u20 20)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z4352 u22 22) u48 48) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1870,(R (R (R Z5438 u22 22) u48 48) u112 112),Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z6388,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z3351,Z7626,Z328⟩,⟨Z1317,Z4839,Z1317,Z1317⟩,⟨Z2025,(R (R Z5646 u48 48) u112 112),Z2025,Z2025⟩,⟨(R Z2760 u22 22),Z6628,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R Z508 u78 78),Z3581,Z7779,(R Z508 u78 78)⟩,⟨Z1467,Z5021,Z1467,Z1467⟩,⟨(R u43 Z2212 43),(R (R Z5797 u48 48) u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2877,Z6858,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z780 16),Z3795,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1623 u87 87),(R (R (R Z5173 u48 48) u78 78) u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2334 45),Z6058,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3045 107),Z7141,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3065,Z7158,(R u1 Z4 1)⟩,⟨(R u16 Z789 16),Z3811,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1632,(R Z5181 u78 78),Z1632,Z1632⟩,⟨(R u45 Z2339 45),Z6072,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3210,(R Z7450 u92 92),(R Z167 u20 20)⟩,⟨(R u88 Z1132 88),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1877,(R (R Z5463 u22 22) u93 93),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z6410 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3359,(R Z7689 u92 92),Z341⟩,⟨Z1322,Z4864,Z1322,Z1322⟩,⟨Z2034,(R (R (R Z5658 u48 48) u93 93) u112 112),Z2034,Z2034⟩,⟨Z2771,Z6650,Z2771,Z2771⟩⟩,⟨⟨(R u43 Z519 43),Z3593,Z7785,(R u43 Z519 43)⟩,⟨Z1477,(R (R Z5047 u48 48) u112 112),Z1477,Z1477⟩,⟨(R u43 Z2223 43),(R (R Z5810 u48 48) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2883,Z6870,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3095,Z7239,(R u65 Z29 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z3847,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1731,(R (R Z5224 u87 87) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2502 49),Z6148,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3255,Z7482,(R u1 Z195 1)⟩,⟨Z1166,Z4576,Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R (R (R Z5516 u48 48) u87 87) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u20 20),(R Z6494 u92 92),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z366,Z3418,Z7710,Z366⟩,⟨Z1351,(R (R Z4897 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2061,(R (R Z5700 u48 48) u112 112),Z2061,Z2061⟩,⟨Z2795,Z6700,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z576 16),Z3635,Z7819,(R u16 Z576 16)⟩,⟨(R Z1540 u22 22),(R (R Z5102 u78 78) u87 87),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u107 Z2240 107),Z5857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2956,(R Z6982 u92 92),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3145 109),Z7277,(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z3878,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1781,(R Z5265 u93 93),Z1781,Z1781⟩,⟨(R u113 Z2520 113),Z6226,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z262,Z3282,Z7538,Z262⟩,⟨(R u88 (R Z1251 u87 87) 88),(R Z4733 u78 78),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z1969,(R Z5568 u87 87),Z1969,Z1969⟩,⟨Z2681,(R Z6550 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z420 1),Z3495,(R Z7739 u92 92),(R u1 Z420 1)⟩,⟨Z1383,(R Z4953 u22 22),Z1383,Z1383⟩,⟨Z2098,(R (R (R Z5745 u48 48) u93 93) u112 112),Z2098,Z2098⟩,⟨(R Z2837 u87 87),Z6782,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3680,Z7850,(R u45 Z634 45)⟩,⟨Z1575,(R Z5129 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2983,Z7008,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3188,Z7421,(R u65 Z115 65)⟩,⟨Z1056,(R (R (R Z4170 u48 48) u78 78) u112 112),Z1056,Z1056⟩,⟨Z1850,(R (R (R Z5420 u22 22) u87 87) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2552 113),Z6348,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3316 u112 112),Z7599,(R Z298 u78 78)⟩,⟨(R Z1306 u93 93),(R (R (R Z4808 u22 22) u48 48) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z1992,Z5614,Z1992,Z1992⟩,⟨Z2731,Z6592,Z2731,Z2731⟩⟩,⟨⟨Z483,Z3555,(R Z7764 u92 92),Z483⟩,⟨Z1419,Z4994,Z1419,Z1419⟩,⟨Z2178,(R (R Z5779 u48 48) u112 112),Z2178,Z2178⟩,⟨(R Z2864 u24 24),(R Z6846 u92 92),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z761,Z3737,Z761,Z761⟩,⟨Z1591,(R (R (R Z5152 u48 48) u78 78) u112 112),Z1591,Z1591⟩,⟨(R u109 Z2319 109),Z6018,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3005 43),Z7119,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3073,Z7169,(R u1 Z12 1)⟩,⟨(R (R u16 Z802 16) u48 48),Z3818,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R u16 Z1644 16),(R (R (R Z5186 u48 48) u78 78) u112 112),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6086,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z176,Z3234,Z7456,Z176⟩,⟨(R u88 Z1136 88),(R (R Z4452 u48 48) u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1885,(R (R (R Z5483 u22 22) u48 48) u112 112),Z1885,Z1885⟩,⟨(R u113 Z2614 113),Z6420,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3378,(R Z7694 u92 92),(R Z349 u87 87)⟩,⟨Z1326,Z4869,Z1326,Z1326⟩,⟨Z2043,Z5665,Z2043,Z2043⟩,⟨Z2777,Z6662,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z542 107),Z3599,Z7789,(R u107 Z542 107)⟩,⟨Z1490,(R (R Z5059 u78 78) u87 87),Z1490,Z1490⟩,⟨(R u107 Z2227 107),(R (R Z5828 u48 48) u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,Z6877,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3102 u92 92),(R Z7248 u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z921 84),Z3859,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1755,(R Z5231 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6168,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3262,Z7492,(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),(R (R Z4632 u48 48) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R Z5529 u87 87),Z1943,Z1943⟩,⟨(R u84 Z2663 84),Z6510,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z380,Z3458,Z7722,Z380⟩,⟨(R Z1355 u92 92),(R Z4911 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2076,(R Z5709 u93 93),Z2076,Z2076⟩,⟨Z2808,Z6720,Z2808,Z2808⟩⟩,⟨⟨Z589,Z3649,Z7826,Z589⟩,⟨Z1558,(R (R Z5108 u78 78) u87 87),Z1558,Z1558⟩,⟨(R u43 Z2245 43),(R (R Z5865 u48 48) u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,Z6990,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3171,Z7285,(R u65 Z66 65)⟩,⟨(R u84 Z972 84),Z3882,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u43 Z1792 43),(R (R Z5280 u48 48) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),Z6308,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3295,(R Z7578 u92 92),(R Z270 u22 22)⟩,⟨Z1266,(R (R Z4753 u22 22) u78 78),Z1266,Z1266⟩,⟨Z1979,(R (R (R Z5579 u48 48) u87 87) u112 112),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R Z6564 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3501,(R Z7743 u92 92),(R u65 Z437 65)⟩,⟨Z1399,(R (R (R Z4961 u22 22) u48 48) u112 112),Z1399,Z1399⟩,⟨Z2102,Z5758,Z2102,Z2102⟩,⟨Z2841,Z6797,Z2841,Z2841⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3686,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1579,(R Z5135 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2303 45),Z5994,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2987,Z7026,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3196,Z7436,(R u65 Z126 65)⟩,⟨(R Z1065 u22 22),(R (R Z4236 u48 48) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1860,(R (R (R (R Z5426 u22 22) u48 48) u87 87) u112 112),Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6366,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3320,Z7604,Z309⟩,⟨Z1310,(R (R (R Z4821 u48 48) u87 87) u112 112),Z1310,Z1310⟩,⟨Z1996,Z5629,Z1996,Z1996⟩,⟨Z2745,Z6596,Z2745,Z2745⟩⟩,⟨⟨Z489,Z3566,Z7771,Z489⟩,⟨Z1426,(R Z5004 u93 93),Z1426,Z1426⟩,⟨Z2199,Z5784,Z2199,Z2199⟩,⟨Z2869,Z6850,Z2869,Z2869⟩⟩,⟨⟨(R Z772 u80 80),Z3765,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1605,(R Z5156 u78 78),Z1605,Z1605⟩,⟨(R u109 Z2323 109),Z6028,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3031 107),(R Z7128 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3077,Z7193,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3827,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1660 88),(R (R Z5208 u22 22) u87 87),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6098,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z182,Z3238,Z7460,Z182⟩,⟨Z1146,(R (R Z4496 u48 48) u112 112),Z1146,Z1146⟩,⟨Z1889,(R (R (R Z5499 u22 22) u48 48) u112 112),Z1889,Z1889⟩,⟨Z2628,Z6430,Z2628,Z2628⟩⟩,⟨⟨Z353,Z3388,Z7698,Z353⟩,⟨Z1332,(R (R Z4878 u48 48) u112 112),Z1332,Z1332⟩,⟨Z2048,Z5672,Z2048,Z2048⟩,⟨Z2781,Z6676,Z2781,Z2781⟩⟩,⟨⟨(R u107 Z551 107),Z3614,Z7793,(R u107 Z551 107)⟩,⟨Z1523,(R Z5066 u78 78),Z1523,Z1523⟩,⟨(R u107 Z2232 107),(R (R Z5838 u48 48) u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),Z6892,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3108 45),(R Z7254 u92 92),(R u1 Z38 1)⟩,⟨Z926,Z3863,Z926,Z926⟩,⟨Z1770,Z5248,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6190,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3266,(R Z7522 u92 92),(R u65 Z231 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4694 u48 48) u112 112),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1956,(R Z5544 u87 87),Z1956,Z1956⟩,⟨(R u84 Z2667 84),Z6528,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z386,Z3464,Z7729,Z386⟩,⟨Z1361,(R (R (R Z4916 u48 48) u78 78) u112 112),Z1361,Z1361⟩,⟨Z2082,(R Z5715 u93 93),Z2082,Z2082⟩,⟨Z2818,Z6739,Z2818,Z2818⟩⟩,⟨⟨(R Z613 u80 80),Z3656,Z7834,(R Z613 u80 80)⟩,⟨(R Z1567 u93 93),(R Z5115 u78 78),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u43 Z2252 43),Z5869,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2970,(R Z6995 u92 92),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3178,Z7292,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z3886,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u107 Z1818 107),Z5301,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6316,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3303,(R Z7589 u92 92),Z283⟩,⟨Z1278,(R (R (R Z4763 u48 48) u78 78) u112 112),Z1278,Z1278⟩,⟨Z1983,(R (R Z5593 u48 48) u112 112),Z1983,Z1983⟩,⟨(R u113 Z2712 113),Z6572,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z455,Z3517,(R Z7747 u92 92),Z455⟩,⟨(R Z1408 u92 92),(R (R (R Z4974 u48 48) u87 87) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5766,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,Z6812,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z683 16),Z3712,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1583,(R (R Z5140 u78 78) u93 93),Z1583,Z1583⟩,⟨(R u45 Z2311 45),Z6002,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2991,Z7047,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z139,Z3201,Z7440,Z139⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z4349 u22 22) u48 48) u112 112),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1866,(R Z5433 u22 22),Z1866,Z1866⟩,⟨Z2575,Z6378,Z2575,Z2575⟩⟩,⟨⟨Z322,Z3326,Z7617,Z322⟩,⟨Z1314,Z4828,Z1314,Z1314⟩,⟨Z2021,(R (R Z5643 u48 48) u112 112),Z2021,Z2021⟩,⟨(R Z2757 u22 22),Z6608,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z505,Z3575,Z7776,Z505⟩,⟨(R Z1435 u20 20),(R (R Z5016 u48 48) u112 112),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2204,Z5789,Z2204,Z2204⟩,⟨Z2874,Z6855,Z2874,Z2874⟩⟩,⟨⟨Z776,Z3774,Z776,Z776⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z5167 u48 48) u78 78) u112 112),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2327 109),Z6042,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3041 107),Z7138,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3083,Z7201,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3831,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5217 u22 22) u48 48) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2492 49),Z6120,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3244,Z7475,(R u84 Z186 84)⟩,⟨Z1162,(R (R Z4569 u48 48) u112 112),Z1162,Z1162⟩,⟨(R u45 Z1905 45),(R Z5507 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2650 u20 20),Z6440,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u16 Z358 16),Z3410,Z7702,(R u16 Z358 16)⟩,⟨Z1341,(R (R Z4889 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2053,Z5690,Z2053,Z2053⟩,⟨Z2786,Z6686,Z2786,Z2786⟩⟩,⟨⟨(R u107 Z558 107),Z3619,Z7797,(R u107 Z558 107)⟩,⟨Z1531,(R (R Z5092 u22 22) u78 78),Z1531,Z1531⟩,⟨(R u107 Z2236 107),(R (R Z5853 u48 48) u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,Z6945,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3134 109),Z7260,(R u1 Z42 1)⟩,⟨Z954,Z3874,Z954,Z954⟩,⟨Z1775,(R Z5261 u93 93),Z1775,Z1775⟩,⟨(R u113 Z2516 113),Z6210,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3273,Z7533,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z4702 u48 48) u112 112),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1963,(R Z5550 u87 87),Z1963,Z1963⟩,⟨Z2671,(R Z6540 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u88 Z398 88),Z3488,(R Z7735 u92 92),(R u88 Z398 88)⟩,⟨Z1368,(R Z4922 u22 22),Z1368,Z1368⟩,⟨Z2091,(R (R (R Z5738 u48 48) u93 93) u112 112),Z2091,Z2091⟩,⟨Z2830,Z6755,Z2830,Z2830⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3672,Z7841,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1571 u78 78),(R (R (R Z5122 u48 48) u78 78) u112 112),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u107 Z2276 107),Z5956,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2975,Z7003,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3182,Z7412,(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),(R (R Z4102 u48 48) u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z1830 107),(R (R Z5306 u48 48) u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),Z6330,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3312,(R Z7595 u92 92),(R Z294 u78 78)⟩,⟨(R Z1301 u93 93),Z4774,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z1988,(R Z5605 u93 93),Z1988,Z1988⟩,⟨(R u113 Z2719 113),Z6586,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z3525,(R Z7756 u92 92),Z472⟩,⟨Z1412,Z4987,Z1412,Z1412⟩,⟨Z2169,Z5773,Z2169,Z2169⟩,⟨Z2854,Z6837,Z2854,Z2854⟩⟩,⟨⟨Z696,Z3719,Z696,Z696⟩,⟨Z1587,(R (R Z5146 u78 78) u93 93),Z1587,Z1587⟩,⟨(R u109 Z2315 109),Z6008,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2996,Z7086,Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z163,Z3206,(R Z7444 u92 92),Z163⟩,⟨(R u88 Z1122 88),(R Z4383 u87 87),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1873,(R Z5440 u22 22),Z1873,Z1873⟩,⟨(R u49 Z2590 49),Z6390,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z330,Z3352,Z7627,Z330⟩,⟨Z1318,(R (R Z4844 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2026,Z5647,Z2026,Z2026⟩,⟨Z2762,Z6630,Z2762,Z2762⟩⟩,⟨⟨Z509,Z3582,Z7781,Z509⟩,⟨Z1468,(R (R Z5024 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u43 Z2213 43),Z5798,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2879 88),Z6863,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z782 16),Z3797,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5177 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 Z2335 45),(R Z6062 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3047,Z7142,Z3047,Z3047⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3067,Z7159,(R u1 Z5 1)⟩,⟨(R u16 Z791 16),Z3813,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u16 Z1637 16),(R (R (R Z5183 u48 48) u78 78) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 Z2360 109),Z6074,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3211,(R Z7451 u92 92),Z172⟩,⟨(R u88 Z1133 88),(R Z4420 u87 87),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1878,(R (R (R Z5468 u22 22) u48 48) u112 112),Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R Z6412 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z344,Z3372,(R Z7691 u92 92),Z344⟩,⟨Z1323,Z4866,Z1323,Z1323⟩,⟨Z2035,(R Z5660 u93 93),Z2035,Z2035⟩,⟨Z2774,Z6654,Z2774,Z2774⟩⟩,⟨⟨(R u43 Z522 43),Z3595,Z7786,(R u43 Z522 43)⟩,⟨Z1487,(R (R Z5048 u48 48) u112 112),Z1487,Z1487⟩,⟨(R u43 Z2224 43),(R (R Z5818 u48 48) u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u88 Z2884 88),Z6871,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3099,Z7242,(R u65 Z30 65)⟩,⟨(R Z907 u20 20),Z3848,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1742,(R Z5225 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6152,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3258,Z7484,(R u1 Z200 1)⟩,⟨Z1167,Z4579,Z1167,Z1167⟩,⟨(R u109 Z1930 109),(R (R Z5521 u87 87) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R Z6496 u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u16 Z368 16),Z3433,Z7713,(R u16 Z368 16)⟩,⟨Z1352,(R (R Z4906 u22 22) u78 78),Z1352,Z1352⟩,⟨Z2062,(R (R Z5701 u48 48) u112 112),Z2062,Z2062⟩,⟨Z2796,Z6708,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z577 16),Z3637,Z7822,(R u16 Z577 16)⟩,⟨(R Z1541 u22 22),(R (R Z5103 u78 78) u87 87),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u107 Z2241 107),Z5858,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2958,Z6983,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3153 u93 93),Z7278,(R u65 Z63 65)⟩,⟨Z962,Z3879,Z962,Z962⟩,⟨Z1782,(R Z5267 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6294,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z265,Z3291,Z7545,Z265⟩,⟨Z1254,Z4741,Z1254,Z1254⟩,⟨Z1970,(R (R (R Z5572 u48 48) u87 87) u112 112),Z1970,Z1970⟩,⟨(R u49 Z2682 49),(R Z6554 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3496,(R Z7740 u92 92),(R u1 Z423 1)⟩,⟨Z1385,(R (R Z4955 u22 22) u93 93),Z1385,Z1385⟩,⟨(R Z2099 u112 112),(R (R (R Z5746 u48 48) u93 93) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2838 u87 87),Z6784,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u45 Z637 45),Z3682,Z7851,(R u45 Z637 45)⟩,⟨Z1576,(R Z5130 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2984,Z7016,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3189,Z7422,(R u65 Z116 65)⟩,⟨Z1057,(R (R (R Z4171 u48 48) u78 78) u112 112),Z1057,Z1057⟩,⟨Z1853,(R (R Z5421 u22 22) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6350,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3317,Z7600,(R Z299 u78 78)⟩,⟨Z1307,(R Z4809 u22 22),Z1307,Z1307⟩,⟨Z1993,Z5615,Z1993,Z1993⟩,⟨Z2734,Z6593,Z2734,Z2734⟩⟩,⟨⟨Z484,Z3557,(R Z7765 u92 92),Z484⟩,⟨Z1420,(R (R Z4997 u48 48) u112 112),Z1420,Z1420⟩,⟨Z2195,(R (R Z5780 u48 48) u112 112),Z2195,Z2195⟩,⟨(R Z2865 u24 24),(R Z6847 u92 92),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z762,Z3739,Z762,Z762⟩,⟨Z1592,(R Z5153 u78 78),Z1592,Z1592⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3009 43),Z7122,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3074,Z7171,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3823,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1647 u24 24),(R Z5187 u78 78),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6088,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3235,Z7457,(R u84 Z177 84)⟩,⟨(R u88 Z1137 88),Z4474,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1886,(R (R (R Z5489 u22 22) u48 48) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z6422,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3380,(R Z7695 u92 92),(R Z350 u87 87)⟩,⟨Z1327,(R (R Z4871 u48 48) u112 112),Z1327,Z1327⟩,⟨Z2044,(R (R Z5667 u48 48) u112 112),Z2044,Z2044⟩,⟨Z2778,Z6664,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z545 107),Z3601,Z7790,(R u107 Z545 107)⟩,⟨Z1519,(R Z5060 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2228 107),(R (R Z5829 u48 48) u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),Z6880,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z35,(R Z3103 u92 92),(R Z7249 u92 92),Z35⟩,⟨(R u84 Z922 84),Z3860,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1756,(R Z5232 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6174,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3263,(R Z7512 u92 92),(R u65 Z225 65)⟩,⟨(R Z1173 u24 24),(R (R Z4656 u48 48) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1950,(R (R Z5532 u87 87) u93 93),Z1950,Z1950⟩,⟨(R u84 Z2664 84),Z6514,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3460,Z7725,(R u88 Z382 88)⟩,⟨Z1358,(R Z4912 u78 78),Z1358,Z1358⟩,⟨Z2078,(R Z5710 u93 93),Z2078,Z2078⟩,⟨Z2810,Z6722,Z2810,Z2810⟩⟩,⟨⟨Z593,Z3652,Z7827,Z593⟩,⟨Z1560,(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),Z1560,Z1560⟩,⟨(R u43 Z2246 43),(R (R Z5866 u48 48) u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,Z6991,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3172,Z7286,(R u65 Z67 65)⟩,⟨(R Z988 u87 87),Z3883,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1793 43),(R (R Z5287 u48 48) u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2525 49),(R Z6310 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3297,Z7579,(R Z272 u22 22)⟩,⟨Z1267,(R (R Z4754 u78 78) u87 87),Z1267,Z1267⟩,⟨Z1980,(R (R (R Z5580 u48 48) u87 87) u112 112),Z1980,Z1980⟩,⟨(R u49 Z2694 49),(R Z6566 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3503,(R Z7744 u92 92),(R u65 Z440 65)⟩,⟨Z1400,(R Z4962 u22 22),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5759,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2842,Z6800,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z674 16),Z3707,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1580,(R Z5137 u78 78),Z1580,Z1580⟩,⟨(R u45 Z2306 45),Z5996,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2988,Z7030,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3197,Z7437,(R u65 Z127 65)⟩,⟨(R Z1067 u22 22),Z4240,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1862,(R (R Z5427 u22 22) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6368,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z310,Z3322,Z7607,Z310⟩,⟨Z1311,(R Z4822 u87 87),Z1311,Z1311⟩,⟨Z2006,(R (R Z5633 u48 48) u112 112),Z2006,Z2006⟩,⟨Z2746,Z6598,Z2746,Z2746⟩⟩,⟨⟨Z499,Z3569,Z7772,Z499⟩,⟨Z1429,(R Z5006 u93 93),Z1429,Z1429⟩,⟨Z2201,Z5785,Z2201,Z2201⟩,⟨(R u88 Z2870 88),Z6851,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z773 u80 80),Z3767,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,(R Z5159 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z6032,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3033 107),(R Z7131 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3078,Z7196,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3828,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1666 88),(R Z5210 u22 22),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6100,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3239,Z7466,(R u84 Z183 84)⟩,⟨Z1159,(R (R (R Z4534 u48 48) u93 93) u112 112),Z1159,Z1159⟩,⟨Z1890,(R (R (R Z5500 u22 22) u48 48) u112 112),Z1890,Z1890⟩,⟨Z2639,Z6432,Z2639,Z2639⟩⟩,⟨⟨Z354,Z3392,Z7699,Z354⟩,⟨Z1338,Z4879,Z1338,Z1338⟩,⟨Z2049,(R (R Z5675 u48 48) u112 112),Z2049,Z2049⟩,⟨Z2782,Z6677,Z2782,Z2782⟩⟩,⟨⟨(R u107 Z554 107),Z3615,Z7794,(R u107 Z554 107)⟩,⟨Z1525,(R (R (R Z5068 u48 48) u78 78) u112 112),Z1525,Z1525⟩,⟨(R u107 Z2233 107),(R (R Z5843 u48 48) u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),Z6916,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 Z3115 45),(R Z7255 u92 92),(R u1 Z39 1)⟩,⟨Z934,Z3866,Z934,Z934⟩,⟨Z1771,(R (R Z5253 u48 48) u112 112),Z1771,Z1771⟩,⟨(R u113 Z2513 113),Z6198,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3268,(R Z7525 u92 92),(R u65 Z232 65)⟩,⟨(R u88 Z1241 88),(R (R Z4696 u48 48) u112 112),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1959,(R (R (R Z5546 u48 48) u87 87) u112 112),Z1959,Z1959⟩,⟨Z2668,Z6532,Z2668,Z2668⟩⟩,⟨⟨(R u88 Z389 88),Z3465,Z7730,(R u88 Z389 88)⟩,⟨Z1362,(R Z4917 u78 78),Z1362,Z1362⟩,⟨Z2085,(R (R (R Z5720 u48 48) u93 93) u112 112),Z2085,Z2085⟩,⟨Z2819,Z6741,Z2819,Z2819⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3658,Z7835,(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5116 u78 78) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u107 Z2270 107),Z5870,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2971,(R Z6999 u92 92),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3179,Z7400,(R u65 Z71 65)⟩,⟨(R u84 Z1025 84),(R (R Z4030 u48 48) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1819 107),(R (R Z5303 u48 48) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6320,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z286,Z3305,(R Z7591 u92 92),Z286⟩,⟨Z1283,(R Z4764 u78 78),Z1283,Z1283⟩,⟨Z1984,Z5595,Z1984,Z1984⟩,⟨(R u113 Z2713 113),Z6574,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3519,(R Z7753 u92 92),Z459⟩,⟨(R Z1409 u92 92),Z4981,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5769 u48 48) u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2848,Z6813,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z685 16),Z3713,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1584,(R (R Z5142 u78 78) u93 93),Z1584,Z1584⟩,⟨(R u45 Z2312 45),Z6005,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,Z7071,Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z141,Z3202,Z7441,Z141⟩,⟨(R Z1091 u87 87),(R (R (R Z4350 u22 22) u48 48) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1867,(R Z5435 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2576 49),Z6382,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z323,Z3328,Z7618,Z323⟩,⟨Z1315,(R (R Z4833 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2022,(R (R Z5644 u48 48) u112 112),Z2022,Z2022⟩,⟨(R Z2758 u22 22),Z6616,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R Z506 u78 78),Z3578,Z7777,(R Z506 u78 78)⟩,⟨(R Z1437 u20 20),Z5017,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨Z2205,(R (R Z5791 u48 48) u112 112),Z2205,Z2205⟩,⟨(R u88 Z2875 88),Z6856,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 Z778 16),Z3793,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1621 u93 93),(R Z5168 u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2328 109),Z6046,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3042 107),Z7139,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3089,Z7224,(R u65 Z26 65)⟩,⟨Z883,Z3842,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5219 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6132 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3246,Z7477,(R u84 Z187 84)⟩,⟨Z1163,(R (R Z4570 u48 48) u112 112),Z1163,Z1163⟩,⟨Z1913,(R Z5509 u87 87),Z1913,Z1913⟩,⟨(R Z2651 u20 20),Z6442,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z360,Z3412,Z7703,Z360⟩,⟨Z1342,(R (R Z4894 u48 48) u112 112),Z1342,Z1342⟩,⟨Z2055,(R (R Z5693 u48 48) u112 112),Z2055,Z2055⟩,⟨Z2787,Z6694,Z2787,Z2787⟩⟩,⟨⟨Z559,Z3620,Z7798,Z559⟩,⟨Z1532,(R (R Z5094 u22 22) u78 78),Z1532,Z1532⟩,⟨(R u107 Z2237 107),(R (R Z5854 u48 48) u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2949,Z6950,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3137 109),Z7261,(R u1 Z43 1)⟩,⟨(R Z957 u20 20),Z3875,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1778,(R Z5262 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z6214,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3275,Z7534,Z244⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z4704 u48 48) u112 112),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1964,(R (R (R Z5554 u48 48) u87 87) u112 112),Z1964,Z1964⟩,⟨(R u84 Z2672 84),(R Z6542 u92 92),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z401 u80 80),Z3489,(R Z7736 u92 92),(R Z401 u80 80)⟩,⟨Z1369,(R (R Z4932 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2094,(R Z5741 u93 93),Z2094,Z2094⟩,⟨Z2834,Z6756,Z2834,Z2834⟩⟩,⟨⟨Z618,Z3674,Z7842,Z618⟩,⟨Z1572,(R Z5124 u78 78),Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z5960,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2976,Z7004,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3183,(R Z7413 u92 92),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4104 u48 48) u112 112),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1833,Z5310,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6336,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z3313 u112 112),(R Z7596 u92 92),(R Z295 u78 78)⟩,⟨(R Z1302 u93 93),(R (R Z4779 u48 48) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z1989,Z5609,Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z3536,(R Z7757 u92 92),Z475⟩,⟨Z1414,Z4988,Z1414,Z1414⟩,⟨Z2175,(R (R Z5774 u48 48) u112 112),Z2175,Z2175⟩,⟨Z2857,(R Z6839 u92 92),Z2857,Z2857⟩⟩,⟨⟨Z724,Z3722,Z724,Z724⟩,⟨Z1588,(R (R Z5147 u78 78) u93 93),Z1588,Z1588⟩,⟨(R u109 Z2316 109),Z6010,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,Z7092,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3207,(R Z7445 u92 92),(R Z164 u20 20)⟩,⟨(R u88 Z1123 88),(R Z4392 u87 87),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1874,(R (R (R Z5449 u22 22) u48 48) u112 112),Z1874,Z1874⟩,⟨(R u49 Z2591 49),Z6392,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,Z3353,Z7629,Z331⟩,⟨Z1319,(R Z4849 u93 93),Z1319,Z1319⟩,⟨Z2028,Z5648,Z2028,Z2028⟩,⟨Z2768,Z6634,Z2768,Z2768⟩⟩,⟨⟨(R Z510 u78 78),Z3585,Z7782,(R Z510 u78 78)⟩,⟨Z1470,Z5025,Z1470,Z1470⟩,⟨(R u43 Z2214 43),(R (R Z5802 u48 48) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,Z6866,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z783 16),Z3799,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1625,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1625,Z1625⟩,⟨(R u45 Z2336 45),(R Z6064 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3052,Z7144,Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3068,Z7160,(R u1 Z8 1)⟩,⟨(R u16 Z794 16),Z3816,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1638,(R (R (R Z5184 u48 48) u78 78) u112 112),Z1638,Z1638⟩,⟨(R u109 Z2361 109),Z6078,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z174,Z3220,(R Z7452 u92 92),Z174⟩,⟨(R u88 Z1134 88),(R (R Z4449 u48 48) u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1879,(R Z5470 u22 22),Z1879,Z1879⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3373,(R Z7692 u92 92),(R Z347 u87 87)⟩,⟨Z1324,Z4867,Z1324,Z1324⟩,⟨Z2038,(R Z5661 u93 93),Z2038,Z2038⟩,⟨Z2775,Z6656,Z2775,Z2775⟩⟩,⟨⟨(R u43 Z528 43),Z3596,Z7787,(R u43 Z528 43)⟩,⟨Z1488,(R (R Z5049 u48 48) u112 112),Z1488,Z1488⟩,⟨(R u43 Z2225 43),Z5819,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u88 Z2885 88),Z6872,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3100 u92 92),Z7246,(R u65 Z31 65)⟩,⟨(R Z908 u22 22),Z3854,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1746,(R Z5228 u87 87),Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z6156,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3260,Z7487,(R u1 Z206 1)⟩,⟨Z1168,(R (R Z4604 u48 48) u112 112),Z1168,Z1168⟩,⟨(R u109 Z1931 109),(R Z5522 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,Z6498,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z371 16),Z3452,Z7716,(R u16 Z371 16)⟩,⟨Z1353,(R (R Z4907 u78 78) u87 87),Z1353,Z1353⟩,⟨Z2065,Z5706,Z2065,Z2065⟩,⟨Z2797,Z6710,Z2797,Z2797⟩⟩,⟨⟨Z579,Z3639,Z7823,Z579⟩,⟨(R Z1545 u22 22),(R (R (R Z5104 u78 78) u87 87) u93 93),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨Z2242,(R (R Z5863 u48 48) u112 112),Z2242,Z2242⟩,⟨Z2959,Z6984,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3158,Z7281,(R u65 Z64 65)⟩,⟨(R u84 Z970 84),Z3880,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1784,Z5270,Z1784,Z1784⟩,⟨Z2522,Z6298,Z2522,Z2522⟩⟩,⟨⟨(R Z268 u22 22),Z3292,Z7552,(R Z268 u22 22)⟩,⟨Z1255,(R (R Z4746 u48 48) u112 112),Z1255,Z1255⟩,⟨Z1973,(R (R (R Z5577 u48 48) u87 87) u112 112),Z1973,Z1973⟩,⟨(R u49 Z2686 49),(R Z6560 u92 92),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z429,Z3498,(R Z7741 u92 92),Z429⟩,⟨Z1397,(R Z4956 u22 22),Z1397,Z1397⟩,⟨(R Z2100 u112 112),(R (R Z5756 u48 48) u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2839 u87 87),Z6787,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 Z657 109),Z3683,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1577,(R Z5132 u78 78),Z1577,Z1577⟩,⟨(R u45 Z2300 45),Z5986,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,Z7021,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3191,(R Z7434 u92 92),(R u65 Z118 65)⟩,⟨(R Z1063 u22 22),(R (R (R Z4172 u48 48) u78 78) u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1856,(R (R Z5423 u22 22) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6352,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3318,Z7601,Z300⟩,⟨Z1308,(R (R Z4815 u87 87) u93 93),Z1308,Z1308⟩,⟨Z1994,(R (R Z5620 u48 48) u112 112),Z1994,Z1994⟩,⟨Z2736,Z6594,Z2736,Z2736⟩⟩,⟨⟨Z485,Z3563,(R Z7768 u92 92),Z485⟩,⟨Z1423,Z4999,Z1423,Z1423⟩,⟨Z2196,(R (R Z5781 u48 48) u112 112),Z2196,Z2196⟩,⟨(R Z2866 u24 24),Z6848,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z764,Z3756,Z764,Z764⟩,⟨Z1595,(R Z5154 u78 78),Z1595,Z1595⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3018 43),Z7125,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3075,Z7191,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3825,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1653 88),(R Z5189 u78 78),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6090,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z178,Z3236,Z7458,Z178⟩,⟨Z1138,Z4476,Z1138,Z1138⟩,⟨Z1887,(R Z5491 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2617 113),Z6426,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3382,(R Z7696 u92 92),(R Z351 u87 87)⟩,⟨Z1328,Z4872,Z1328,Z1328⟩,⟨Z2046,Z5669,Z2046,Z2046⟩,⟨Z2779,Z6672,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z547 107),Z3606,Z7791,(R u107 Z547 107)⟩,⟨Z1520,(R (R Z5062 u78 78) u93 93),Z1520,Z1520⟩,⟨(R u107 Z2229 107),(R (R Z5830 u48 48) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),Z6882,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3104 u92 92),(R Z7251 u92 92),(R u1 Z36 1)⟩,⟨(R u84 Z923 84),Z3861,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1768,(R (R Z5242 u48 48) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z6178,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3264,Z7513,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z4674 u48 48) u112 112),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1953,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),Z1953,Z1953⟩,⟨Z2665,Z6518,Z2665,Z2665⟩⟩,⟨⟨Z383,Z3462,Z7726,Z383⟩,⟨(R Z1359 u92 92),(R Z4913 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2079,(R Z5711 u93 93),Z2079,Z2079⟩,⟨Z2815,Z6725,Z2815,Z2815⟩⟩,⟨⟨Z606,Z3653,Z7829,Z606⟩,⟨Z1563,(R (R Z5111 u78 78) u87 87),Z1563,Z1563⟩,⟨(R u43 Z2250 43),(R (R Z5867 u48 48) u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2965,(R Z6992 u92 92),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3173,Z7289,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z3884,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1807,(R (R Z5298 u48 48) u112 112),Z1807,Z1807⟩,⟨(R u49 Z2526 49),(R Z6312 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3299,Z7586,(R Z273 u22 22)⟩,⟨Z1275,(R (R Z4757 u78 78) u93 93),Z1275,Z1275⟩,⟨Z1981,(R Z5587 u93 93),Z1981,Z1981⟩,⟨(R u49 Z2700 49),(R Z6568 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3505,(R Z7745 u92 92),(R u65 Z446 65)⟩,⟨Z1401,(R Z4963 u22 22),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5763 u48 48) u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,Z6809,Z2843,Z2843⟩⟩,⟨⟨Z679,Z3708,Z679,Z679⟩,⟨Z1581,(R (R Z5138 u78 78) u93 93),Z1581,Z1581⟩,⟨(R u45 Z2307 45),Z5998,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2989,Z7033,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3199,Z7438,(R u65 Z128 65)⟩,⟨Z1078,(R Z4332 u22 22),Z1078,Z1078⟩,⟨Z1863,(R (R Z5430 u22 22) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6372,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3324,Z7612,Z320⟩,⟨Z1312,(R Z4823 u87 87),Z1312,Z1312⟩,⟨Z2017,(R (R Z5638 u48 48) u112 112),Z2017,Z2017⟩,⟨Z2748,Z6600,Z2748,Z2748⟩⟩,⟨⟨Z500,Z3572,Z7773,Z500⟩,⟨Z1432,(R (R (R Z5007 u48 48) u93 93) u112 112),Z1432,Z1432⟩,⟨Z2202,Z5786,Z2202,Z2202⟩,⟨Z2871,Z6852,Z2871,Z2871⟩⟩,⟨⟨(R Z774 u80 80),Z3769,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1617,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1617,Z1617⟩,⟨(R u109 Z2325 109),Z6034,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3035 107),(R Z7134 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3079,Z7197,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3829,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5211 u22 22) u93 93),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2490 49),Z6116,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3241,Z7468,(R u84 Z184 84)⟩,⟨Z1160,(R (R (R Z4536 u48 48) u93 93) u112 112),Z1160,Z1160⟩,⟨(R u45 Z1892 45),(R (R (R Z5501 u22 22) u48 48) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2640,Z6434,Z2640,Z2640⟩⟩,⟨⟨(R u16 Z355 16),Z3394,Z7700,(R u16 Z355 16)⟩,⟨Z1339,(R (R Z4884 u48 48) u112 112),Z1339,Z1339⟩,⟨Z2050,Z5685,Z2050,Z2050⟩,⟨Z2783,Z6680,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z556 107),Z3616,Z7795,(R u107 Z556 107)⟩,⟨Z1526,(R Z5070 u78 78),Z1526,Z1526⟩,⟨(R u107 Z2234 107),(R (R Z5844 u48 48) u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),Z6935,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3121 45),(R Z7256 u92 92),(R u1 Z40 1)⟩,⟨Z936,Z3868,Z936,Z936⟩,⟨Z1772,Z5257,Z1772,Z1772⟩,⟨(R u113 Z2514 113),Z6204,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3269,Z7531,(R u65 Z233 65)⟩,⟨(R u88 Z1242 88),(R (R Z4698 u48 48) u112 112),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1961,(R Z5547 u87 87),Z1961,Z1961⟩,⟨(R u84 Z2669 84),(R Z6534 u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u88 Z391 88),Z3469,Z7732,(R u88 Z391 88)⟩,⟨Z1363,(R Z4918 u78 78),Z1363,Z1363⟩,⟨Z2087,(R Z5723 u93 93),Z2087,Z2087⟩,⟨Z2821,Z6742,Z2821,Z2821⟩⟩,⟨⟨(R Z615 u92 92),Z3665,Z7836,(R Z615 u92 92)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5117 u78 78),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u107 Z2271 107),Z5903,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2972,(R Z7000 u92 92),Z2972,Z2972⟩⟩⟩,⟨⟨⟨Z87,Z3180,Z7402,Z87⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4031 u48 48) u112 112),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u107 Z1827 107),(R (R Z5304 u48 48) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6326,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3308,(R Z7593 u92 92),Z289⟩,⟨Z1284,(R Z4767 u78 78),Z1284,Z1284⟩,⟨Z1985,(R Z5598 u93 93),Z1985,Z1985⟩,⟨(R u113 Z2714 113),Z6578,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,Z3521,(R Z7754 u92 92),Z466⟩,⟨(R Z1410 u92 92),Z4982,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5770,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2851,Z6817,Z2851,Z2851⟩⟩,⟨⟨Z688,Z3715,Z688,Z688⟩,⟨Z1585,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,Z7073,Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z159,Z3203,Z7442,Z159⟩,⟨(R Z1093 u93 93),(R (R (R Z4351 u22 22) u48 48) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1869,(R Z5437 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z326,Z3337,Z7622,Z326⟩,⟨Z1316,(R Z4838 u93 93),Z1316,Z1316⟩,⟨Z2023,(R (R Z5645 u48 48) u112 112),Z2023,Z2023⟩,⟨(R Z2759 u22 22),Z6620,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R Z507 u78 78),Z3579,Z7778,(R Z507 u78 78)⟩,⟨(R Z1439 u20 20),Z5018,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨Z2206,Z5792,Z2206,Z2206⟩,⟨(R u88 Z2876 88),Z6857,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z779 16),Z3794,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5170 u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨(R u107 Z3044 107),Z7140,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3090,Z7226,(R u65 Z27 65)⟩,⟨(R (R Z904 u20 20) u22 22),Z3843,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5221 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),Z6136,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3250,Z7478,Z189⟩,⟨Z1164,(R (R Z4571 u48 48) u112 112),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R (R Z5510 u87 87) u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2652 u20 20),Z6446,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u16 Z362 16),Z3413,Z7704,(R u16 Z362 16)⟩,⟨Z1343,(R (R Z4895 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2056,(R (R Z5698 u48 48) u112 112),Z2056,Z2056⟩,⟨Z2790,Z6696,Z2790,Z2790⟩⟩,⟨⟨Z565,Z3632,Z7803,Z565⟩,⟨Z1535,(R (R Z5096 u22 22) u78 78),Z1535,Z1535⟩,⟨(R u107 Z2238 107),(R (R Z5855 u48 48) u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2950,Z6962,Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3139 109),Z7263,(R u1 Z44 1)⟩,⟨(R Z958 u20 20),Z3876,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1779,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6218,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3277,Z7535,Z247⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z4706 u48 48) u112 112),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z1966,(R (R (R Z5561 u48 48) u87 87) u112 112),Z1966,Z1966⟩,⟨(R u84 Z2674 84),(R Z6546 u92 92),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z406,Z3491,(R Z7737 u92 92),Z406⟩,⟨Z1381,Z4936,Z1381,Z1381⟩,⟨(R Z2096 u112 112),(R (R (R Z5743 u48 48) u93 93) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2835 u87 87),Z6758,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u45 Z622 45),Z3675,Z7847,(R u45 Z622 45)⟩,⟨Z1573,(R (R Z5127 u78 78) u93 93),Z1573,Z1573⟩,⟨(R u107 Z2278 107),Z5962,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2978,Z7005,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3184,Z7414,(R u1 Z92 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4108,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1837,(R (R Z5418 u22 22) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6342,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,(R Z3314 u112 112),Z7597,Z296⟩,⟨Z1304,(R (R Z4799 u22 22) u87 87),Z1304,Z1304⟩,⟨Z1990,Z5611,Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z6589,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z478,Z3540,(R Z7758 u92 92),Z478⟩,⟨Z1416,(R Z4991 u93 93),Z1416,Z1416⟩,⟨Z2176,Z5776,Z2176,Z2176⟩,⟨Z2861,(R Z6842 u92 92),Z2861,Z2861⟩⟩,⟨⟨(R u16 Z732 16),Z3733,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1589,(R Z5149 u78 78),Z1589,Z1589⟩,⟨(R u109 Z2317 109),Z6014,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2998,Z7098,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3208,(R Z7447 u92 92),(R Z165 u20 20)⟩,⟨(R u88 Z1124 88),(R Z4400 u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1875,(R (R Z5454 u22 22) u93 93),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6400,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z3355,Z7631,Z333⟩,⟨Z1320,(R (R (R Z4854 u48 48) u93 93) u112 112),Z1320,Z1320⟩,⟨Z2029,Z5650,Z2029,Z2029⟩,⟨Z2769,Z6638,Z2769,Z2769⟩⟩,⟨⟨(R Z511 u78 78),Z3589,Z7783,(R Z511 u78 78)⟩,⟨Z1471,Z5035,Z1471,Z1471⟩,⟨(R u43 Z2216 43),(R (R Z5807 u48 48) u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u88 Z2881 88),Z6868,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z785 16),Z3800,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1626,(R Z5179 u78 78),Z1626,Z1626⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3056,Z7150,Z3056,Z3056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39012 ok39012)
