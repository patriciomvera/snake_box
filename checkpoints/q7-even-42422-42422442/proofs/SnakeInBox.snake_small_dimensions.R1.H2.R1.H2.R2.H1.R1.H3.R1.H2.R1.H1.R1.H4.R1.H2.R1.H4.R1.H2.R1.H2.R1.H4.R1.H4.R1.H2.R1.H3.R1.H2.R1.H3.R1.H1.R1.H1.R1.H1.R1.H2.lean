import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25121 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14832607381) (lf 819742002056183838) (lf 14832607381) (lf 14832607381)) (node (lf 66524279119913) (lf 122608701177924) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777863) (lf 936849888300892216) (lf 1777863) (lf 1777863))) (node (node (lf 900803497552822404) (lf 3244349) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816082665643) (lf 783720901618548780) (lf 102816082665643) (lf 102816082665643)) (node (lf 34638576148527) (lf 855774098281185288) (lf 34638576148527) (lf 34638576148527)) (node (lf 876647) (lf 1098986072224727108) (lf 876647) (lf 876647))) (node (node (lf 9346855575561) (lf 13087014952) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585067) (lf 900822188511789114) (lf 61027123585067) (lf 61027123585067)) (node (lf 110514274869385) (lf 6494019602851450667020) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 8707709980683172020280) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080579607) (lf 918813497142902800) (lf 2080579607) (lf 2080579607)) (node (lf 92484965266054652776169490) (lf 1080980467123880020) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297862) (lf 846766899831734292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 112434676557187076642734132))) (node (node (node (lf 1409359877) (lf 3227925) (lf 1409359877) (lf 1409359877)) (node (lf 105014166282383) (lf 927828392979054622) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576115755) (lf 950367285460631602) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 855775199671861286) (lf 6510288921) (lf 6510288921))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 1080959575597252654) (lf 33538124898317) (lf 33538124898317)) (node (lf 105015844192414) (lf 9002839845076273135624) (lf 105015844192414) (lf 105015844192414)) (node (lf 1941733) (lf 7674692302657953431590) (lf 1941733) (lf 1941733))) (node (node (lf 88520417992845) (lf 13087260796) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015105904807) (lf 112156629106752) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980235) (lf 7231970430594467725324) (lf 13758980235) (lf 13758980235)) (node (lf 1080994217999302828) (lf 8781713131959281877052) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10330428896601853558792) (lf 711652310450946072) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 64324987412501) (lf 116009215295500) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418185) (lf 7231952420594004721684) (lf 62127843418185) (lf 62127843418185)) (lf 16712130805))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 112155286732840) (lf 417827) (lf 417827)) (node (lf 102816351084699) (lf 1099008065611399276) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 846773497975242800) (lf 1810635) (lf 1810635))) (node (node (lf 13758472325) (lf 3408225) (lf 13758472325) (lf 13758472325)) (node (lf 130303739125925) (lf 116553870213172) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663171) (lf 6936615359831718608908) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8707746001783609655338) (lf 16040911015) (lf 16040911015))) (node (node (lf 114909770817673) (lf 79173293244432) (lf 114909770817673) (lf 114909770817673)) (node (lf 26941189365801) (lf 136347495694400) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323595) (lf 801730903155294222) (lf 130306155323595) (lf 130306155323595)) (lf 62129856946225)) (node (node (lf 119307817394313) (lf 819738699360550936) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123407757334) (lf 1004406080929234964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579089) (lf 107763146686532) (lf 132505178579089) (lf 132505178579089)) (lf 8389566573))) (node (node (node (lf 40134926016521) (lf 3195187) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875364007) (lf 8456241192) (lf 127005875364007) (lf 127005875364007)) (node (lf 11658630518499585720364) (lf 7231790284410349322248) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8389402717) (lf 936849888569327672) (lf 8389402717) (lf 8389402717))) (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 918834384642506806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172895966150788) (lf 882793497290637324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 9002857881465015205936) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 927820693310537744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 1117002667207360584) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707854107422429315212) (lf 8707709957593427836942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8255348851)) (node (node (lf 12550660251) (lf 83571340214296) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651826838) (lf 134154579869812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1062942981286101034) (lf 134704470204565) (lf 134704470204565)) (lf 8523620417)))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1335429) (lf 1335429)) (node (lf 990895282853200020) (lf 86867861569566) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 66524816023577) (lf 134154579902580) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023635) (lf 936852087324147772) (lf 2023635) (lf 2023635))) (node (node (lf 2885787659) (lf 3440961) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 94566322274348) (lf 129205167038635) (lf 129205167038635)) (node (lf 69823216705583) (lf 6936723444023752441864) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990885) (lf 1071986464693010540) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898505) (lf 131954482479168) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049777679) (lf 102262903668794) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 8707628891700623392780) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 9002866893062316474424) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691241495) (lf 954842292282884112) (lf 3691241495) (lf 3691241495)) (node (lf 133603213631667) (lf 131949851967584) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 1062939681945911316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136355885498580))) (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 1080950780309930014) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550600218) (lf 950367286131720252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 792727003911815210) (lf 14564368537) (lf 14564368537))) (node (node (lf 9887797121270329483268) (lf 3539279) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 59927477755949) (lf 927837187193028654) (lf 59927477755949) (lf 59927477755949)) (node (lf 4362592317) (lf 8781496930589865377800) (lf 4362592317) (lf 4362592317)) (node (lf 16443613413) (lf 8707718977986822127654) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 684626314640162832) (lf 97316511015049) (lf 97316511015049)) (node (lf 131404458746027) (lf 112158642372672) (lf 131404458746027) (lf 131404458746027)) (node (lf 8634004080183119200394) (lf 9002857861673805905932) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 9003074061943710777406) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573028832560988168) (lf 918817891967893528) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 64325524299797) (lf 950357387305697292) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843418129) (lf 8707709960891962720276) (lf 62127843418129) (lf 62127843418129)) (lf 16712114361))) (node (node (node (lf 9597689991) (lf 3244331) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 1116992771199516712) (lf 1466531) (lf 1466531)) (node (lf 9224227824150620029082) (lf 738667313829609480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827019) (lf 1062946280089419824) (lf 1827019) (lf 1827019))) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511141) (lf 8456241204) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681115941660810297348) (lf 6493920523659648335884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175128777) (lf 6936777509209513541680) (lf 16175128777) (lf 16175128777))) (node (node (lf 7674566190327676371080) (lf 783705504295010320) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 26941189333009) (lf 131949851967552) (lf 26941189333009) (lf 26941189333009)) (node (lf 130305886871693) (lf 1062939681543258126) (lf 130305886871693) (lf 130305886871693)) (lf 16175194349)) (node (node (lf 7969714099905612644488) (lf 900803493190172696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135802102669491) (lf 14966620320) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 134151425753204) (lf 696403) (lf 696403)) (lf 68727329366077))) (node (node (node (lf 79791760605864921497911300) (lf 3326259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 1080976068271767592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685099180) (lf 90170692009992) (lf 12685099180) (lf 12685099180)) (node (lf 14832804045) (lf 855787294299766844) (lf 14832804045) (lf 14832804045))) (node (node (lf 113811198697611) (lf 3342709) (lf 113811198697611) (lf 113811198697611)) (node (lf 26941189349415) (lf 100064014368822) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512007) (lf 765702106002046988) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 7674728336952530599984) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 1116971880478670864) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645491159056) (lf 954875279510765644) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 100949364644900102929465414) (lf 747685509006147604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515)) (node (node (lf 12684894363) (lf 86865713889310) (lf 12684894363) (lf 12684894363)) (node (lf 31339772813353) (lf 122606956347434) (lf 31339772813353) (lf 31339772813353)) (node (lf 9002984002601856041108) (lf 846773497706807344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389533761)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 1302559) (lf 900806793335734302) (lf 1302559) (lf 1302559)) (node (lf 16644513974) (lf 950357389318963242) (lf 16644513974) (lf 16644513974)) (node (lf 1630359) (lf 1062963872007028816) (lf 1630359) (lf 1630359))) (node (node (lf 10403029131) (lf 3178821) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695816810658) (lf 918829986595897390) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 69823216672799) (lf 6936768480020026228744) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 6936768496512700645414) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398541) (lf 13087244352) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015240155307) (lf 918844280247222336) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564335817) (lf 7231916387398939181068) (lf 14564335817) (lf 14564335817)) (node (lf 132507057873069) (lf 8707718990081450033212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282175639) (lf 79173293703184) (lf 12282175639) (lf 12282175639)) (node (lf 1089971177395601554) (lf 131949852065904) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434573) (lf 6494019607249497178132) (lf 62127843434573) (lf 62127843434573)) (lf 8523800631))) (node (node (node (lf 13221568645) (lf 3408159) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 94564442800168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528627387) (lf 1098994320172548156) (lf 138001528627387) (lf 138001528627387)) (node (lf 761931) (lf 855777398695116842) (lf 761931) (lf 761931))) (node (node (lf 11610988683) (lf 3473749) (lf 11610988683) (lf 11610988683)) (node (lf 11068532865974057410602) (lf 95665968349230) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 4362575929) (lf 9002866866674037407752) (lf 4362575929) (lf 4362575929)) (node (lf 16443547813) (lf 8707655929791062081578) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 711647914417700880) (lf 114910844559503) (lf 114910844559503)) (node (lf 131404458745999) (lf 1117005965339246656) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 9003074034455920082956) (lf 44535388872717) (lf 44535388872717)) (lf 132507192090799)) (node (node (lf 88520954929289) (lf 83571205537816) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716799950966136852) (lf 1062965519932293132) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 101553901283135817486237712) (lf 9003083046053221351444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056315))) (node (node (node (lf 10134610055) (lf 3457325) (lf 10134610055) (lf 10134610055)) (node (lf 125355399856260) (lf 109955995140136) (lf 125355399856260) (lf 125355399856260)) (node (lf 1548349) (lf 720654014831771656) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 855781796741627954) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723237347941498886) (lf 3195245) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812916909) (lf 1117009263874179124) (lf 130304812916909) (lf 130304812916909)) (node (lf 125908377215173) (lf 8707529812508821061644) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712081609) (lf 6936804530807277813808) (lf 16712081609) (lf 16712081609))) (node (node (lf 7674638256168252833928) (lf 783705508455759888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672361) (lf 7600977402648716738632) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306960629957) (lf 7674611224670521081870) (lf 130306960629957) (lf 130306960629957)) (lf 16175194289)) (node (node (lf 7969822190145161560200) (lf 83571339952152) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135802102669479) (lf 116010826072120) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 882796797167697958) (lf 1728659) (lf 1728659)) (lf 8523849849))) (node (node (node (lf 110511187370119) (lf 3522869) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 113258154016808) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356244511) (lf 846764700003172360) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 1071960076413943868) (lf 778319) (lf 778319))) (node (node (lf 113811198828687) (lf 3219847) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 900822184887844922) (lf 34637904994343) (lf 34637904994343)) (node (lf 8486430125394151096454) (lf 846766899294863372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 9002947953457562779696) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876947) (lf 7600959357463881646096) (lf 10268876947) (lf 10268876947)) (node (lf 132503030833297) (lf 954876379156611150) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644899552838074382) (lf 846764700808478740) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2007157)) (node (node (lf 10805747853) (lf 6715398556030482104350) (lf 10805747853) (lf 10805747853)) (node (lf 66524816023607) (lf 122607493218354) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 1062946279820984368) (lf 729111) (lf 729111)) (lf 3162371)))) (node (node (node (node (lf 1597579) (lf 3408145) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777367054) (lf 8855355976573503766558) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16644513944) (lf 1062965521945559082) (lf 16644513944) (lf 16644513944)) (node (lf 6510288981) (lf 792724804888559654) (lf 6510288981) (lf 6510288981))) (node (node (lf 13624270987) (lf 3375433) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 837765192497971246) (lf 1417261) (lf 1417261)) (node (lf 105015911243935) (lf 7674647250169005228040) (lf 105015911243935) (lf 105015911243935)) (node (lf 8929278100447367282850) (lf 6936804525309719674918) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605750796) (lf 13087244384) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524477583) (lf 1117002666804314176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 7010564465713276665868) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 8781532987974186729532) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282224791) (lf 1116971880747565072) (lf 12282224791) (lf 12282224791)) (node (lf 31339638579221) (lf 950352988990685192) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 7010555462912068419604) (lf 44535523123217) (lf 44535523123217)) (lf 16577880247))) (node (node (node (lf 11074183301) (lf 3522847) (lf 11074183301) (lf 11074183301)) (node (lf 10805780625) (lf 927837185984806952) (lf 10805780625) (lf 10805780625)) (node (lf 138001394393259) (lf 950373883738456132) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 1071950180809293866) (lf 1007643) (lf 1007643))) (node (node (lf 11611021453) (lf 3391835) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 102258876825652) (lf 97318390292621) (lf 97318390292621)) (node (lf 565315) (lf 9002947931467330224136) (lf 565315) (lf 565315)) (node (lf 2023655) (lf 8707709972986590625834) (lf 2023655) (lf 2023655))) (node (node (lf 97317584773261) (lf 954842291477217296) (lf 97317584773261) (lf 97317584773261)) (node (lf 8781505959783715651726) (lf 1117009263874179136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 936836692953399310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1076488969238724782)) (node (node (lf 101715631349909) (lf 954846689523826712) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307680295) (lf 116009483796500) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 97867542036530) (lf 132505178595529) (lf 132505178595529)) (lf 16846315707))) (node (node (node (lf 13356032135) (lf 3178801) (lf 13356032135) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 6442975272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570860085) (lf 738671711876186120) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056347) (lf 1098976176620077106) (lf 2056347) (lf 2056347))) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884109) (lf 8456503348) (lf 130304812884109) (lf 130304812884109)) (node (lf 8412670172896167502018) (lf 792721504743063564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136355549855944) (lf 7231970450385677025328) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 10134659219) (lf 79173293342736) (lf 10134659219) (lf 10134659219)) (node (lf 35737416572945) (lf 8855365006862502707272) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132676) (lf 6936804512115580141582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057660081)) (node (node (lf 1269899) (lf 918817893310365720) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 116011631378500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 1098969579281874982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523817057))) (node (node (node (lf 110511187435657) (lf 3506487) (lf 110511187435657) (lf 110511187435657)) (node (lf 90067113590792198824411146) (lf 8456503336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823350956087) (lf 765702105733611528) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 1098982773689843774) (lf 1826975) (lf 1826975))) (node (node (lf 7600842271574581174410) (lf 3441021) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61026184060943) (lf 1116994970222854202) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135164195684672269221896) (lf 1062939681409040396) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 7674701316454277955634) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 900799098633388048) (lf 117108257235077) (lf 117108257235077)) (node (lf 131953275027600) (lf 1117005965742243918) (lf 131953275027600) (lf 131953275027600)) (node (lf 131405532717255) (lf 765702106538917908) (lf 131405532717255) (lf 131405532717255)) (lf 68727329169461)) (node (node (lf 14832377997) (lf 783713205037154334) (lf 14832377997) (lf 14832377997)) (node (lf 35737953542185) (lf 122608164307004) (lf 35737953542185) (lf 35737953542185)) (node (lf 581655) (lf 855781796473192498) (lf 581655) (lf 581655)) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 14832607373) (lf 837756396404949022) (lf 14832607373) (lf 14832607373)) (node (lf 66524279119897) (lf 122609506484304) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023641) (lf 1098979474886524984) (lf 2023641) (lf 2023641))) (node (node (lf 900803498022609030) (lf 3350935) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 96218878664843) (lf 94564442964012) (lf 96218878664843) (lf 96218878664843)) (node (lf 34638576148511) (lf 936838891574001672) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 1062963872275464272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854093) (lf 13087244328) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049810447) (lf 927843786276061242) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399367) (lf 6936741460621285212172) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 8781496956978144444472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691192343) (lf 918813497277120528) (lf 3691192343) (lf 3691192343)) (node (lf 92487031301390908245950482) (lf 1117009264277127252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 855774099086491668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641320661))) (node (node (node (lf 4630585349) (lf 3293461) (lf 4630585349) (lf 4630585349)) (node (lf 87421577519247) (lf 1116979577060327454) (lf 87421577519247) (lf 87421577519247)) (node (lf 94902964506261946789871642) (lf 1062965522482430002) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973286937) (lf 936839992964677670) (lf 5973286937) (lf 5973286937))) (node (node (lf 42334217707533) (lf 3457357) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723179) (lf 95665833639982) (lf 59927477723179) (lf 59927477723179)) (node (lf 105015844126878) (lf 7231970428395444469768) (lf 105015844126878) (lf 105015844126878)) (node (lf 2007269) (lf 8707709970787567370278) (lf 2007269) (lf 2007269))) (node (node (lf 97316511015053) (lf 684626312492679184) (lf 97316511015053) (lf 97316511015053)) (node (lf 96218744414351) (lf 1080976068271767616) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772278987) (lf 7674692288364302270476) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 9003074060844199149628) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 83566373699608) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33538930286613) (lf 116009483730956) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535388905489) (lf 8707691946493453205524) (lf 44535388905489) (lf 44535388905489)) (lf 136905775554745))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 136347495333928) (lf 1351843) (lf 1351843)) (node (lf 138001260109995) (lf 5239505895649074839560) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 855780697230000176) (lf 2056413) (lf 2056413))) (node (node (lf 13758734477) (lf 3440993) (lf 13758734477) (lf 13758734477)) (node (lf 103915460059277) (lf 6442975284) (lf 103915460059277) (lf 103915460059277)) (node (lf 1613893) (lf 7674485122781442850828) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 9003074050948594499626) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559497) (lf 7527046280379342618640) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622125) (lf 8322285632) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082829) (lf 828752500919566350) (lf 114912724082829) (lf 114912724082829)) (lf 7584210993)) (node (node (lf 119309428072601) (lf 819738701508034584) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091763) (lf 950367283447365652) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178546321) (lf 114360216453200) (lf 132505178546321) (lf 132505178546321)) (lf 8389566525))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 40134926082057) (lf 40134926082057)) (node (lf 819750800901554310) (lf 954873077803057192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11658900734477227950124) (lf 7674512142180183867400) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6241820749) (lf 1062950678135930936) (lf 6241820749) (lf 6241820749))) (node (node (lf 113811198713999) (lf 3178869) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709974640019669132) (lf 100062001102902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630279) (lf 936836692819181580) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 7231979457584931782704) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 954842291477413904) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191848) (lf 109959619510344) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8707854109071898083468) (lf 8781496933888400261134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679219)) (node (node (lf 12550627475) (lf 83571340443672) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 134155385176180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 1071950180540858410) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8389599329)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 990895282853200012) (lf 1116979577060065310) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 66524279021593) (lf 134155385208948) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728663) (lf 1062952876890751036) (lf 1728663) (lf 1728663))) (node (node (lf 2885804043) (lf 3473729) (lf 2885804043) (lf 2885804043)) (node (lf 102816082649227) (lf 94566456492076) (lf 102816082649227) (lf 102816082649227)) (node (lf 69823216705567) (lf 7674593206973476683784) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 1099008062457282668) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398543) (lf 8322023459) (lf 44533509398543) (lf 44533509398543)) (node (lf 61027123585039) (lf 102263037886522) (lf 61027123585039) (lf 61027123585039)) (node (lf 14564270277) (lf 9002776796880513089548) (lf 14564270277) (lf 14564270277)) (node (lf 110016824868412175078228012) (lf 9003074058645175894072) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893331) (lf 954842294161932304) (lf 10268893331) (lf 10268893331)) (node (lf 133602945163411) (lf 136347764326496) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712209) (lf 1098968478964940820) (lf 1712209) (lf 1712209)) (lf 1117027414004498644))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104918) (lf 1116979577328959518) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124557991190806554) (lf 1004410481660166204) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 801734203166572586) (lf 16711885001) (lf 16711885001))) (node (node (lf 9731940491) (lf 3244369) (lf 9731940491) (lf 9731940491)) (node (lf 59926672416781) (lf 927837189206294574) (lf 59926672416781) (lf 59926672416781)) (node (lf 4362592313) (lf 9002857859474782650376) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 9002866883166711824422) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059465) (lf 684626316519211024) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384971407) (lf 954876376337989696) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 8707718963693170966540) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567638062) (lf 9003083069142965534782) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330573028832560971784) (lf 954846689523728408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11363464596172608782356) (lf 950362884863918092) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 53331750363153) (lf 7231979442191768993812) (lf 53331750363153) (lf 53331750363153)) (lf 136905641107641))) (node (node (node (lf 10134560903) (lf 3260715) (lf 10134560903) (lf 10134560903)) (node (lf 94569074278532) (lf 102258876825640) (lf 94569074278532) (lf 94569074278532)) (node (lf 9224227824150619963546) (lf 6493884492663606050824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056415) (lf 1098975077108449328) (lf 2056415) (lf 2056415))) (node (node (lf 43432789811215) (lf 3539297) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390243469) (lf 109959484866612) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926681115943859833552900) (lf 6789068428839538032652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16711999689) (lf 7010564485504485965872) (lf 16711999689) (lf 16711999689))) (node (node (lf 7674638247921714299016) (lf 7527055287578597376016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416622097) (lf 136347764326464) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323589) (lf 1098968478562287630) (lf 130306155323589) (lf 130306155323589)) (lf 132507192107217)) (node (node (lf 7969822190145161576596) (lf 83569326686232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091751) (lf 116010289201200) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 765703206855852070) (lf 1745107) (lf 1745107)) (lf 114852565098911132447113276))) (node (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 112158508154920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 792721504474628104) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 882808892064038972) (lf 1810645) (lf 1810645))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637904994347) (lf 100063880413238) (lf 34637904994347) (lf 34637904994347)) (node (lf 15503843527) (lf 792723703766319116) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 8707746005082144538672) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840614172431630340) (lf 79173159223312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 112158508318796) (lf 97318524526737) (lf 97318524526737)) (node (lf 100948774286038799349235726) (lf 792721505279934484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243)) (node (node (lf 10403094669) (lf 927828389891735582) (lf 10403094669) (lf 10403094669)) (node (lf 31339772813337) (lf 116010289233968) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 855780696961564720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389402689)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 8855337962174994251806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 136351858475160) (lf 950360687853895722) (lf 136351858475160) (lf 136351858475160)) (node (lf 2023575) (lf 1071986464424575084) (lf 2023575) (lf 2023575))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 95665833541678) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69823216607263) (lf 7010555456314998652936) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990891) (lf 7010555472807673069606) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398537) (lf 10939777088) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524510351) (lf 927851479636181056) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399305) (lf 7674638245168773726220) (lf 14027399305) (lf 14027399305)) (node (lf 132507057823949) (lf 9002866895261339729980) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546515) (lf 9150666003643397701648) (lf 10671546515) (lf 10671546515)) (node (lf 1089973376418857106) (lf 136347898577016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535523155985) (lf 6567833605142233874452) (lf 44535523155985) (lf 44535523155985)) (lf 16712130803))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (node (lf 10805829785) (lf 94566321848360) (lf 10805829785) (lf 10805829785)) (node (lf 103916399648939) (lf 1099000917242314812) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 882798996459388970) (lf 761883) (lf 761883))) (node (node (lf 13758472331) (lf 3490133) (lf 13758472331) (lf 13758472331)) (node (lf 11068532865974057410572) (lf 100059853537332) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 4362575921) (lf 7674728314962298044424) (lf 4362575921) (lf 4362575921)) (node (lf 15369543845) (lf 9002803834970951778346) (lf 15369543845) (lf 15369543845))) (node (node (lf 88520417976457) (lf 783705503087001616) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010555477762724118670) (lf 113258019799104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 738671712278839310) (lf 59928820162573) (lf 59928820162573)) (lf 132507192058063)) (node (node (lf 101715631349911) (lf 83571339755544) (lf 101715631349911) (lf 101715631349911)) (node (lf 1499191) (lf 1098994316951322636) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 91270472269862) (lf 114912858317001) (lf 114912858317001)) (lf 8523849851))) (node (node (node (lf 11208351879) (lf 3408175) (lf 11208351879) (lf 11208351879)) (node (lf 1026915284114751620) (lf 112155286831144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738222026805) (lf 6493893499862860808200) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728667) (lf 882803394505900082) (lf 1728667) (lf 1728667))) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 116556554731572) (lf 103915460010125) (lf 103915460010125)) (node (lf 117111478853765) (lf 90170692042764) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355549855972) (lf 7010591507102250238000) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1543675923) (lf 900799095143563280) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 918844281589432392) (lf 35737416605713) (lf 35737416605713)) (node (lf 121509793800333) (lf 6789194530728616263694) (lf 121509793800333) (lf 121509793800333)) (lf 132507191877809)) (node (node (lf 3959676955) (lf 7822320290746845429784) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841255) (lf 122607895838776) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 936839992696242214) (lf 1744981) (lf 1744981)) (lf 8523849841))) (node (node (node (lf 84122371432581) (lf 3359031) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 116556554731560) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823350956091) (lf 855771899257929736) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 1098981674178215996) (lf 1040479) (lf 1040479))) (node (node (lf 6420178585566483398790) (lf 3375485) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 927843783054721082) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 855774098549620748) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 9003074054247129382960) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295408787) (lf 7822320286348798918672) (lf 14295408787) (lf 14295408787)) (node (lf 97318457409680) (lf 113258019946574) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858300615) (lf 1062937482922655764) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867093)) (node (node (lf 12684894357) (lf 6862972508620426952734) (lf 12684894357) (lf 12684894357)) (node (lf 31339772715033) (lf 116010826104888) (lf 31339772715033) (lf 31339772715033)) (node (lf 680007) (lf 1098975076840013872) (lf 680007) (lf 680007)) (lf 3187075)))) (node (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357615247) (lf 918821193724297246) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 1098994318964588586) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 801732004143317030) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476885643) (lf 3408201) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350187) (lf 837765196658720814) (lf 33538393350187) (lf 33538393350187)) (node (lf 105015642808479) (lf 6936804508817045258248) (lf 105015642808479) (lf 105015642808479)) (node (lf 7852630117) (lf 8707691956389057855526) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750792) (lf 10939777120) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131403519221927) (lf 109959484866624) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 6936804511016068513804) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152620) (lf 9002893916859104002108) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12282159239) (lf 1116971880881782800) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864371) (lf 936823494854443016) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412305) (lf 8707655917696434176020) (lf 53331750412305) (lf 53331750412305)) (lf 16577781943))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (node (lf 88521290481808) (lf 95663954444328) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911276715) (lf 1062965523690389572) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 1098971778573565994) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13758505101) (lf 3539291) (lf 13758505101) (lf 13758505101)) (node (lf 130304007577771) (lf 918836583665713204) (lf 130304007577771) (lf 130304007577771)) (node (lf 614467) (lf 720654015100207116) (lf 614467) (lf 614467)) (node (lf 1892551) (lf 8781496949281563050026) (lf 1892551) (lf 1892551))) (node (node (lf 114909770817677) (lf 79171279978512) (lf 114909770817677) (lf 114909770817677)) (node (lf 8781505959783715618958) (lf 116556554731584) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 1062937482520002574) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1974385)) (node (node (lf 101715094446217) (lf 83569326587928) (lf 101715094446217) (lf 101715094446217)) (node (lf 93694038668630720082395158) (lf 122606553563156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858284177) (lf 101166076919864) (lf 114912858284177) (lf 114912858284177)) (lf 16846250171))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 131948912050216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738221977645) (lf 6272559592575707807752) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956932425629850) (lf 846777896021753912) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 96216999387271) (lf 3211631) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936768500368374268044) (lf 8456732724) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7822338331541218279556) (lf 828750301762093068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355549839560) (lf 7674692308155511570480) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 12013707411) (lf 837748703850086416) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446953) (lf 927851482857455688) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117504253868195217548) (lf 7674674275065304383502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16174948529)) (node (node (lf 1532059) (lf 918817895189413912) (lf 1532059) (lf 1532059)) (node (lf 9076653869361651925158) (lf 116012436684880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 792727003643379754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523817025))) (node (node (node (lf 684626317392527492) (lf 3359035) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 131949717749800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356146207) (lf 801730902752641032) (lf 35738356146207) (lf 35738356146207)) (node (lf 12986944728738600517712) (lf 936856485639094340) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7600842271574581174406) (lf 3359103) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 25841409253391) (lf 102262903406650) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101460473106039095304) (lf 1071946880663797772) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1941613) (lf 7010609525898806263864) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 7600977371862391160848) (lf 14295408773) (lf 14295408773)) (node (lf 131953275011216) (lf 113258154393678) (lf 131953275011216) (lf 131953275011216)) (node (lf 113813078204559) (lf 792723704303190036) (lf 113813078204559) (lf 113813078204559)) (lf 112434676557187077582389300)) (node (node (lf 14832607393) (lf 837756396002246686) (lf 14832607393) (lf 14832607393)) (node (lf 35737953542169) (lf 116011228758078) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 1098976176351641650) (lf 974871) (lf 974871)) (lf 3285391))))) (node (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 846764701211852940) (lf 837756400565698590) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 35737953443865) (lf 129756533391468) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777815) (lf 855787294031331388) (lf 1777815) (lf 1777815))) (node (node (lf 900803498022609028) (lf 3375425) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 129204361732267) (lf 94566322012204) (lf 129204361732267) (lf 129204361732267)) (node (lf 69823216705591) (lf 1062939681140604936) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 1071971071530221648) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898509) (lf 10939531328) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637770711055) (lf 954865383906115642) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512009) (lf 7010528436916257636364) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630988) (lf 7674701319752812838968) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080563219) (lf 8855364976076177129488) (lf 2080563219) (lf 2080563219)) (node (lf 92487031319405306755432466) (lf 116556689277012) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 882795696850763796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905641205973))) (node (node (node (lf 1409392645) (lf 3375385) (lf 1409392645) (lf 1409392645)) (node (lf 105014032031887) (lf 86869740879902) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 1004406083345154104) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 1062940782531280934) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 95665967857710) (lf 59926403964941) (lf 59926403964941)) (node (lf 105015575691422) (lf 7674692286165279014920) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876165) (lf 9002857875967457067046) (lf 1876165) (lf 1876165))) (node (node (lf 114908697059469) (lf 7379382255796850196496) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403384971431) (lf 1117004865827602496) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893197963) (lf 8707709956493916209164) (lf 13893197963) (lf 13893197963)) (node (lf 69826438094895) (lf 9003083068043453907004) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330573028832560988180) (lf 819738698689347608) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 64325524332597) (lf 122606553497612) (lf 64325524332597) (lf 64325524332597)) (node (lf 62128917192781) (lf 7010609506107596963860) (lf 62128917192781) (lf 62128917192781)) (lf 16712130745))) (node (node (node (lf 2617319431) (lf 3162411) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 8321925160) (lf 1368227) (lf 1368227)) (node (lf 7010609527555859234970) (lf 5460866824533992112136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810587) (lf 882802294994272304) (lf 1810587) (lf 1810587))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884139) (lf 136347495432244) (lf 130304812884139) (lf 130304812884139)) (node (lf 46734412161093) (lf 738671712144621580) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 9003083058147849257002) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844690577) (lf 8855211853688846254096) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941189365777) (lf 8456503360) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871749) (lf 846766899429081102) (lf 130305886871749) (lf 130305886871749)) (lf 7584194641)) (node (node (lf 119309428007049) (lf 9150404799263056248856) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957927) (lf 1062965520469164052) (lf 101717107957927) (lf 101717107957927)) (node (lf 941365585509941392) (lf 129753379242092) (lf 941365585509941392) (lf 941365585509941392)) (lf 8389500989))) (node (node (node (lf 79790579942186610048679940) (lf 3277107) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652258) (lf 109957605818408) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11658900736126696718380) (lf 8707529810309797806088) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 8389369941) (lf 1071957877390688312) (lf 8389369941) (lf 8389369941))) (node (node (lf 96217938911371) (lf 3228021) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 1116992771199598646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302198343) (lf 1062937482385784844) (lf 5302198343) (lf 5302198343)) (node (lf 7181262891) (lf 7674701315354766327856) (lf 7181262891) (lf 7181262891))) (node (node (lf 46730922074131) (lf 79171280175120) (lf 46730922074131) (lf 46730922074131)) (node (lf 91882494582086001678942224) (lf 8855365009061525962828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1695823) (lf 8707800029585975410702) (lf 1695823) (lf 1695823)) (lf 16577896691)) (node (node (lf 12550627467) (lf 783713199668396062) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 122606687911974) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 801737501433020464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389599297)))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 990895282450497676) (lf 86869740617758) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 136901614297241) (lf 950352991003951142) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023647) (lf 1098981673909780540) (lf 2023647) (lf 2023647))) (node (node (lf 5033517067) (lf 3506497) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 94566456721452) (lf 129205167055019) (lf 129205167055019)) (node (lf 34638307647519) (lf 7674611221371986198536) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 6936741474914936373286) (lf 1876131) (lf 1876131))) (node (node (lf 26939175837705) (lf 10939760704) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122137102) (lf 1116994970625966138) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502109321) (lf 6789194529629104635916) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016824881924623227781164) (lf 7231979464182001549372) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10671562903) (lf 1080943082923098128) (lf 10671562903) (lf 10671562903)) (node (lf 837769598262853778) (lf 136347898544224) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 44535523156041) (lf 6936723450620822208532) (lf 44535523156041) (lf 44535523156041)) (lf 134706416615636))) (node (node (node (lf 10000343173) (lf 3522841) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627843104910) (lf 86869875327006) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559987) (lf 1004417078730031164) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 828755800930844714) (lf 14564270233) (lf 14564270233))) (node (node (lf 95117487743115) (lf 3391829) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723149) (lf 95665833902126) (lf 59927477723149) (lf 59927477723149)) (node (lf 4362592305) (lf 7231979435594699227144) (lf 4362592305) (lf 4362592305)) (node (lf 15906676901) (lf 6936768498711723900970) (lf 15906676901) (lf 15906676901))) (node (node (lf 97317584773263) (lf 684626316653428752) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015105872015) (lf 113256140750912) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 9002866868873060663308) (lf 42336231399437) (lf 42336231399437)) (lf 110621361578709332299202606)) (node (node (lf 84122774184073) (lf 83569326489624) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363716799950966136882) (lf 950367282910494732) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 62127843385361) (lf 8707718968091217477652) (lf 62127843385361) (lf 62127843385361)) (lf 16711884985))) (node (node (node (lf 11208302727) (lf 3309867) (lf 11208302727) (lf 11208302727)) (node (lf 125355869642914) (lf 102262903357480) (lf 125355869642914) (lf 125355869642914)) (node (lf 9224218816401005428890) (lf 6936606350433440595976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 828760198977355826) (lf 1826971) (lf 1826971))) (node (node (lf 43433863553039) (lf 3228003) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577765) (lf 1117004865827602484) (lf 130304007577765) (lf 130304007577765)) (node (lf 117111747322053) (lf 6936642381429482881036) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081637) (lf 7231925414389403238448) (lf 16712081637) (lf 16712081637))) (node (node (lf 7674638256168252850316) (lf 783705506442493968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737416605737) (lf 136347898544192) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724033677) (lf 6936723447322287325198) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107185)) (node (node (lf 7969822186296669536392) (lf 1116976278525181976) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505339063) (lf 122607358967856) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 792724804620124198) (lf 1728707) (lf 1728707)) (lf 8523735103))) (node (node (node (lf 84122371432583) (lf 3473717) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061863) (lf 112158642372648) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356244535) (lf 801728703729385480) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 936852087592583228) (lf 1810637) (lf 1810637))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189349391) (lf 100064014630966) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893165191) (lf 801730903021076492) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 8781532981377116962864) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981059645083369476) (lf 79173293441040) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030849709) (lf 112158642536524) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465358) (lf 801728704534691860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699)) (node (node (lf 12684845205) (lf 86867861372958) (lf 12684845205) (lf 12684845205)) (node (lf 66524279136309) (lf 122607359000624) (lf 66524279136309) (lf 66524279136309)) (node (lf 729171) (lf 882802294725836848) (lf 729171) (lf 729171)) (lf 8120967233)))) (node (node (node (node (lf 1204363) (lf 3326223) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 900806795214782494) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 136351858475160) (lf 950362886877184042) (lf 136351858475160) (lf 136351858475160)) (node (lf 9076798002143725928598) (lf 1099008062188847212) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 6863008546213539004462) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 105015911309487) (lf 7674638242969750470664) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925315) (lf 7231916401692590342182) (lf 1925315) (lf 1925315))) (node (node (lf 10035244958226898321416) (lf 13087260736) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403519221931) (lf 109957605818432) (lf 131403519221931) (lf 131403519221931)) (node (lf 14564270217) (lf 8707655913298387664908) (lf 14564270217) (lf 14564270217)) (node (lf 132507057823917) (lf 7674728343549600366652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159251) (lf 1080943083728535568) (lf 12282159251) (lf 12282159251)) (node (lf 8929061901273685835922) (lf 116009215262728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 6789194534027151147028) (lf 53331750412361) (lf 53331750412361)) (lf 16712130791))) (node (node (node (lf 11074117765) (lf 3473695) (lf 11074117765) (lf 11074117765)) (node (lf 10805829777) (lf 95661806960680) (lf 10805829777) (lf 10805829777)) (node (lf 138001394393267) (lf 950367286265937982) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007691) (lf 936842191987933226) (lf 1007691) (lf 1007691))) (node (node (lf 9731940485) (lf 3539285) (lf 9731940485) (lf 9731940485)) (node (lf 97318390292645) (lf 100062001020980) (lf 97318390292645) (lf 97318390292645)) (node (lf 4362543153) (lf 8707800026287440527368) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 7010609518202224869418) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316510998665) (lf 79169132494864) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715651750) (lf 113258154016832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132458639373) (lf 90170692059150) (lf 51132458639373) (lf 51132458639373)) (lf 132507192058031)) (node (node (lf 101715094462601) (lf 83567179104280) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772796967) (lf 122606553513998) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595533) (lf 93469495525418) (lf 132505178595533) (lf 132505178595533)) (lf 8389615675))) (node (node (node (lf 13355835527) (lf 3440943) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 113254932676648) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 6936615357632695353352) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056395) (lf 936846590034444338) (lf 2056395) (lf 2056395))) (node (node (lf 96216999387275) (lf 3309933) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884133) (lf 136347495694388) (lf 130304812884133) (lf 130304812884133)) (node (lf 125908377247941) (lf 747685508469276684) (lf 125908377247941) (lf 125908377247941)) (node (lf 131956832239816) (lf 8707691961886615994416) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 1812111379) (lf 918813493921480720) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 8855355999663247949896) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886822541) (lf 6936768483318561112078) (lf 130305886822541) (lf 130305886822541)) (lf 16175177937)) (node (node (lf 1302683) (lf 900803494800850968) (lf 1302683) (lf 1302683)) (node (lf 105015642742935) (lf 116011228725310) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 1062940782262845478) (lf 64327135043605) (lf 64327135043605)) (lf 8523849825))) (node (node (node (lf 110510650499205) (lf 3408183) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 131948912312360) (lf 1400875) (lf 1400875)) (node (lf 35738356211759) (lf 1098966279136378888) (lf 35738356211759) (lf 35738356211759)) (node (lf 778271) (lf 936853187104211006) (lf 778271) (lf 778271))) (node (node (lf 7600770206283894702214) (lf 3391869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 954865381221597242) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120437257) (lf 882795696313892876) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 9003083061446384140336) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876933) (lf 900799096754339856) (lf 10268876933) (lf 10268876933)) (node (lf 131953275027628) (lf 113258154164302) (lf 131953275027628) (lf 131953275027628)) (node (lf 131405666967755) (lf 1098966279941685268) (lf 131405666967755) (lf 131405666967755)) (lf 68727597867061)) (node (node (lf 14832378005) (lf 783713200876404766) (lf 14832378005) (lf 14832378005)) (node (lf 66524279136297) (lf 122607895871544) (lf 66524279136297) (lf 66524279136297)) (node (lf 679959) (lf 828760198708920370) (lf 679959) (lf 679959)) (lf 3195139)))) (node (node (node (node (lf 1089541) (lf 3457297) (lf 1089541) (lf 1089541)) (node (lf 88521357582479) (lf 927828391100006430) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638710399027) (lf 1004403883784994864) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 828753601907589158) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624500363) (lf 3424585) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 927837185984954414) (lf 26941055131661) (lf 26941055131661)) (node (lf 860289795624386718) (lf 7010591485112017682440) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315693637) (lf 9002839861568947552294) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605734408) (lf 13087260768) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015240155279) (lf 109959619084352) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893214411) (lf 8707691942095406694412) (lf 13893214411) (lf 13893214411)) (node (lf 1080994218401956012) (lf 8707800054874742849596) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1253401) (lf 79173293932560) (lf 1253401) (lf 1253401)) (node (lf 33538661834773) (lf 936823495659749384) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434513) (lf 9002803822876323872788) (lf 62127843434513) (lf 62127843434513)) (lf 2039929))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 95665833492520) (lf 319523) (lf 319523)) (node (lf 105015911211163) (lf 1098994320709419076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827037) (lf 801737501701455920) (lf 1827037) (lf 1827037))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 102263037575220) (lf 103915460059301) (lf 103915460059301)) (node (lf 1614019) (lf 738668413609689100) (lf 1614019) (lf 1614019)) (node (lf 1892519) (lf 8707718980185845383210) (lf 1892519) (lf 1892519))) (node (node (lf 114910844559501) (lf 1080943082922639376) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959233624260750) (lf 116556688949312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 747687707626749966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584211053)) (node (node (lf 119309428007061) (lf 1116976278525083672) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 950352989795991572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595473) (lf 103365100175420) (lf 132505178595473) (lf 132505178595473)) (lf 138004951548090))) (node (node (node (lf 22541666230281) (lf 3244337) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 136347495432232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723839311925) (lf 6936642379230459625480) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321749) (lf 855785095276511288) (lf 6510321749) (lf 6510321749))) (node (node (lf 113809185431687) (lf 3244399) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709976289488486564) (lf 837769590544482358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412634141899923931268) (lf 846764700271607820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 8707709976285125509168) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 900799095143661584) (lf 12013723795) (lf 12013723795)) (node (lf 62125695639569) (lf 109959485063240) (lf 62125695639569) (lf 62125695639569)) (node (lf 8707800064226900869260) (lf 7231970431693979353102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1085498367919390896)) (node (node (lf 10671579283) (lf 954846690329395224) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925142) (lf 129756533358700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 846770199171924010) (lf 134704738771141) (lf 134704738771141)) (lf 8523751521))) (node (node (node (lf 7379382255801213173892) (lf 3391803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 131949851967528) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823350956079) (lf 828752500516913160) (lf 69823350956079) (lf 69823350956079)) (node (lf 876645) (lf 1062957275205697604) (lf 876645) (lf 876645))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026049810471) (lf 102263037624378) (lf 61026049810471) (lf 61026049810471)) (node (lf 12101460473106039078920) (lf 1098968478428069900) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 59930564993069) (lf 7231970454783723536440) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 954846693886673028) (lf 918813495263854608) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 116556554829908) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 801730903557947412) (lf 131405532717199) (lf 131405532717199)) (lf 112434528969722038816768052)) (node (node (lf 12684796045) (lf 6863008537417445982238) (lf 12684796045) (lf 12684796045)) (node (lf 66524816023605) (lf 122608298524734) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777875) (lf 846777895753318456) (lf 1777875) (lf 1777875)) (lf 3293443))))) (node (node (node (node (node (lf 1204357) (lf 3293449) (lf 1204357) (lf 1204357)) (node (lf 990879889287708812) (lf 927828389891932190) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 66524816023593) (lf 129757338697836) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728711) (lf 882808891795603516) (lf 1728711) (lf 1728711))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 94566456229932) (lf 102815948431499) (lf 102815948431499)) (node (lf 34638576082975) (lf 1098968478159634440) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 1098992669294493776) (lf 1925349) (lf 1925349))) (node (node (lf 26939175854089) (lf 13087014976) (lf 26939175854089) (lf 26939175854089)) (node (lf 61027123585063) (lf 954865384040333370) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027399365) (lf 7231889365801174908940) (lf 14027399365) (lf 14027399365)) (node (lf 110016824881924623630630956) (lf 8707718987882426777656) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080563207) (lf 927820696397660176) (lf 2080563207) (lf 2080563207)) (node (lf 102816619585683) (lf 131949717749856) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 936838892379308052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136355885498596))) (node (node (node (lf 4630618117) (lf 3408153) (lf 4630618117) (lf 4630618117)) (node (lf 105014031999119) (lf 86869875097630) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550665754) (lf 1004407182856798264) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 1098969579550310438) (lf 16711885013) (lf 16711885013))) (node (node (lf 9887797121270128132100) (lf 3457359) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538393350157) (lf 918829989951537198) (lf 33538393350157) (lf 33538393350157)) (node (lf 35738356260913) (lf 8707709954294892953608) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876133) (lf 7231979452087373643814) (lf 1876133) (lf 1876133))) (node (node (lf 88520417992841) (lf 7822104113566684741648) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015105904783) (lf 112158508154944) (lf 105015105904783) (lf 105015105904783)) (node (lf 15772246155) (lf 8781496932788888633356) (lf 15772246155) (lf 15772246155)) (node (lf 110621361578709332567834670) (lf 9002893917958615629886) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84628054252196339615170568) (lf 83567179005976) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 64325255864341) (lf 950352989259120652) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 7231970434992514236436) (lf 53331750395921) (lf 53331750395921)) (lf 16712114393))) (node (node (node (lf 2617368583) (lf 3195179) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 100059853537320) (lf 1400995) (lf 1400995)) (node (lf 9224227824150620029098) (lf 720652915320127496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827027) (lf 936845490522816560) (lf 1827027) (lf 1827027))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 8322023476) (lf 130303739125901) (lf 130303739125901)) (node (lf 97926681079912863791333380) (lf 6272559594774731063308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081639) (lf 6789203556619568693296) (lf 16712081639) (lf 16712081639))) (node (node (lf 6493974569610265067656) (lf 774698309201002512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416622121) (lf 131949717749824) (lf 35737416622121) (lf 35737416622121)) (node (lf 112713566560397) (lf 936838891976654862) (lf 112713566560397) (lf 112713566560397)) (lf 7584194609)) (node (node (lf 6789122479188201341064) (lf 837753097870065688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957911) (lf 14161313952) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855378520966094717072) (lf 130852890869870) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389369917))) (node (node (node (lf 79791760533807327459983364) (lf 3309875) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 109959619084328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685107373) (lf 9002677715489687502856) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1098979475154960440) (lf 8389369933) (lf 8389369933))) (node (node (lf 113810124955787) (lf 3309941) (lf 113810124955787) (lf 113810124955787)) (node (lf 1433647) (lf 100063880151094) (lf 1433647) (lf 1433647)) (node (lf 13893181639) (lf 747687707492532236) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 9002866888664269963312) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074117) (lf 1080943082922835984) (lf 46730922074117) (lf 46730922074117)) (node (lf 91882494649641645491191824) (lf 954875277631717452) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 61028331806735) (lf 90170692108308) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147)) (node (node (lf 10805797005) (lf 837756396002148382) (lf 10805797005) (lf 10805797005)) (node (lf 35737953558581) (lf 116009886580778) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 828759099197292592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8389533793)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 990895282853150860) (lf 86869874835486) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12416630936) (lf 950356289807319082) (lf 12416630936) (lf 12416630936)) (node (lf 1826967) (lf 1062953976402378814) (lf 1826967) (lf 1826967))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 837765192095268910) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216672815) (lf 6789194527430081380360) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 6789194543922755797030) (lf 1925351) (lf 1925351))) (node (node (lf 44531361882121) (lf 8322048064) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510375) (lf 102263038115898) (lf 97318524510375) (lf 97318524510375)) (node (lf 13490495625) (lf 6936768482219049484300) (lf 13490495625) (lf 13490495625)) (node (lf 132507057873101) (lf 7674701321951836094524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268893319) (lf 79173159485456) (lf 10268893319) (lf 10268893319)) (node (lf 1089973376620322978) (lf 8456732768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750412365) (lf 9002758786880050085908) (lf 53331750412365) (lf 53331750412365)) (lf 136355885383892))) (node (node (node (lf 11074084997) (lf 3359007) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140627843072142) (lf 94562295316520) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105016045559979) (lf 1062965523153518652) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711884953) (lf 846770199440359466) (lf 16711884953) (lf 16711884953))) (node (node (lf 112709673787531) (lf 3424597) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068316686594672508940) (lf 95665968119854) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 35738222010417) (lf 7674701293364533772296) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547845) (lf 7231916403891613597738) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817679) (lf 711647910256951312) (lf 114909770817679) (lf 114909770817679)) (node (lf 131403384938639) (lf 1080977167783411776) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 8707745985290935238668) (lf 59928820162629) (lf 59928820162629)) (lf 132507192090831)) (node (node (lf 101715094462613) (lf 1116976278524985368) (lf 101715094462613) (lf 101715094462613)) (node (lf 93091568025198314593337364) (lf 950373879980359692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192721) (lf 9002866873271107174420) (lf 62128917192721) (lf 62128917192721)) (lf 1121531563521802424))) (node (node (node (lf 13355786375) (lf 3391789) (lf 13355786375) (lf 13355786375)) (node (lf 1026915284114751620) (lf 102263037575208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9224227823600260169882) (lf 7674476113383164837896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 846774597486870578) (lf 1728715) (lf 1728715))) (node (node (lf 43433863667727) (lf 3178861) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 112158508154932) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713432342661) (lf 7010429357724455305228) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175112393) (lf 9002812845468741419056) (lf 16175112393) (lf 16175112393))) (node (node (lf 7674638256168252850312) (lf 8855220860888101011472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 26941055115281) (lf 8456732736) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510062301325) (lf 6936741461720796839950) (lf 121510062301325) (lf 121510062301325)) (lf 16175194321)) (node (node (lf 7969822190145161576584) (lf 83571205734424) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 116010423418930) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 855775199403425830) (lf 1990867) (lf 1990867)) (lf 115457101795695841518534718))) (node (node (node (lf 110510650499207) (lf 3506485) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663433) (lf 113258019799080) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356244527) (lf 828750301493657608) (lf 35738356244527) (lf 35738356244527)) (node (lf 794719) (lf 1062952877159186492) (lf 794719) (lf 794719))) (node (node (lf 113811198697607) (lf 3187075) (lf 113811198697607) (lf 113811198697607)) (node (lf 61026184060971) (lf 100064014860342) (lf 61026184060971) (lf 61026184060971)) (node (lf 15503777927) (lf 828752500785348620) (lf 15503777927) (lf 15503777927)) (node (lf 16846282987) (lf 9002893910262034235440) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182981059645284720644) (lf 7527172381168909221904) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 132503030849681) (lf 112158642765900) (lf 132503030849681) (lf 132503030849681)) (node (lf 100949364644900102929432590) (lf 828750302298963988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138)) (node (node (lf 12684845197) (lf 86869874638878) (lf 12684845197) (lf 12684845197)) (node (lf 35737953558553) (lf 116010423451698) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 936845490254381104) (lf 974937) (lf 974937)) (lf 7584096321)))) (node (node (node (node (lf 1335435) (lf 3375377) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 918821191845249054) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136351858475160) (lf 950367284923760682) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777753) (lf 765703207124287526) (lf 1777753) (lf 1777753))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 819750793988456494) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 105015911309471) (lf 7010564463514253410312) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 9002803832771928522790) (lf 1925283) (lf 1925283))) (node (node (lf 10035389073414974177288) (lf 10939760736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015240155303) (lf 1080973869248479296) (lf 105015240155303) (lf 105015240155303)) (node (lf 7969930299079227113608) (lf 9002803818478277361676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 8707746011679214305340) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671546503) (lf 1080943083862753296) (lf 10671546503) (lf 10671546503)) (node (lf 33538930286643) (lf 122606553464840) (lf 33538930286643) (lf 33538930286643)) (node (lf 62127843434569) (lf 6936768486617095995412) (lf 62127843434569) (lf 62127843434569)) (lf 16712130743))) (node (node (node (lf 13221601413) (lf 3490079) (lf 13221601413) (lf 13221601413)) (node (lf 88521357598865) (lf 918829986595848232) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399583387) (lf 1004410481794383934) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 1062942981554536490) (lf 614427) (lf 614427))) (node (node (lf 95117487743109) (lf 3359067) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511147) (lf 1116992771199516724) (lf 103915728511147) (lf 103915728511147)) (node (lf 11806208975238779568176) (lf 8781587002582412951560) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1958119) (lf 7674692304856976687146) (lf 1958119) (lf 1958119))) (node (node (lf 114908697043081) (lf 918813493921382416) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781442908838841073806) (lf 116554675683392) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 792721504877281294) (lf 59928551661581) (lf 59928551661581)) (lf 132507191861423)) (node (node (lf 88520954912905) (lf 918817891967991832) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930791) (lf 1004407180038225934) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858316945) (lf 96768030408752) (lf 114912858316945) (lf 114912858316945)) (lf 8523833403))) (node (node (node (lf 11208417415) (lf 3457327) (lf 11208417415) (lf 11208417415)) (node (lf 30239724216359) (lf 116553870213160) (lf 30239724216359) (lf 30239724216359)) (node (lf 33539064504365) (lf 7674485120582419595272) (lf 33539064504365) (lf 33539064504365)) (node (lf 1663131) (lf 1062947379601047602) (lf 1663131) (lf 1663131))) (node (node (lf 113809185431691) (lf 3342701) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739076749) (lf 8322285620) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111747289221) (lf 765699906978791436) (lf 117111747289221) (lf 117111747289221)) (node (lf 136354878750920) (lf 9002839867066505691184) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 3422724115) (lf 79171280076816) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672337) (lf 918844283602698312) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306960629901) (lf 7674638246268285353998) (lf 130306960629901) (lf 130306960629901)) (lf 16175177905)) (node (node (lf 1269907) (lf 900803496679899160) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 122608298491966) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 1071947981517602854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849793))) (node (node (node (lf 110511187370117) (lf 3424567) (lf 110511187370117) (lf 110511187370117)) (node (lf 32438613270539) (lf 8322285608) (lf 32438613270539) (lf 32438613270539)) (node (lf 35738356211743) (lf 747687707224096776) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 1062953976670814270) (lf 1827023) (lf 1827023))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61027123601455) (lf 102261024358458) (lf 61027123601455) (lf 61027123601455)) (node (lf 12101460473106039095364) (lf 936838891842437132) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15772246187) (lf 8707691962986127622194) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295441557) (lf 8855337954478412857360) (lf 14295441557) (lf 14295441557)) (node (lf 1080961229026328720) (lf 1080977168723214414) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 114912858267791) (lf 747687708029403156) (lf 114912858267791) (lf 114912858267791)) (lf 66528305913909)) (node (node (lf 12684894349) (lf 783713203023888414) (lf 12684894349) (lf 12684894349)) (node (lf 66524279136281) (lf 116011094540348) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 846774597218435122) (lf 974919) (lf 974919)) (lf 3227907)))) (node (node (node (node (lf 872488965) (lf 3522833) (lf 872488965) (lf 872488965)) (node (lf 105014166282391) (lf 8855364983772758523934) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064487979) (lf 1004406082808283184) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 846768000417103910) (lf 6510288969) (lf 6510288969))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 95663954591790) (lf 59926672416811) (lf 59926672416811)) (node (lf 105015844192430) (lf 7674674271766769500168) (lf 105015844192430) (lf 105015844192430)) (node (lf 7852564549) (lf 7231970444888118886438) (lf 7852564549) (lf 7852564549))) (node (node (lf 79724190736521) (lf 10939777148) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221903) (lf 954875276826345536) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 7010609501709550452748) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 8781587031169715273788) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759285257) (lf 711652308303462424) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325524299827) (lf 950340894631034892) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750395977) (lf 7010591491709087449108) (lf 53331750395977) (lf 53331750395977)) (lf 8121131065))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 352291) (lf 4295393320) (lf 352291) (lf 352291)) (node (lf 138001528610987) (lf 1062965524495695952) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 828759099465728048) (lf 1810643) (lf 1810643))) (node (node (lf 11610988677) (lf 3375457) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 112155286831156) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630403) (lf 6493893502061884063756) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 9002866885365735079978) (lf 16040911047) (lf 16040911047))) (node (node (lf 97317584773257) (lf 79173159026704) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450033) (lf 131948912312384) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 765702106136264718) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856946257)) (node (node (lf 101715631349897) (lf 83571205636120) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730989123407855638) (lf 950362885400789012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 104464611803198) (lf 114912724066449) (lf 114912724066449)) (lf 8389615677))) (node (node (node (lf 40133852274697) (lf 3162419) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059360903) (lf 8322023464) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723570810925) (lf 7010429355525432049672) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321741) (lf 882806693040783416) (lf 6510321741) (lf 6510321741))) (node (node (lf 96217938927759) (lf 3342703) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707655931444491223180) (lf 837769594705231926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670170696942895236) (lf 855771899526365196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 8781496952580097933360) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013756563) (lf 918813493921579024) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446929) (lf 109959619280968) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132620) (lf 7674692289463813898254) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1990771)) (node (node (lf 10671579275) (lf 83571205996568) (lf 10671579275) (lf 10671579275)) (node (lf 9076626847213796245654) (lf 129757338665068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771093) (lf 855777398426681386) (lf 134704738771093) (lf 134704738771093)) (lf 8523751489))) (node (node (node (lf 900799099506311300) (lf 3178813) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 8456732712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 69823350956063) (lf 846766899026427912) (lf 69823350956063) (lf 69823350956063)) (node (lf 827427) (lf 1071964474460454980) (lf 827427) (lf 827427))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 34637770743823) (lf 900822188377571386) (lf 34637770743823) (lf 34637770743823)) (node (lf 13490512069) (lf 6936723446222775697420) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 7674692312553558081592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 8855355968876922372112) (lf 1237015) (lf 1237015)) (node (lf 32439284441139) (lf 116556689047636) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 828752501322219540) (lf 131405532684431) (lf 131405532684431)) (lf 112434676543674628493180980)) (node (node (lf 14832279693) (lf 819741997895434270) (lf 14832279693) (lf 14832279693)) (node (lf 31339638497305) (lf 116011631411268) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827033) (lf 855785095008075832) (lf 1827033) (lf 1827033)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p25121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32342d0808904f621143f9887f194a32e400587c308c91e064078ca504f232e43e187808f3f015430a478196a21ab4121878104a1138625e84e08f031c2c64a880f194a12bc13c8cb9001600f401c8cb318c6175423288810ff223943cf878096b3016430a4b519ec21c2c64a880f194a12bc13c8cb9196a1a9c5488c4f0016090c6598b5118c600e41284b518a6e009c25c87c90d36175423284cb0e3a2202548c243006a165a520c70706c62904468480f8d4e203a125c243006a0b4c12545a98dc208fc04485370b51203e13c8cb91ec232cc34f84b90486093412882bd05a60b5400e8039191a16846278cb518c608fc04486e10a6e175413d84cb108a23bc448427984861ac413c880f194a0af4126480f84f21ffc16082bf101e2d445488281189e32d40058f611966157429b8aba96a309e43ff82bf189e0b0465a86b100161c2c64a824308362d447b08251196615740038537130a326420e8caf064e315c0a5810312a92d4640782790ffe0b0415f8a91989e32d40058f611966157429b8a90948323c442d480f84f21ffc15f86b10582090c1288c4f196a002c3858c95007a32cc2ae853714820d1c55f47ff8d623daa13cc6b104860934358870b048609e44078c8d04f232d4370870b0ffe168411f82d31ec2313c65980890a6e1a742d4c5a904f5203e170803504a109e664686b104860b5465282790836107c64c8985000e09422d0cc8d0e16325464582ed0b42014c62b427985ae313c16a8ca5191a08fc358800b0e16325412182510006168425982788b4332343858c9504860b9c64582ef04ce1b0465b400b8486203c5ac841b12f60a643538251000e168465c800b130a0b0416a8c99191a107c65245a184861a9c128803918c600d4627801d000e25ec14c8f611966203c5ac841b0e160e841d48c99194a0e3415e82d51ee2323465a85a1011214dc5a8827a9eef056c4c248d79002235a471c8ef1075203e11f8c8d0486238c40786ad05820932471c241193208fc64682430532238c125480f801625ec4078cb896b31c2c64a824316b20a64126824b0d5a00d465a82ab189d2d661218b590d5a093412882d50072329463183a907460e7465c8c9f19321da43d4878696b33d846598243196a002c65c85a112f6203c64686a704a2007401a8c4f011214dc5ac4f61848600f47b045a1801632e465a870b192a090c36e86df0dc232dc646880f049e092c6598005006a0a4c627855d065614dc2d0480f84860af465283a918c600e42cbc6a704a1002e65a870b04861ac412682510016007401a803d0072313c6598c630ffe165c36e86df0dc232dc64682bd194a0e7464c87690d6e1a623ffcf771969165e65a869d0a6e12e4358870911a623543fc87ff1126203c26585d3014e022464682bd194a0e8c1ce8c9f19321ea42cb4f778e8e32527bac7f9107d15fe25f80550afe1afc2784f738e321ba637486eb0cb53dc66468c9519160bac1e98cae9edf080432d4f63907623bc42c48e3806a313c002870b192a090c15382ab194a32d42198f6290cb1da43c3484791e2211a42fc003000a099c34782928ff70c3c148477d8efa217c47788e284a7090c002825288c31fec432427981120a84230827910c221fa7b6c24304a53dae121824c9ed312f401e86b309b93d9e349871a9ecb12f401e86b309bd3d8e376829490471ffc411486191de2112385c70b12f5202e47888608ac718141f0455d8ac619042ae470b84860b3416482cb056a32d46528c4f191a202c3858cb31ec31acc1284f5f91aa22f44074f5d8c4a2d9633585e696b309f45a8cb511089233e406871d91d6224a385c2cb189e009c1668cb50a6e1a7425c82c9194a0ad4646880b01121b8411f82990486094434486b119721f2438588cf11a61fcc3fc8845112609f4265841b083e175464c871d18c52d463f9868290170224370823f0532090c003801d007a00e46598c6309721a7429b80a7101620343f987f9108a224c13e84cb0836107c2ea8c99197226163b4839292f7090c353824c92ef0c44147497181120a9405349438486092a127c243007a1acc12748cd80a6099a390c6f7013a0a5238ec15b07251a0e40580a68b5b1fe446686828b531c2442288ef119d1686627833f18ae052c08189428b3b1c74343872081f723f441740f981f2003407d45978ed21e2a2c8c5910b5a165c2d0858d130916462ce859712ee16444b8459d8b3a2d542c98b588b3b16a42ce8b5087e3101c1f88409134916b62d685a30b322d922cbc97b12fe165c4b74f5b83b23d6604e865a9eaf025c37682969eab0dc405c814c9917322c64a82e919191b6e06c8f528db31b6c34286d8990f321c1d08c589ea707541144f3f8cee3cfa27fc50b09fe18527a8c6f505253d3e3dd87b90d313d360ef801a8ddf1bc4377865a9e97075c0ec801a9e9318b40e74f4791823d1647b88ac9e87077c04f4f418cee139c28e85b30b053cfe27385869e7b14742ac4f3b8de60a5a79cc1a91e6f20bc47e88249e6b1034799c62f039d3cc6147829303b61bd40e8c6f70cb5071e0e88605038d111e21b809b05291116223865908893cbe0f0822a9df30f9c236837f077d2ade0ea822a938b0dfc77c4095938a025457283eb158927164e689c507ce26f204ac3fb07de2ada048c091012a196a796c15b0721) (q (ReplayFast.packedGroup 6 0x3fe6310867b8cde19ea7fbc1d504663fd60c6822a9f9f18b47e74caf881a32ba1c6c2490719320e2e58c8282ab00a40aa47f3848e1fca466c24511991b6e33c86da9ea719e47a94f57848e3d5a4c2c24913093d461238f509e77091c79d42518486094226cc4bd09b1137e25e84de8edf173c3b74447848e111a0b0c5d102c109a6122826884d70914135428f848e0a3a133c24504cd0996122826484c7091413145eb8b9617aa2f2c5cb0bc917a62e585e88a53130429444db897a136a26ec4bd09b9160e33b858289e312fc2784297848e0a5a148c24705210a5612382948527091c14945858cee16122c0c6770b01161e33b85868b1319dc2c4439384920e4a1cac24907290e461248390871f09241c74f2d84923cb279ac1911e6908be33c822e956f19e455b42298cf208a2797c6791e5d08ae33c822a845b19e41164fbb892e3eea474c24711d120ee122883a8e43091c3904ff3847202d40558ff1803628c40c581c89fdf00c42ad4f8f8176082a543c199093608c633c8230950b19e47c74a8395062a1c5424fed8cf21b6c055811f0036064c7a94feb8cda02ec1034fe9842618dc2b54fe7805a02047f2c00f02f93f8e0c18c8b8c4219bc0d48f9d19153e6e0c08f9a9fc300ac03d41418282020a7efc1fd02a13f7633580b502f6081a7edc66b0412082c0bd81731fb302ac00d4fd78cee139c30a4fd5874e396a543c7d5150d3e1e33c8f869fa7141430a48938e1205be0b788929fa306440e644f7913613da06cc0d301b2006a476c6750302085244ec8ed11393e0e31181a8906f20dc7c184b69f9f063411b8079039117662e485d89f9b018408e481b82362274476881a9f97139427d4fc98f2e10343d74fc786ba046a3fec001117a1ff27e2c6a10d313e060c081a49193071c0e48191082122ce46488b2903f223c40f48a591fa22924a2c35b06b225120d5c2471f0106860d585f103413f0e2478fbc8bdf17c42f783c09043172c4104fc18c0a184c3d74fbf8c2a1b442784fbd84ae0f0247fc5b91e7d215e47f88e110ad3eee33c819903c208c21edc51d0cb50f661ec861307b53ee60bb81910c52072a7dbc6430c8a11227dac4ed00fd3dee33c8f7a9f13191431e8f889e9301e47a44fb39e96081a7d8c07300da006a1dfc1d3077d3d762e58f5c90eb18b40e543bf877e109c43a887d91ee21f27d7c5c9098a175a439c8fd10e52d962e58b649f5b23fc453c8e1114d3eae027807e9f4f3d3c7d34fa98b9e196a7d3c4950892112c1c48f7c9f4b024400d4fa381ca006a7d0c5bd0b0d3e7e30f85ab0cf520e6447883890ef23b443b4f9d918620a647688289f171e543c98698905f3e2c4174f9b8c4219bc0e98f3704293e661818ede8bcf172c33485e69f2f172c2f34f95817619b42db851d0ab53e4e350871a8bc7172c2f148c79192231a1c6c15b07193cde79b81a49f2306047bb4f8f846a2ada042c4e90c29020e041800301093e3631781ca9f1723f445f4f89833208aa657c62f195d1b6e0cb86da9f0f077c0698228915b0fec4564cb78c3a172465b4f85918e3e0e464888c915b172430e818102d20694412882711fa23dc41788ad042a18cc2ed4f818dda0a4a47dc8fd11f53dfe0d483a303453df614686989ef7125c0cc8f2e9ef3074c3da867503120dfc241842710fa23dc4188214946305d40b8801a91eb23dc47a4a2f945e28c27bbc67508e2074c10a4f7186fe0eba65cc4fd113722b447b889a915f23b44574cb78bb6069465ac8ad11ee209a659c18d039532be0c881ca9467172c3c286ef0d3128be51787eb1465327e4648836993320bc47e8884991b189c3d74c8b8c4219ea641c6250cd61792410c669099a1792361c6c50d861852264c2450d8a1322253c245094e0f4430a86c51041129e122826508221e54253415f8d261a5c0af839298c71a843694c578d461b4a627c6a509fe1b5a5cec2990e3520fe41f87cd11d623743934b9b853211a25a8c2c508d125de0058c8291d31bb404982c70529239e354871e91cb026c32d48bb812625da44ac00f10c51fee37687fa91031d5c35086bd0da521fe1248f7690c709241c6483b86321af4466482d844208ea410c05904cd203e0be866b04151fce04b87f2900309243b483908ff309243b683908feb22f444a47f386260a4a3f8c6a10e311d8634486930e3d1c2e2a485570cb516862a3865a8aa3067420745458d721a6229ac4e9003502960438103014914b6312861489971a8c36a44c980b209a2253c6c50c29119640088e883c707940f1801a88c71fc40004361907623bc42c836084f31fd4000424d8dea196a0b7c8eb11a5055625c869f0baa132a0a9c5510a8a196a005c24300160a64126800b0e1632543568cb505560aa4627824b1949002e4078ca504f232e42d08597000e007401a8c4f007a32cc01c8c630f86175434f8c9f00161c2c64a8243173a2e6c0a9846508c6129c20d8caf02aa1fcc0ab8c9907860e320aac2430ebe1d8c64c83c30721054e2ea869f097222043fc8821112623940b6816f0992132c3bf815302aa188c29a852d0ec218ec45d81a91007200c41648458caa157a3f9c77f02da1e0641188e68cff090c35682508cfb218c47588488b2f090c2cb45a1901e329413c8cb90e1632542578a91189e2d443c0867d0cfe1a7c659824f0582) (ReplayFast.packedGroup 6 0xe6471e50f59caa0e646c350f39cc60e6472b50f1809606b486e50ef8e6613ac2c050ed8cd214742da871309aa15627a1c0e71e8543ae28786a50062137a29fc61b0a7d43a633680c3041905e6314807302f20722873c1770cd618a42f28f970d5e3f741038feb0156137403c8ff103914396148829701260b92871c0310d4a143c26e42c185824312870c1770bc9437e3799062a1bb00b40404ebd9cda0a8467b4eb59cde33c41528e2e9a5733e41508e369a0b3ad46828ebd054234aa682c2a3055a341275acf111d6a0a9468f50db836e01ea86cce431cee0aa473450d78d5a3db2810c6192041435640f88caa1a700d44a14871916a21c41d850d199fa3a2c1558e4aa19f1bcc14850cd84ae373a865ce2b1cae0a9467650c99c9a39641d38d7ca18f33b414e8e3ca18b1ab47b5456d8ada430e318867a81db03b4073801aa18300e42f550bf807200f42f250bd8cd6178a85dc0cf04313e8e0ed820a85af1da43548786832f427416b8ab703aa08b40bd81971f4542e63c386af0bc942de3218645089542d630881970b0642ce292801aa163161c2c286110cae08c2410c625104142be3758528a15b0a4c37986ed0eb942ae01980370bc93ffe335817b1ffd400e39284e50a36400c33950a983aa082a06cd09d01b13f6e7a58fda81b303647a6d09d045e08b40cb8f4ca14f035406d801a85af19ac55b909d03aa18140cb822d040e179404780370035083e01a82d6840b0814322820ea11716ac84550a58d120e3a468c14d029e02d446850a383aa19b410450a183c208b206ec4ed01ba160a84fcdb91ace0e746de4f7988b23de27ecc0b51fb13f560ee8fd4a13b064c55b509b8a3615b2437c16910dd3ff60cb8ffca133037c116506585ca3d5c16d4cb782d2419264fc1d70a52196a43ccc9f10f114fe33184c50a7d21be3328cb6875f172443783ae9ee321bc7b85097a12e390467582a11c51425e84b8ce9054e38ba84bc29d053633c27f2c0031fc9425601c90938d623db2848c005002a05f27cdc48b1f35423e06182e49e6f060479b88eca11b038c0a7508b80be322a844c6630b91140e28885030c29421e35d86b90c29421632e85c8a10737246de839f1b710b5e35682d71ed942060ad817ca0ff13142ec507d8ed63cb283dc7691e5941e62248f51088923e60028292915f22bc47c87caa0cb19948325077858e06aa83ac3c1061219ca839c2890d3122ce019817c90df22cc4374f7188b23dc2628ccbb18a2043469b4c8389a605ec641507180ba0682832c1830ef24192837c5c1029541b61c4878ca0d7001403e50018c364002834c0970035419e3798325052541961f58cb69f3b06947ce9058a0c7024c149506190e6209282fc73720bb16d42c24fe1809a3f8282dc0610235416632e867aa0af131478a50558516097c00d5053891a41460648218a09f121c10b504d806a3db280ec0cb203a15b2146c28d0895251602e894491631aac26e45d789e2185229fc5d7116214fa825c7b50c7541263488786a08f1d9c3c3504589ce1602821c18f0391410611c8079038d40fe2e080bb0abd40f63c9876ea077180c30981c8a073184c0e550378cae157a81ac6af09bd40ce06582169f4313947d0503189be1aac2af502f846240b607280eb00353cf62da8f3c905f20bc33d502b831a3e1c36d8a30a0530e243b746b38d661382813c613039d40960c681cea04340842e450238bb240867a288c10cf5407e24181d31ff53fc60c78ff0a03b18dc1094cb9898a198c65c85d8a03700dc26e501981da3d4a0d1c1690346405280bc03b040d405633281690ef21722809c5f90351404620d846889a318943c284d10bc5403e024807c810b0144042500d996a0682805c09101894026291872f0b01226e016807c89fb13f444d85d6a00f02cc803457d8dde15f429450078a42156a802c6a90e35066e28f865a832b066c0ca4fb38cda02ec7d950039f5a15a2800c4c50bb214e4458c8a3116113de33184c509ee17627ffc0b5041d3ff60c9801a9fdb08a40f0849e9fd31abc26e478f8a3a16023c4c78f0d121e227f1c6370ad53f560c981609f871a9426e41a3996a068a7d0c51b0ad13e7e01d84dc9e6332d42ec4a338d4a1362406c001101925161f98fe291fb020401680310bd123de01680310bc923c60cd88ef809e1852475c4d50bc506560ca801a91c314e42b4889f914a227a46fc783146523663388fe891a308d47f648bd848e3cc245dc7911f8522b633a88ac8b530a942d4488f87523f5242fc34d12891fee33b8fa08cdf19bc7cf47cf848a1fea2edc2b911750966123885e842f19d410b423d847a09621c1c24107050e161208384870309041c0425b847a096a12ec23d04b909ee11f827a84fb08fc13e427f847e09fa263c4b9098d15ae338856a8b9317242ed45d78b92175a109c6750425086633a82188ce719cc3e745718ce215c22b7c6710add15a633885688adb19c42b64871911e21c2000c8eb00012016475880484f323c413c48b991e22342451c8e1114521464708850903b238440e47f791ee1fda450c8f7114121ae47b886a909f23dc427463b91fa18ea43dc8fd10f5220e44188de912f220c44b4813917a204a403c8bd100d118e4778462916f23bc46c463b916e18ea3fbc8b90c7500063fb80009ff7062410ac6750429))) (q (ReplayFast.packedGroup 6 0x29ea8f5c7f710611ece3d987b515f93d667ac88bca3c7190c8f151e988fe11ec55751e78cae08322ddc5bb1e7d47968f28af708fe2c2a8f2c47109162d128f1c659041947863438715052e0b7a8efc03523614126342904889d3065427450f9a1f2396a8eec6c304d1476e26085251461476604791d4a3af06441f051d5809203ca4d5c3e107b21e641c949279356018449346b3807a1aca8e9c03904a110ae11f824108553d5e1938f56a3a300e486b51cf8d0e1a243de51cd82b60e4a8e5c26304ca015c36141eb83d6196a8e4c09d052d13a6274852ca38f090c12382da9f87141c7e151c58ece1ef28e1c6870d261e1a8e0c04900f546fe8798d88a37b17fc32d51bb8d521aac2f551b98d121a4c38c504b8cea412a8dbc6ed052146d60718f3ea0ab024c0624903848e28f44819054a3670a1c22551b18d6209428cdcf5d233546be335865aa35b1cdc0718584a35719dc273852ca17342e45b251a981de006a492c59f0b4e2492104c6410cae08228d3c59f0b4e254a8c1c5b92305469638886988ac7180c2b151a38e06028c29e518b8b72462a828c18120a13f3e8158fcea343163c597519f809a01fa8cec6b10f0d466e7b485eaa30f18a48c3519989d2463a8bdc35b06be24fa56fc47708e22b7a88cd11922f62812042c525010a03ca517c003000a03ca459c85f06a628ba1aac35b06aa28ba3bbc17302f6006a3bac2091166082a3b9c7770eea1dcc5604777958e1ddc59d4c9f897e173430a40b7802a174464f40ad815a02dc00d4ff1a1c218a47f491869d8318147f84d1786220c3c1f0487190e24222664cd170baa3322757ceaf05560a747604eaf9dd60a9475751978d0e1a3c36b50398c0640e2846c36f0b7a42328cac1d90a4a027a8c9c249048a0f7a770ced91dc217546cb4da59b4a3c342ea8f12a3233c44786852f1e1d45ee238917aa31f145c35284e0a31b0124015807ea3171cdc822504b83a6412a0bcd0e1230e05e47f45189831e01c40e4518782ee2d928c2c4992141460e39b8f3ea303066424d822ea2ff066424d8ab6a2fb195c114507f8cc641fa8bdc46d08e62802612c2451849439e11c90e690df1de443741a38c3a068a815c235205515f6320857c9973186c65c44f78c3613da242c479090944ae249912aa1b700b486d50218cba408217bc3a705ed414e0c49052a07f19b481f44258d5e10927a1c5251e85401e3369006a02b187480a47cf85761f3a2edc2470bb5408e30c865d20451b6e11a86daa167161c2c284ed216545e60ea8233041114b62e5852c8ad3165427285688c7703ec33a87b51eee074c2fa863aa2ef196c2bec0990af932ce1198cb291c3146c47051759e02346c29b8efca13308d40ea90989f1f19b47c75173897a130433680bb0b82156a78dcf1b1e4614dc69451718c4e42f2870c66b21c13af602d81469c6b3af471a443d887a196a819c48b2065438631490e0a2df075432d48a3914623128b6c4bd097e01e43168516a2d7163482b51698c4e19ac2f251678c4e179206bc0d70a4a160a212c5e109bd108e2128639084543ee04b86f321f545965fc8bed0552301a619c5a3162930ae39a87310d312f065e08c330baa30aa8b1c7d516654586001800501f9456e1478291000a456a8a3d147174941de0499076a2bf1be434c4f638d6a011c7b14fe1826a3f828aec68f0525456e3438f6ca2b3024c1475157974a2fa41528c06a2ab04b418e80f8a2a70f2c8a8c6bd04c9453e5d28bed054e2fe2544ca890fc22a328a6c6a30dad452e0e988eca2931a9c0178f6ca28f2fe41568c06a28b1d5c1bd4b8797221f845c347e98fd22d0c5a787dd168d307e289807e983b307460f4907922a24443ea8906a2871af413451418fae2e3288bc679222e45042429111a222283a8a0d1170cf227fc574913f89162b725f2cbed17ca09b45fa45a98d3a16a289ec6bd227701341345139969e1c9459951378d82099289ac7af0da544ce0298262a263124c57e512397da2f941378b96a0b325b43ea89648fd344c43f490590fd62e223f4c7e9224544c63e987d720b144be54e80cb129144b636f8708a25711fc2488a96a2531fac3eb8aaea24f2a7c3ea8aa4a24b00b403f51238fce2d12612c6bd184944865f68bf504da09cc5f2911b172d447e0268266a23b0134131511b809a27ae35e826693cb279433b8679019a03244f551178cf2445c88cc47f08f211cc4fe51178cf2445c56f84711401445e33c846d08ee281260ec4b109663072612c26700261a6260fcc25096a307a88ac48b14c127be23989ee890b12442428a02a227297c53087d514b1096e022825aa223120c57e510f8fde1f7c3f48b8ea21b1fb43f28b8e9d8b19dc33c808f1d89442e02480fc9d8b047c762510988761282883c0470612096a882c04d0035293e23f8a4ea0b32d245a387d5167d096e35a825a9e7719dc37986b70e713cae04b8f3a9473186482c49e58cee19e44f280cb147125064a0893b0faa24fa77aca5914aa163c5294ec5809203d21dec6c111990c0602980fc85ef0e8c73942eb85d63b9c75983011de90bae1758f2b05de3afa175c2eb05ee3b121ddc3bd0bf60eea881c62b0c5e0202880c09706460a4a87fc6ed05761fca87ec5091ed143ee19582929ec70bcc1b28f6304b543e6726839d1afd43d687a8e60a1ef) (q (ReplayFast.packedGroup 6 0x130c3188a8289d319ec0d291f315f213ec2cd84e889f747cc59887e116f113a68f98fbf1f3a22fc51c856b09f61f842744af9961a1f8457c4c8ba49e1fac6454f9d8196074c8198f9d042d3efe07d90331fc63e762388b4c91d71e1431388ea9e6f2b7c88c457d8cae15f26abc61921092e0e3cc902896c3186c83f4b19823e4632546c62d2311247e37b91c892131b1c7df4683804e1a0a46cc58d200522667ff8fda9037064c85a44fd8c3613f23f3c6610cdd15ae30f85ab019615aa33dc0ff2495179e04189768bcb1da43c644fb9706480c5b044e99672480c58c41a5834a13a40d287eb24a906960d2823923e6179433d891f124226745a78b930bce2dec065859b0da229fc5b1835900c2187c272881b09f515ae272856a8cf7179433d87e724ce1f8448885e716651f9e2f291f3191519ee2f281a5047247cc64587e112d6032c2cd86d114be2d8c030861f09ca13ec44c88a50ad21f342b746318e2e15822f2c1a5047247cc33087eb0faa2d3448a896d1226179c59a859b0bca17c433d88c3113a1b445308b1d00c23f2a2f3c1db0cda14742da92470d9a48b22f2c8d924c915a62cd8fe2899b12541f0825f00fd06960d284cd13c61f844e741a5899a0694274d2550fc21fbc5c844d582d240820d2c4cd23e6322c93582110476133493384e923e6322c8b9862103023e5433681a5169e2dec1fd859509ca15a455884d5170a05a47ce45698c42060423d80cf0fcd135631391730b8202ec336836f0ad207cc26a456983b608340bd920914fe250c546834d1c8d06963f08b330ad22cec0b48d57034915a63f085950c622a8c3138d57034a058c26ac5e50bce13543c185688c6318840c08493121115a62e0836f18561d743879258834b16543108181034a209441488a511863fe431986311e6e1f342b4526b8da22d8a274d1730b82076c33684e8a4d3297c3f08a7ea4cf2434914c7e1123d2d8e58d87e116c5322e5a587e11725242639280cf245113363ea87eb13a2060426687d50fd63e5459e926910dd133626687d50fd6274246cc59b0196187c33784e5117e15ac45288d88fcf15ac10c44cd8faa19843f587e71f2a076c33691f324ce492c05d89091692493c48990ed0b821e5c59a92691916133458e526987fe2982933c7d50cc21fac3f38f9503b619b48f9924b12122d24927891315d243b41f58b35191649963688b1c991706042ca8c8b00c62982931c6b10f194986170867f05b5298e1558cf0927324e402f8a62a4bf10b41f0525d8d521e3292dc4c1097a15826abc3ff14bd330e661810d1aad494e2e885cf07213e5692987e10fd62b6a56ec0cf15b913a67ca851d248e48b4355903e899b133432484e8a4b31b1c34c52578516027a92ad255169e1f9c5a452558fba1f545a3525395921f5456352518faa273a927cb4d249b1f545a5524b842208ea4c9c9930fce266245dc3f3117548a691482188bcf189c2f352478f761cbc4da4fe3914a03ec0658219042e17e47f15207830208624dac6770a3a16d4903878e87ef0fdc4da83ed13813e9e24a92311f4d1b3e3679246a4130dac14092090cfe0b8256ec47b0431121e2438adca4930d2408d52478d921a62922c5c12401490e4ae92418b362c4a91fc5ab0b2a258291ec45715f547f60ed91fca47748cc87452398b362cd291bc51d0b6a157a91ac2610669417628e905ca1db172c33b851d0b6a43bc87643db8cee0f6a8fbc4d70bc946a606391f6a31714748c5505f8a3a417a074c0e9235148ce336865703ce1582918c26106754076065901d0bf215ba917cfef0419413e0e9904ea187018427d45b38a3a16cc822456b906a03ec45388bf218615aa916c67721de3ea28f9c7d90fda1f8c5a750eda1da47ca7d4c6991e9e3ea2915c6330cf548a641a80fb114e22fc2b6504f8192413a275c4eb0ff5479e8f3855a89cf139c90c4387870e0582913d0a7028d489632b82069f4b182c0c78fa4a34316948d050278c06409a484d1731211102e35584e08807100c4d384011369100e201840b147d277626289dca447195c818442580761092459c47711653fa64418842949f11c452749a38bca3fa47cb44098072250a203c3fd080e10244d15221831211dc10c520986d6482290fc36b028d2b7e23f8adea43b09bc12d521b8492091c222521981c61cdc3fd5217878a0cea90ac71706e20b92909c05304d13ef60c4848d1f79484635586a90bc5483e2438aa4888f1bb42234fef8cda195c7f78f4aa41b195c10544cd8b7e13342ad520b8092006a904c28105b526064c58979098a2602818d0310ab502b603680ad02993d7e2e0855c952b3d7c384468b8d16006a459c47b1529217e2e0814c8b6f14742db855e86ab217c4598355127940ce0e99032a157014c07944d389a623dc85590bf007d3e862c68fa0a4071334870504388ce480a0ecc4531611075e873862902ee43840ec81d709ae006c7d89042a40f181c32d44e9899a208480384e8a40b43ac2ae44e9990613a43bb52038186082a900c469227f1c5c061855e8923124489f51ff86b229d28fec467041947ee35584d8a3f318b411c81771906462487084bd1e96439a8fbc7370b0947d637b8528a3e73d3c32d51f19e2a14dc69151ef8f12380a29ac0f5066512fe25f853487ef100c1fb8ab2a3db205c08c517ba2f6) (ReplayFast.packedGroup 6 0x108413f40758eae0b442ce904b0d7a1d5c36a85bf05a220ec122871b0d2a02ec0a4804d00ea3eca5c0c24112ab1df46d948d385923daa20fc41d083e377a3bec6a704a23dac01a82c9040909060b78d6b1b9a36dc3a283c5048237923a2c6bd0d4e09a420ac00304a1090635382410d7a105436b86d3179a2f2c1e78c4f0a061d1428a8fd284830904128474598d637bc6f682511ed600d466c8151021e14c44aa86038e2e157220ac6bd179a2f2c3ce87a90f5a37cc1e883b3078a37947b083a102ae1d8c6f683830d3e17543be43d1899209a402b861482df180c30987a502de0f4480181c9082905be3d286130c0605bc0e484188d7304f41bd416f8d721e946e68d69209e1d140b7875111a505be6e687a50d723f1c6e8904f18c6375434e8dd717021b64369837b0a261a8c14c8dd31bb214bc0aa816f20192e066e6836d1701413e3d286b911a60dc45c0d1491b65234e36986a71b651d163d286b91f8e37446318dd51ad2180c4698dd70ea21b6436985130d46374c2f48dd90e8a1f042ea8b8091a71e9435c8fc71ba2318c6ea869d0052234a631c75718c5234e1bc83730e761d5c3ad82991baa374c36f852f0e12234c38e84c702aa13cc8a68dd89f8f143c7e34fed9fda1292825c2d1228930ce6198964a0932c542cc8b2ca0670f343d284109cb340cc72c8e730742393a72cc39d07523962819cd7d1b020e7c6c55029820a336280ed01d0fb21f8c4ce501d93221f444c74eb5801a001403d4d2b9d6a34ac15682a319d1403639f912ca0070f4489e4fe3a38201247fb80f49fb7071428a80828a231eb428886d887071d8c1c1481381a2204c4264fcb819e062410c4fc78d4a1b5a7dfc65f0b4e3fe27dac62d231d3eb639b875c825704ac7cec1dd04513d5e11a8f529d9f06640788af983aa08c2550c0cb15f247b23c0d00d16c11dfe0b4900d202905e631491f90472075c0bc416b82ae17543b1816b0f021dfa4a7c6a30f421e1a4a4c94906b20d745504949929e0d6c4a44df190c60e340ae81c89bb70e747674b7782ee071a5b8c097052d2d8e33f82e112851a2e121868b04a12d6e04b828e96931da41c74b3d8176217a597c66d0a3a16d489f41d78472075a595cb2b05ca3d5c16d4b2b807219fc12882e10d0e025c1938296963b01842d1800a89a718942694b078dea0a52582ce591ce60e5c7334b0387f621ba579c6c1064a2bcc833430d84ae0c322c0c5810b0a13b40794af3801a099a538c62f0f5d298e3c691670f0d298601785968e1b1a7429b80270152204446b87c50e1900960128cc5005233d2012c025004e36124e2cd7f0742399a45fc1d5045920be41788bf19d60ab472048bf8552298a417ce4919f20a9c73747e79b92359c2ea8dc08f1f1b0c2eb43f187e20252341c6f5052119ee3b391cf0f1917ee2e585cf0f1917e62d3882f20a517d63088228842f086410b85f90bf618dc31c85711f5a19ca2d7c8bf0be909f63d486a320921b5a120c03d1bda12e401a8cd9005e31ac01c8d6b003a000c12083990742055c1ce8de71be637a435886831bb602247b5829905aa37c4370867b10c2118c13e8043008a108469b8dcd1bd60f2c2d74683857a3daa33dc5370d0517c60ed880e8b5f0cb413144e980a2015430a81bd1fca189c209426b90c60e3c007869104d5084e37b8292822f19ec8f98213022e322c317867701fe495427481910f2e10343688af50b5628e458085cb21c205dc30a84d71f6a0732274c2130cf649542da81a50b5e47cc08b8c8b042212843c784830fce1e3c2d5866f1472198458091870f062b1c1c789c4822f19ec27488bf01f617c4465881f11862274109866d24aa045c52ac5ab0fcf1b4457a421583221e5c10a4117a09e407c0e9851d24aa16d43c781910f2e10343688af50c3e045c24587d5042e46a45514117822e2a923c7cae906631f54573411786622c7428e85b50e6e1e3c2c284e3018e045c53045f1834a16be57e87d515f50cc67a085b3065e0cc41f044e9a3e6322a109c4e90426166c2d585af0be21f843f5859b16f518c61f384b68be32c4c3688b2e842b10348c942138cf6084c10a8a390be21f845b8920316f61f9c5ad45f19656480c59987e7162508560d2821309f613a445f88c301f6227431881d3042a17c42fc8a550fc21fbc5bb86d114e2430c5ad4a55966a1f7459786d114aa430c5894631834a084c57987e1160513ee27d848b08e22cd227dcaf308fe2c0a08bc11700c23f1c5a44213819619ec27480ff034a084c51c84fb0c6217d42b58af524062c0658087e10fd62e12580cb3b0faa2cf257acb630faa1fac58e4631891611c42418b3d0c622ba227dc2131472032c33d84e901fe069427d8af50bea15ac58086d1240649543f08b0695eb18c4583847f15e913ee51c80cb034a13ec2fa856b1602480c5838af50fae2c12580cb010faa2d8a2fac219042e17c49154213819613a445f88c3119603ec7f1889d103e3e740e9903308e2084c5a785f10bea17e4330904b0a32298492a866d0da2045c58e4f9d917e3f8c23584e90cf618bc07f81a509f606443cb840d07ba18c4586c7af0d46179257cc8a501f6407256fc35920b518c6206879708d606441ee862f21c2461c901817709ae1e0c1c981cd001e01fa27dcadf09222bf208bc0610236045c27c834f0142)))) (q (q (ReplayFast.packedGroup 6 0x7f46b390390b6600a46d98eb50d6a224445b8728800300ac09a8bc9178e12e411f808300fe2c640078041009a063c69a81fd1b663e3404582fb1ace40e436c802907061cec3a88dc31b8e159c35a872911ba236c7ba80010b5a211c12e81570ebe09fc1d98db908360e5219ecf95178e2f246db8cd318d200ac09a8fa51fb60dec1b980c51eba020c03f804d067a27ea7aec6d11d9e3d727cac24b128600bc6234875840617aa2d9c135009a3f84134807f032221d2062c02b026a023c58c831f1f2a16cc0624cd78df6335c7ac4fd7806a376266bc29921a6335a7e6c299049d3f2e6f98db49f8f0a648a4433d8ea20cf27d2c04b036a01ea7cac31d1fc53d763a8850500ea185412a833da0660cf275ac02b0532020c75a84f30a1e03146e0852b098d374e875850f230e020a672c8090f5243843c448098f521062035c897101201aa66bcdd319ba335c1518ce49eb336d46e282a31b792b4601b84dd1eba1382560cad115821f945694ecf837610624acc7e112b138be34986a908d21e3433581db0dd13856808827e92df14c4087896e9c2736d41508dbc9c231a4c3c64e0f8d4e234a702c299218937ce14c897a9bdb1ac44694de18d62377e14c8f6a9bbb00e46ecc2991285374e6e98de10542382a6e9c2ad054a37726e8ccd3053a36d26e6c76d072535d636d8fd8913719ac103407d913601f40158206807b00f48604d699ffa1852265c7970c5e132c3d74d3b82ee18a40e6456f89ca16642b74adf8a36468a564d0d515bd2b0e5618ac899b32c641034adb83aa19b48518207018611a256bcadb15873e5456b87d715852b5656a8ad70fca2b0a56dcad915b61fac5644c6b86b2046a631c7250ce5313e1a78fcc97c7421c36a412b831a08dc7c3812b1f612f861558ca697bf12dc64c8f908de31bc42944bdd8c563f5a5e7c62f015602d45e6806d1f6228c40c58f8c979b3b040e74bcb817619b40ea902b040d075e0eb91f91fe127c633689f0970319b4906856096f342dc7d14b4b8d62474a59cc6150a0a073a3eec249048a0f623e9c7dd0fa629da586c2331ea52b1e2cf8a38957b1e5c206862f16190c361a4830c9573425c16d8a82955740b4193909c952f063c80c4a938e421bb44728294951f173c1c94a8d83220f840e781cb13fb013489249f183b6410a1abc0b905bd0d560ba80b5040d0d461aa8a8306a2296c1ab893486a30d3c1a8896681ef026407b48cf99b2040463548b38cce468a236c8b308da27f423789f088db11b423a89f280cf225c4048066814f233c05349fb831e23ba459c4711165274e1528e288ee71dcc5a58b390ef22b124c5c245048e0cda4c4ca9913ea120c54b497383163e924b1c4ad1c0925567208e6f053e38ba49cc2711c3d223e6bf888f1ccd249e1cf8b0491ff396c1cd8e4e80e301c403b801b03c646ca440c5a309fb131427e48698e5e4112433c06d00f206d42eb41c3844245520d9c1c303661852426c1db08723d62425c2c92291129e8e583cf094d208e17a87288ffb06441ee477d8efa258a3fbc797032218bc53883e107ba261443f825f000e01fc0e6477d93121fac4c545f3906220d43fb88a70be615c20cdc19b0d311dee02c82668ec711d425b8c991f951c4e24d8ece8dc71ff4426469b87ce20dc7fd46958b6a3cf480490ef0cfb1c4c34c462591ee268a2d8d1bb0bd63e5c2aa86252035167619186bd119910762e685cf0c9e19448af4417882e35c470683a71bf9105e20b8d6f074a35d220bc3a30752380a1c2c3851272018c02e8972870b249c4e942418d4a137a0b7c52f09ea131a03ac16f04821df403a8955070a105c35e87ad1792107220bc417082111963508b9c883b0f4420bc3c51b710e165e783c524a501d6120877d00ea359a0b6c73f083901d60b782410efa2e0435e8075070a05b435186d708ca450c546841688cb0e1435e86a30da61b5c3a8883b11fe1d6c1e58d351b7e371c6e187cd0ace1672230cd351b7e0bfc6da441d8ace16c20b6c16d1b910e0e3ad85030db105b620f8075070a1af40ab841d04ca099c1d983cf009a0e0c433882317922f1c6348c4f00421f9c0b6441d8ec620ec0ab82e7062e0c3c20e44218c0a0f3c1e8441d9a6a36fc6da86e10cf90e1635e879d0f521eb420f841d062e0c3c6e48421076613248a18057070910860ab876308ca0e0a1c2c41f02ae08bc230876308ca0e142108db488cb1a6c43484650f821dea230cbe117c6185220ec7ad0f521af4132826722a60f3c02c841c883f0e846e4441d845e107c30a841d17c5107e5f0841d8f822b6c563847d152508be5eb8bd50c2901d635e837d0d2a01d484f841f04ca099c8a983cf00b208bc5eb8bd51c1e18543d68880845f454c34a81570dc6118420e822e8dc71af441d88810da61b5c69d87510eb623fc7098e11061616fe2b385be88c311843ab82bb06e908be41d91530d7a09941e7822f06fa11144fd8a8f08f62ae220fc37d0d2a01d484f8317061e0c6c222841d157a371c3e68dbe883b107c20e8e04870b0e141c0876307662f845f183d0883b10742108ddc8d2b1a846e2467d8116108413f867d070901d603a8dc48b7f1f34555459d96f22cd43f68b7488c320ec69d8bdf17ba1af43d487ad1c2a0f441d983cf07960e0c2538e0f08c20b9c187831b1096378470986e30116) (q (ReplayFast.packedGroup 6 0x22ae56984c515951c7655f8acf0fca2b322a2c88f05ee0e946c5443d8f2e12920b7c43f087901d6023807482db05bc27a871d115605b203ac309010e01d21e9c7990a8909ae1e9832d04d533266648d1099b333bc71f829d1c59335e6e88db68843184c210498988da26224a2c667128909de32f82768ad716642b5416f8d3a05ba4b1c4b312c50d5611c8354808b1b9c0224a9784662a5a434c52310d1253e3b2894e8afb193c2be4cb5805e46c2635c2cb21a5111e1628446950702748fa4213813a084a475c66911d50d161a583451505311e19188cd0d1e4402484c4c11211262e4c58fa691a308d44684b838cc64002203c0bd2429100e2038402892311fc2484b61817208d41024b5994c20542564cac90cdd2c3613083e095bf1ee45c1482f905e0b940454ad18cda19ac27043bd865e0ef2545c2ab19a52a26137826d18f929d633491f68fa729d43e98a78947b037c5ad49c59cc60aac67749bf9dee0ee478349b98cf2196c305822a936f1a1c708422d9af633146c482ab0115006612380050032025c7a641df96b60a3c0ef822c924b249449485a313a925162c98ade80ef18b403b81c892430cac795491d923a375c1778dca923b0bd41748de2923302f42e0860321d6052a46ac2351ef5142e28588d4922b017463546038b8202f43014911819a4922462c8c521920e6c4e249079a56022a46ec60d0f5d236e7268b05074a23fa46cc1ed1edd235646a89108983130448348d58faa2452260c4c10a171f843f58920898324743f087d7123112f625e84c10a1523260ed84a0918b43246c583991ccd1cb6328864b0c291cae80e899a8d031cac340872c917722ec6458b8c917744345a787e31689229638a91a480eb1b7c03a48918cda082a0d3c61b034e2d82440c103188d21e6852825090eb31fc1378e1e90c341e414986930721212647888f700f5211e02f878e902f08d47c748138c4e2d92405c0c71f751ffe0c68b0c8fef0634115822901be127a3fac791091e23623c7c3fb08c11dd61fd81691f011d7e85f90928e7f0f9c3b146e396b21e3a36cc79314e107460e8844e8d731b443cb8a7103220f743fb887f047232ba2d7c87f07bd09ee371827a8ad7032c2b585690b5d17e67308e4704da388a2dfc6770c2916ce0c188ba8b5b3df419c45a18d221e6c1c983dc8adb197c2fc45158ef205a480a83eb1ee1142e33685588a0b018c7c144b99d22355417d8eac88c717442e586530ee911860b487808117022c54143bf831a08cc7a981d519b207221cac66921d90e0e7de887920a50e060de81af0c290dde2dc904484ff018411f42778b4e251211fc6631101069e65a81a6807b1ffc01e89428237188402e83490b36033408d8817103a2294462856c847b0dfc1df4157896e3e1451c408b95121fac3eb8a8a808b1a843a4871a804328f451a87eb1475000614c86fb1f960a7c1528001008a08f45e38bc91eb236dc6698dbb1b82080c0f781fd1ace11a40108431085a055c6dc813501760e6463481c7033e26dc38189be80431bec11e8f59053211a420d8fcb054a334c022829f1b6e36ec0008dc103fa359c0f7820317922f1c3708377086a055c07f8135024604f46348d3508c2370c021819f0042022c13b827f1b8e212411f880500c90dde11e8dbf0df63d647e582a519a601146dd81fd1ace36e41cc84ab15850dd62a68fc2867b16142df431b8b061ce213cc6a5203508fe138823f063636ca13bc08b0606159c409827e847f1d441ba423d80023f2c1528fcd1fae3382022c0011f960a9414f82a30df60a640228f59049e381a035c06b01a1011619e897b19a601146e040758e7e1ad42b380d10e5201ae4418814808b36dc5e48bc70dc201ac1bd83730e761d441738dc703fa01d4022820303de055c23486b5086a10c46dc8dbf0f9a0ee43938fe904b9055e01b85a1201501ae6db81571b86016c07f81231a6a022c021806b0e761d446e383030ace034440a88830e521ad40fe807480d708f403581fd0f521b6428588c880d71a94035423d8d4a2024035c1fd01762b42000cfcb054a0a7c14c8cd7000201ac4bd80230d3a130c3708db719a6055c6e1852f02de22443fa886111aa08f41bd837502460b9c69a808b1c2908f639d87050f8233946e4406b8002016c66b8fcb054a0a7c14c8df31b6e334c6dd83831ace071c0cf806b1b6620ec69a80671b86055e3ad86b880cf010c011869d09ea05bc084806680d7359c0cf82a519a60a7c6db80230d3a130c25c804504e2055c6e184f500d605ba0abcd67033e1d6c09e81571b7208f46e487e710ea0e9c4dc423d8d461da41018a6282af09c40ab8399047e0a6402283b506ee0b9c11e883d101609e413b8380870737cc7e582a519a607f466b4041a04e475a000cfcb054a0a640008fc721a6311a000c2991f960a7c1528cd7067a1a743708db719a631a409a802b0002145402080c5238207f465991d880833f2c370869d19ae0a7c6db82a519a600042898dc30a5e13cc0158135097208fc69a808b0082012c03d81ad0322062c6b3913d005236cc263804705f62244430846304fe055c20d88631b71010614c8fcb053e36dc1528cd3008204d41bd40419f961b8434e8cd7053e36dc1528cd3000214545e38505179218548438d350a26370c01581350e761d446e385670606) (ReplayFast.packedGroup 6 0x39441cc8d82981f13142cf9022981b146c5c14be7867e044c0838cc2876b0ed46fc4bdb8502022a20bc7f9082e29f443f8bd8882f105c3fccbdb17ce37dc3fc83a51b722d2c6fd4be787360e5c1cc8e0d1b7a2d2c6b84bdb9bfa37d46dd839d073e35bc5a58e028ff337d46fb83a31ad9111622287f908952f666de8dbb0746359a53ecdbd1b920e946dd441794fa105c4c28007236129f601c91cd0d1209423e9c7d314f61f5453e407380e6071a5dec38f16921dac5384ba783aa3f725d0c18d046607224c4c8c11c91121e14982130522079432d43b99b6636fc1dc8db888db11b44c48487090212345014487890e27fa5cace771c620a946794b5799de0a947164b5583e62ada5a9d17704610efe31783be913b066424d902e8ddf18243778f8a89f3188c44e8829202613e2515c69d004e131a098cb530c2a28ac09881230c9e18fc2af8b55059a093a5aac12d178d28ae30a8b53025a194c31f8123026204a480b85cb231e28aa5a9c12d026218545ed861516ae2e8409181310c9e18fc2ad81290a2e04b45ca8bd909ea14c45aa8b110fde2d4a5d0c123025a2e825abc12d0c2a048c5d08615174e04a409885170eae048c327863f0ab604b42048bbd172a2f6427a8b56977b04b40988bda96af2c445a987e116ad2e9e30a863f0262048c3278c9f0e5a2e9c3ab855e974f193c2e785cb0ea21d5c3528ba709b2138437c80090d9d2e9e2e581310246193c31f855f06e21fcc34384d917331b442c04b8b800237125a6c6270c292c1665587c1194d2b3e3138ace95ab1a8c7e04acf8d4a1a8c2f14acb800e01fa55fc37101152aee7d881c88d7f1afc2784a8f8c5242e2522c0390b2d26a616d88d3a12e022a455c2dd12aa022a44bc5d1151d1f263178fc8881310244558c3e8f3b0c9c5ad478b86462d6a3a0c1bf01051c2636385808b9b0be41b242c5858a022a22ac7410dbe14dc384444d848e173c2e686ed1f890af615e808a881314c43ce42d585aa022a0aacbe714c22f9c204845518262e642268c0f0d4e1e2c2cb8c1b049625ec7b091d3003a2e9c14c82d5182e2ef40868c190a6e055444b8811015111565cc8be708120f943e48bbd033e17f430581cd089a303c1398455174e10245f3864f0c7e25ec7b082d5182e158460c853713511f262e585d10c1617f401c817d03e6073a1b0cac105ea09bc1b04509824e4702204c409174e11565488be6881302842268be708aa00e4930840888ab0284329863f041911365f388d30592194c32885cf0ba21424226839307220f0c225444d97ce234c1648c1518221f243288653089a0b3460c82cb174e193c31f8f61182e158429b8abb157e18fc3278f610ac2115456747c997ce0e741cf8bbd1696306a284cbe711a60b3460c82c9182a304c56a8c1b074a1f245228be715aa304c2848b99048618242fe8271181a1af43538acb22692b565f388d305960b24329863f16960832469c8d308122f9a469cbe70ca618fc35390d311a60832284cbe722922f9c5828b4b18362b54609864f0b9618fc16582c9059a305460c83a50f92142460c8ba70c9e18fc60b85610a6e2b3a582cbe70ca618fc582914917cd2b565f3914917ce2b54329863f160b0b2c164820c8a131acc7b285090abd2b5601785cb0ba206ec0be4ad38062102a565c7570ea21072560c2f52439160624e85808f17173c2e586a30f521e2a034c043020e01a2521c7d905bf0b7c0454a2b8c9e172c31f903109b5288e01585cd0ba2023c905499b8bfa46f20b6c10902d901d6082807482db14bc0b6496f8d6a441c394cfe90e51254e11b814c924f0a6c69248ff91fe249c68082a31a1d249e15682a51d5923fe68a8eb105423b72460c8c105560a7471b48c199f20a7c67448bb85563012459cf691696178a455c53718711f6635485fa880b1014521479d8a6630ea38ec5cb235d12763ce88bb093a1f6438e461b8c363eba447ca230fd628aa2c0c49d0b011f465078a090faa283238ec7d1168516065a6924d168115ee0fd865a8a8b13d44b7453b8cee181c2bd865a893b22ec3f087db0fae2e2a079c09701e50de62d188b28387266408cc7d713350216110812d063a070c1bc87570eb61d442a28a2f04761604292857b23aa02147da8221063a0de43a88581094604b40e187570eb615140638641010a0dcc28c849d067e1294565871d1582198c56a91a7111e28e40b188c1119647f4450881f014214ec08c84c512a5223e8d39023204222ac3f587728b03070c1bc87510eb60c7409682210b02025c0478757145e165c1b9888f05c5151628e8581011e19b42af449d844204b418e81c306f21d5c3ad8751010a23fc2a286cd0d8e10f4493823b093a10345384545844204b418e83730a8a223e23384a28a8b0884096831d03860de43ad87510eae021447f8373145e165c00a854503e205f417181b9012e236c2c0843b123d151672c82f70786104217bc88f0a8a0bdc6c04acd962a131459b48ff84420c743c484a315961292042ca2f0cee172c11d8ff1230e18b41bb894f0109236e46d88ff16092b2e1bc87510eb61d5c41d81c3063a04b411086cd0d8e10f4493823b20da1ea40c883de924f130456580f30b02004429189269597005c04b80991e9e1be4493c69915be129200ac00f002a03ca1bcc31d025a0de246dc92711b5))) (q (q (ReplayFast.packedGroup 6 0x5aa263c1070b99029e3d284fe804f009c05384c6959b06fc0dd8204956b1aac80d4a9f8f4a0f42532c6a504f23e7c10649bb95c62a7c12b8a5887df26ec1f78ab486bf18743ba435d959a2c821adc35b06be2cfc1ae8a5886b726341ad8964870b17541c249dd8d0e474a4ecc05d14c9272601591c086f70a641bd49618dea2dc2491c923139201844d3492f925e44bc06480cf12c124be4978a07019a27d24eac9d913ba2752532c05f14c93dce03189749ee324a403089d49edf05a430e90889ecf057c32d4f5d979e248a7acc48b08fe2bea7a6c1d323d53aee48f824c8d131a247b347bd8dea1ef2628c3ff07d52d1e890877a89971af42654b0d869e36da3cdc79b161926ae4d586ff0e022c9a4d5cb470e062c8a2d0c9ab0b42099a42fc371017a217a5e7cbcf126a018c4ae4bcf80be017452845798af218524fbd1e913ee289a5a9c67916a52f2e6488edb09ea3b62564cebb131d25361a1835312990b9645882e492a325444a6834b068e24ea056c0ad029d0b3e167808a8ec70d0c3b148238b562b220b5c6b5104500a6014816a974f130485949bd8f2e26f20b6c02302d9118e31f84628843182c21047e9970e1fa259cc235174d28ae29b8a2a90d30b348624375806e0dd235cc5b910d115f6324857c8907103435c4071a43601c211ec48304791a563168b388a3b147434a497384722f3a426c46710991a7e307897282d71a7c0b5491986e22462555c2331795233e1238aaa910331444678107110116b661592310b59342e3618d0a83cb07942908fa89e570fec0d0456f8e4a15ba783cfd515751cbe39782890a452aee0c682371f0e2aea77fc5a1223d1a6e23b869a91db3d3c0e88698914723b41fd88368a73228c29c4ab587f62ad277dc7eb0fc2267277bce15132116b661585ac91fb37d477b48f18b9623c447e4df58fc237d277bce23144d3b567d892269d733b5475c48498b96212275dc35914ed03de0f0867901ed0d7e1af91fe9baf1c946eb495b8fd6256a07bc79701ed23ae2e588eb0cd2066e7a7819a81af1e5c31385cb1d760f72004c0d700113b563eb8b0116f93b0e2e592111ee53aee25383e29d732c045bf49bf937e3a6a75ac245048e0cca759c55d1d631c5c0454eab8982429a746cf9d001112de1fc84b69caf12d477d4e4d885e10cc1ee4e3787be17ec3bd4e2b8eaa1d6c4174e298f2a1e4c4524df58fd628b26f4cdf51bd1388e3eb8a2493ef11f423f89f69c2b1f5c4c74a818fd6267251dc5a316d525461ac834b1475251e4a3834b06a62a024a3c94706862542708ce110fae1f845b54e1196da1fac5b74e0d95da29e412b8aae95df1f5c7064aeb95de1f5c3f08aea9c1b1f844ef4aef95de1fac5764e0393c61fac4f04dfd869a29e207bcfbb01ee18523fec7970ff937ee23c86309bf3063c03681ce8457126c0cc822a8ef71854361877a970f443c5c34b898f2e06442068abd07b92e1e5c387eb0fae2e226fbc4e50b1a13da6fac4b5095637aa6f4cde7095a37fa129c2530525378e6aa8f991d59356664d8f011dfa3bfc0338d589baf033418642dd85ba2a441704dd1801e062c2eb49c3938637f26e5c2dd23be0b824aac2dd12a9364646082de938712d46f449bb93760f9c4e144b7869a12da6c5c5030dc50b46168808a86b70d7c1ad893a97c7050c2ae46f98d4a13fc5f1456f819a15ba291c5230df135fe12b8eaa9ae316f48d64d6f8b4625da6b6c3ff20e1345e8cb82948c0743ac301470f821a379a057c0af0a42079406a92568cfb1c3c33e4b698c063d842034b678a9a0b925abc0f106712c7e7c5861487af0f5c58f49bd8322103468b43d796ce1fac5b443d587aa0f5c37149af887210dc459ca830cb51cce85f88b32362466a07bc0550c0e196c29d80f689d71ccc2754905805e19fa2fac9e1080b1f5c4ef40dd920a1012004c0e1046a16f4260800901ba26bc3a885f4935f053c015814c934b444c4d28a7f0fc229da4d2c7d70fd629e21f5c3eb07f60f9c4d243eb948e0fac4d3491b93a249444e5491796022cda482c40307f60fe44d74009846a03842de85f500121d440a740098486002400880e11ea606640c6840f01021b444de8dba90372d5c73147fb922e246c3eb89048beb03842de85850ff6195c2fa40dd81c2006c40d917d01b926f62018094880b100c4de8405158933f67398e4b054e33f2695cd7b0752392a433c1c510cd30566628c151af533b66768e3d0556395a68ec0b500f218b47f991f9233134568638e2a9a233aec17c8d4e9a1b1af49094d0b98560cd2684cdbd1b6e0a6c6da495581162554684829b055238da684ce49054638a247fc8ff0115340e6818d091a1a0aa468e4d09855a0a9c76a4d039da2346c1558f009a0305a40d34ce98f521b5a30dc6630c35339635b875c985713046154927829624843ae48ff91fe3394674829d124d33a66728eb9054e3422672c2a905560a7c68142f385e63a32670c3a71b910e2e1c583e2951726ac1f0815b207126266db8a8b1b892306460898896b70a3c5ad809b0451331e6c882ab198d327e7598d0b05563b0a3afc75f0bc5274e3cb8fc107c126264c489d319d530fe67e829d1c7530ee60382ab17d9306e3cb83e098332c1c32d4c179c7e43dc6bd4bef87362fba4e2c9c51c7d305614e8d78982705a41ff8d7e9823) (ReplayFast.packedGroup 6 0x31346538ca909c2328c51586df0a6e1a7444942f9870a31346538ca305f22c1429b8359164d0e160868bab1a4233746668d2903660e12369c93512be09cc8ba462d9d3245d413789368aaf31346538c891936328c13684b50a6e294a2a7cc4d194e14dc65145438a223134088800a8a571d0c29585430a22044c08685650b8e348a2a1c97f12ce12d48ba452b989a329c64d8ca3096a14dc5914511821a349c692855719fd041e0838c4d02063152170c2e111fd13865f08c4c820f041c0868cc082d73c8c79286df19563c940b58ea488432c143e0810d1a490dd62568e5686d301fc041862f13f50d9e02880f486c7044c70442f998ba2c146558ca30baa29ca02fc2f913b2017c3ea8a6685f326b43ea89b2849b30c461485d5177d046608c89990fda263a08cc7e5023108264b589690fc625920e1cca322e232ac58285d5167504ee8938aa2824b0d642568125132904ce5488022824b3c4c3e08f10814f1af43d68a9e806f344417782ed1ac5008e7208023105e1d0c053829922ca0d3c01b813b0386387c1368e5b026639bc5fb882f115604943ae898d132a1f8c3e089930f5239ca092c093005604943368fa51fb6150c2e68513009e012430a833b0f4a05bc68b41c3814e00dc09d9165105e22ac05d804d0056024c123807b00fe480c31684c100363d2c51885d1031605848ee8abd0b0104ee417805b053222ac099825a806f20bc01b80bb006e029c73888ab004621d463f82731cb60d9486c87cd22ca1af42108299188e0d3c3a1882f17ee2be46de89970eba150c0498747160e24c40d28990806f029c73888ab004621d463f82731cb60d9486c87cd22ca1af414c8c471a8a39bc1a7882f038636f409d8e6d02da00dc73541c393061c0c4ce40a7905e022c061808b0e86008c41780a71cde070c70f826d1cb6438c73582f91a8a08243ae824d1cd90be6015811f00920d8a0e1c1c3014d04ce0998dbc849b042c29780b912fd082609b85cd0a26013c04181bb037e17141048588838720bc59f81c2814f39c401188750d7a22ac2ce8bf9105e09343ae8bf71cde39b463f8d4504e605b472d8e6b08421a9413c80a70da50936011887517f21d0c41788ab049a0da45fb8e6f18fe351436f8273020e0be472d83750d7a108428883651cd639a434e87cd095a0d9c42c885b116e22e434087070aca1f046c58e730f4a315a1b4c24d004621d43a1882f11560dd435e8e6f18fe39ac6a286df04e61a7408382f91cb60d9473487cd095a0d9c42d88b90e0e1f0473986a30f521b5c2e1872a86cb0c848a9424d804621d42ce88aa8047390401181c38eba1fa2011c82f049a153c2a180231156024c1b2829922ca2fdc63f812503862cfc5fb8093067605bc58387471b790d964178069049b39c4011882f049a04ec09b8c7084b741540158c7e849b1d0c011882f1cde31fc36f824d04b635121b1c07b037e36f212dc2f9167e144c70f896f0aca1712126c02318fe070e02485cd105d008e0118e40824b19b445e40698186022a011c023105e02ec0928e6d022601a2092ce410e86008c417854f0a86153429583631ce204947378e6b1a8a1b7c34e810705f2070c70f86b5158220f442188e31172220c42c87050e4e1f5c1b441c3905e153c05d8bf701164594455882f012622f419090d90f9a12b44b64125811639c48b28743115620bc049812517ee39bc0e186df1c3e096c45e41c38f1644040e181e104990d8e847802283870c8c85540239c8220bc01187430eba1f4a01bc4c101261a9401b827909c21cf482a8f3f0b96053c541874680d31d0c3ae893c80cb044c0838d5e804739041b283750e860d8c03281c30f5239c48b88ac11082201c7378e6b1a8a39cc01187c100d229ac2628a7286c70dd41b1812506a222ac09280930e761b742b28b990b89096e35a82e7064e096c41f90d88e531ad4394825a8e8f07e40f3865a8e7b091c7a78b06838739bc7388d450dbe1ad456082f5020e210c471888310b21c9c1b487db1b7a04ec0e146dd811622ac39e8f2115820bd40b588430dba220c1498681064e1f3486c473d9ce2155e36f816a86c739bc3a38e6f053239ac738869d0dbe1ad456082f5107a210c47188b91106216438387270fae0d8a1b2c3650aae022c42e8edd1dbe1cf44028a6890bb1d0c2ab808b06ca29a473788058e0629ea032c7431cd639c46a28e5b004601922abc3650aae39043a180b9098e24f23a1c7470e863c821b2c8ab06ca022c7208e6f1ce2387c6238d4505f2201435e915104ce456412c8a37001e1c0c48140658086041c17c84b500ca0da2402c32121b21f3453f870314d90d962ab83651c3d131e0838d4486cb0a6439d837511561af449982e7064239047378e6b1ce235142638e6906ca1b7c34e8023095a217452088050f8201a473984f30d4633a21b2c10706c924ce7208e711a8a041c17c80b91265155e455859d1c3d131e7208e6b1ce2396c6a281070046131c021806590ba2014032819f1b0207c46de451d862a1bcc15c40d18086042406842b98572418a0f1c5570a9223a40b786ed048e41dc049802b0aaa1a844c5833b0092047c0f1870b1f521ee435d8f930a3a3f8a4c5c6a1048e41dc026913d0b3a00ac47481e31315307e0dd90dc967f01342e645078a0e3da22e6c02b026e307a0b5cac11fd2)) (q (ReplayFast.packedGroup 6 0x1ac00f84c7056a070c09d8f610eb610841c28f16898f25ec035438588420e142988d2488ab0d44035801f06da0dbc127858108aa070a25aceb9122d11563ad91490da210842a78f1d1a4a151478b435180d631ac00f406b80d6007a02fc0a91282017c1a8437584c60994006915c80432bd401087d716bd02a61ba80a900c62bd44ba437580c2017457a8f7086a349a453b413b827644a455687e115610a062e58b4c84f339ac126c24d098a3ae2035c75b00d60dc41b7808b04f20b8c8a38281185e3c7469285810d9a1b440e185311e2e136426e866b000a22f2140c45504f301ac09c875b0b021b4413c8351038501ae3ad873b06ea0b8c14082e706260c4418784b51e423c746928d611e223a8c08280870ace011c3e6806b0d0112d625a8e6c85c70b8c483428186e60dd43ad84551e3a34942638d61020a046436686d10386150c2988f1709b213747cf866b0c4e2d940038da923fa0a043d4898521e5131e3ad8f1d1a4a16040e186cd0da214c478b84d909ba3e7c3358a2f03aa083222ac455096b070c2998cf088ab1d6c7364421a3e214cc2978d2086eb39bc3ad858103861b4413c8374870b3c7c75b830305fa357c41d8ea086eb39b42978e6a803f007c3f440278a6e009a010caf516b9007e010801f0e9e3b6c76e8e411ec23b64297816b03850d960848d5486c707040d8861486a3382c703852f1c110d2e3a78a9106950d163c18c8c85231de43be42098172022a099c299052100863f4801f004204cc0b5882e8267030c05d8133068a022c45590fb0652436425685430e9e08221a2c3510a860d1409d43518116251c3f0894c869729840a5428192b2255a054c92d12561f54494402180421604054801e849b010c2628916833f458c59a41258a863bec77b40a985c220bc3a786cd0da2049426c81c301522d6411a819f0e6e0ca41959191029612b48a48043122e0a048b584fb140d067e4178239049a1ea45a5917514c2067c25a891a849b08e441782430d9a0b84379874f09823e2c35b8699049a29842078adf124d09363d791750c0212d4126891b15be314456140a9863612b425a8eb9232245d419487a923a625440548af50b3e3c52010c581003e2a44010431b8a86245c02185a320ad0bce33c8d68852b0d3c2a1423d9ffa3d4a010c8ab048e1bcc04980210e6e1cd419484c115061d3c0e186cd0da230ac80d8f8b0b9e4644256823d0172022c14a873d22ca39ac0ed871d06ba245c2628af4847b12b4455832b012608f42a180bf00ca020c03f862f17f227ea11ec8ab06521bcc045829521b208f42568542804322ac379824721ca437c0ed80b9017e1d3c67281c31e761b34368873906360bcc320802106a23eac2c14021919a2c6443a802112820d2c1b18a5114b2167c65242f385e60d44041807f0c5e004c37786990b9e27ea1a8c0651282150c43a89c322a6258a18dc73903b607e4179831b0c5e13043778f4f0d3248b434f85cf0af10c6e041823b00ca3eec4a0913710e90bce2be88cd16323ea443a82f285eb3ff411842f38a162402104ce6d0216351208cc11904110bb61768d4f05d23532176c2ed05e5096e1f187991855093649086f3123e0c6a11ec82f11560cac14084c704b501960328ca50216315200fc01f0fd1008e0ca83de803f008c0b58023003e1d742838ed91dba2a44687853703873844126416b826605aa0b3c09701ea0d9c3cf401f82ce007c011816b82d63d845c0416b8b2e3d844bd80392475059e00f802302671a9c061904c820f062411e40a59fca440a00fc02314c2007a021caf51629007e3f48023020e1d742e18f690b1603fc353813305c21d0c2c0812505ea007c8e987a9040a08e40978043095a3ae46d283650a2202940548e1082cb1fac3f08b6e815305ac2ea8f1a814b348478c8ca31e2e3574155826f1ec5010e48b824d123605ac78d816702ca070c2ea8d211e2e357415587c10086021c052890f1216203200fcd1b1a06326c7818f0122ea3bf400f80a90d3a204446b845485eb3da425a8917049a0bd4522820485eb12d411c891b033e058c17a8a59162a09cc65c42f5981e2bd2126cb2716521f54590419f82d6067c2a7416b9b52333429b8da6824b189c3358732820f008c353813305c216040b584f30c561b4412687a923a63d841a882990e8613842f481070efa24f44b3826f068e252409283210a21041e3a18107021a16746938d251a4234a467f86df0d3a108413782f522f62902126c6d109e63d843a184e106ea043468d84b504e6296a0b5c16b0b02008c353813305c23da429587a90f5a474c2f483850efa155c5e0824d0a2209bc4a045119d4a3a7c2ea8d8c870b3da43d686a723a61ea42f487a50a221b542e385910d76002c61683848a57008c7b4816b02660b841ba81070b3a14ac288c5c50eb905ae2c08023026605ac17cc6d10fd105ae2b286a705c23da428887a90f5a1e948e985e905f205ac2abcca3160a26020b5c7a90f5a17a433b85650e8609340b5894104de3a8c74f87c11301150e82c896a849b1ea43d685e90efa09341b280a71b4a2e242568f5c85f31a9c2b28f690a22474c33b8743020e0be42ce85770a851446288837586ea31346538c9b194612d429b895e86eb1b4c25a837522ea18b41908937068e252a288c743020e1674288855689c3) (ReplayFast.packedGroup 6 0x122c4cf431b8ee647ba126c48513fd091621c88b283cf066424f412181be487a087c66707ad030e08581111885017e0878cbe806f3a241528cfa803f030c01b883b018600dc02989eb00be030c01b8323003e26a42c0811f13920914511802b1d8a34340c88424803f007c482805f818600dc02989eb018600dc0298245003e079c107808f089616043f484c10da2048463f805f0c5e10345188fd0824304846de41e7879e112c0618037064626a413085810f2e13043f4832d134a091400f90c50cfe3d8438b88a50072070c0f3840d0fd2160436887a90f5a008405485e9049a328a0f3c1c30fd2160400f86d1068a1d540f3831a879f00dc071844b01860c8c4d482610b021e5c26087e9065a014c122801f218a3d8438b88a509720f141e786d10f521eb4278872d0edd12e60e187e90b02007c36883450eaa01940f382ed1e29112e0618d0d006d019604081c2806f030c032803722350d8e342836285771fac4bc427983b6112a0f3c1c30d6613ec256851e8103093401040378b02007c3f484c10eae1a8406186bd006e09143688065009a020c89e807f081a1f24017802b13521bb419086990ed21ff2032c01f0fd21d5c3aa8065024a00de15d80370272007c1078dbc806f020400f84b9057641dc01b813a8103160425c87e90982007c15d820f0186091436881e704be09e44c5802b067202041e5897284f3097c3aa86a1098209140a78bf9016a02ec05c81f91fb23d2c38f85d10dd1079e36880210eaa083c89e814f017607e40f381f114ca070c8b4827889731fa43a4801e85771fa425c82ba8aaf0bb459043638d1e1c7a15dc2bb06c6022c3f485570186007c3508755029601348a4913d200626a45fb914f079e1bb42c0871f0f5a4174484436385761fa426080c3003e16041228e290d7a1d543d486d1114a052c026913d183e0f148f1876e8577156404587e90aae13040618245003e1af43508755029605340269149227a26a45fb914f0dda0f4c2c0871f0da24174278836321ba0aea2acc01f0fd2160426080c3048a38a436880210e2e070c35e8755114a052c1a290e3049a298473545578186007c36087e90e9a1d2c0a5911f064a24144d442ed85da167c2c78b128a9f164c2d38b2c8a8b06fc207415d82ba218a061c7e9003e1d24061452b8cda479a27dc4fb1a1d147e7878d1f0a623c32288c7d51219142e0c98f9c85b7075446442c1801a41aa0f1c00710c505ae0168c1f21e23f94007804f0502193440740c382d6030c160801e81871fa42c080c3003e05ac37682470eaa1b1c2268bf91cda0b6c0f182c70e2e438c0e18e6b0a6233c20f1c01f17f21bb4350871f0d8e11343ab87550982078c123850b04721b1c22687570982078c37682470d423e2c34c86d10a22189c1a2878311e2103a288c66d0eaa1b44875855b0cae3f9c106450b829a3e3c0248fee85b71b4401086a109823e2c04183690c5e27ec015802d05b61c5c0e185078b46167c25ecef70a850b6e3aa84c10d421c7c15dc66d245d030e15d80c313490aee00f86a102d61bb43ab82bb0e3505ae16d8a6102d501fe368807e82d71fa425e8581003e0b6c35687550da22694010816b23a61ea43d690c50e2e070c7b48bcb0bd212d4126851104de328a263c4c7040913ee76c85311db513866668d210baa34a20b5c16b19123a641398e90897b007c43482da85db2c542c68b2c85b71fa44d282db097a030c27d813b05da138408f8347157113ee25e82db027613841a4c3470692150a270ce911d5a0bf476f42db934a007c3aa8e6d097a138416d8337003e1c5c2c585810da22c6455a802110ea2f2a270c4bd066e022c84b80c317322c62263c20d03aa08ea25ec7e909731d5c00f44158a2605021b2c26504c61a1420a4037806e378a032c06506ca324222ac6cd0b01109613687c886cb0d9476d404b809623ba176c2ed097109b63d087a704d90d9e3d287ad1f4a09b67e9836882d705ac137826d193505ae64882711da104664b580611635030e43a8e4081833dac4a1868711f102ce3218844814f191481b406b9f6e3e8a033d1690f19010e0598c7e803f1fa400f816b00d5007e03382e300d6007c02182470cda496c3ad855f0aba192432b851f123e08345cc803b0d4a160421282410d8e3e2c4759187191a2b7c207404380ce0b8c123806b003e0dbc18883130cda496c3ad855f0aba195c290820b041a160401d86d105ea0904212918704750086010804280cf019c3a8801e80cf2e64035801f0eb631ac06180bb018219b41b984e108aa13ec03382450d7a20ec18b830f1cd239b46a2810902321b3420e85430956029c12091870f52396a053c19d0ab23564324840d014d019e035801f09f6138422a8c6b0182019c12091870b0226943d480b39272396a033c06b0186007c05d837308aa1d6c25e8c6b016619b42ac8f3d0c9e192428f8067063a3fdc07a83670b02004402a84c680cf06747368d451cde019c73544fb80d602ec270805f08a91386035801f017631ac060807f010600440c7804f09c209046e985cb0bba16043d08bf90c291386035801f0eb612f433685590c9e192428f8581098f1b343178b1e88ab007c6358c7e80d7007c3a8806a88430f0c24f43859c9e0e646c04351880603741ff89cc856b0994131868500063db2035c45506a2))))) (q (q (q (ReplayFast.packedGroup 6 0x43aa3e7c13517c5099e19082668ddf39cc74582a91c951a066958e408bff0fa42008ae48af71ebc2c04567855a33ba1f5c3eb07d20fe41ff89c0802f1304336801688d311cc9078a0e8807117c22d8a5e86e3359c6708dba86c71bbc6b340dd8806037452e433d84e631da184cbf317de3022181c30317490c162608ffd156d088e85089b904463cba181c29d17d90bfe68a8c1719b20e643cf416d912e3d9a068c5ff11b9021e1b8808b01a2021c40d87591cc20c0c182408781a233bc17f83710116021c73182ad1cb610bc23440d186de0dc45fa8bf3026a04f40918c7d1cc2350c18180d1010e024c15c8e651cc602d445e868702da2b4472f42ff9cba0bfc73081451b750bfe17f83059a8604b46dd40878eb243fc7308d431b760c0c0688e65010e0c2c72e83091c3a0dc41b78bf317ea084c045813919de0c1472d82ad1cc606ac3e7800d02de099c3368362860b084c217828f0d06026c2bd430386e2022c7168087060639943a688c91035021e0438dba81a30dc4045836f0e9a14748678e6319de0ab417f8e5b085e3972043c37101160dbc09c813f19de31f404388d104261d44063858b0e7639942c28567153a034440a88830d021f8455442ff86e20bfc19e8dba85ff0bfc1828e2c867b04e41b8808b067a23463ab881a867b0dbc1b880c70b16084c3a8833d1cc90c16182830b1c3a2bcc73248c9827236ea45dd09d085a3f5245cc4c10d8e229245bc08b08d2425a42dc4c10d261e8c92e877700cd1e7e6bc829d19891c063cf8dbc8027004c380429f853e327c42d85d5198d0a7e14f82a51991019e3498067238522ce31e864d040d22ae46c8c3b1749227e6bc8d89054a3312449c1fd03e6262243ccbf517e20e645dd48758cb61a8c2fd486997d622ec5d1470194521c0450d48618e42024c0f782031831217633288e690b73abc68348598f462d547ea862a90af30fc72548458f2e127a421c4c10db63e1c3bb4511908614421abc35701151e8e42185110ff50fc6119818d0cf2172c314866b151e461c8708cb303920efc3d183f090871fec3f59228908308cc207483d8eb20b8a2bec3fb08a615f21cbc7970b010e161cb838490770d3471f4811848e090c8e388d2901b031c48a48078982091c8344805a18a250c01a82e08ffb2f1c6dd8db31792129a3fbc1691e5512ce259801e8fc712841268dbe8fb738f472583a11af51f567848daf07463c4a23ec47d13e62a6c23f8a9888fb11f423d913088fb281423e8a0281b308d406c452d84723ffc0eb450d8cd6237c5b245018cd6189c4d140d99672036225fcc83097e14b21f8c5010a1a185204ac3f101291f4e0bb91788f77091c83946d58daa385c1818d3c8dab0c2417e8d3e8aaf1b542ab47b7997a0ab46a4479f99a60ab46e2478b83223bfc3c5475f9b6e0aa46e2424f849e1d7a05ece1319a502e605c80bd11210fce0c183f28f17064454583d88b5f3a7476b826f1cce298465044cb8f2e064426585af0f911dd6320920c8e8727845858aed16fe145456c47358f062b7a1cbd0f907460e5c6be40278d3a009a397c39f1d8d179e0ce89d90bcd1cae33580bf03e2268a393cc8f223a3a3a38dcebb052d19d633a8f4d2295142646d838d05ed068e0c081a289a7020c28490db09a5071e31781c70f5e298481343d78cbe19741eb471782d2018c65c41e383c621e2083c7b70f22041a172c03b05c91c3e2a58b668e0f1ea48b84705891a35fa1c1c79107051bfe1c888da8dbb21fc4c286dd03991bbe6dc83991b751b760078aca8daf21fc3e4461b958e3d1c30d41c7969632d40e346d380c22442316c62d10ae1b4a36ad23f2485077611b81dd15751a2e11b87f6805f00bc34541dd831a19e40ee8fd504520e3c07086910ed61a12308c3450d8e23aa0c9cb330fc62cc2004c5bd0daa18440c980088dab03847c38e8c8da71e442478c62888b218422246bb8faa2ba2288c51112250b967b482e48d6f095c2478e928d67166c537411b8e4a046a2b2c6290ac913f633184fc8cff02ec33f46ad89822342352c7bb0e5d00a61d080288d3f10343fe43458f260d122d6c5551569079675a85ac81ef066407b4017802e0792342c5d11ba119fe8b68d1c83a31eec0e846658fb238ba25bc45b096d18b62478dd68c571304816428d8f760a32312c59f12b91806119917e817b1c5c05e85c1014d17a66b8921901c61cdc39084c9066d12261b785c10eba1b1c33e447388e612220f3c2351eae079c45f45dd9b363bac2ea8ef28b8f07dc46045918b56169c58845838e06199c3e545798b2615e204ac413012a206a1f8c41307e2206a27dc4fb20a515f62388bde8af3251444f909a87e70fcc03185b320c206a2233c46701151316311866302d2131479887748acb06dc31245598322362c1ef451f8f2e064420683de89f73264318436b854a3542126cf370499043e332810e8583464c882802280fb07f465740138dfe1c0c50c401183aa0044009807c8023075403e82c100060044024823c815b0dac85380ac897300b484043f787d22b9a04ac3f7012900de01b8e3889170c8419188be8913122c24489f4883f107c6dc4301812e0c8c18041a780c6069a248cdeb19be0434639448593d24454525444b98de1c3c66d424d849a44445744425969e3d64506424d892209321e7c9d1138e) (q (ReplayFast.packedGroup 6 0x21bc3eb8aaf06861cfc5bf86eb16ea172c3358627049e07cc0fb8677072a21345b286fd90ba2e52375c40f1bfd0d563eb89e0856b189c4648b64853f14f4317811d17362b5c23b86eb0fae1de46fe82b50dfa10bc5c3836f06aa092c6ee8e051bc20a7a1aace4b04722e6c0ed87a30e0a19b405d8feb015e0d540b889068e0b2fb45b6885d0e06392237ecdfd04722e6c0ed86fd1c860dbc5c346fd9bba38146f08feb1e521c0c5b642b594f20ecc10884a5155e383437e8de1056a1c1237ecbfb17fa472c71046eb9736076c3d188d7096914f608e87e5228104765c7853d023a2ab229ec79115ae0f9c0c4847708a20d0c6fd869b110a18e407d887311f641d4910411d823a263c3f4836f0a7919ce335824f1fba268c0fe898919ae4844376871e8a7b2b5c1f383b31be629dc1a68e3f1b6e08e420743c186de16f439b8d710eba1bac366871e823b1e44228818915ae0f9c3ef87e908ee0d4c6fd84fb0d362214443888b0c6618dc31c80fb10e623ec450881d24420f0433980c701962ab45b9918320be00840e185a30146313c08e853d0dfa1ca2421cf3503e6073214fcfcd053d1e2e1b687a3058a48d445246d784122afc0a845e9881a32bc79a81710f1501b62de836f01c642346b8892b00da476c65785e88d17234410345dd834a2cf22e3c5c71715170e0bd85cb0eee08f402a82f28a4f18ac243c613108a2ada0e8c17b14e904065f38cc30202344a095c1d1090d048611b812b02410a7e14f85dc88631bcc39c40d99c0a157204ac235012a07f43d1890d11762e6c10440958f4603640ea88d70cd6034c11a86db001219e410388430c0a089c04a85270e3a10c45cd87a301b208d433581d5040e210c11386db11ae02542e186d68a4f170c3d187771506149c3458b9b0daf2afc86e81468d1719ac23386d7049e1d6c46040958f46036411a866b03aa081c42182270332181436d877711ae034c004867912561ab40a4824f06de43743458a830a4e1b5c36880948daf484438f468b8e3a027c218868281a7075411a86db0f4619e42e0866d01763fac345877701a6148404f871d08724802345c235017617043458151240a075411a8feb0f4623fc2e080bb0d1605440168b3d01be424475889430356335a345c757157e0dbc81f8213046a07547f58ddd17150efe7d68932801308d400443679f3e2d92011c9850045072e36b838c80ef18bc33c81d5031a3fd434587ff093e039407588d103960efc0e4820700ee288c1b342998532243a430c29910c11d8614c8760811722e404548058532201245bc299116d217614c885c807b0a6401e40b98172022a3ddc7bb01151cae395808a849f0a6412742e585ca022a4bdd06501151c3e387808a8bd30a642f4444585321112090c121011502b6056808a81830a6406042b585320ad21bac29906e91a2614c86888e7b0a6439e46a58d4a022a42fc85f01152416482808a83570a640d542538532094a16ec2dd011525e66e5808a92eb2da404546038c06022a243c299090d25ce14c8b5a83bf0a640ef496f85322a4a4b4c29922b11e7614c879c92cf0a6451e422d853208b248cc9190115258e5b0808a914b2294045404585320112332c2990cc9239e14c88e6818b0a64062495d85324132038c071011525664f8808a92af0a64583468385321a0a4a8cb2f01152536595808a84270a641094407880e022a4a5c2992125252614c9004928f47f40454945a3c2022a4a1c29921ad250614c91d0927b0a648db49398532456a49bd0e9011524d614c90fa92670a64856492d853242523f9c2990fe524ae7aa808a8e430a64390425985320962493c2991ea10b36166808a85930b2404542d985b2022a169c2d301150afe15f808a85870b0c04542cb8596022a163c2c7011502fe05f808a850b0a1404542898512022a15bc2b701150a0e141808a816302c4045437385320dca147c299051d1c46388808a86db0db4045471f85321c7a149c29905251c5638a808a917b0a6445e4287850e022a265c191081a32bc7a484ca922f116c31844fb88ea13ea41bc471106e3dda489c15517d60a6c5fb45d59af6175472244e189c2244c15382a91a5e34c42ea8cd0922717741568cc889c33b8427082ab1b523c5c2ea8f22921f030440241eb83fe07aa3afc75f1b7913063cb819507c1036626080d88a5b1304296450d89821432486c4c11ae91eee26087ba81d31304074490b89823c1a076c4c101d9077626081dc89131304244461189821842160c4c1058102b626080ac8e7b130439e40238982008a179c4c105e508f6260823c85eb130417a419b8982066a0f2c4c103c923b626088ec920f130476a4905898238a233ec4c10cf9240e2608f8a913b130444e43d389820f4a452c4c1114924062608bcc8257130409548ff89822aaa47cc4c11ff9233e26088ce83af13040eb48f1898225ca038c4c100e123ae2608fce8d9f13043674179898205e2471c4c11f510e56260839491bf13047d948dd89823b023bbc4c10eed0656260819491af13048734899898222620cbc4c1032d234e260902a91a3130451848c98982237a441c4c11e9520562608f4e8d33130434c401b8982006a3e7c7f914fa41ec5ec4271855a398c7128271190919a66248ce704e233ba0a1ce6d1d060ab467b4135828604d43e7855f0cd2) (ReplayFast.packedGroup 6 0x29fa00ac7e1002900be1598581005e061c0c080150c422b5c1fd81071f2220cc41481a9170e1b444d2806315e900be0c28015020e106c56b81911736160420682450fc22e1c3e484830da229fc1b686cd14c20fe42fd81cb195e07ec11c899d005e0d6460b41cb8f920914206862f0f2e06440f9817702e205d40e58bd30cf60f7c0f282c0830f0de400a41858fd60052087c7ef002b00543f4408d8eee268a00ac08d002a17d2046c581020e2b5c0c083fb1f2220cc41489a50a0a01363688020804b0434667401585661604083841b032210341228015004a21fc65781fb047200be351887f0ed218bc36e850f14c500963e48580802b1604206879714e2160403e840d048a005412781910f2e0f7c190804d062e0cb4017862f0f4600940f981ed11a2465404f86490d2a1b8a012c015049e16042068191020e1e5c1228cb50ee20f7c18b826106420b9c03e81d308e22b5c3d18451195e0bfc60b823905be2b241ad86fb1d621ed44528783021e2b4c3e5802511e603ec43d863b1eee10ac21484bb0dca02340c3818504f500be56b87a30ba2193c329809f11a200bc17f8a431189093e00a81070836084425141e587aa149446c40158b02091420681910f2e18bc08384710836084456b869f07c2225c0f28157009a1dec2d08c27002a0fe45db89e51275091620681910c5e210a0f2cb870b02041c20d848282af08e42f44107820e160203ec1f700f9041e0ab810705661e5c0c8840d031239343178ad70f921a8c23387e91be617ec36889a507f20d3471f8bf5010e1d5c3bd881b092a07dc5464189a4be0f7a0abc1e503121fac5874107820e055c0f2cb090fae2c2a0abc7eb0fc22c3c083c10704222b5c3d1829f0b96055c3f087eb15d616045c38e0308ce076c33586270c4206041fd824f134a0d340f281a5047607cc0fb8b65048a04ec23d84b7110a222407d8829240e2b740d480c716f6018c33b84eb15ea0ad42dd424586de0f045f6824510ba23020f2c467170e160431389a5069a2b5c335824f0fc2380c1fd87970b9636dc5e481e506de3bec424805d18d107962338bc902761ff44268db500020bf46e2874d1b8d055e2fa8467170e041c5758581053e189c4d2834d15ae0fe4335824f159e1cd410884510302055c25b88a3110a221c319863901f623d490380c7055e08ec0f982550fae0ba424a836f03c90ba62c091690cd6041c5758acf0e6a076c2338b870b961e8c09d8add16e619dc1ca84eb109a047440a82b50a461a62157cdbf092a10bc09d87fd05f636d212acb8f0b02189c3358b870422114411d81f303ee2d943b883550f96160c09d86fb03862b742db8b7482af0844235847f13ee055c12a823a853f2b5c157829f08fe1f5c25a89df08ce0d7c4148889096e2692159c10715d50abe3f087eb170a197430c87ef0fda2b5c22889e317220fec1af8169104e20a4427886b1e8a222446185d91ff2130c2c58b9308ce076c4d2834d096e0eac235837d055e09d422786430caa0acc3688064856706942ad800101420aca157c58b0986114415882af0df614bc050855d03850a7e56b89e116fe06045818b8e84ab0dbc0f98b8f0cd6119c3d186270e6a45a41278f970d5e079412a84d71bfa1c120abcb8f0cd6119c3f28b8d0c4e1e5c127815706de29e44c8805d1792212463441578e6a119c3358627049e076c3d182e91322055c14f867309a20792174cb0d14f10a7e0ed8fdd04ab076c06d80d51d561ddc0ca838682af0dbc0ed8feb015e2cf406d8776823b1ba4355871e820f04742338ad707ce11440ab810703131f843eb8b0882af04742338ad702ae2c2c7bc8b8e82af08441d9811d08ce128456b83e7031211dc2288b870fd62c3c1bf81d3106e407c19f8831106620d443e8877114e108c2138ef9077609d417486350bee09545588333066a031c39187370ae22dea03cc23900f219fc0a4411d86a6114456b83e7023a1f845cd8343053e11dc10887a303b608e446b87eb170e12d4244836f14fe0d340ab8db70b16092c7e38150891318bc1d984a5156237fc5ea8bd7094e433453f435388a22b5c08e87e117360d0c14f8477091218841a987eb0fde174c32e835f02d22094413882901f63d1444492210bb218c4063833f17221b442ee8064891304741bcc7e11c050d4e08e87e10fd61fbc25a8b910686189c2e5811d0fd61f845cd829f15ae0f9c23b83b304221e8c0ed866b049e0d4c5bd8677072a0f04252884d0dd607cc0fb86fd1f2d0d4e1d98343023a11443358627049e1fac3f0829f15ae0f9c3b1813b06de103c41d8a7e868704743f68c8a853f04743f08a81023a11dc56b829f122e221407d9221018e223446384510d3618cc3f083b3042213ec2b4866f06a60d0c5c343538fd62dea1a1c0210b72460c7a08373094a2a9c2d38ee4853f04741a98efa823b0a7c08e847715ae11443eb87e913220d4c27d89170d362abc44288870c6e03ec4509221018e032c5ba905f23062db41bc8b5e853f04743eb8dfd0a7a047456b87d707ce062414f89e110de2dfc31387e906860dbc23b8451122e1a6c4428887111218e407d88f510524884063835516ca058c0f981fd1d7a06821aac7a308a21dc43c187850b0630ac24481c286871fa414f853d023a2e6c0ed8ad707ce062423b83b304221e8c22884a506aa))) (q (q (ReplayFast.packedGroup 6 0x1e8c3b4808b10c902de3f48755016d05fe40a844e824306fc4bb40b78fd202dc03c82d515ae2e6413e812121e905863d48580825f05dc20c40b795ae0b5403c80b7024307cc6e141038796103a071c12f0475025673c83a11ca1004604a801101c646e4233917f071d038e3aa8011012a01e416a82d108ce19e444b917f10c60e3c0ae800f213a142c3b5826b01e2160407185f9134902de7438e550742361a008c7e9002203ac07880950cf201e416282d505a21e8c0e1858108ce24144d280b70206089c3aa86d10d8e17e427881b323f602043d68c390c29040e3a48334816f45fc0759142802302548c087ff081e02547a986130c0a15ec16a87e900f22b5c00882010205004604a91850cf207543f48711238a004403c82d90df61e8c103887502c614640e1858101161b443c18af517062c0204ac7e9016e025403c82d515ae07cc081c75521e902de42082d1058a126c08181990e2a025433c87a30c022be407580b70f16173c3cc841901c71eb448440b7865e096a04ac2c505a21e8c07180b7093606641e2833502421c5461585cf0eda07ec04a4121816e126c16882c501c60f1419a86e70fe102de071801100f2119c05b41038e6e2d5a05bd2530cf21bec5a48863071a0e3c0ae81d5046607ec00386930eda1dac209865b016e2f7428c88b10bd60f5c0e18b01010214e451c40e38cf20b1416880e308ce218c1c781fb001e1a4434991b90eda02dc39b80f104d20cda071c467093606643cd86790f46225c0ea81fb15f21ba438980e50a52196c3b686a10d31025619a833304362d4a01fcdef19c6040c69c401185b20b443d180950022048406f8952802302540e9801100f20b5416c8ff7031a47ec33c87a315ae126424d82db0ffe038c07880eb0c7e08042e2817f02c243d4315803f038a10443d290870bad05fe1c788630d221dac342862f0b01025600881d302fe037c0c9849b0129064e0e9801102fe119c0ea80df01e21714072867900f20b5416c86fb0422225c0c98095045607ec37485290cb61ec43b68393000e403c4bb821712fa263c49481a30ef9085e0868cf68327064c0e9801102fe037c07885c523f601e41688ee91de227542f382168423074c008817f01be08448bf8094842f2b5c148898e8423074c008817f01be47ec16a82d903e6087442c81ef810600fa0c9c1d3002205fc0ea80e501d603c406f91fb0cf249743ec86a910b61d9c294865b012a07ec115417f8022074c16c82d115ae119c0ea8a8703de08d40a38f570326016c0bf8b4316ba2dac5be89df07de34020f7c01103a602562338ad7097a064c5a18b5d16d62df442389de80230044313858080230b4416a82c500f2119c3d182d90cd6038c0e981b303de126c2e5867903aa1ba456b8ec3012a12f400881f3043e2d944d191c51692001438e85290e6e0cdc36188a50eca1e0c30a84130ae643d2008c011110107be33581d50cf21e8c56b8197067208c419981f30c0a06640ae86c11d861434209874b21e906ce2e5867903aa19ac37487a305b2038c03c82c505aa0b4406f80f101d603942e287770a52081c8dd871d105a087438c81b30c4e411c2f584dd000e373456b841921e906ce2e58b650ece1c5468588a481c7075407141a38cce2b5c2288779115e3dba0c9c7430fae2b5c57b89cb15c6145459b407980f206ca071c7ff046603ac072868a80f31fa45cc80790b46008203cc07901c6064c00a858b05a2263c3eb81ee8327169c2cf82ba81c701e407181d3030b30cc2d3862481c701e43f48eb11642257c5cc859080f3064c03c80e303962c82071c19300f2162c16887a3002a07940e58a1680f31fa45cc87a305a2162c16280790326068c00a81e505b228442c6818501c6052c19c8337002a03fc89e849b1c4607ba0d1c19300f2162c16282d905a21e8c56b81d305da038c2c3814d02960ce419b86c50fd2016c4528b43227a160424d83cb14120d1411c8b370346272a0e9cb990fd1064e03c858b05a21e8c0f281b30b1e167c0e982110042139c3688192842300543f587ed111e1b4450a41d38b3e16942c7858b03a6005450991b5143d074e2cf85a50b1646848da8b1683671fa475881c2830f06cc11d407980f21cdc3f4407985a2072c03c81870386163c0cf4187830e163c0e14187838600542c587a30b4e1fac4c381e5144101e60e581c300f22cb45b987d716e901e623387230b160b6416887a30b26146c10882ed16862d1457b89650f66199c0f28a0903a6479403c80c7042e19c42f9407994121e8c56b814b00f2016c4e581870cea452c0c083ff0bda3ce2108c2d10f4600540f787d7131e079451241ef8f46289c4c881e581be1ab20e5ceb10fd106a62e5862703a20bca0c3c9ed002a29620c2ca1d002a2cb2023ca17002a2c82009c04702460b3c0008185049602ec45f81a90866004c1b78186808f0b3c0008373061e0c4c173837b0e76061428e824b035210cc6d98dbf1b8e0ee469a86df0d6a011c41f825c8353092c5e48bc710c1061e5e4818503de080c3d182b90d0e1a3c3498bc711d9061621785da82af0c4c18888be821f389c6bb83a11c35041e0328e32805f321c63d40139356004c00ac02f020e106c10884a30566061456b810f002a2e445588581030e278c0c887c90d3e10340ab862f0da21b720c3c57d068e) (ReplayFast.packedGroup 6 0xe1c1f0886b075a0eac3b88169102612d21f0c05d0f462b5c41388190fee24543eb84b516e6166425f8b5c872f0db456b89a507f203ac0cb805d0856075424c839715d611e472e8fc719390e5e0cc8a8706320e5c0c44197884e1014075c0eb084e2782075c36d03aa2b5c4d283f906de067402e819707c210645cd8a8701d608ac0fd81f303ee06640ce87a315ae0e1c5c7889d0efe2dfc01e84d322d2312426b80a316d90f860ea8a870632126c0cc83e10f2e12745c6419795da067420789a500ba067456b83f906da1e8c1b78b9b09322e3c65b8b7f0cd6065c01e81f703e633bc63e80a3010620845b6442b97360db2214c3e507d603740cc8c1a884f3fdc18e87fe8847117c91e4385870a43e2210c42116361164578442188ba114c57f441f97462fdc1538bea8837102449844138c4e08f429385c28813150c3f08e1487f7116c00f4393806a3762044c409175a2ec42978bae804f3d840448fc70112291454884f30b9e174431f841b15ae32d400882bd02aa251c1c983f30826009c1fd441b8c7e2a443298a45041902266f9808888272e7c5d983a117510fee5e28c410742308a1f9cc3d17860e846104089848617f430385170d4e18fc5488653148a083400882bd0fd21d3c364841c804f022401342a1854238c21f7c1f319ad0c0e1818be8854339a41508cf287af1a5c38f43d599de396c1538e3e87a701ec0ad88db15ad0f267388e39054233ea1e3ce5915ad0f066bd829b1af10ede0e28ad684471eb430a83c702b901ee17b8ad68097084c0ef8019124e088a01cc04b00f500d601c803504090ed61db83b487730d7c73442a398f20a8c642428f851e396a1c6c21302de09c21c5c45f15ad0e2641e89a8851f159c731427184261a0c472828e808709c4021437f8f6e35121b3c20f128208121afce31054639da0c9c6a90aaa064a138c2710cd10d6e40289a886b3025c0d54355950642bc4aa4353840a377416a4351846a42a21a5c1d5102d0d1e335894686871ae48d587990d9d0cf6258801e867301a439543338fba1302033c68700cd0cbe2cc86d2865b188c1f9431796c626a2183c58d18190bf642e801085f7199400841118eda0442179c7110d490bbe33587d285d32524008428d91ce0042124c3c920f908de24a921b102a112414683890d31077612487690d31047e47588d31966063411b8ab712160f0c7a981c9023e081421681dc82d706ec0b542e78ea20d2a16dc603010503667eb80d885b301a475940d99f9a0362162cbcf1245044e72d8e2d0546398a088c4430f79042e5f58c0505522fda02fc049100d00fe01f805f1976044469b405f821640a2005c05f00160b140898c52820301846b740c380be25dc08980c318a5017e080805e85ab36dc66982a71b790b4604b8247100e06541c542c581862f9c00542bb80ce0a4a15ccae9002a280215ad26322d24672061cbe701850ace0f981ed033245fc114891f12c22362157c5750de109f6363869881bb0d4406e427383e63f7a135cc0b07362fc212dcb9b0872236210bc46d1b7d041e7658ed30732366202ccc111cb9015e5a58cb50399004602b8011020e0164216842080b3041c3f487a300b2229402b87151d62004416282d10ed21d2456b8581027626945cc82eb042e10348a8826b146612d4032877904e60d1c12d8ee284e72b9c5a78257091e3a9a135c769230d085e2c087ad07ca1da420783c7078a0e2410b83671465085e2c08ad722e212d40328779042e3b8c74a83071dd9085e56b8349068e2a1448d8afb16862d3c50681691f3502060408ad6820f16043f48eb10f460164452834500ae1dac3688a330ed229c416a8ad7134a019472f808187f20ffc48d40598e121fa202bc9a505a20b5400887e9020e020410b87150e221e8c35e8c2513d6454446685cf00b2015c1e9827304f62d1a083c2170fd21c5475882d505a21d544d280810bf22e647cf810704d63912083c0110fd21d24162821703e6247409d40818fd21d5410b87151d620b5416880811c8e09ac5cc8f9f1c8902063f482170e2a3ac400882c505aa1d245cc8f9f0b0209f43d681c3217a04ec040810705de39fa14fc4a3042236fa0dcc1bb03720542148d0dd21e223ba097c12f0f1109ee00780030bbe1e24317817c84e72b7c3b7872d03e63d4c25183dd037a1eb420c426b8fd23ac416a82d905a233ac29881c2842f085c3f4826b0b023ac416a87a915ae1b440328a331b0a394c1cc8e5e84d7160410b87e90f461e0c045425d84b60974130cae70d762b8a12ec481091e2bf212dc47515d509560ea889a844f1fac00a8226849f128c34f42278fc228b2089c10b020a312a080c1090201017e661811300bd087e544833d1c39085e10b82d515ae071411a82d10fb6004410ec13b04370d244d2421780220b542338ad709460254108c47d08d211cc237801513f1025604a8d82840f11a423e41c5883e359a0d1c17511a227ec4804011839600420c3c18714e1064e3b48a62816f19e48b740118fd21d2416882c5016e064c00883c507860cd2008c7e90eaa004203cc42d09410046008807905aa119c0d94193816e1fa40c981a2836709342508e74834706cc3f4807905aa1e8c3aa858121c61b440d180651cf506ce3f4807905aa0b443aa89771c8e26941398e608347241464641938e2a)) (q (ReplayFast.packedGroup 6 0x204c0bd828103fa02320b9c17310250d0e6998d410742352a046c66b033225441a18f4309da023208ec15302390a5e3368feb0cae076c922415f82be0a5a1c3cee707423b2a152ccf5054a38ca1c2c8dd03910dfe07e853b0b7d0dee4f789e686e718bc0c6805686df1d74490814c86db19e488b84a117f9016612684a100b101ce11c817500e5075e11c866b03ae18a447b8b7686d707dc0e2433f8cda48942b0433180aa140c2bb84f085d70bac7938f291d7e16a46964249849240ea048c0911eb60b7a174c2e9182d09ae1358bf4863b15fc57c43198786442218ac17710261e0c1f8431381261c844ab874685d346fc4e28ced05560e6466242c581b2171a156c2fb05d1023e04b808f1b21005600a8df513410a8e0fe886911550a76467850a825f1ea4097417f9b220044354817f173509e624583230487051c44082278a86005420d421581d21fa20cac19507c505560aa8beb053a2e8a0e6c37301d20dea095c42f086610dc09541b181d2021c1b941218322103431786cb0d7a1b7428f41199cf20e7c728411382260e941cd8ec882271cbc76841098486091c4aa410589323fda074c119020a03a44de8580820b03a4011801306de0db408c810504760e4a082c199024103a6156802306da2b5c7eb845f08ae116c57d802300260db408c8ddd092a478c13c40cb81d22e9a011c023023103161c28ad68047031408280cb00560dbc0c88581042a10343e4879700fe1b44266800d001e097c01141058b02031408c8191019618bc2068f3503e20732062c36f018a2e6404140c586de03141b680130476007c63485810da2028c16240c58232032c1b6819906de126c57c83190242004c3ab83b9018a0c7c1628ad70852044c3688418818b0c4c06282a318fd032e00980cb0eae0b8a065c75706260c540d880cb00260dbc1b6837f02121d6c19885430286007c082854f044e33e428787c50aba2c9a084c36d002604243ad81428213004c1b6831306fe032c1b785430212041462441b183aa004c19f831305c60db400981d5067e0c7418982a101e2032c1b7874d0eb20f240d88e34867f2a1c08c40cb86da004c06543318f4616142c386410cae1dd4276820d23b608ea18fc4a9003d0c461e986ff15ad046622a81190b010c3e56b81c188b6108a0d8c7cd168a48e44b6412186220c4c57c411986da2b5c00983fb06da2b5c009801f08061d6c0e081b1081e0db46ef8ad706da004c00f845f06de04640908dc282331b4408c41c1855a2b5c1b6845f08b60dbc18741b186da2b5c0d8836f03820ab422d845f061f25ac1bc8b42855b004c00f41c186da377c1c341b195ae0db4009801f02af116c22f83f7080503ae58487e1161d039673b8e69055a33ca065c01f0147116c56b40478aae011a03ac07507f20ff41f38a4880eb17fc52e83ed148d004e051801315ae01d4213917f07d501d61b6836f00ea004c065884b014626942c08ad707d20f94072808104563ee45c440e58622412c5c540a3934a0db41b7801301d6032c42580750a862b5c20083e90eb6109c0fb80a303622b8c07289fe81472d04051815683630db403a836f0a86032c4258ad70eb6004c075842703ee0c3c3a88757038206c40f983e50da226f43e48037113e1f341cc8b952196125436e430f968a283c05181171651055e5a08a0b022e2c92075cad707d608ec0ea8a8709360c6421440e58146045c57040cb8196269206cc4331735032e06c831915ae004c1f483ff00ea032c56b81d5084e2a1c1f540d980262b5c06c842707d6126c21440d980262b5c1f483ff00ea032e2c0891b048a08aa009c01306de01d42a184270eb6032c20784190e261b44113804681971d6c3a8875701d6004c1b780750a860db407281d50f460c441898157046242c40fb81fb019639842ae855f044e133c29088f88197075433c81f703f6206c18883130462182c4d78b9a808f020c162897680270db403a836f008e1cdc18f8315061e150c5968a0901961c8c3a9874d168615e459080d91a9234fc152801319790c3e02387370ea60c7c18a874d0e460dbc03a854306da0cfc0cf87d10b36032c550836b1ac9028e05185a719ed011e0238580802707dc0094047808e0c3c25a401380263712187c07515ae0cc45a1877901d60c3c6dd87a91b910c3e1b780750a8603ac3ad836d1736076c3d181fb061e1b4436686c7044e061440a89b503850c3e1878e8686630db41b7807501d61d6c2a183791b8607dc19843798b56166c2d38021033e462c0e1433195ae150c52a8cf7061e028c74381c30ef2045c50642b980c23202115c2b906622b8a023c58106da0dbc03a80eb0eb6150c023822b230e0c3e3d48e60845708ec6e140479736076c36887a3030a089c1ca8591008d089e82485ab24810396115881a80eb01d411380e4845707dc6dd407595ae26941fc836d01d608ac1bc8e631b7607dc40d8cef062a0c3c7328e1d0626350c03a83878eb639821bcc36f209508ae213836d03aa03ac072836f081e10641158a8703ee07cc189880910260de4825889f15ae05a425a40eb9be60db201ec66b0079039600a80e501d6289a0cbc1691ad903ae00a8e2301cb0dbc25e8ad7134a0fe41b681d50cf211440758197033a0e5c207841904560664543849b0e261e5c0f980c7063203941f1837d1736) (ReplayFast.packedGroup 6 0x7ec0a28757001637cc01280311012204a018c6d11465009623391691ebe1b440e18065011239f4600884d054900560058ad70daa040c1e284a70f560d0c18580948003119c6f980e908ce073446a81db00162f243ab8dc5000210e4109903f0e3a00045e48ad7038612d43818bc704b6359c0b48015139d002e0058067157a06442068797004a18bc3d1824503ae438428780310dba467c0c44067804a002c400800723622d2403f84670122073411389a500ce023c04cc7a91c7d02465a484671002001c8d8818b08661da43d18179047249745c5407f804a002c03f8b49085a3fda03fc00b062a2af203ec95b0a85002e01287a9001501b611c80b5015604dc1c240598b7a1fa2014c06517fd002e005862f047237e402c806d0f2e06440c4802913d501b601287a30016075c02c89b70c5e08e46fc80732362047c478807d11a201b4252842f015e0a3410a8d9080fb01cc8d882390f46075c82088df134a40d403280671cbd01b602c8467001601cc3d1862f047237e444180252362047c47887e9134a1b1c03381b117ea2fcc04e817e80cf019c56b4059801618bc11c8df9004a01cc8d887a3023e075c56b806d00b20db412684a1040223445fd87e9004a46c45cd8011157e19ec048406d801601cc3d1862f047237e4441811f11e21e5c265869f195e064412783df0d8e01b446880e901aa099c04f814d0c9e19242ac400b804a18bc3f4800b01d20734233807d03e605d410081ed02e205dc33d807f0cf23fdc3ff818d204a121c43a849f01320b0203fc00b039a0094233807d03e61fa40748ded049e128c10b407d8016073423387e901d200946f6862f15ae32cc1278058801718bc3f486c7004a2b5c03e824b1ec20dcc35880571bbe071c5a582bd21c2089c305860f0c26064423381e903f60f4412684a10016041c19a821c80fb18bc3f486c715ae01fc6598c17044e023c02c87970d3e064403e824f07be097c1338d9105fe0042047c467069e269203fc62f0fd21b1c01287a303e605d40fe820103da01fc81281cf1202089c3078ad51102023c04c82fd05f61d54471920080ff1fa403f811d021a1b444fe411d804a05dc233867b035a07b41008175023901fe0d681fd02ea01fc0d681ed040205d43f486c7004a2e6c21784390d3e44ec086811d90ea193c136410d97ca269203fc0251bc20554181826c8053125434f4025804a119c6f9802503b6119c3e4862f005207cc0fe820100fe10d47968433085a1e4c7fb87af035e06ec08686890eae1d541398076821b1fa46c8915700ee03a43ad810c80ff01fc3f4802902ea00942339187023a192432580d1054606ec36882410eb62e5c0108c0109ea300a08ec02508ce047403f87e90d8e00a40ba820103fa076c8c387a30d9a1b441208815207a23b40cd842f00ca0a9473e411d80fe1fa4014820103fa07cc01281db08ce18bc3d18ad70c161824323865110d20c2407481cd0eb606ec08f810d8262052203fc7e90d8e00a40ba81fd004a119c8c3810d00fe11343ab8154821b1b1c3d1864b207a1b44120867d00ca300203fc7e90eae00a40ba8171040207f40f9802508ce335c23387a3109a0a2c4838076805300a456b802508ce01fc11c81c480ff2b5c0e687db134a0d3c1ca4029804a076c23391870f9210d4219842d24a63fdc01481f703f608e40e682270b8e215c18189a5096a04741a785d480530094233802900ef07341cb89a48053009423387e90866461c3e48297171612d43b08391000e102c3f340258f9218bc5cd8011004a00a403b838f112e05744318793001e001c0868df10fd201fc1048abf116636441b785bd121104363e4802500ee2ef40df8233047201e412682270fd2269436882b9004101de01480250f922b5c086823300ed04360128ad70052071203bc24d09420252033c3f907d208aa014c20103e600943e487a300ee1f8a012ca4517360af416487c903c6092c31787a3004a242c11c8a61028e05440e48d0d031e165c00287e90b7a1d3c250833501f900963f48a61230e1f240f1862f096a1cec5cd82bd05923d841258011033a2b5c5d0824d0942089c03380250ef20baa012c025024200a40868386805332b46588029192d048669683a11a31009662f80251b31019e03387970f92120c2068121048a447c8eb4067973600444d283c903e607dc7fb8227049a0b7c1f38f610e9e15743688a6103862c74010400b9ec20af415a8cb52362019c33d85cf0006001413483e10cee254432d9177055e002a1f0c5350e710b7e5de81e3037e0b7c490874f01850f2631783e1079201f43f48b9b017e0fb44318df1001e01fa1f6c3e1079207f403e824b1fee0f9e56b80590f5202521f0cff70422093424187e887933fdc113849114c23fdc1138b9b0fd2004416f89210e9e00fa18ec31d0c2907ae5e48bc703d50eb67b8805d1ee50eae47484430e150e6e32c864d0ca61914220896e8733392c1d38d7a86c7128c1088490813b027412d419397362b5c1cc836306e2080c0c9439995ae0d8c2198cd6872f2c346db8395869a150a1c9c3c3242d09ae56b843304d60e4a162cad703fa080c0fb8fd706e20d8c0c9c2c51792064c17e439395ae10e42198213118a0c2446c437f82d21de44ed89df0b3e275a098c1310c0e015432d809906fd02360cc86790f46)))) (q (q (ReplayFast.packedGroup 6 0x38da068c0370f5d029600281d50cf20124047813b0016247c15e8ad701aa029412e819904622adc5b8896103f626dc0b6899b006e2312052c0490016001406a8ad7023a12d40b480a50da2034c0328a3301a103565aa860b01290296024808f02760adc10d8d98812b075433c80a4800b002c0478049057a001411d829e800b2b5c005808f023a025425a816900920844251891f057a004416182b70da240fc03280d109b2136c002894481a330d46d58c3703da029610090910e35025604780490422128c005811d123e0af400886d1134a00540108063012a40fc64090e30e0e397204ac08f05860adc113823b01060d8a024c08f057a0b0c15b87a30506029406880950b96461c2c0881302e645c431381f30eee05ec20987a50da21b342078f9f04be25444d2804904862cf4041404981b601248918166812b160406880a501aa02543d68036812b002c05283e50da20254081832701b10256368800b011e0af400882c3056e1674083809482071b44005808f057a004415b810d0eba0cec2c580e3134a0474010810300c60b6c634410d8da2002c05283e51242036604782bd05860adc56b811d134a12d4010816900c61e040e182db20de08ec63440d58016103c05240d182c202960478285057a004416182b7014a034406a85810d8e1b44366894f0f4e002c05785e50bf6047401089a5002a018c086859d012a0f442c583dd0206066406c410d9cba0f6463e824d2132020a06ac0d1011e0a1415e801105860adc3d185810da21b3400589030f5e3f0464680d50ac6167404a8af9020f162c4d280d902072b5c08e8021096a1c5c0e140d9811e0b0c15b82db123208ec13c40d5811e0af456b83eb023a00844d284b5011a018c0b48183034e070c16d8c7c81a3023c1428011056e1e8c193832906421d742c086d10d9a240c05780d51f8203444d2808f057a16040058ad7023a008400a806318fa105425c837081ab023c14282bd056e004419485810d9a02bc005875d0b161b441938771134a0474010801501aa018c20a8c7c81ab047401089a5096a018c27e8c7d0386217c04140d1811e0af42c0800b056e2b5c1ef84a11ea607cc20a8c17043e2692052c08f050a19e4307860d014a0c8425083df0b021b1c36681dd01a10296306860f011e0af42c080d10d8e1a8c0ee83dd06d9023e5cd80a5011e035400987e881ab03547e6892d12961ac400282ba81ab084c5cd8439086e160400580d50e3a26dc1499091173610e410984370e3a04b421c8bb9025607ec6b340d58b022e6c219808f00162b5c5e481f310f20004207408f9736160408180d900ce1bb406a82750d521e8c481800b0fb20a3437d81f302c637843b88ad708a2269400a83b110da2144158808f06820d342a1813b0b822cf4097827301b61b445fa802d22060a4206cc1031bc2224c06ac10301aa1aa4376828d0cda2d4421c87d9088e041c0a98a630b021e0c25a800b023a378456b87a91826269206ac0d90206378406a8ad7021a0ba2096cad70016048625a8169023b246c087caef1c0504360b08102820f040c6f080d5174a040c6f08ad717da0aac6038b510b0210cc3d4887881ab0354081c0a51735035606a87890f520b1206ac7e90b9637845cd820303ee1a8c2c08783179210bc21981db0f461b1c47640af8f460d1413e40a58b02119c2198439207a1e8c05280af0dda1a8413e8464814b029423380d5042a09aa06ac581018b000404f40af814a10cc56b80af03fa0daa057c0a50b02119c2198439207a1e8c56b8ced21a21fa41d086cd0d8e08b434c86f7054502966f98466813f1044005840e811b2bac13040378fd22e6c046803715ae1b3436880a507860f2c04f863f0c9e02bc26c806507e502be36880110016034c03492010ac2020c3ad8f610189027e7ea849b0f2e1b443668011006e06640ea86790016185427180af03ce08a404181f7013e2544484800309be09442ae875b0189027e26c809f0042070c2838ad7096a04ec4d2802100ca070c1a484f71dde0e8476640c595ae00bc3ed810f04de269204fc2c90eb6027a057c7970cf2066430a86d10d9a1b1c00880370f46002c110857f0662015456d875d1212136455f82c9059e07bc07640a58f2e1b343638b9b002206640ea86790f4608c405283e3119a0ef412f859d01e2107448440a583321e5c36881d504621b343638b9b0022023401b86790016225c111831d066201543ae89090592254426c809f95ae12d40328e7b1d020dfc6c2408d973629143f48029802208040fe803700161b4404685d10c9e05f401d85610051023600580371fca1e5c36886c7033207cc7a9867915ae1854484833112a200246e184b5038626940108185124a167c1d6878e806f1e5c0cc86790f46172c8b88173102600dc14082b3210e00ec27f81f317360234278800d082501d603a8ab3147e0fd4562409d9b2e36741d28d94812b3644192875c812324f41504089839a20ba043c7690f520312040c3a908b6117c5998b271bee2c6a03fc45b08be2cea033c6a90dda2e7201bc5cb0c4e1be48b840258016009420740318c4e0292012cb9b00031fa400580011c1e119c0e68087002b02044d2400181d2119c0e6800103ee07cc0968757027637cc012903f0c9e192410980150ea200da012c467039a03a400081f703e6) (q (ReplayFast.packedGroup 6 0x2e02038c00100e105b600085f082cf000417b4161800225320afc001105d057600091e282ab00048a7414f80023e3a0a2c00122f1050e0009146827f000460e413d8002459209ac0011c6904ce000909e8263000444c412f800226a2096c001210504ae000880e821b0004171410980022552083c00104150416000820c82070004102400b800220bc4aa810b22ca002a06cc0011a0a24e407240d581aa0fe41ff83ce81ab1214527837a817b000405e40d3800210443e740d180021f3a067c001040a48cc49b40c587360eaa058c6b314ed02960008205041618fc1c040a3800204243ae86cf0b89027e04b822502de1c6a04acfd7057d01fe35181dc80cf000409b90fd105d007e00080951cd9005e2c080010d52019c408892d13521bb448180170e3e19b44a4801f229e1dc456b830f08be116c0ed8fa305162d0c0d28a0d069604142a1811d06f2025426a854100fe238c3bb84ef0351005e000892d00ce26a437686a90e3e19b44a4841f229e04cc45e8709002d025672382a719ed01e600085cf1226091c376869880cf24b403c86a90dda019c38f8549012a1a443638786812b07c4049892d0e7a07aa047c001063e081a044c0b50f4602ac09c8123047a04f4074820908aa257456b80bb0002007c22f845b16862c9c5518a0d1716147410985851666033c2c78d4680f7000400f81c30b02008422f845b22e22ccc59d8df7075214fa03cc1f100ef0004684402383e2008a012c0250b0101b604988bc80cb0004380404394762d7201dcb4312d616ac58d402f8c8a194c0ed827080530004044402580020014044402380021d7a00ec001003d0016000801f1fae00143a886d101d21d6c0e6812302722e2c1098585004204ec1c580a316662d0c89c85951d0900562de83be800b00047eb895502164594002800b86261d7a002cfd700161b1c36680050f4a1eb40008955078e1104049810b22ca2b5c00a801d081e08dc45e81f90ebd00760008093021201b411c875d077e24d4433814e802b00044aa843b21b226940008681063e0a52005c0011fae07c43af4005800200147eb800b191a0d143cb8310801700040028fd700f600cc005801380020f4c03d83110db205f2005c00100f600cc1e987c902f90016000800500161e5c6f9882f05c6451c03d80230f5e17f41c681f50e01004601d8240801700043d180050d8e1b3400580e9093e20546f982e308760042005c013000a002c3ae4013800237cc7154011a07a0c42005c0010d9a1d44170882f06521bcc1294005800a00043cb8df3105e0b8c03d802307a6274c3e48c8d04b205f2002cdf300021b440728e2b105e0a3c1718023028607343a88375042612ac4d28043025216141768135038500063f48001000a381400840058b02002c002801300020b4c53086d1148a3d8419f916900023d8456b811d004212d44d2806502d2018c630400580260004169873b000a2b5c0f98a610b02002c3688f610b2e45a400e811d004212d44d2816900c631946308c4518b614dc4b8869d0dc22a52009cdf3000300940098029041200142e380150b021ea401485810406025400085b101a500a6012802903b600146c888b7002100a604a8001000a226c0128d91002230540968580804b005400985810fd2009401440138b0200543d48581001600bc03b80050022004c6c88069038604742338095000200541f28ad708a2204c06284b506fa01e430e81690cc636fc6b98d6b075e1f042568424805f01dc00280110026364405880bf0b02025400a87a3060a036406283c3013d004e03b87e9024a1604005811d08ce0254000808f002a0f9456b8451059e004c04f89a500ba02940248adb04aa0f0c0e184b5005e18740b4877110e101de04a8076818b025400083b6812b0314000808f15ae0344119811d134a017404a84b502d2316204ac0150b02000404a40d1846a0492062c1f70b02002c11d80050fd216040148015173603140008c15025a02563d4881280530014083400183e6005404f80290b0200445cd81fd000a0002014c0950051029604780d0805300140fe8d9103e6023c0528467023a1fa40098abf134a049402e802901a3128c1088c728053005405287e9013e119c2c088090f5a00a2052c1f30149023e047801501a23b3a018c02d0061034608180d5000a2e6c068410780222afc1ab410388ce023c0f981fd002a001404f80018002335a06ac0d50b01023e2c0808f01b31ea400a40d580160be404140d180220342047c08f0b02204c069c12d1acd023e00281f7011e04fc6c88011182a1604409812c811f00542c087e90da21d0203cc015078601e200ac005011e004400a80d186ae2afc3f440158fd2160400586d101060052057c6d10105005608e8125002a269402e8c7c813733940cd408f811e026c0fe81f70325023e04d800515ae364466c830301a20bfc04780ae81a3001404d83ee815f215c1cc83a70f3d02960028b8a81371fa40d88015012b002c2c0408f85f61aa415682d7015e1792002c08f08ce0012024c199156d00163f480050b0100de04d815e800b002c024891f000a19e40ea80950c4e1c7436686f5015e471401b840e812b00140058049014a17f404a808f014a2b5c005811d096a0af44d287ad182502960028049014a127c0cc88450cf2034436687a90bca) (ReplayFast.packedGroup 6 0x26456b80e9000e001400a83a300260aa43d48e62802b35ec1548d8880272b5c409801302be04240128229096a024c00e80150da202ec040401395ae073c56b801d0026086c14d801f0752302460580171c75007e00e8ad70026086c5dc83c11776005e37680c508aa1c7a009c18d0752073c1538cc4800b001c0748ad70da21b343638017000a1d5400e845f08b607040ed820b02ae004c10e801f081e06e401d40138d9a2b5c00387a30d8e03a400b8005003a07040ed820b102a116c22f8b430da2008403c8755008a1bec05080330b5a45c4009840f02e2032c599859518061c2c03d4005800a057a00bc0170046057a015c08715ad001e00387151d621e8c36886c7114a00ac313878316ca3e7c85e402b800e1b447588ad7010e001c3aa86d11d6200ac0748ad7008e269400e8021038604042a1840908ba2672023c20904720542003c02b0f4603a456b8047000e064c1428bdb05061b4436686c70f521a641a2804b00e601fc8ef8a45019e021e4d2811d07fe019a03fc0e90f4600ac003819317b60a0c14286c70d9a1a6402587a9068a2b5c0af8087041202fc0f8817d053a01f2039ca331ec2069a025c7a9068a1b440c98ad70f4601cc0af8f61009501ce3d487a7012a02fc04381f11201012e3b8815f0b2e291403980cf003a10844d284b5009609fc0e14067823a00840318126800f011c01587a301d22b5c39d86d10d9a1b1c3a7819b050a2f6c4818699000e019c03f81d501e2171403481f7148a057a03fc0e903360a0c3d186cd050a240c36386990b9e1cec56b802b008e1d3c0038bdb00ce0c8c19386d100fe19dc0778577013a02b40af80bf100e0b44112824d0446046400e409d830e038a03fc5c501ea01a4001859702bd019e0748ad700fe027403387c9049a128400e833b0e8a450c44a811880cf0274207823b00ce04b4056c0350b2d02763ff81d5150e103a03fca7100fa075454381af03c62a44522815d207901f611d8184800f066c5ed80ff0412057c7b08597148a001c01a81e902ba08e4071903d10c6019c00e80ad00fa0c84058809d00fe0e942578c671b620d846c740b184960e8c1d485ae815b07a410480ff01aa01fc09083a9084a1f14785407f9b46332c3868da080fb07141d283a91b3d019e18c9216808f00ac3d180e915ae33943ae86d10d9a066c398873718560cac4818067008e08240a5404783360ca4195828317b60c943d1807d0f5a01fc0af80bf00d2406c8b881d9008e2e24126801d0232218c0d98685224602c2023c04711fa047425a8021098a070a03fc5cf1522165c8e9815d0006001c81e86bf10c6088c206863d039101f653889d31f8206bc57c8a9100f9019e074875d03360ca4195828317b61e8c19287310da233940158ad70f5201fc1ec8067049a07940ec801d017e030c025406787b21d7456b801d134a023412283e91cba26fc78282e70f8a00ea015c7a301d202b4033875d0da21b340cd8a610e6230ac5ed832902be240c2e7802b041201a480d8369010643845c4836c80cf02b403380b90f921b1c31780e915ae1e8c36886cd033629841428bdb02be06bc4818699026e01a42e681b50b9e171402785be817302b40748cb502be00ac09b80690da21b343d085c50bf619dc1b44067815a03a43688141010602e4104806702be040c65a91711fcd02b63aa81a30e9202b2093c11d0386118425a40ad8e221e8c4828eb10da21b1c53090e3114a049c20687c9032201fc04383df02e205d40db80ad13f9049e53086d101d2020c10481670f5245c47f381030436049c1c9416794c21b4456b83451fce021c0b341a38f4624140748ad70e921b443638a61227a22942e781df025e2f6c14181a3081e06bc3d3808706da0a420d1c5cf14c21e8c317820d14e2021c1b681b70345077e1638b19066d07660ea82f480fb0934250823b003a1244025c5430096114c03e40b19dea1174058404b88ba076200cd09d03be012c7c4801903c207ba12cc1391791095634683d68243058c129810304720482129c45b0cd6251c127c45d08a603aa125c1630806092c229845d149a26c44a381690cd629ca125c40302c6269c52f816908b2295c1a38a4a848b075c10b8ed28487190c32c81068483186c1d48c0e846f007442988551e8a21dc2f783bb073a355c2e487c7168508c66ea853719a902c6058893e80030004295422d80020e22043c001010d02460008090813b000404e422b80020c7a114c0010ddd044e0008112844f0004188422580020f4a10fc001083d042e000810a843b00041ea421b80020f1a10bc0010679085600082d484230004715420d80022b32072c00101c9082e0008236840f00041aa420580020d42101c001069500d6000803480d70004035420180020ee20fec00106cd07ee000835283f300041ad41f7800224da05cc001017107ce00084e083df000422241ed800225d20f5c001053107a6000896283bb000420341d7800212ca0e7c0010d01072600084c6838f000429641c580021f520dfc001102106ee00087748363000417741af800214220d6c00105c906a6000897a834f0004387416b800205aa0cdc00105b9064e0008978831b000467e418b80023e8a0c4c0010ff10616000841682ff000418b417b80020b820bcc001112105de000846282e700045bc416f8002))) (q (q (ReplayFast.packedGroup 6 0x189c36881ad0bc5006e00e87e915ae116c206810f134a08ac10b81d70036057c75887a90fd22b5c368881300cd006e56b801d1ec245a425a81691b320f0c6c9839f0f523672006c01d15ae08ac10b81d7001a006c00e8ad708b600342c08029045600ac01382cb020500ae3f4801d15ae116c55f8581001a00a44d2840d045600ac0e980a918e60f0c636839f18d22d2c63a402b8b02003400e87e915ae116c014840d015d00a63cb821703ae1fa46f38bd317a21b4455f8021134a04940308c6f01060da40168cae804f04cc1e18dbe8037379c6f583c31bca0e746b58a451b6d003600d80271522075c10b800d1bcd009e00e87e915ae116c00d82cd01d20d941658f61134a04ec575810302de095c03d82310385006e3f4822b03ae36dc074801b1b66269409d825715d5006e56b80d101a6132420780050c5e098c8998265031e3fb43ca822e80331fa4002813b003a2b5c22e8b8f134a116c09289df0032028405f8069003619ac31380271ada058c36889a2804f01740eb8825105603ec439881d006616cc08a88fd1016023200dc02b0fd10066092801d0fd22b5c4d2845d13be0174002813b171e076c22d822b03ae00f40078825105603ec439881d006616cc47e808d1f76125c0638115122a00645be801102d207dc6d6853316d5006624b81990b9619ac3138acf01ae251c07b91d302220432007c01d024a35b40cb816304a612d2001c00d0206000c016800f006a2b5c02f815b0311003e0018a61001e1fa4108814c801f07ec56b8035024a1fa40068103000600b412181bf0376061401f818903160a1c4ac815b087619ac00d817d00e2013c2e2874f0b110036001820d020600b40df8035081e10640bb8797006205ac006801900de003c403809702b2056c5ee910b06020c9c0ca40198072193401e400f8a260532006c177006a040c001802d0cf201247bd917f007200340f34003837e040c01380190cf2075408381790c7e000c01a809700521044207817102ea06f47fb88d10c5603b400684e9001e1e4c3ca828908621eec017811f024900be07f87e90e2a028a014c0350032009c08180491ef6003200cc003005e009c0df8103006a025c00c80ef11a2008c20c4019804e00d40178103001e00a400c818b0cd63f94079805902a100be0138103000600bc01b817300d6056c0fd8bdb22c200a40b64037805e062c3358003004e040c01a8097064e03f40148fe4805f00bc0018027020600d420c81fb00460062017c003004e06fc081817102ea00a401a83271d560494248824d1e6a1602014c027020605c40ba8035100e015400780190316076c31e80a5049201ac1e6843d082100660d489dd16e1000e01380350006040c006843b0095003e0f5835902bd00363ce816080071fa40068de9004e2b5c01a8097000602b400740038006014c028801900ea010406e401986663ccc1f5400f804e00d404b8ad7001a06fc08188d107d6012400780f300fa08545ed400f84220542006c027037e040c225812502a2003400781310fd200a401788d301be006403c403582fe00d4097402f8b7a00a404b800501f900a63aa817a801f00342258125004e040c001800f0db6014401480db1e6600ba006c00d089604940df81311bd20c6a006c44b024a009c0818003001e1b6c01480db001a00be0b6817f006e04aa006c44b024a009c06d8053001a000c6f481bf02062ddc480827b0ee63a7476b85af1e120bc451a4029804e014c03583d90052049412684908053009c02983d900d6003c00181bf1d5602342368dff076a373a013c14711020492012c0ab0f4602d4182823d01be243409180e111f202ec1048025041e06ac03b40259fae174433c82070212027c4b9843b03fe3f52009c1131dad002e4a88007800e1914329864d0cb2004c00585551f9a04bc0ed896e8017004c7e6800703b6002a009cfcd004a004c07480070cb2195c32686530c8a02dc03681db0946023c1004025802603a4003864d014e162c7e6802f0089004e07480070aaa3f340ea81db011e128c0484007800e3f3400985c10a9600a2009c0071f9a004c012815502be087c0a940259f9a0734074802504261d5c81f4025800e1d5c0864013800e02cc3ab80071f9a04bc0098580800f02ec7e68555004a1abc013854d00fe1784003407f8aaa009401386af0ece1e32013c55500fe009c08581cd00fe0204013c5cb004e3d92040c555021604e45e3407f8aaa151c2a983db0cb63f3409e82591f9a04f40748ad70cf203e400e845b125e2ed2003c66d020a02ec2fd87a3039a001c325866d0136002a03dca451b8100463688ad70022291410882d9010d01e60f6802b8da200aa039c6d1010d012e0c48ad6808b08b409a403d8c7a19e411d81068077380478280851ab500ce23d9050804700143f4401f8cda053c05d85c12445005e0ba80b5020500563ff8a97028a039c468401382be007400987b9061d004e12386c70cf9001e3b68767043500160748007000a3d846ee8de1007a38147eb81f30969001600380e915ae0014009801d002a07e40af86ed0d52070438f81db0cda041200ac0e9000e00140098ad7003a116c00a86a9002e26941a78543016a02ec3b0878d0da2140200bc0e9000e0014009801d15ae35ec1d18098802b001c00e80e9000a004c56b80150746) (ReplayFast.packedGroup 5 0x159200bc581002604743178511002204ec25a8a391196207c4d2801700321ffc08f80c7024a0d2482d40178026047425a89a51472232c40f801b096a13cc00e87e904722b5c00b8241003e070a00dc011027604941a480c920b5006647e87d080272694279806300263fe44618ad71052018c2c083ff09f20684261816302d245a425a40138b02004409d87e90cc2197c32e81c3096a189c36681d104a200145a78013001a07742e083411c8d004e0ce801102761fa409280830692046c0cf85b512a2073464a401180461602006c00d01d22afc00884a3011e007400989690eae3f5c1af401381d21d5c06c4011957e1d5c00880131be60432009c757011100463ab80e9157e084c81f81db001a2b5c04480c10286160400e80050276117c5068b4f09260394252843f08761c7403982390a3e446c79a400f891a44ac552400d846a2afc01281031bba00340088025040a19ac0818abf021a091c4b387f311a63dec34989b7081e089a006c0250206080c55f800d03fa234c00740118eae1d6c55f802502923f1c032400f8eb22afc11a800f0252142c0ea8103005a04aa007c14921fe02f2006c68d0d2e06fc12a8abf0e31001e00381dc800300042e087e8800302ec7b080010aba25040e54005803a1fa410b822b15ae116c22e800d000a2afc0748125003616044d2813b001e2e3c00888fd047603243ab8383011a1034368875b004200ec021859900d219b491b8b7280231fa456b800d003a116c0028abf003616044d280e90276003c11987570031003e092801d08ba116c3f487e1002208cc087805d0026070c034866d1d6248dc0078b7b1056166c40e8910802709dc2d38fbf011a232c7dd881f1019004609287e911fa03240d281650cbe208c02640058026075c115821700223b4c006801d0fd22b5c22e845b0b022bac00284a50276088411a82331aa6049408780cd0306009c3f08b7b12a2070c368865f21160082013c10f003a160422e87e9171e1b44010832d1349006e00e824f15ad004e00e8ad708a61174075801d0fd22b5c22d858103ae08ac10b80111da604fc006801b0d9a004a00dc1d70456085c0088ed3092e23f456b858115be1cd43b884b5115a047471f862f0322015a009c7e90f46022c56b87a300361e34009843b0335006e0ed86d10c4e184433583390e66057a008c5810036004400687e90456075c00289a5081e1b4401082390466049425280611925006e0088545001900462c0800d003a2b5c11581d700221ea40f8801b1dce36741e18dda80370e7c1d48d990786364a008c01d0fd22b5c22d840d001a006c0fa8011159e474c0af8eb10f52)) (q (ReplayFast.packedGroup 4 0xecc2a8400b800204940038011027600745a18b2d0f7e18b2004c0110276269412b80030766001c00e87e915ae00141f48b430f8a45443ab8e9a80070ecc0008125000e004409d8581003a2b5c0028b43168a1f0c4d289bb06920fa4001811d081e01743934003876618bc8a886b71c323a5c2528cb516962e82000c0070ff6004409d801d0fd22b5c0028b43168a1f143e387bf08b22bdc0e980210002162c2e085bd03862cb427287250fea3e844708ae311520d7446a8839038e282408e8181092642ea000c1d300421fa456b801d000e00145a1845f04122d1400680110276000402386d70296047411a80c70c4628240c08493043220cc4148f7f00c62692000c7e900222b5c00e8007000a2d0c00081c303a600843e2858100b6000c30b86270c5e12d408e901502d222d41838803165a002450481811efd000e3f480110002074c3f48ad7003a001c0028b4308be082422c8af7001a160436686c714c2438c001812f04721eec043866b0f06178a003c5810fd2013400887e90016162c2cf85ab03860494000c00d01760004003812f02be077480381aa801f1ffc5d08b190205002e30f84f30a22004409d85810fd2004c08e8017000a06c400c81c721c2049400d808d001e15b42b581c30016067a00dc66b081a06447dc8d3b022e) (ReplayFast.packedGroup 3 0xa001c00e8b430716000409287e90b021b4401089a500c200740038b430f861fec001808d00121b34363800b001a12d411f89510385003639a8ad70d32117c179400b803a001c5a18af708b22b5a004c011027600040928007165a2d142c087e90da200842b788a9103e2694008813b00020cbc0924003800e000c0028b44800700144d2800b003a001c5a187c5002204ec247825700060ecc3f4800d023a454400484a50eae3aa2004c7e90b02002456b862f003a001c5a187c307ca004409d89a504ae000409287fb152e00543ff81b10c82031c07384b511a208dc186872304660ddc007400d8012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25121 : (runProg 6 (evenMask 217) (s25121,get4 s25121 0) p25121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h18 h64 h78 h84 h90 h96 h112 h116 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25121 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z716 78),(R Z5257 u127 127),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1428,(R Z6324 u18 18),Z1428,Z1428⟩,⟨(R u107 Z2228 107),(R Z7356 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3601,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1070,(R Z5430 u127 127),Z1070,Z1070⟩,⟨Z1583,(R Z6785 u18 18),Z1583,Z1583⟩,⟨(R u49 Z2495 49),(R Z7472 u18 18),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z354,(R (R Z4296 u84 84) u112 112),Z354,Z354⟩,⟨Z1163,(R Z5724 u127 127),Z1163,Z1163⟩,⟨Z1867,Z6959,Z1867,Z1867⟩,⟨Z2750,Z7737,Z2750,Z2750⟩⟩,⟨⟨(R u43 Z519 43),(R Z4881 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1275,(R Z5858 u126 126),Z1275,Z1275⟩,⟨Z2043,(R Z7193 u18 18),Z2043,Z2043⟩,Z2972⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R Z5296 u126 126),Z758,Z758⟩,⟨Z1477,Z6506,Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z7403 u18 18),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1103,(R Z5547 u96 96),Z1103,Z1103⟩,⟨(R (R Z1621 u96 96) u127 127),Z6846,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7533,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z381,(R (R Z4732 u126 126) u127 127),Z381,Z381⟩,⟨Z1185,(R (R Z5763 u96 96) u112 112),Z1185,Z1185⟩,⟨(R u109 Z1925 109),Z7002,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2786 u126 126),Z7791,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4932 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1317,(R Z6038 u16 16),Z1317,Z1317⟩,⟨Z2061,Z7250,Z2061,Z2061⟩,(R u116 Z3080 116)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5344 u84 84) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1509,Z6694,Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R Z7425 u18 18),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u78 Z291 78),Z3759,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1128,(R (R Z5611 u90 90) u96 96),Z1128,Z1128⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6892,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),Z7614,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z397,(R (R Z4798 u84 84) u127 127),Z397,Z397⟩,⟨Z1202,(R (R Z5780 u96 96) u112 112),Z1202,Z1202⟩,⟨Z1972,(R Z7071 u18 18),Z1972,Z1972⟩,Z2844⟩,⟨⟨Z609,(R Z4992 u96 96),Z609,Z609⟩,⟨Z1385,Z6200,Z1385,Z1385⟩,⟨Z2091,(R (R Z7300 u16 16) u18 18),Z2091,Z2091⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨Z160,Z3555,Z160,Z160⟩,⟨Z980,(R (R (R Z5381 u84 84) u96 96) u127 127),Z980,Z980⟩,⟨(R Z1540 u14 14),Z6757,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2332 45),(R Z7447 u18 18),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z335,Z3830,Z335,Z335⟩,⟨Z1145,(R Z5664 u96 96),Z1145,Z1145⟩,⟨Z1782,(R Z6925 u16 16),Z1782,Z1782⟩,⟨(R u49 Z2688 49),Z7658,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z455,(R Z4861 u96 96),Z455,Z455⟩,⟨Z1222,(R Z5815 u127 127),Z1222,Z1222⟩,⟨Z1994,Z7141,Z1994,Z1994⟩,(R u49 Z2898 49)⟩,⟨⟨(R u109 Z660 109),(R (R Z5050 u112 112) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1411,(R Z6286 u16 16),Z1411,Z1411⟩,⟨Z2201,(R Z7328 u16 16),Z2201,Z2201⟩,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z720 78),(R (R Z5272 u96 96) u112 112),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1432,(R Z6342 u18 18),Z1432,Z1432⟩,⟨(R u107 Z2233 107),(R Z7364 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,(R (R Z5501 u112 112) u126 126),Z1077,Z1077⟩,⟨Z1587,Z6797,Z1587,Z1587⟩,⟨(R u113 Z2508 113),(R Z7483 u18 18),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z360,(R Z4576 u96 96),Z360,Z360⟩,⟨Z1167,(R (R Z5745 u112 112) u126 126),Z1167,Z1167⟩,⟨Z1876,Z6967,Z1876,Z1876⟩,⟨Z2757,Z7746,Z2757,Z2757⟩⟩,⟨⟨(R u43 Z531 43),(R Z4889 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1293,(R (R Z5865 u112 112) u127 127),Z1293,Z1293⟩,⟨Z2048,(R Z7198 u18 18),Z2048,Z2048⟩,(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z772,(R Z5308 u126 126),Z772,Z772⟩,⟨Z1490,Z6574,Z1490,Z1490⟩,⟨(R u107 Z2272 107),(R Z7411 u18 18),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z273 u14 14),Z3688,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1110,(R Z5567 u112 112),Z1110,Z1110⟩,⟨(R u64 Z1629 64),Z6853,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2553 113),Z7542,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,(R Z4746 u112 112),Z385,Z385⟩,⟨Z1189,(R (R Z5767 u96 96) u127 127),Z1189,Z1189⟩,⟨Z1939,Z7007,Z1939,Z1939⟩,⟨Z2810,Z7813,Z2810,Z2810⟩⟩,⟨⟨(R Z590 u16 16),(R Z4944 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1326,Z6058,Z1326,Z1326⟩,⟨Z2065,Z7261,Z2065,Z2065⟩,(R u116 Z3093 116)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5360 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1515,(R Z6716 u18 18),Z1515,Z1515⟩,⟨(R u109 Z2319 109),(R Z7430 u18 18),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z308,Z3763,Z308,Z308⟩,⟨Z1132,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1132,Z1132⟩,⟨Z1755,Z6905,Z1755,Z1755⟩,⟨(R u116 Z2660 116),Z7634,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z401,(R Z4816 u96 96),Z401,Z401⟩,⟨Z1207,(R (R Z5785 u96 96) u127 127),Z1207,Z1207⟩,⟨Z1979,(R Z7078 u18 18),Z1979,Z1979⟩,(R u116 Z2867 116)⟩,⟨⟨Z613,(R Z5012 u96 96),Z613,Z613⟩,⟨Z1390,(R (R Z6236 u16 16) u18 18),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7305 u16 16) u18 18),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3176⟩⟩,⟨⟨⟨Z164,Z3561,Z164,Z164⟩,⟨(R Z986 u84 84),(R Z5393 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z6764 u16 16) u18 18),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 Z2360 109),(R Z7453 u18 18),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z342,Z3849,Z342,Z342⟩,⟨Z1149,(R (R Z5671 u96 96) u127 127),Z1149,Z1149⟩,⟨(R u107 Z1819 107),(R Z6933 u18 18),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),Z7667,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z475,(R Z4865 u96 96),Z475,Z475⟩,⟨Z1226,(R Z5826 u126 126),Z1226,Z1226⟩,⟨Z2017,(R Z7174 u16 16),Z2017,Z2017⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z700 78),(R (R Z5198 u84 84) u96 96),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1415,(R Z6300 u18 18),Z1415,Z1415⟩,⟨Z2205,(R Z7334 u16 16),Z2205,Z2205⟩,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z724,(R Z5280 u112 112),Z724,Z724⟩,⟨(R (R (R Z1461 u84 84) u90 90) u96 96),Z6406,(R (R (R Z1461 u84 84) u90 90) u96 96),(R (R (R Z1461 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2239 107),(R Z7384 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1090,(R Z5513 u90 90),Z1090,Z1090⟩,⟨Z1591,Z6820,Z1591,Z1591⟩,⟨(R u113 Z2512 113),Z7503,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z369,(R (R Z4584 u96 96) u126 126),Z369,Z369⟩,⟨Z1176,(R Z5753 u96 96),Z1176,Z1176⟩,⟨(R u116 Z1880 116),Z6975,(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨Z2764,Z7772,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4897 u112 112) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1304 u90 90),(R (R Z5871 u126 126) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2052,Z7215,Z2052,Z2052⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z776,(R (R Z5322 u84 84) u112 112),Z776,Z776⟩,⟨Z1496,Z6594,Z1496,Z1496⟩,⟨(R u45 Z2299 45),(R Z7415 u18 18),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u78 Z281 78),Z3712,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1117 u18 18),(R (R Z5586 u126 126) u127 127),(R Z1117 u18 18),(R Z1117 u18 18)⟩,⟨(R u64 Z1638 64),Z6861,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2557 113),Z7574,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,(R Z4783 u127 127),Z389,Z389⟩,⟨Z1194,(R Z5771 u96 96),Z1194,Z1194⟩,⟨Z1956,Z7032,Z1956,Z1956⟩,Z2817⟩,⟨⟨Z596,(R (R Z4950 u84 84) u126 126),Z596,Z596⟩,⟨(R Z1333 u18 18),Z6086,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2072,Z7290,Z2072,Z2072⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z933 u84 84) u90 90),(R (R Z5373 u84 84) u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1519,(R Z6732 u16 16),Z1519,Z1519⟩,⟨(R u109 Z2323 109),(R Z7436 u18 18),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z323,Z3811,Z323,Z323⟩,⟨Z1136,(R Z5640 u90 90),Z1136,Z1136⟩,⟨Z1771,Z6913,Z1771,Z1771⟩,⟨(R u116 Z2671 116),Z7643,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z405,(R Z4825 u127 127),Z405,Z405⟩,⟨Z1214,Z5789,Z1214,Z1214⟩,⟨Z1986,Z7101,Z1986,Z1986⟩,(R u116 Z2873 116)⟩,⟨⟨Z617,(R (R Z5020 u96 96) u127 127),Z617,Z617⟩,⟨Z1395,(R Z6254 u16 16),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7313 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z176,Z3570,Z176,Z176⟩,⟨Z997,(R (R Z5402 u84 84) u127 127),Z997,Z997⟩,⟨Z1575,(R Z6770 u16 16),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7458 u18 18),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z346,Z3868,Z346,Z346⟩,⟨Z1153,(R Z5708 u96 96),Z1153,Z1153⟩,⟨Z1833,(R Z6937 u18 18),Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z7676,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4869,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1243,(R Z5842 u127 127),Z1243,Z1243⟩,⟨Z2022,(R Z7179 u16 16),Z2022,Z2022⟩,Z2946⟩,⟨⟨(R u78 Z708 78),Z5223,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1420,(R Z6308 u18 18),Z1420,Z1420⟩,⟨(R u43 Z2214 43),(R Z7339 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3393,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z749 u16 16),Z5288,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u96 96),Z6434,(R (R (R Z1465 u84 84) u90 90) u96 96),(R (R (R Z1465 u84 84) u90 90) u96 96)⟩,⟨(R u43 Z2243 43),(R Z7399 u18 18),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5532 u96 96),Z1095,Z1095⟩,⟨Z1612,Z6833,Z1612,Z1612⟩,⟨(R u113 Z2521 113),Z7522,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4704 u112 112) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1180,(R Z5758 u96 96),Z1180,Z1180⟩,⟨Z1890,Z6984,Z1890,Z1890⟩,⟨(R Z2781 u126 126),Z7779,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4901 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1310,Z5978,Z1310,Z1310⟩,⟨Z2056,Z7230,Z2056,Z2056⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u78 Z814 78),(R Z5333 u84 84),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1501,Z6630,Z1501,Z1501⟩,⟨(R u45 Z2311 45),(R Z7420 u18 18),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u78 Z287 78),Z3735,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1124,(R (R Z5598 u90 90) u96 96),Z1124,Z1124⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6872,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7601,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z393,(R Z4793 u84 84),Z393,Z393⟩,⟨Z1198,(R Z5776 u96 96),Z1198,Z1198⟩,⟨Z1964,(R Z7062 u16 16),Z1964,Z1964⟩,(R Z2839 u127 127)⟩,⟨⟨Z603,(R Z4985 u90 90),Z603,Z603⟩,⟨Z1371,(R Z6174 u18 18),Z1371,Z1371⟩,⟨Z2081,(R (R Z7296 u16 16) u18 18),Z2081,Z2081⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z957,(R (R (R Z5377 u84 84) u96 96) u112 112),Z957,Z957⟩,⟨Z1526,(R Z6749 u18 18),Z1526,Z1526⟩,⟨(R u109 Z2327 109),(R Z7442 u18 18),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨Z1141,(R (R (R Z5646 u90 90) u112 112) u127 127),Z1141,Z1141⟩,⟨Z1778,(R Z6920 u16 16),Z1778,Z1778⟩,⟨(R u116 (R Z2679 u84 84) 116),Z7653,(R u116 (R Z2679 u84 84) 116),(R u116 (R Z2679 u84 84) 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4837 u90 90) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1218,Z5798,Z1218,Z1218⟩,⟨Z1990,Z7128,Z1990,Z1990⟩,Z2882⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5031 u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1407,(R Z6266 u16 16),Z1407,Z1407⟩,⟨Z2177,(R Z7318 u16 16),Z2177,Z2177⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨Z185,Z3578,Z185,Z185⟩,⟨Z1063,(R (R (R Z5411 u84 84) u112 112) u127 127),Z1063,Z1063⟩,⟨Z1579,(R Z6780 u18 18),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7466 u18 18),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z350,Z3876,Z350,Z350⟩,⟨Z1158,(R Z5714 u96 96),Z1158,Z1158⟩,⟨Z1859,(R Z6942 u18 18),Z1859,Z1859⟩,⟨Z2731,Z7706,Z2731,Z2731⟩⟩,⟨⟨Z500,(R Z4874 u126 126),Z500,Z500⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z5851 u127 127),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2034,(R Z7189 u18 18),Z2034,Z2034⟩,Z2965⟩,⟨⟨(R u78 Z712 78),(R Z5234 u127 127),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1424,(R Z6316 u18 18),Z1424,Z1424⟩,⟨(R u43 Z2223 43),(R Z7345 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z717 78),(R Z5258 u96 96),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1429,(R Z6328 u18 18),Z1429,Z1429⟩,⟨(R u107 Z2229 107),(R Z7360 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3613,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1071,(R (R Z5468 u96 96) u112 112),Z1071,Z1071⟩,⟨Z1584,(R Z6787 u18 18),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z7475 u18 18),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z356,(R (R Z4308 u84 84) u126 126),Z356,Z356⟩,⟨Z1164,(R Z5737 u127 127),Z1164,Z1164⟩,⟨(R u116 Z1869 116),Z6962,(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨Z2754,Z7738,Z2754,Z2754⟩⟩,⟨⟨(R u43 Z522 43),(R Z4882 u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1278,(R Z5861 u127 127),Z1278,Z1278⟩,⟨Z2044,(R Z7194 u18 18),Z2044,Z2044⟩,Z2975⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3418,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z761,(R Z5304 u112 112),Z761,Z761⟩,⟨Z1487,Z6518,Z1487,Z1487⟩,⟨(R u43 Z2251 43),(R Z7405 u18 18),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z263,Z3675,Z263,Z263⟩,⟨Z1104,(R (R Z5549 u96 96) u126 126),Z1104,Z1104⟩,⟨(R (R Z1622 u96 96) u127 127),Z6849,(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7535,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z382,(R Z4741 u96 96),Z382,Z382⟩,⟨Z1186,(R Z5764 u96 96),Z1186,Z1186⟩,⟨(R u109 Z1930 109),Z7003,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2787,Z7792,Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4939 u84 84) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1319,(R Z6042 u18 18),Z1319,Z1319⟩,⟨Z2062,Z7253,Z2062,Z2062⟩,Z3082⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5349 u84 84) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1510,Z6713,Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R Z7426 u18 18),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u78 Z293 78),Z3760,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1129,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1129,Z1129⟩,⟨Z1731,Z6895,Z1731,Z1731⟩,⟨(R u113 Z2616 113),Z7628,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z398,Z4805,Z398,Z398⟩,⟨Z1203,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1203,Z1203⟩,⟨Z1973,(R Z7072 u18 18),Z1973,Z1973⟩,(R u64 Z2849 64)⟩,⟨⟨Z610,(R Z4997 u112 112),Z610,Z610⟩,⟨Z1387,Z6206,Z1387,Z1387⟩,⟨Z2094,(R (R Z7301 u16 16) u18 18),Z2094,Z2094⟩,(R u64 Z3171 64)⟩⟩,⟨⟨⟨Z161,Z3557,Z161,Z161⟩,⟨(R Z983 u84 84),(R Z5384 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1544 u14 14),Z6758,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 Z2334 45),(R Z7449 u18 18),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z336,Z3842,Z336,Z336⟩,⟨Z1146,(R (R Z5667 u96 96) u112 112),Z1146,Z1146⟩,⟨Z1784,(R Z6926 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2694 49),Z7660,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,(R Z4862 u96 96),Z459,Z459⟩,⟨Z1223,(R (R Z5816 u126 126) u127 127),Z1223,Z1223⟩,⟨Z1995,Z7142,Z1995,Z1995⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z663 109),(R (R Z5056 u126 126) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,(R Z6288 u16 16),Z1412,Z1412⟩,⟨Z2202,(R Z7329 u16 16),Z2202,Z2202⟩,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z721 78),(R Z5274 u96 96),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1433,(R Z6344 u18 18),Z1433,Z1433⟩,⟨(R u107 Z2234 107),(R Z7366 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3617,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1082,(R (R Z5502 u112 112) u127 127),Z1082,Z1082⟩,⟨Z1588,Z6800,Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R Z7484 u18 18),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z363,(R (R Z4581 u96 96) u126 126),Z363,Z363⟩,⟨Z1168,(R (R Z5746 u112 112) u127 127),Z1168,Z1168⟩,⟨(R u116 Z1877 116),Z6969,(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨Z2759,Z7764,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z542 107),(R Z4892 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1296,(R (R Z5866 u112 112) u126 126),Z1296,Z1296⟩,⟨Z2049,(R Z7200 u18 18),Z2049,Z2049⟩,(R Z2996 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z773,(R Z5310 u126 126),Z773,Z773⟩,⟨Z1492,Z6576,Z1492,Z1492⟩,⟨(R u107 Z2276 107),(R Z7412 u18 18),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u78 Z275 78),Z3691,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1111,(R Z5571 u127 127),Z1111,Z1111⟩,⟨(R u64 Z1632 64),Z6854,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2554 113),Z7544,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z386,(R Z4749 u126 126),Z386,Z386⟩,⟨Z1190,(R Z5768 u96 96),Z1190,Z1190⟩,⟨Z1943,Z7012,Z1943,Z1943⟩,⟨Z2811,Z7815,Z2811,Z2811⟩⟩,⟨⟨(R Z591 u16 16),(R Z4946 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1328 u18 18),Z6066,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2067,Z7265,Z2067,Z2067⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z930 u84 84) u90 90),(R (R Z5363 u84 84) u96 96),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1516,Z6719,Z1516,Z1516⟩,⟨(R u109 Z2320 109),(R Z7432 u18 18),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z309,Z3764,Z309,Z309⟩,⟨Z1133,(R (R Z5623 u90 90) u126 126),Z1133,Z1133⟩,⟨Z1756,Z6907,Z1756,Z1756⟩,⟨(R u116 Z2662 116),Z7635,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z402,Z4818,Z402,Z402⟩,⟨Z1209,(R (R Z5786 u96 96) u126 126),Z1209,Z1209⟩,⟨Z1981,(R Z7080 u18 18),Z1981,Z1981⟩,Z2869⟩,⟨⟨Z614,(R (R Z5016 u96 96) u112 112),Z614,Z614⟩,⟨Z1391,(R Z6246 u16 16),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3183⟩⟩,⟨⟨⟨Z165,Z3564,Z165,Z165⟩,⟨Z988,(R (R Z5395 u84 84) u126 126),Z988,Z988⟩,⟨Z1572,(R Z6767 u16 16),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7454 u18 18),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨Z1150,(R (R Z5700 u112 112) u126 126),Z1150,Z1150⟩,⟨(R u107 Z1827 107),(R Z6934 u18 18),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),Z7669,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z483,(R (R Z4866 u96 96) u126 126),Z483,Z483⟩,⟨Z1230,(R (R Z5830 u112 112) u126 126),Z1230,Z1230⟩,⟨Z2018,(R Z7176 u16 16),Z2018,Z2018⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z702 78),(R Z5201 u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1416,(R Z6302 u18 18),Z1416,Z1416⟩,⟨Z2206,(R Z7335 u16 16),Z2206,Z2206⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z5281,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1462 u90 90) u96 96),Z6410,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u107 Z2240 107),(R Z7392 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1091,(R (R Z5519 u90 90) u126 126),Z1091,Z1091⟩,⟨Z1592,Z6821,Z1592,Z1592⟩,⟨(R u113 Z2515 113),Z7504,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z372,(R (R Z4586 u96 96) u127 127),Z372,Z372⟩,⟨Z1177,(R Z5754 u96 96),Z1177,Z1177⟩,⟨(R u116 Z1882 116),Z6976,(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨Z2772,Z7774,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z551 107),Z4898,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1305 u90 90),(R (R Z5872 u126 126) u127 127),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2053,Z7227,Z2053,Z2053⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u78 Z804 78),(R (R Z5325 u84 84) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1497,Z6596,Z1497,Z1497⟩,⟨(R u45 Z2301 45),(R Z7416 u18 18),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u78 Z282 78),Z3713,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1121 u18 18),(R (R Z5588 u90 90) u96 96),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u64 Z1640 64),Z6863,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2558 113),Z7576,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z390,(R Z4785 u84 84),Z390,Z390⟩,⟨Z1195,(R (R Z5772 u96 96) u126 126),Z1195,Z1195⟩,⟨Z1959,(R Z7038 u18 18),Z1959,Z1959⟩,Z2819⟩,⟨⟨Z597,(R (R Z4951 u84 84) u127 127),Z597,Z597⟩,⟨Z1360,Z6094,Z1360,Z1360⟩,⟨Z2076,(R (R Z7293 u16 16) u18 18),Z2076,Z2076⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z934 u90 90),(R (R Z5374 u84 84) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1520,Z6736,Z1520,Z1520⟩,⟨(R u109 Z2324 109),(R Z7437 u18 18),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨Z1138,(R (R Z5641 u90 90) u126 126),Z1138,Z1138⟩,⟨Z1772,(R (R Z6917 u16 16) u18 18),Z1772,Z1772⟩,⟨(R u116 (R Z2676 u84 84) 116),Z7644,(R u116 (R Z2676 u84 84) 116),(R u116 (R Z2676 u84 84) 116)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4829 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1215,(R Z5791 u112 112),Z1215,Z1215⟩,⟨Z1987,Z7108,Z1987,Z1987⟩,Z2876⟩,⟨⟨(R u45 Z634 45),Z5023,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1397,(R Z6256 u16 16),Z1397,Z1397⟩,⟨Z2155,(R Z7314 u16 16),Z2155,Z2155⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z178,Z3572,Z178,Z178⟩,⟨Z1006,(R (R Z5406 u84 84) u126 126),Z1006,Z1006⟩,⟨Z1576,(R Z6771 u16 16),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7459 u18 18),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z347,Z3873,Z347,Z347⟩,⟨Z1154,(R Z5710 u96 96),Z1154,Z1154⟩,⟨Z1837,(R Z6938 u18 18),Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z7683,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4870,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z5845 u112 112) u126 126),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2023,(R Z7184 u16 16),Z2023,Z2023⟩,Z2958⟩,⟨⟨(R u78 Z709 78),Z5224,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1421,(R Z6310 u18 18),Z1421,Z1421⟩,⟨(R u43 Z2216 43),(R Z7341 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3394,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z752,(R Z5290 u126 126),Z752,Z752⟩,⟨Z1466,Z6442,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R Z7400 u18 18),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3653,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1097,(R Z5541 u127 127),Z1097,Z1097⟩,⟨Z1615,Z6839,Z1615,Z1615⟩,⟨(R u49 Z2527 49),Z7527,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4706 u112 112) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1181,(R (R Z5759 u96 96) u126 126),Z1181,Z1181⟩,⟨(R u45 Z1892 45),Z6992,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2782 u126 126),Z7780,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4902 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1311,Z6005,Z1311,Z1311⟩,⟨Z2058,Z7234,Z2058,Z2058⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z5335 u84 84) u112 112),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1503,Z6638,Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R Z7421 u18 18),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u78 Z288 78),Z3741,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1125,(R Z5600 u90 90),Z1125,Z1125⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6885 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7602,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z394,(R (R Z4794 u84 84) u112 112),Z394,Z394⟩,⟨Z1199,(R (R Z5777 u96 96) u126 126),Z1199,Z1199⟩,⟨Z1965,(R Z7064 u16 16),Z1965,Z1965⟩,Z2840⟩,⟨⟨Z605,(R (R Z4986 u90 90) u112 112),Z605,Z605⟩,⟨Z1381,(R Z6176 u18 18),Z1381,Z1381⟩,⟨Z2082,(R (R Z7297 u16 16) u18 18),Z2082,Z2082⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨Z959,(R (R Z5378 u84 84) u96 96),Z959,Z959⟩,⟨Z1530,Z6751,Z1530,Z1530⟩,⟨(R u109 Z2328 109),(R Z7444 u18 18),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z332,Z3820,Z332,Z332⟩,⟨Z1142,(R (R (R Z5652 u90 90) u126 126) u127 127),Z1142,Z1142⟩,⟨Z1779,(R Z6922 u16 16),Z1779,Z1779⟩,⟨(R u116 (R Z2680 u84 84) 116),Z7654,(R u116 (R Z2680 u84 84) 116),(R u116 (R Z2680 u84 84) 116)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4857 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1219,(R Z5801 u127 127),Z1219,Z1219⟩,⟨Z1991,Z7131,Z1991,Z1991⟩,(R u116 Z2885 116)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5034 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1408,(R Z6270 u16 16),Z1408,Z1408⟩,⟨Z2178,(R Z7320 u16 16),Z2178,Z2178⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3589,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1065,(R (R Z5413 u84 84) u126 126),Z1065,Z1065⟩,⟨Z1580,(R Z6782 u18 18),Z1580,Z1580⟩,⟨(R Z2457 u16 16),(R Z7468 u18 18),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z351,Z3880,Z351,Z351⟩,⟨Z1160,(R (R Z5715 u96 96) u126 126),Z1160,Z1160⟩,⟨(R Z1862 u52 52),(R Z6943 u18 18),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨Z2734,Z7733,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z503 78),Z4876,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R Z5852 u126 126) u127 127),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2035,(R Z7190 u18 18),Z2035,Z2035⟩,Z2968⟩,⟨⟨(R u78 Z713 78),(R Z5236 u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1425,(R Z6318 u18 18),Z1425,Z1425⟩,⟨(R u43 Z2224 43),(R Z7351 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z718 78),(R Z5267 u127 127),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1430,(R Z6334 u18 18),Z1430,Z1430⟩,⟨(R u107 Z2230 107),(R Z7362 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R Z193 u84 84),Z3614,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1072,(R (R Z5471 u96 96) u126 126),Z1072,Z1072⟩,⟨Z1585,(R Z6789 u18 18),Z1585,Z1585⟩,⟨(R u113 Z2506 113),(R Z7476 u18 18),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z357,(R (R Z4570 u96 96) u112 112),Z357,Z357⟩,⟨Z1165,(R Z5741 u126 126),Z1165,Z1165⟩,⟨(R u116 Z1873 116),Z6963,(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨Z2755,Z7742,Z2755,Z2755⟩⟩,⟨⟨(R u43 Z525 43),Z4885,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1279,(R (R Z5862 u126 126) u127 127),Z1279,Z1279⟩,⟨Z2046,(R Z7195 u18 18),Z2046,Z2046⟩,Z2986⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z764,(R (R Z5305 u112 112) u126 126),Z764,Z764⟩,⟨Z1488,Z6536,Z1488,Z1488⟩,⟨(R u107 Z2270 107),(R Z7407 u18 18),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3680,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1105,(R (R Z5550 u96 96) u127 127),Z1105,Z1105⟩,⟨(R (R Z1623 u96 96) u127 127),Z6850,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7537,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z383,Z4742,Z383,Z383⟩,⟨Z1187,(R Z5765 u96 96),Z1187,Z1187⟩,⟨(R u109 Z1931 109),Z7005,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2807,Z7794,Z2807,Z2807⟩⟩,⟨⟨(R Z588 u16 16),(R Z4940 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1320,(R Z6044 u18 18),Z1320,Z1320⟩,⟨Z2063,Z7257,Z2063,Z2063⟩,(R u116 Z3087 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5350 u84 84) u90 90) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1513,Z6714,Z1513,Z1513⟩,⟨(R u109 Z2317 109),(R Z7427 u18 18),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z296,Z3761,Z296,Z296⟩,⟨Z1130,(R (R Z5614 u90 90) u96 96),Z1130,Z1130⟩,⟨Z1742,(R Z6902 u18 18),Z1742,Z1742⟩,⟨(R u113 Z2617 113),Z7630,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z399,Z4809,Z399,Z399⟩,⟨Z1204,(R (R (R Z5782 u96 96) u112 112) u127 127),Z1204,Z1204⟩,⟨Z1975,(R Z7073 u18 18),Z1975,Z1975⟩,(R u64 Z2854 64)⟩,⟨⟨Z611,Z4999,Z611,Z611⟩,⟨Z1388,Z6218,Z1388,Z1388⟩,⟨(R Z2097 u112 112),(R (R Z7303 u16 16) u18 18),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u64 Z3173 64)⟩⟩,⟨⟨⟨Z162,Z3559,Z162,Z162⟩,⟨(R Z984 u84 84),(R (R Z5385 u84 84) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1545 u14 14),Z6760,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u45 Z2335 45),(R Z7450 u18 18),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z340,Z3845,Z340,Z340⟩,⟨Z1147,(R Z5669 u96 96),Z1147,Z1147⟩,⟨(R u43 Z1789 43),(R Z6928 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2700 49),Z7661,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z463,(R (R Z4863 u96 96) u112 112),Z463,Z463⟩,⟨Z1224,Z5819,Z1224,Z1224⟩,⟨Z1996,Z7159,Z1996,Z1996⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z664 109),(R Z5194 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1413,(R Z6296 u18 18),Z1413,Z1413⟩,⟨Z2203,(R Z7332 u16 16),Z2203,Z2203⟩,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z722 78),(R (R Z5275 u96 96) u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1449,Z6350,Z1449,Z1449⟩,⟨(R u107 Z2236 107),(R Z7368 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3618,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,(R (R Z5508 u126 126) u127 127),Z1083,Z1083⟩,⟨Z1589,Z6812,Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z7492,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z365,(R (R Z4582 u96 96) u126 126),Z365,Z365⟩,⟨Z1173,(R Z5751 u127 127),Z1173,Z1173⟩,⟨Z1878,Z6972,Z1878,Z1878⟩,⟨Z2760,Z7769,Z2760,Z2760⟩⟩,⟨⟨(R u107 Z545 107),(R Z4894 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1301 u90 90),(R (R Z5867 u112 112) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2050,Z7206,Z2050,Z2050⟩,(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z774,(R (R Z5312 u126 126) u127 127),Z774,Z774⟩,⟨Z1493,Z6580,Z1493,Z1493⟩,⟨(R u107 Z2277 107),(R Z7413 u18 18),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z276,Z3708,Z276,Z276⟩,⟨Z1115,(R (R Z5579 u112 112) u126 126),Z1115,Z1115⟩,⟨(R u64 Z1634 64),Z6856,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2555 113),Z7569,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z387,(R Z4750 u127 127),Z387,Z387⟩,⟨Z1191,(R (R Z5769 u96 96) u112 112),Z1191,Z1191⟩,⟨Z1950,Z7014,Z1950,Z1950⟩,Z2812⟩,⟨⟨Z593,(R (R Z4947 u84 84) u112 112),Z593,Z593⟩,⟨(R Z1329 u18 18),Z6074,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2068,Z7268,Z2068,Z2068⟩,(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z931 u84 84) u90 90),(R (R Z5371 u84 84) u126 126),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1517,Z6722,Z1517,Z1517⟩,⟨(R u109 Z2321 109),(R Z7434 u18 18),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z310,Z3769,Z310,Z310⟩,⟨Z1134,(R Z5629 u90 90),Z1134,Z1134⟩,⟨Z1768,Z6908,Z1768,Z1768⟩,⟨(R u116 Z2665 116),Z7636,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z403,(R Z4821 u112 112),Z403,Z403⟩,⟨Z1212,(R (R Z5787 u96 96) u127 127),Z1212,Z1212⟩,⟨Z1982,Z7086,Z1982,Z1982⟩,Z2870⟩,⟨⟨Z615,(R Z5018 u96 96),Z615,Z615⟩,⟨Z1393,(R Z6248 u16 16),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7308 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨Z172,Z3568,Z172,Z172⟩,⟨Z994,(R (R Z5396 u84 84) u127 127),Z994,Z994⟩,⟨Z1573,(R Z6768 u16 16),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7455 u18 18),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨Z1151,(R (R Z5701 u112 112) u127 127),Z1151,Z1151⟩,⟨(R u107 Z1828 107),(R Z6935 u18 18),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),Z7670,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4867 u96 96) u127 127),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1231,(R (R Z5831 u112 112) u127 127),Z1231,Z1231⟩,⟨Z2020,(R Z7177 u16 16),Z2020,Z2020⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z703 78),(R (R Z5203 u84 84) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1417,(R Z6304 u18 18),Z1417,Z1417⟩,⟨(R u43 Z2210 43),(R Z7336 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),(R Z5283 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1463 u84 84) u90 90),Z6414,(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R u107 Z2241 107),(R Z7393 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,Z5521,Z1093,Z1093⟩,⟨Z1609,Z6823,Z1609,Z1609⟩,⟨(R u113 Z2516 113),Z7505,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4588 u96 96) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1178,(R (R Z5756 u96 96) u112 112),Z1178,Z1178⟩,⟨(R u116 Z1883 116),Z6978,(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨Z2773,Z7776,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z554 107),(R Z4899 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1306,(R Z5966 u16 16),Z1306,Z1306⟩,⟨Z2054,Z7228,Z2054,Z2054⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u78 Z805 78),(R (R Z5330 u84 84) u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1499,Z6602,Z1499,Z1499⟩,⟨(R u45 Z2309 45),(R Z7417 u18 18),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u78 Z284 78),Z3715,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1122,(R (R Z5593 u90 90) u112 112),Z1122,Z1122⟩,⟨(R u64 Z1643 64),Z6870,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2588 49),Z7597,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z391,(R (R Z4789 u84 84) u96 96),Z391,Z391⟩,⟨Z1196,(R (R Z5773 u96 96) u127 127),Z1196,Z1196⟩,⟨Z1961,(R (R Z7053 u16 16) u18 18),Z1961,Z1961⟩,Z2820⟩,⟨⟨Z599,(R (R Z4981 u90 90) u96 96),Z599,Z599⟩,⟨Z1362,(R Z6112 u18 18),Z1362,Z1362⟩,⟨Z2078,(R (R Z7294 u16 16) u18 18),Z2078,Z2078⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z5375 u84 84) u96 96),Z936,Z936⟩,⟨Z1523,Z6739,Z1523,Z1523⟩,⟨(R u109 Z2325 109),(R Z7438 u18 18),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z329,Z3816,Z329,Z329⟩,⟨Z1139,(R (R Z5644 u90 90) u112 112),Z1139,Z1139⟩,⟨Z1774,(R Z6918 u16 16),Z1774,Z1774⟩,⟨(R u116 (R Z2677 u84 84) 116),Z7648,(R u116 (R Z2677 u84 84) 116),(R u116 (R Z2677 u84 84) 116)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4830 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1216,Z5792,Z1216,Z1216⟩,⟨Z1988,Z7109,Z1988,Z1988⟩,(R u116 Z2878 116)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5024 u112 112),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1403,(R Z6262 u16 16),Z1403,Z1403⟩,⟨Z2175,(R Z7316 u16 16),Z2175,Z2175⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z180,Z3574,Z180,Z180⟩,⟨Z1042,(R (R Z5408 u84 84) u112 112),Z1042,Z1042⟩,⟨Z1577,(R Z6777 u16 16),Z1577,Z1577⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7462 u18 18),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z348,Z3874,Z348,Z348⟩,⟨Z1155,(R Z5711 u96 96),Z1155,Z1155⟩,⟨Z1850,(R Z6939 u18 18),Z1850,Z1850⟩,⟨(R u113 Z2725 113),Z7685,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4871 u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R Z1249 u84 84) u96 96),(R (R Z5846 u112 112) u127 127),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2025,(R Z7186 u16 16),Z2025,Z2025⟩,Z2959⟩,⟨⟨(R u78 Z710 78),(R Z5225 u96 96),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1422,(R Z6312 u18 18),Z1422,Z1422⟩,⟨(R u43 Z2218 43),(R Z7343 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨Z35,Z3395,Z35,Z35⟩,⟨Z755,(R Z5293 u112 112),Z755,Z755⟩,⟨Z1467,Z6456,Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R Z7401 u18 18),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,(R Z5544 u96 96),Z1098,Z1098⟩,⟨(R Z1619 u96 96),Z6840,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2528 49),Z7529,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4708 u112 112) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1182,(R (R Z5760 u96 96) u127 127),Z1182,Z1182⟩,⟨(R u109 Z1918 109),Z6997,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2784 u126 126),Z7783,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z565,(R (R Z4903 u126 126) u127 127),Z565,Z565⟩,⟨Z1313,Z6007,Z1313,Z1313⟩,⟨Z2059,Z7236,Z2059,Z2059⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5338 u84 84) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1506,Z6646,Z1506,Z1506⟩,⟨(R u109 Z2313 109),(R Z7423 u18 18),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1126,(R (R Z5607 u90 90) u127 127),Z1126,Z1126⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6886 u18 18),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7608,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z395,(R Z4795 u84 84),Z395,Z395⟩,⟨Z1200,(R (R Z5778 u96 96) u127 127),Z1200,Z1200⟩,⟨Z1967,(R Z7068 u18 18),Z1967,Z1967⟩,(R u64 Z2842 64)⟩,⟨⟨Z607,(R Z4988 u90 90),Z607,Z607⟩,⟨Z1382,Z6182,Z1382,Z1382⟩,⟨Z2085,(R (R Z7298 u16 16) u18 18),Z2085,Z2085⟩,(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨⟨Z158,Z3547,Z158,Z158⟩,⟨Z962,(R (R Z5379 u84 84) u96 96),Z962,Z962⟩,⟨Z1532,Z6755,Z1532,Z1532⟩,⟨(R u45 Z2330 45),(R Z7445 u18 18),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z333,Z3821,Z333,Z333⟩,⟨Z1143,(R Z5653 u96 96),Z1143,Z1143⟩,⟨Z1780,(R Z6923 u16 16),Z1780,Z1780⟩,⟨Z2681,Z7656,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),(R Z4859 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1220,(R (R Z5809 u112 112) u126 126),Z1220,Z1220⟩,⟨Z1992,Z7138,Z1992,Z1992⟩,(R Z2890 u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z5042 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1409,(R Z6278 u16 16),Z1409,Z1409⟩,⟨Z2195,(R Z7323 u16 16),Z2195,Z2195⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z189,Z3591,Z189,Z189⟩,⟨Z1067,(R (R Z5414 u84 84) u127 127),Z1067,Z1067⟩,⟨Z1581,(R Z6783 u18 18),Z1581,Z1581⟩,⟨(R u49 Z2491 49),(R Z7470 u18 18),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z352,Z3881,Z352,Z352⟩,⟨Z1161,(R (R Z5716 u96 96) u127 127),Z1161,Z1161⟩,⟨(R Z1863 u52 52),(R Z6944 u18 18),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨Z2744,Z7734,Z2744,Z2744⟩⟩,⟨⟨(R Z509 u90 90),(R Z4878 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1254,(R (R Z5855 u112 112) u126 126),Z1254,Z1254⟩,⟨Z2038,(R Z7191 u18 18),Z2038,Z2038⟩,Z2970⟩,⟨⟨(R u78 Z714 78),Z5247,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1426,(R Z6320 u18 18),Z1426,Z1426⟩,⟨(R u107 Z2226 107),(R Z7353 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z719 78),(R Z5270 u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1431,(R Z6336 u18 18),Z1431,Z1431⟩,⟨(R u107 Z2232 107),(R Z7363 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R (R Z5472 u96 96) u127 127),Z1076,Z1076⟩,⟨Z1586,(R Z6791 u18 18),Z1586,Z1586⟩,⟨(R u113 Z2507 113),(R Z7477 u18 18),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z359,(R (R Z4572 u96 96) u112 112),Z359,Z359⟩,⟨Z1166,(R Z5742 u127 127),Z1166,Z1166⟩,⟨(R u116 Z1875 116),Z6964,(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨Z2756,Z7744,Z2756,Z2756⟩⟩,⟨⟨(R u43 Z530 43),(R Z4887 u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1292,(R (R Z5864 u112 112) u126 126),Z1292,Z1292⟩,⟨Z2047,(R Z7196 u18 18),Z2047,Z2047⟩,(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z767,(R (R Z5306 u112 112) u127 127),Z767,Z767⟩,⟨Z1489,Z6540,Z1489,Z1489⟩,⟨(R u107 Z2271 107),(R Z7409 u18 18),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3684,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1109,(R Z5565 u127 127),Z1109,Z1109⟩,⟨Z1627,Z6852,Z1627,Z1627⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7539,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z384,Z4745,Z384,Z384⟩,⟨Z1188,(R (R Z5766 u96 96) u126 126),Z1188,Z1188⟩,⟨(R u109 Z1936 109),Z7006,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2809,Z7801,Z2809,Z2809⟩⟩,⟨⟨Z589,(R (R Z4942 u84 84) u96 96),Z589,Z589⟩,⟨Z1323,Z6050,Z1323,Z1323⟩,⟨Z2064,Z7258,Z2064,Z2064⟩,(R u116 Z3092 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5353 u84 84) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1514,(R Z6715 u16 16),Z1514,Z1514⟩,⟨(R u109 Z2318 109),(R Z7428 u18 18),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1131,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1131,Z1131⟩,⟨Z1754,Z6904,Z1754,Z1754⟩,⟨(R u116 Z2659 116),Z7633,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z400,(R Z4812 u127 127),Z400,Z400⟩,⟨Z1206,(R (R Z5784 u96 96) u126 126),Z1206,Z1206⟩,⟨Z1976,(R Z7076 u18 18),Z1976,Z1976⟩,(R u64 Z2855 64)⟩,⟨⟨Z612,(R Z5002 u96 96),Z612,Z612⟩,⟨Z1389,(R (R Z6234 u16 16) u18 18),Z1389,Z1389⟩,⟨Z2098,(R (R Z7304 u16 16) u18 18),Z2098,Z2098⟩,(R u64 Z3174 64)⟩⟩,⟨⟨⟨Z163,Z3560,Z163,Z163⟩,⟨(R Z985 u84 84),(R (R Z5389 u84 84) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u78 Z1553 78),Z6762,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2337 45),(R Z7451 u18 18),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z341,Z3848,Z341,Z341⟩,⟨Z1148,(R (R Z5670 u96 96) u126 126),Z1148,Z1148⟩,⟨(R u107 Z1815 107),(R Z6932 u18 18),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),Z7665,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z474,(R Z4864 u96 96),Z474,Z474⟩,⟨Z1225,(R Z5823 u112 112),Z1225,Z1225⟩,⟨Z2006,(R (R Z7173 u16 16) u18 18),Z2006,Z2006⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z699 78),(R Z5197 u84 84),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1414,(R Z6298 u18 18),Z1414,Z1414⟩,⟨Z2204,(R Z7333 u16 16),Z2204,Z2204⟩,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z723 78),(R (R Z5276 u96 96) u127 127),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),Z6402,(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2237 107),(R Z7373 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1089,(R Z5510 u90 90),Z1089,Z1089⟩,⟨Z1590,Z6819,Z1590,Z1590⟩,⟨(R u113 Z2511 113),Z7502,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z366,(R (R Z4583 u96 96) u126 126),Z366,Z366⟩,⟨Z1175,(R (R Z5752 u126 126) u127 127),Z1175,Z1175⟩,⟨(R u116 Z1879 116),Z6973,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨Z2763,Z7770,Z2763,Z2763⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4896 u112 112) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1302 u90 90),(R (R (R Z5868 u112 112) u126 126) u127 127),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2051,Z7213,Z2051,Z2051⟩,(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z775,(R (R Z5317 u84 84) u96 96),Z775,Z775⟩,⟨Z1494,Z6586,Z1494,Z1494⟩,⟨(R u107 Z2278 107),(R Z7414 u18 18),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z277,Z3710,Z277,Z277⟩,⟨(R Z1116 u18 18),(R (R Z5580 u112 112) u127 127),(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1636,Z6857,Z1636,Z1636⟩,⟨(R u113 Z2556 113),Z7571,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z388,(R Z4774 u96 96),Z388,Z388⟩,⟨Z1193,(R Z5770 u96 96),Z1193,Z1193⟩,⟨Z1955,Z7018,Z1955,Z1955⟩,Z2816⟩,⟨⟨Z594,(R Z4949 u84 84),Z594,Z594⟩,⟨Z1330,Z6078,Z1330,Z1330⟩,⟨Z2069,Z7270,Z2069,Z2069⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z932 u84 84),(R (R Z5372 u84 84) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1518,Z6725,Z1518,Z1518⟩,⟨(R u109 Z2322 109),(R Z7435 u18 18),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z320,Z3810,Z320,Z320⟩,⟨Z1135,(R (R Z5630 u90 90) u126 126),Z1135,Z1135⟩,⟨Z1770,Z6909,Z1770,Z1770⟩,⟨(R u116 Z2666 116),Z7641,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z404,Z4822,Z404,Z404⟩,⟨Z1213,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1213,Z1213⟩,⟨Z1984,Z7098,Z1984,Z1984⟩,(R u116 Z2872 116)⟩,⟨⟨Z616,(R (R Z5019 u96 96) u126 126),Z616,Z616⟩,⟨Z1394,(R Z6250 u16 16),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7312 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3237⟩⟩,⟨⟨⟨Z174,Z3569,Z174,Z174⟩,⟨Z995,(R (R Z5401 u84 84) u126 126),Z995,Z995⟩,⟨Z1574,(R Z6769 u16 16),Z1574,Z1574⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7457 u18 18),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z345,Z3866,Z345,Z345⟩,⟨Z1152,(R (R Z5707 u126 126) u127 127),Z1152,Z1152⟩,⟨(R u107 Z1830 107),(R Z6936 u18 18),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2718 113),Z7671,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z485 u14 14),Z4868,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1237,(R (R Z5837 u126 126) u127 127),Z1237,Z1237⟩,⟨Z2021,(R Z7178 u16 16),Z2021,Z2021⟩,Z2942⟩,⟨⟨(R u78 Z705 78),(R (R Z5207 u84 84) u127 127),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1419,(R Z6306 u18 18),Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R Z7337 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3392,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),(R Z5287 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1464 u84 84) u96 96),Z6422,(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨Z2242,(R Z7398 u18 18),Z2242,Z2242⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1094,(R Z5522 u96 96),Z1094,Z1094⟩,⟨Z1610,Z6831,Z1610,Z1610⟩,⟨(R u113 Z2517 113),Z7510,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4702 u112 112) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1179,(R Z5757 u96 96),Z1179,Z1179⟩,⟨Z1885,Z6980,Z1885,Z1885⟩,⟨Z2776,Z7778,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z556 107),(R Z4900 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1308,(R Z5972 u18 18),Z1308,Z1308⟩,⟨Z2055,Z7229,Z2055,Z2055⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z808,(R Z5332 u84 84),Z808,Z808⟩,⟨Z1500,Z6604,Z1500,Z1500⟩,⟨(R u45 Z2310 45),(R Z7419 u18 18),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z285,Z3733,Z285,Z285⟩,⟨Z1123,(R Z5595 u90 90),Z1123,Z1123⟩,⟨(R Z1646 u16 16),Z6871,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7599,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z392,(R Z4791 u84 84),Z392,Z392⟩,⟨Z1197,(R (R Z5774 u96 96) u112 112),Z1197,Z1197⟩,⟨Z1962,(R Z7056 u16 16),Z1962,Z1962⟩,Z2823⟩,⟨⟨Z602,(R Z4983 u90 90),Z602,Z602⟩,⟨Z1365,Z6140,Z1365,Z1365⟩,⟨Z2079,(R (R Z7295 u16 16) u18 18),Z2079,Z2079⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z941,(R (R Z5376 u84 84) u96 96),Z941,Z941⟩,⟨Z1524,Z6742,Z1524,Z1524⟩,⟨(R u109 Z2326 109),(R Z7440 u18 18),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z330,Z3817,Z330,Z330⟩,⟨Z1140,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1140,Z1140⟩,⟨Z1775,(R Z6919 u16 16),Z1775,Z1775⟩,⟨(R u116 (R Z2678 u84 84) 116),Z7650,(R u116 (R Z2678 u84 84) 116),(R u116 (R Z2678 u84 84) 116)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4833 u90 90) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1217,(R Z5795 u127 127),Z1217,Z1217⟩,⟨Z1989,Z7112,Z1989,Z1989⟩,(R u116 Z2879 116)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5027 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1404,(R Z6264 u16 16),Z1404,Z1404⟩,⟨Z2176,(R Z7317 u16 16),Z2176,Z2176⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z182,Z3575,Z182,Z182⟩,⟨Z1050,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1050,Z1050⟩,⟨Z1578,(R Z6779 u18 18),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7464 u18 18),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z349,Z3875,Z349,Z349⟩,⟨Z1157,(R (R Z5712 u96 96) u112 112),Z1157,Z1157⟩,⟨(R Z1858 u52 52),(R Z6940 u18 18),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u113 Z2726 113),Z7693,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4872,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1251 u96 96),(R Z5849 u127 127),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2029,(R Z7188 u18 18),Z2029,Z2029⟩,Z2962⟩,⟨⟨(R u78 Z711 78),(R Z5230 u112 112),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1423,(R Z6314 u18 18),Z1423,Z1423⟩,⟨(R u43 Z2222 43),(R Z7344 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z756,Z5294,Z756,Z756⟩,⟨Z1471,Z6460,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R Z7402 u18 18),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1099,(R (R Z5546 u96 96) u112 112),Z1099,Z1099⟩,⟨(R (R Z1620 u96 96) u127 127),Z6842,(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u49 Z2530 49),Z7532,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z380,(R (R Z4730 u126 126) u127 127),Z380,Z380⟩,⟨Z1184,(R Z5762 u96 96),Z1184,Z1184⟩,⟨(R u109 Z1924 109),Z7001,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2785 u126 126),Z7784,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z579,(R Z4927 u96 96),Z579,Z579⟩,⟨Z1314,Z6034,Z1314,Z1314⟩,⟨Z2060,Z7249,Z2060,Z2060⟩,(R u64 Z3065 64)⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5342 u84 84) u90 90) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1507,Z6658,Z1507,Z1507⟩,⟨(R u109 Z2314 109),(R Z7424 u18 18),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u78 Z290 78),Z3758,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1127,(R (R Z5609 u90 90) u96 96),Z1127,Z1127⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6889,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),Z7610,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z396,(R (R Z4797 u84 84) u126 126),Z396,Z396⟩,⟨Z1201,(R (R Z5779 u96 96) u112 112),Z1201,Z1201⟩,⟨Z1969,(R Z7069 u18 18),Z1969,Z1969⟩,Z2843⟩,⟨⟨Z608,(R (R Z4989 u90 90) u126 126),Z608,Z608⟩,⟨Z1383,Z6198,Z1383,Z1383⟩,⟨Z2088,(R (R Z7299 u16 16) u18 18),Z2088,Z2088⟩,(R u64 Z3162 64)⟩⟩,⟨⟨⟨Z159,Z3553,Z159,Z159⟩,⟨Z979,(R (R (R Z5380 u84 84) u96 96) u126 126),Z979,Z979⟩,⟨Z1537,Z6756,Z1537,Z1537⟩,⟨(R u45 Z2331 45),(R Z7446 u18 18),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨Z1144,(R Z5662 u127 127),Z1144,Z1144⟩,⟨Z1781,(R Z6924 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2682 49),Z7657,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4860 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1221,(R (R Z5810 u112 112) u127 127),Z1221,Z1221⟩,⟨Z1993,Z7139,Z1993,Z1993⟩,Z2893⟩,⟨⟨(R u109 Z659 109),(R (R Z5049 u112 112) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1410,(R Z6280 u16 16),Z1410,Z1410⟩,⟨Z2197,(R Z7324 u16 16),Z2197,Z2197⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3598,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1068,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1068,Z1068⟩,⟨Z1582,(R Z6784 u18 18),Z1582,Z1582⟩,⟨(R u49 Z2494 49),(R Z7471 u18 18),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨Z1162,(R Z5723 u126 126),Z1162,Z1162⟩,⟨(R u116 Z1866 116),Z6950,(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨Z2749,Z7735,Z2749,Z2749⟩⟩,⟨⟨Z512,Z4879,Z512,Z512⟩,⟨Z1255,(R (R Z5856 u112 112) u127 127),Z1255,Z1255⟩,⟨Z2041,(R Z7192 u18 18),Z2041,Z2041⟩,Z2971⟩,⟨⟨(R u78 Z715 78),(R Z5248 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1427,(R Z6322 u18 18),Z1427,Z1427⟩,⟨(R u107 Z2227 107),(R Z7354 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25121 ok25121)
