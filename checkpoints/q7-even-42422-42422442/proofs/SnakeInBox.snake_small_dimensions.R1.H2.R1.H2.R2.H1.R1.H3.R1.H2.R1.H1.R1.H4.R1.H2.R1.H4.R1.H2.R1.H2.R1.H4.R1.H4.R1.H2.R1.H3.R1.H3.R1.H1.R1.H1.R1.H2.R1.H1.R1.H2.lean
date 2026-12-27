import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s12664 : Store4 := (node (node (node (node (node (lf 57349) (lf 17047077022) (lf 136905708437720) (lf 127552476479496)) (node (lf 918828891447050372) (lf 114912858316945) (lf 3391829) (lf 918828891447050372)) (node (lf 10330573011789929414664) (lf 16980353229) (lf 138548129792016) (lf 10330573011789929414664)) (node (lf 11611185293) (lf 140203907735727) (lf 16107536496) (lf 11611185293))) (node (node (lf 11074084997) (lf 13893165191) (lf 139105000128732) (lf 97867675353126)) (node (lf 7600842263877932630150) (lf 1098999269854716100) (lf 3375481) (lf 7600842263877932630150)) (node (lf 10671579279) (lf 16443580645) (lf 139648178307096) (lf 10671579279)) (node (lf 63225878454323) (lf 132507124957392) (lf 136351522422836) (lf 63225878454323))) (node (node (lf 92918464454791) (lf 15772262603) (lf 3391773) (lf 130857453863016)) (node (lf 10403094675) (lf 2023575) (lf 13087653934) (lf 10403094675)) (node (lf 30239724216359) (lf 66527500509225) (lf 17046683676) (lf 30239724216359)) (node (lf 16443154611) (lf 139104664576181) (lf 16912449594) (lf 16443154611))) (node (node (lf 11476885643) (lf 12322920481182758551566) (lf 3506487) (lf 11476885643)) (node (lf 117110136316053) (lf 1007643) (lf 16643981379) (lf 117110136316053)) (node (lf 128104447402149) (lf 9150666052578913616040) (lf 98967321215016) (lf 128104447402149)) (node (lf 1107986125593821334) (lf 7986798647) (lf 139651802185806) (lf 1107986125593821334)))) (node (node (node (lf 1204357) (lf 46734412161093) (lf 8389615675) (lf 97866064740366)) (node (lf 43433863536647) (lf 114912724066449) (lf 3539285) (lf 43433863536647)) (node (lf 972861642219094152) (lf 1990885) (lf 92369177608216) (lf 972861642219094152)) (node (lf 61026049777679) (lf 140203773452495) (lf 98967723868206) (lf 61026049777679))) (node (node (lf 13221666949) (lf 128106595147973) (lf 1040505) (lf 114360350015526)) (node (lf 1140973577) (lf 1098999269653250196) (lf 3416479) (lf 1140973577)) (node (lf 2080612369) (lf 16443547813) (lf 1409052) (lf 2080612369)) (node (lf 1089971177462849682) (lf 16577880243) (lf 109963377180726) (lf 1089971177462849682))) (node (node (lf 92918464454789) (lf 5167996941) (lf 3490079) (lf 92918464454789)) (node (lf 801725406134829203) (lf 8120901717) (lf 12214255651) (lf 801725406134829203)) (node (lf 96218610196615) (lf 136905372803301) (lf 98966650126366) (lf 96218610196615)) (node (lf 12148056213) (lf 136905641205973) (lf 131954818023496) (lf 12148056213))) (node (node (lf 42333143932939) (lf 1071971074416656526) (lf 3506491) (lf 42333143932939)) (node (lf 954862087250813060) (lf 1810587) (lf 83572547584016) (lf 954862087250813060)) (node (lf 127554691580068) (lf 16040943787) (lf 131952670539816) (lf 127554691580068)) (node (lf 1414197357163462682) (lf 16712130743) (lf 139652204838996) (lf 1414197357163462682)))) (node (node (node (lf 1597575) (lf 8412670172896167502018) (lf 17114833147) (lf 107762072190996)) (node (lf 87420906365063) (lf 941365585509941392) (lf 3490139) (lf 87420906365063)) (node (lf 3959676955) (lf 1892547) (lf 100065759117336) (lf 3959676955)) (node (lf 131403384971431) (lf 925807) (lf 131953073193006) (lf 131403384971431))) (node (node (lf 13355835527) (lf 128106595131529) (lf 991345) (lf 107764085456946)) (node (lf 114908697059465) (lf 581655) (lf 13087408144) (lf 114908697059465)) (node (lf 237593) (lf 16577798375) (lf 475164) (lf 237593)) (node (lf 64324987412517) (lf 68727597867093) (lf 131953610063926) (lf 64324987412517))) (node (node (lf 110512261177481) (lf 112713566560397) (lf 3391797) (lf 110512261177481)) (node (lf 46730922074117) (lf 14564368585) (lf 13423370312) (lf 46730922074117)) (node (lf 1035927981531660455) (lf 136905372803241) (lf 112160789856286) (lf 1035927981531660455)) (node (lf 1396146124410372118) (lf 139104664461493) (lf 116561923440716) (lf 1396146124410372118))) (node (node (lf 112709673787531) (lf 44535523156041) (lf 3424585) (lf 112709673787531)) (node (lf 3691175943) (lf 137453719077018) (lf 98965710602256) (lf 3691175943)) (node (lf 1400875) (lf 1639378441600843876) (lf 11678351406) (lf 1400875)) (node (lf 2064556) (lf 9372063017957968363702) (lf 138555109113976) (lf 2064556)))) (node (node (node (lf 873778601320824964) (lf 8412670172895966150788) (lf 17114816747) (lf 97867541135396)) (node (lf 113810124972175) (lf 12544308438262711230532) (lf 3309923) (lf 113810124972175)) (node (lf 1946329101) (lf 1089999768121016514) (lf 116558433779736) (lf 1946329101)) (node (lf 131403384938639) (lf 132507192074449) (lf 112162266251316) (lf 131403384938639))) (node (node (lf 40134926082057) (lf 8560262138234951729288) (lf 3244301) (lf 1900648)) (node (lf 114358941237388) (lf 2023641) (lf 1597468) (lf 114358941237388)) (node (lf 99517413531813) (lf 16577781927) (lf 14227767324) (lf 99517413531813)) (node (lf 1387172460461703204) (lf 139104933028083) (lf 13690830906) (lf 1387172460461703204))) (node (node (lf 10403029131) (lf 990904631520952460) (lf 3359031) (lf 10403029131)) (node (lf 99516071190675) (lf 14564270233) (lf 14227767363) (lf 99516071190675)) (node (lf 57727112241189) (lf 9150666052579048063144) (lf 136350046027806) (lf 57727112241189)) (node (lf 12282388647) (lf 9150688575524852891828) (lf 139651667968076) (lf 12282388647))) (node (node (lf 112711552868493) (lf 62127843418129) (lf 3408207) (lf 112711552868493)) (node (lf 12282175639) (lf 6241820701) (lf 112159850332176) (lf 12282175639)) (node (lf 128654538801323) (lf 132507192090799) (lf 13423181896) (lf 128654538801323)) (node (lf 17114194079) (lf 136905775554793) (lf 78074452492296) (lf 17114194079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1614019) (lf 1121531563521933528) (lf 78074720927756)) (node (lf 1171471) (lf 132505178595529) (lf 3424597) (lf 1171471)) (node (lf 84122707067016) (lf 106994141370981130044981282) (lf 139647641436176) (lf 84122707067016)) (node (lf 95119165653132) (lf 132507191861423) (lf 16644407416) (lf 95119165653132))) (node (node (lf 13221568645) (lf 8486430125394151096454) (lf 17114816751) (lf 1359910)) (node (lf 7600842271574514024582) (lf 990910679573102740) (lf 3408249) (lf 7600842271574514024582)) (node (lf 10671546511) (lf 15638241477) (lf 10603446300) (lf 10671546511)) (node (lf 63225878470707) (lf 16175136976) (lf 138550545711156) (lf 63225878470707))) (node (node (lf 92919001325703) (lf 13758980235) (lf 3440925) (lf 114361155321906)) (node (lf 12013707411) (lf 135254427353238) (lf 12080021539) (lf 12013707411)) (node (lf 30239724199943) (lf 136905372803303) (lf 92369580261406) (lf 30239724199943)) (node (lf 99517816152213) (lf 139104933028069) (lf 17046683706) (lf 99517816152213))) (node (node (lf 13624500363) (lf 12322920481182758518798) (lf 3359035) (lf 13624500363)) (node (lf 810731505810817156) (lf 1558312547454107674) (lf 16644595832) (lf 810731505810817156)) (node (lf 128104447402121) (lf 909419) (lf 100066832859176) (lf 128104447402121)) (node (lf 67623924949035) (lf 16712130803) (lf 131955623329876) (lf 67623924949035)))) (node (node (node (lf 1597573) (lf 117111747322053) (lf 8523833403) (lf 127552879132686)) (node (lf 87420906365067) (lf 132505178579089) (lf 3490135) (lf 87420906365067)) (node (lf 118757524684936) (lf 1876163) (lf 11543969816) (lf 118757524684936)) (node (lf 1360147563759878158) (lf 140203773452463) (lf 100067235512366) (lf 1360147563759878158))) (node (node (lf 13221798021) (lf 128107132035271) (lf 1040497) (lf 127554489745446)) (node (lf 1140957193) (lf 974937) (lf 3383707) (lf 1140957193)) (node (lf 253981) (lf 15369543845) (lf 11677319196) (lf 253981)) (node (lf 133052988022930) (lf 1126035163149394098) (lf 112162400469046) (lf 133052988022930))) (node (node (lf 92919001325701) (lf 5167947789) (lf 3359023) (lf 92919001325701)) (node (lf 1220629) (lf 5973385241) (lf 12214362166) (lf 1220629)) (node (lf 100616656707719) (lf 132506789388489) (lf 100066161770526) (lf 100616656707719)) (node (lf 16443154581) (lf 136905641205941) (lf 136352864600136) (lf 16443154581))) (node (node (lf 42333143932933) (lf 1071971074416623758) (lf 3547567) (lf 42333143932933)) (node (lf 3691192343) (lf 2056395) (lf 9663905808) (lf 3691192343)) (node (lf 1044928033423917192) (lf 16846250155) (lf 136350717116456) (lf 1044928033423917192)) (node (lf 16980025517) (lf 17114783987) (lf 136355548954736) (lf 16980025517)))) (node (node (node (lf 1204363) (lf 7822338331541218279556) (lf 16980599027) (lf 97866467393556)) (node (lf 96216999387271) (lf 1080978823360086160) (lf 3318163) (lf 96216999387271)) (node (lf 10671579283) (lf 1990891) (lf 10201022488) (lf 10671579283)) (node (lf 16040452267) (lf 7584211025) (lf 136351119769646) (lf 16040452267))) (node (node (lf 11208417415) (lf 128107668971721) (lf 3227907) (lf 114361155321906)) (node (lf 114908697043081) (lf 974871) (lf 13087473688) (lf 114908697043081)) (node (lf 237585) (lf 15638257863) (lf 13422362652) (lf 237585)) (node (lf 64324987412501) (lf 66528305913909) (lf 136351656640566) (lf 64324987412501))) (node (node (lf 110512261243017) (lf 990906280989769924) (lf 3424565) (lf 110512261243017)) (node (lf 46732801155093) (lf 16711885013) (lf 13691805772) (lf 46732801155093)) (node (lf 1035923583082487942) (lf 132506789159081) (lf 113260301500446) (lf 1035923583082487942)) (node (lf 1396180759362289702) (lf 139104664330421) (lf 131955086458956) (lf 1396180759362289702))) (node (node (lf 112711552835723) (lf 62127843434573) (lf 3375437) (lf 112711552835723)) (node (lf 10268893331) (lf 1810525) (lf 100065222246416) (lf 10268893331)) (node (lf 32438747488267) (lf 1957999) (lf 12081004596) (lf 32438747488267)) (node (lf 12282355871) (lf 2039929) (lf 139654620758136) (lf 12282355871)))) (node (node (node (lf 2483134469) (lf 5302198343) (lf 2072701) (lf 114360215797796)) (node (lf 113811198713999) (lf 12544200349672429617172) (lf 3178861) (lf 113811198713999)) (node (lf 10478164980977407000588) (lf 860261) (lf 131951596797976) (lf 10478164980977407000588)) (node (lf 1071952929991475342) (lf 16175186152) (lf 113261777895476) (lf 1071952929991475342))) (node (node (lf 79791760605869320014209030) (lf 1663051) (lf 3391763) (lf 1998964)) (node (lf 114358941237384) (lf 1777815) (lf 13087522846) (lf 114358941237384)) (node (lf 95119098552453) (lf 15503777959) (lf 16107044892) (lf 95119098552453)) (node (lf 1387172460461703188) (lf 136905641320661) (lf 14227767354) (lf 1387172460461703188))) (node (node (lf 11476770955) (lf 990906280989720716) (lf 3408183) (lf 11476770955)) (node (lf 117108257235091) (lf 16711884953) (lf 14228676692) (lf 117108257235091)) (node (lf 57727112241161) (lf 8855486620552901755048) (lf 138549069316126) (lf 57727112241161)) (node (lf 16577388723) (lf 9298276040562678857908) (lf 116562057658446) (lf 16577388723))) (node (node (lf 112711552835717) (lf 62127843385361) (lf 3440975) (lf 112711552835717)) (node (lf 10671546515) (lf 6241755165) (lf 116557896908816) (lf 10671546515)) (node (lf 128654538793098) (lf 140203907735783) (lf 13691617356) (lf 128654538793098)) (node (lf 12215238814) (lf 136905641238745) (lf 90169080578056) (lf 12215238814))))) (node (node (node (node (lf 1106053) (lf 1630403) (lf 136905708339416) (lf 81373255860236)) (node (lf 43433863553039) (lf 132505178595473) (lf 3473749) (lf 43433863553039)) (node (lf 972861642219094152) (lf 1892581) (lf 10200776728) (lf 972861642219094152)) (node (lf 25841409253391) (lf 140203773485263) (lf 16912842876) (lf 25841409253391))) (node (node (lf 10000375941) (lf 99135754527527676485877828) (lf 140204511772910) (lf 127554489745446)) (node (lf 1187857) (lf 1098999269854716052) (lf 3449251) (lf 1187857)) (node (lf 87421510402190) (lf 15638241445) (lf 1116979577059786780) (lf 87421510402190)) (node (lf 100067639189650) (lf 16577896691) (lf 139650057355316) (lf 100067639189650))) (node (node (lf 110511187370119) (lf 15772278987) (lf 3490077) (lf 134152364916786)) (node (lf 12013723795) (lf 1777753) (lf 12080144436) (lf 12013723795)) (node (lf 56628540203047) (lf 132506789404841) (lf 11544018974) (lf 56628540203047)) (node (lf 134702322573477) (lf 139104933028053) (lf 112163608428616) (lf 134702322573477))) (node (node (lf 7453250302387237781643) (lf 1071971074416656582) (lf 3391803) (lf 7453250302387237781643)) (node (lf 954862087250813074) (lf 1810635) (lf 16913031292) (lf 954862087250813074)) (node (lf 128104447385737) (lf 16846282987) (lf 11274764328) (lf 128104447385737)) (node (lf 1414162721943142426) (lf 17114800375) (lf 136353669906516) (lf 1414162721943142426)))) (node (node (node (lf 1138823) (lf 125908377215173) (lf 8255332411) (lf 90169885884436)) (node (lf 96216999387275) (lf 132505178546321) (lf 3359067) (lf 96216999387275)) (node (lf 118757524668552) (lf 1925351) (lf 95667712540696) (lf 118757524668552)) (node (lf 1360147563759845390) (lf 8855513644349823500462) (lf 11677417518) (lf 1360147563759845390))) (node (node (lf 11208302727) (lf 128106595147913) (lf 1024121) (lf 127554758180906)) (node (lf 79724190736521) (lf 729111) (lf 878285499884830736) (lf 79724190736521)) (node (lf 253977) (lf 7449944167) (lf 12080021532) (lf 253977)) (node (lf 1482805) (lf 2007157) (lf 113261912113206) (lf 1482805))) (node (node (lf 92919001391241) (lf 100344237589254090412032012) (lf 3457327) (lf 92919001391241)) (node (lf 46730922074131) (lf 8120901705) (lf 13087719478) (lf 46730922074131)) (node (lf 127005875364007) (lf 136904835899561) (lf 10603675678) (lf 127005875364007)) (node (lf 134702322458773) (lf 136905641074869) (lf 138551887888456) (lf 134702322458773))) (node (node (lf 9887580933094851559428) (lf 1071970524325265550) (lf 3375433) (lf 9887580933094851559428)) (node (lf 3691175955) (lf 1663131) (lf 86871082516496) (lf 3691175955)) (node (lf 127554691580040) (lf 15772246187) (lf 138549740404776) (lf 127554691580040)) (node (lf 1474732) (lf 17114783975) (lf 138554572243056) (lf 1474732)))) (node (node (node (lf 1597579) (lf 8412634141899923931268) (lf 16980599019) (lf 134150351650836)) (node (lf 113809185431687) (lf 1080978823225868432) (lf 3514795) (lf 113809185431687)) (node (lf 10671579275) (lf 1925315) (lf 109961363914776) (lf 10671579275)) (node (lf 131403384971407) (lf 925801) (lf 100067638165556) (lf 131403384971407))) (node (node (lf 13356032135) (lf 128107132035209) (lf 3293443) (lf 1605700)) (node (lf 79724123619464) (lf 1540295949652901910) (lf 286748) (lf 79724123619464)) (node (lf 204817) (lf 15638257831) (lf 13690830876) (lf 204817)) (node (lf 64324987297813) (lf 68727329169461) (lf 139650191573046) (lf 64324987297813))) (node (node (lf 7379382255801213173892) (lf 8117504253868195217548) (lf 3506485) (lf 7379382255801213173892)) (node (lf 29139004465157) (lf 14564368537) (lf 13826023502) (lf 29139004465157)) (node (lf 1035927981128999046) (lf 136904835670185) (lf 116558836432926) (lf 1035927981128999046)) (node (lf 1396180759362289686) (lf 9298276040563618513076) (lf 136353133035596) (lf 1396180759362289686))) (node (node (lf 95117487743109) (lf 62127843418185) (lf 3391821) (lf 95117487743109)) (node (lf 10671562903) (lf 6241820749) (lf 9664151568) (lf 10671562903)) (node (lf 129204361732267) (lf 62129856700463) (lf 12215222326) (lf 129204361732267)) (node (lf 17114259631) (lf 8121131113) (lf 139654889193596) (lf 17114259631)))) (node (node (node (lf 9463472261) (lf 13893181639) (lf 16980599029) (lf 134151425392676)) (node (lf 96217938911371) (lf 12544308438262711230484) (lf 3482023) (lf 96217938911371)) (node (lf 1302559) (lf 827461) (lf 136349643374616) (lf 1302559)) (node (lf 1466419) (lf 132507124957392) (lf 116560312827956) (lf 1466419))) (node (node (lf 79791760605869320014209028) (lf 5302231115) (lf 3408153) (lf 127557308317776)) (node (lf 114358941221000) (lf 2023623) (lf 13087604776) (lf 114358941221000)) (node (lf 1026919682362613892) (lf 9076870068535266164902) (lf 16643981340) (lf 1026919682362613892)) (node (lf 1387172460461588500) (lf 136905641320629) (lf 16107044922) (lf 1387172460461588500))) (node (node (lf 13624254603) (lf 12322920481182758551622) (lf 3424567) (lf 13624254603)) (node (lf 99516071190661) (lf 1117012018828214424) (lf 16107724912) (lf 99516071190661)) (node (lf 57727112224777) (lf 9150634525732254580904) (lf 139648580960286) (lf 57727112224777)) (node (lf 135801968418983) (lf 8121147447) (lf 136353267253326) (lf 135801968418983))) (node (node (lf 774698310208405636) (lf 114912858317001) (lf 3457359) (lf 774698310208405636)) (node (lf 10671546503) (lf 14832804045) (lf 131951059927056) (lf 10671546503)) (node (lf 11611234469) (lf 132507192058031) (lf 13825835086) (lf 11611234469)) (node (lf 17047142574) (lf 1121531563521933528) (lf 97865662087176) (lf 17047142574))))) (node (node (node (node (lf 1138821) (lf 1663171) (lf 136905574121688) (lf 97865930522636)) (node (lf 43433863536651) (lf 132505178579145) (lf 3490133) (lf 43433863536651)) (node (lf 118757524684948) (lf 1925349) (lf 86871619387416) (lf 118757524684948)) (node (lf 61026049810447) (lf 140203773485231) (lf 17047060606) (lf 61026049810447))) (node (node (lf 11074183301) (lf 99135164195684672269221896) (lf 1040509) (lf 97867675353126)) (node (lf 1140973581) (lf 1098997070629994644) (lf 3187075) (lf 1140973581)) (node (lf 2080612377) (lf 16443547845) (lf 11274616860) (lf 2080612377)) (node (lf 133053122248883) (lf 16443662515) (lf 12214288438) (lf 133053122248883))) (node (node (lf 84122371432581) (lf 8634004080183119200394) (lf 3522845) (lf 134154378182736)) (node (lf 12013756563) (lf 5973385289) (lf 13087703092) (lf 12013756563)) (node (lf 100617059377319) (lf 136904835915945) (lf 95668115193886) (lf 100617059377319)) (node (lf 134702322573461) (lf 139104933028021) (lf 116561655005256) (lf 134702322573461))) (node (node (lf 1155085) (lf 936862535504150670) (lf 3440955) (lf 1155085)) (node (lf 954862087049461892) (lf 2056413) (lf 17047249022) (lf 954862087049461892)) (node (lf 92919873962120) (lf 16040943819) (lf 116559507521576) (lf 92919873962120)) (node (lf 1414197357163462698) (lf 16712130791) (lf 138552693194836) (lf 1414197357163462698)))) (node (node (node (lf 1204359) (lf 125908377247941) (lf 8255266875) (lf 1212436)) (node (lf 113809185431691) (lf 1080978823360118984) (lf 3391835) (lf 113809185431691)) (node (lf 3959660571) (lf 1990887) (lf 98966247473176) (lf 3959660571)) (node (lf 11745452199) (lf 7584211049) (lf 116559910174766) (lf 11745452199))) (node (node (lf 11208351879) (lf 128107668906181) (lf 1024113) (lf 1458226)) (node (lf 114908697059469) (lf 974919) (lf 107212047613968) (lf 114908697059469)) (node (lf 253969) (lf 16040927463) (lf 12214255644) (lf 253969)) (node (lf 29140480991253) (lf 64329148440629) (lf 116560447045686) (lf 29140480991253))) (node (node (lf 110511187435657) (lf 114912724082829) (lf 3375413) (lf 110511187435657)) (node (lf 29139004465171) (lf 8120901657) (lf 1597498) (lf 29139004465171)) (node (lf 819750800968704134) (lf 136905372803273) (lf 109961766567966) (lf 819750800968704134)) (node (lf 1499191) (lf 139104664461525) (lf 139651399532616) (lf 1499191))) (node (node (lf 95117487743115) (lf 1712209) (lf 3408201) (lf 95117487743115)) (node (lf 3691241495) (lf 2056347) (lf 11543904272) (lf 3691241495)) (node (lf 127554691563656) (lf 1126030764498567338) (lf 139649252048936) (lf 127554691563656)) (node (lf 2064564) (lf 17114783927) (lf 139654083887216) (lf 2064564)))) (node (node (node (lf 1597587) (lf 8412670170696942895236) (lf 17114816755) (lf 1343524)) (node (lf 96217938927759) (lf 1744981) (lf 3162467) (lf 96217938927759)) (node (lf 86871821664394) (lf 1990851) (lf 112160387203096) (lf 86871821664394)) (node (lf 16040452263) (lf 7584161873) (lf 109963242962996) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 7969930299079227113608) (lf 3293449) (lf 1704016)) (node (lf 936828446616682632) (lf 1777863) (lf 548892) (lf 936828446616682632)) (node (lf 1351717) (lf 16040911015) (lf 13825064988) (lf 1351717)) (node (lf 1387137825643986964) (lf 64328208916533) (lf 13422362682) (lf 1387137825643986964))) (node (node (lf 9597722763) (lf 936861435992506508) (lf 3522869) (lf 9597722763)) (node (lf 46732801187861) (lf 16711885001) (lf 14227767331) (lf 46732801187861)) (node (lf 1035927981531652230) (lf 9150666052579048063176) (lf 131951999451166) (lf 1035927981531652230)) (node (lf 1396180759362191382) (lf 9298276040563618382004) (lf 138552156323916) (lf 1396180759362191382))) (node (node (lf 112709673787525) (lf 44535388905489) (lf 3359055) (lf 112709673787525)) (node (lf 10268893319) (lf 8389369941) (lf 109960827043856) (lf 10268893319)) (node (lf 95669055742090) (lf 140203907735787) (lf 1409082) (lf 95669055742090)) (node (lf 17114259615) (lf 13872496543863466164312) (lf 76974940848136) (lf 17114259615)))) (node (node (node (lf 10000343173) (lf 13490512007) (lf 16980549853) (lf 93469628776486)) (node (lf 96217938911367) (lf 134704470204565) (lf 3252619) (lf 96217938911367)) (node (lf 1288046537603203086) (lf 7852564517) (lf 138548666662936) (lf 1288046537603203086)) (node (lf 32439284441139) (lf 16175186128) (lf 131953475846196) (lf 32439284441139))) (node (node (lf 84122371432583) (lf 13893214411) (lf 3375389) (lf 130855843250256)) (node (lf 10109040946669330530323) (lf 1630359) (lf 1597612) (lf 10109040946669330530323)) (node (lf 1368103) (lf 1908841) (lf 16912449564) (lf 1368103)) (node (lf 12148170901) (lf 139104664576213) (lf 16643981370) (lf 12148170901))) (node (node (lf 11476787339) (lf 12322785372643846045710) (lf 3473719) (lf 11476787339)) (node (lf 117108257235077) (lf 1007709) (lf 16643981347) (lf 117108257235077)) (node (lf 92919941079177) (lf 9150666052579047833768) (lf 11544100904) (lf 92919941079177)) (node (lf 12282290327) (lf 8523800631) (lf 138552290541646) (lf 12282290327))) (node (node (lf 918813498284261508) (lf 132505178595533) (lf 3375445) (lf 918813498284261508)) (node (lf 1253401) (lf 16980353237) (lf 136349106503696) (lf 1253401)) (node (lf 11611234445) (lf 140203907735759) (lf 14228488276) (lf 11611234445)) (node (lf 17047142558) (lf 136905708437736) (lf 1114120) (lf 17047142558))))))
set_option maxRecDepth 524288 in
private def p12664 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x104417f82d5054a1ba435f84248e1f090c12c470585fe0f14382470d8d1e123a385c03f08411c2602180f709411c1e14583a28e0b0b6c364470384360972380c2db06a2101237fc04d02dd1bf604a8018813f0d441b5409d813a027c00c465984fe196237dc68306b51be602681028def104436dc3e508491b66026810a86570cac10c46d18582042a1c5c0f502150e1e1c583870cf91aa600780e28d2f00fc178448189020a622bdc6b5084912ae011821289530bd4104857b053512960608124893f03ec00c43db864e08521ebc3db06120f5a24cc23d04bd032607d80c8892b0cdc0ab44938cc20e3221ac435060510e6208842484bb08f412e4003800610e2107c20f054112461a186a8891f0b5434b448d85b615f2245c6d90db511ae14186d088af11ac22b42e3892a0b8a15ac4950569111624a84448007127c0014453894a114a219c4a9086502fe25480be88eb12a423a44518952114221dc4ab0875118e2558462889712ac2254437892610da181c49906050b8e24882e2887712341714433891e0b8a15ac48b056902fe21d80be800710cc001469b85a20bf434d420d85fe0832371c2db0dc51b7e16c86de838b0ca40e242118406084210bc203042d091e10382468427080c109421584060852111c20504451a7e07c865287d70fac34f46f581e60412364c40106d61b241f186a88de70b5c377c34f07f908361e7820c8d070fb434146e9879e0efc34a46bf8582041a10ec21d05851a5e083810b01b61ada345c04f01ea197a343c21b0cb6089c34584748aff03e4084457d87ca100420283bd0d0115ee24082248947128c1fb457981c21af2018c6c50af200c416d857c8af315ec2bf83e50af115fe018857d8b0610c42c0457b8062161c2158580807f10542098318806300c401f82db0d8911c62528470807f00c401f86c5097e1a5a2bcc687080100fe3628031026618a427784bf0dd203d40fe83e90ca610142008691007e0d0c0e386be806300c4379855f00621bac3628411057210941bf8373058a0b542bc8583097e15fc2be834104361bbc2bd8271047a082412e846d04491bbe20883010ddd1bce16c86c4888f11ac22340318d8a18a401880f502661ae427746df81ea013c082462982561512018c5790dd6104409581330a8a13bc07a81f70db215f4379857b04e200c41f686df0c511bce2088301084207b40e581068dbf15d425f855f05161b7c2b881510de3050431146298aea12fc2af86dd0c5215c2018c411097e10941bd80310ddf10840f686ed87820f4434a403185d20b0c092803104451bae2c184290b0d1ba636e828b0dbd1b9e1f486e5878e100234bc2db07ca1a5c20046e387d21012370c40b0d611b7e07a8097024a044c08a86b7020a19cc05a46dd81ea025c331c0bb024a00fc02381130cc51b6e1bf8425057a0fbc0fd809b04d51abe16a86ae8c5305440a086288db30dfc04c8425057a09aa236c47708d901de03b80188d4b0b4c35246d7880a0ccc16146d587ca100221ac003092610d2357c3d30d5d1b4e027828d01751b4610e8264890f12542434477895611da367c3fd0d3e1a02366c2c901ae0ecc17c829c8d970aec16084008d930f9c1a183fc8d8f0c04210420d841a0a82352c3c50d491b16098850a8d5f0bfc357449d81ea049408581070116036435b444d893a1132361c23f05e11b061df83188d7f054c0f046bd81f21aee16a810687630ec414e46b9809e197a251c65d09451ade023803f0031075608881d503d307a422d84658952119222cc4ab08b10da61b484588d6b0fac1f6831888fb127423e46b387ba1932358c19f0ca11abe07082a48d5b016400c426b850a09aa355c3e908011aa61a483190d4f105421046a585fe0a9222ec4a508b91a8e1f383e3063109961bf82648d43106420b83188d3f105c1d5469d85fa0a9234dc20b05411a6606181a48d030d24340469787ca0ee41e18411084a1a561bb837b06311a4e16d81068d230b6c33f468f822a022c092468d85ae0d3c202448189021a2e254846e8d130b6c3424483894a120a343c1f1078e07b221ec481095210f2342c0f5020d1a0e19784248d030f941a1831908320ddc212467f81f2041a33ec3b907860c62224c4950891110625484408cf70f941e6833b85a6100219cc33b06720b0a33cc313018e06aa33bc30d0ceb00b40a94673804a0202338c32106b119be191822906b9126e19a849a894f0b5c16144a185b6042224dc02f02ad071e06181c706bd0cb61c7832c892f087c00c440786420d6a1ffc029053e039a1b8c3a7034d0dae1ff82b9080d066619b802f03310da625584a082f30da40bc436386d60bc2196c363065a0dc4181849b094e125a10cc203043119b601a82c28cd70cdc334c19702a5017e02f86568ccf00ac195813c87ab0e9c1ea4361840600ac195821484b7080c015832b042d095e12d82e504ad0d7e1d381aa86af0cbc1ab41c5874e07141ec430580c60bc2117c361060a0d7a114c22f04520b0a332c3970c71198e08a80188cc30d9c1b282f08cbf0b64085465d8952120232dc23d0499196611f82528caf0da40bd465587de0802329c2db0215194608781e8821b0db41784103821a0aec08141998332055a327c32106ad19360cf81d480bb067c0dd405980b20174178464b818606a2324c02500fd) (ReplayFast.packedGroup 6 0x84a3ddc0310a5107a60f481d0887b05443a283ed0871040621e810083ab067c0ea47b98b0a10bc2c046298c5214a23dbc42d0b051ed62c284270b0d1ece1dd86948f63142c09885288e4f0bf439347af809a194a3d3c7a7090d1c9e01587268f5b03f416147ab87d20b6c371840708011b3e1f286ce8f530bfc1e284208f4f11fc23b83b08f470f3418e479b85b612723a0c0f50d1e1e8c35b4387870e1bda356c367048d073619481cc8387070c34c422d858608b4085469f85fa082c129460380a6197a2fcc0f301b21a4a2fbc6b5044902a607a8124814f02a405385f6815717e40558602894f03e407a81fa86b703cc356435986b60d641f484a686ab0b6c1aa46778d221a7c00f80e68ca3102432841c98392060a20bc03502a5058e34084170db501ee34f869101f20b6c1f284110daa1b6c37181f507720f0c0e3832f063207840b1867680e701cc03d80188d7f1e643cd449789ca10b427142378e7e1d0435f404585b2125c00c8045046d198e04c82850cc51e9607a810b0eca1e8e05887a1822604923cfc0f701220492274c13309d11e7609984f08e3f13d438f84f08143003c00980a08f3717ac21585f28f3310a421885ee8f2f069434c80c50209045e0608116822314b408885308f2b05bc0b4802d02ad1e4e0108791864a04f2360c1410ac1198e07a866288d70bfc39486c1084107360e6846a8f1f001c050478d8282067c313424387ce0f8c18c867d04851e2e1bf86f68c1b0b6c20041b38c1a06cc30e478986721c4a3c3c37d07351e1617f841108411e0e06080e2857f0afc092449d893a044c3b2427387ca1c02107c3c905a6083a130c27304c118de0988636890f0b1c243432782260c9a031c36d00c51e0617f84208e2b0b1c38a468784e21a1a3bfc24106dd100e1a484028efb0d3c1b5469d87ce101218ec2d30d390ac618e843484870d241b54065848601920a3c0f9028d0a1e143825284c70ac4131477b812602d20e5c7730396040a356c0f70d591de61b9819a8dd3104439486e90eef0fac34a46ed88221dcc376842486c3104424542a980b20202152c2a505520b441b0407580ea02d20f3c02903cd1b4615c86d0811b023402c80b48eeb0e04145839e8ee7104436347718236019c08f4227843609c4113476f81f21ae23b6c06702351dae02680bc88a7114c2334769851602f2381c04b01ba040a14cc20905320ec6138870285ef0bdc1d84767825a04ac28246fd80ae02f237ac28d074511f60968504853311f416482f5053115ee11281fa892f081424b448587de109223ec47d0909055619c81548937059c24d816e823f013c08f432b80560caa235c0270279052606181aa8067053c0a880330671018e031817a808301040a443b185920ec20a5c2bb0572052c0f0408f811e1bf222bc32902790a0e1bf82828297052c00c42eb88ea0932141c46b05060bac122834b0af5112622b839a86eb0c1c224426186ea098203ac06f00ea006236cc2d501b61bd235fc73f0a45120615c86be844b10441c08424807b1204112403b81c21be2000c03b000200f2332c0f90db1121e17a84868c6f04d427544a98cca18da1fbc2c709510b3e16783f6864f03ec09241e7864e079a0efc03303bd0836168820c87ef0f741fb476581ea042c34786b68ec7081416d83e505850886026835a8253088432f407d897204a4258400b8016005403e808101d30a2c074475b87de1d6a13fc27f01d3080c10380e88ec30a14132475f8406081c180825884cb081c10282648ebb0b6c10283e90eb703e4161475986321d5e21884e30856139c1f282050eae0b6c16180f5053d1d5e2598755826212e23a9c3c705c30b6c36a429f8ea612e210bc1410c4d079e14f821683cb079c17081e4824f14a42a281270a150df61be83790631051e100814703c11d4e09584ba8ea304ac2ae474f8262141a3a6c20904e2196a3a5c33702a91d2609685228e8f0cd40aa4745866e0542017c02f029d1d0e19a81528e8304cc276473f825e04ac275473d866e054a2fac42d0be9074e16d840483a3074c15981d08e7705742ff41df8582109419b819703be055a34bc3a703510cb616982ff078a0a82118c3010d2d008e11883230046085a18dc31b06591ce616a804701be041239bc023064608c410a46258282189239ac00900fd115e1bf8291074506f61d986cd01ae122422b81bc8e6716842df819f0b65191600980e68c33191430981b50c311cc600b86b48e5f02641c6472d804a039a395c00b0d691ca617f83cf08411c9e01382a888e31ba41cf4093811a024c00c43a18092010400c428385060dfc1d0446f8612069a1fac47107ea089211cc21b0952089423784750232196a110c2bb057e08e204ac221012a099a224c31307b1047e14680bc8193044c064411181de1c8408884610892047a392c6cd01ae067c119449f82260bc200ec01d00fd098611e826081fb03f424f472387020e6a251c2c909460a72390c0ef0d650ad610d82b488ab0a74119c455037508660148218845708cc11582c286630ccc19882c28e3f067c279471d81320492243c2090535115624384548e37014c07c865e8e330fa434640e98602094a072c0e90012039238bc33502ad05260a4816686ab0d54202438987120e1418c471581ae12a2389c2230585084619382108e23)) (q (ReplayFast.packedGroup 6 0x4ac0fc861303ea15342a58549033e11b6236862e8c270f941d583d18256052a07dc335053e04c40db86f703f207dc1e885110a260a5c072850f01ae067c30981a5034e03ec089830f06261cbc09243d1826206dc18fc1eb0d890b7e189838c8093001409d80490c4d06de28d842f0a3d052e2ad842f0aad03b62f184310bc9006e087819f0c9a1ac40db805d03a2079407680f105be1034207831f028a05cc08d801b086900de33282b70df2013407c868f0e0603640a5801903b2024401b43c1809a05b21cec1310a310916122836e87130d4409c879486971bf405d41ed86960e8a0bbc27f02ed07263ae879a80470a2c07480790046072414580e90dbe195205cc0f5051603a403c80b882ef07d40bb81ec81731ae432a4023817a02e4011805f07390c4614580e900460e8a110c04f044109fe14580e900f21c1c01180bc82ef07ac3b983c107a2104413f830106221a5435a838904821dfc178811502ed19561d1825b0046060e32a81828cbb12b436d465b85161b7203bc07100ed15ae026838a870714a419c83f0857f037c07b426b8a82109c29f4207840e15aa134c37f01320a14134826b05da0afa103c4290add016e02d8672840b081c102436986d21602133c39f065e0e8a102c20504ce002a1bec38300160df232ac0b700be0e7a133c28504cd090e16d83430cfa090c3064645801e00140734637800e045a315c6a30801189603081248c3f02b409246198c32027a0d7c6170c1e06bc3174007800e191230ec01f01c518661dc83c306a21e1a30ac2db0d5517fe0e082f085fb004c39a42a785fa1c3a10ac215054d11b60d3837107521832050c0a108d917d629481e08ac31cac39880e689a7134c2b045c5886214ea28ec51d026214f22b8c63b0c2e06c431742d785ae0f9437743ab85b61b921acc3b90755054e2c884310b2500d619b874502a600d41ac4559800a1aa2274c0d708a907a60a081e889ab034c1d9861489a7158c0cf856489a304ac2ac44cd81a61412263c42d0bd513060138790897b052408344af8256156a256c41103dd125e19b81910ce905e60c9817d02f1057e0af8674888b04e401940b38166060a20cc183006509e62e2827909ed0f4e2fa8429084e17c21cac1fb090a08021c8c0f903c10e2632a81fa866b18dc2748504862f0e441ca8640862b0e2437b431184fe1bb201ec2f50079049e20c8126841f0bf4107426584ca002a185c761001509fe13f800a850f0c0414342a187ce0cd40e941c18382031c1af41958cf219820adc6230bfe056c31c41598c46185c0ac863880bf065402f41b5835e06d431783710c750a7e3b3874f0a4503de073801901ee123a12fc28d06b9002e00584ce84af12b409884ae83130d04315401581d200ca005c00b002a12e409884b302561a2c25d418785b21d6a005c31706160c54188800b088902a604b80a881d30a2c03c8256802b12c409984b88017002c26a8315062e0054188830b0022062414f84e30852125c26884e703f207dc25c817b0982055c266810f026204cc25984b1009a03d407484d3030e11e4220845108ea197412f8119090e136c16a82a107a60eb402e84c684bf0bec138811b0cb6032c104810505aa136a0c3c271047a086c1d8818704bd062600584e30312002c185831106ba10a426884bd09ce0d043918315002a0c44008817b0982054c05185708313002c185831106ba0044271842909a212f427381f903ee0d0426081530c4a13320c3c189030e187a0d9c61d0c3206c40d94469862a0c5c188830b088b1d6426e407d80fa12ea171c6cb0d25002e14f875509aa1d5c25986a709ce102c3ae84cd09ba12e4087800b09a608f417d8445098e1b841718468888b109c272820383d600ca005c4b90406131c005842709c9002e0f5800b0ebd080e08786e108d2109c22284e504061d7c17c80d70ed91a9e07a87628407080c272832d09b515d61e682d50ae9187630c8615035e1872336c1650f2517d62fa85f285430bfc35382a104060c62080c2c70202121a236c0e7000a1e3a113c21b041208f4113846d04bd18d607086ba8c5b0d441cd446f88de04f2314c04d0c4f059c38b816e8c1703d43d74585813209aa2c0c0eb0c9915d607082a680db03843d14003800601b22b9c0f5024a025c0fe44ab805212ac08145718c56182c0c2862c8a5319b43c4403d858e0824138821b007912fe19682030465058e1d9816288cf119c2418486806715c40198587097e14a43d886eb085616042ba857303f915d63dd85288ae71c041a8824306f20e6a2b8c0330b0e14a43d886eb08561b8c2c083510f75075607781d48abf071c0f0410b81ee042a1a1c3e706861012294c0330f690fd6104863486471164326427385fe0cb41e2836b0676080c19183e70e15015e02b864884670bfc16983c50d91072e1d9872482c71b3406b823281030fd423d40338a521b1401985850c5207b42948031097e03d40b184ef0df21a3c026870301b2072c0408019012202d20b1c1330a51049e1bb836e80671ec420d87b90f6e0f9430681d305b6049c2b884bf04e612340b1868d0d02157c2b9837f074e15dc019857501f207843ad80350f1100ce0e78141033e00cc3134127824e106c25f87b907021edc0b1c3e502c6074a093c1f9024d1a1e10486868427065c3a240298052) (q (ReplayFast.packedGroup 6 0x634095819d0442052c215855c829704ac0ce806b029506760ce81c901ea1a3c21584dd091d0726099842b09f9067607a8133033a139c3868502833b01ac0e4819c83d301b416d81a706e21e5c34c8309009e0c7410a41c981ea1a3c353848e833b04cc0ce418d8bc6155427d80bf031a10ac2f4418d89b61e6c2ce860b0ace16bc07a81f90b76163c087819f028207a40e8840908be179c22686f7087a0dcc0c68083024a044c0d28620836f04c428c81c902620b0c098806b036d066e1f2865d03360b5a0cec501085e13f20cdc7b3020f0b4c1e4840280db0f3403640e18d6e1dea036c6cb079a03842ba806d09421cdc1b5409d81b6037c04e40c381520bbc3c040bf89b600c428c40998eba123a049c5b10b2205042b4406b85a60f1436a4047858e09c411340178016024a000c01709a2005c03585a1008e16fc205810f01ae138c00082f9052e04cc28e84ff0d7e02642ea80bf087608f433185dc817f10fc23f833c813302e42c1406b802e00041e981eb002e160a023c017000217ca00bc099008e030c00b806b000204ac08381ff0c2a0eb4371834905b60d0c1f4868d01f20be42a4854d0976153c05f80d7021e102c121803f058e067414e81e108fe08040cb818f087608ec1b74107884e156a05fc2f90a92153c06b82c708a90266061809907d20eac00b8047084e12ba04cc017000207fa023c12b0002157400bc06b0002030c1028133002e02fc07a82db008e07f41f486150d1a1c041d682f909e213dc06b82c708aa067404c4047802e02fc0f9871f08d9005e05f8297002d00d61be819a802f03d416d81070716011c0738017006902fe16d86e703fa0b6c1e380f50bf21a4c06e811f096202fc3644205818600040998297040a13942808035806200d2102c205084e0a5c2738503006207f2102c42709ce0aac281411f85b60e2c07a80970d1e081435b40c380d6000408f80c30262144c205826104ae09241e3850f01ae0cd415d829701ca145c28a821104121842124c3e90a2e144c08782f90de61454170850f01ae121c23f84890876111c124811a84af04c428982f90a22095c098851104c2145c061851308160c7c287877d01ae1ac4233851485c307ac28542bb869e1bd2156c42105de104c092849105760b041fe426182620a5c19a827f0a15095e1d683c704ae143a08fc00102620b8407fc4270a4101ae07f800100d6047c11084dd052e098401882ac84c309842cf85ef0b6216f4087840b033e04cc0f484fd0c1615a2130c2610441047e03581c881ff01ac07f859080d70004035842b0ea101ae08f80ff000210ac14b84e703fa01ac018c0f505b61d9401881130e39026604c81e0823f000408f42c388561482159c3010e1503fe07f80010442072426e813309fa0aae0f9803484c304cc27e84dd0f350726098851a81ff04cc000842b01fe047c281875109ce0b6c14b81bb81ea025c092868f02261adc082872d0795047e21580c281ff030c28184e70f361d42061c1310a4102fe174809d024902661618339082d01ae099850280d304cc280403585b61e9436e81fc806303d416d83e903921a4433b868b018617d2017c401080e1012000c02f09a200bc000813309fd00061da8035095a07dc01785b309c6035c0dd803105f207e42c985bf021e0aac1d683af076e1b1c2ea8001023601a403385eb023e0f2c19e848b0b96020c23f85dd043609c423b849880031ccc2df80a50b66137c27080d701fe10fc221845908c6120c0e886b1090e05140a0840f0b960c0c16c804f086e1e5c00085fc80d300bc01a84ad037600c417c83b503ee16cc06b85bf05560eb436385d5076e0ebc087873303f2164c27184df09c2046c033806b00d20f2c04180990bba098411e847908f610cc228846508ba103c00d81d105660f840a180be879703d4347812502261adc05a43bd86a61bd205fc0bf08690ed601a802f0b4106ee01783b5006a00bc2df87330b4217c40dd84530ca10ed60fb84d0806b00bc268802f006a17c40f58582806b00c401782f9052e04cc27f84e30b7e043c20480350066008c2ea86630bba08f421d843f08e611fc19e80cb02321b7c3a685ca867b0be408d848700ce047c2e54035885e131a018c51d005f00d4018802e8647195c02f8624862b01f40d2403180620b7e25686db06ee0dfc005824303dd01f600780f30e2500c6018848d061601f2018c6a7091900be099802f00610ade2cd85970f4e166212bc0d7055500c6098829701ca143c06b860e805f0a7c0fb8035005e00d41e381eb013e00c2017c25705be0f94098851f0a1a1444289857d021e102415b82bb062a0f2c1de83fb0d2a1b6c31682ef0d420494017833c862b0dac04f86810a120fac0ce81e884af0c2c12b42e18262147a16fc1f9053d08ae115852881f70c3c16f4035806a03ec156c13309f903ee01a80fb055a08dc0fb82db05f204cc3ce84f509e6035c15583ad0da906ee06b83b503750ab601a80fb0ea604cc2178500844304ac2ab40358c2603ec16d83e507a212b436d84a70ec6127417081fb0dc6185434183b90786088418a8109038e078401a82db06aa14a2155c19f00ba115422782ad05560c8a170c4ad05c20f0c30582db07ca101434586fa893b07bc1e8c0fb07ca0eac24e83d08c9b1b042ca449d85b61a9c24e461381f6) (ReplayFast.packedGroup 6 0x2ee17880610cad02e6212877f0d6900860108456816f1e0c09240a9885e14fa04ec65f053d0236000853a8077023401d4097800214aa049c0010a4d0236218842f0be101b613d827880d314f4214854080cf19b405b405b8a7a10b429f404582d20cdc3ca403b836e17aa01bc27509f100d6031836280530a843d54023847e1a7a00dc3c501c900060988001085204ac01a80230266006c2ae84ed03ea006c01481eb0a8900a600d85470002152401480010822006c25d819d020a0d842a68177090a15542a9810f02c615440c6837301ae1b3411e87a708fe10ec2a7844b03c603fc36940358256008c099801b033a00042ae84ed006a00dc014804d0da2089201bc01b033a008c01b86af0aaa0be4000855d026613b401a85430862155c1c0877506c215442a9839f051a01a42a740378046006c2ae813309da00d4208854b097606740008549006e01342a681cb0aaa0bfc046804d0db20afc37c403780361524011855d026613b401a84110a960004036854d0396155421885570702089439483ed0e46097c1cf4035803607ea014c4310aad008e00d8001025610b42ad401b800210a400d819d006607cc0fc806d07a607ac03683d30d7e16d42e184e701ea00042d281cb0bd20b5409985030d1e02a404b865b0e72030c342866302261b4c07083cf077e016c1c1803480370674099801b004607dc38d80f5000201b42c384e70b86140c2e78037021e1a3c02686f90b4a123c06585e905f206f436683b3026e12240b78447067e046c2518067055e1afc3b5827f04de1c542ec4023803607dc00d80010b0e1e642b781330a06139c07a80010cc61784014857900461ae42f485d9031a01a42e7402989ce04cc28186630bc2170c087856f0002169401485e901720be436680d70bb2122403484470ee2173a014c4e7017d006e07a806d03fa006c0dd810f0052011401d804d0ad61be430182c50196024c076803305f2000409c849b03d602d403380790236110c241829b05ee173410485d681271be406c804d0da21c0c07a868f061600643cf809105d20bbc05a80bb05160aa409c816f07321092022c01b008a00cc000842d03d610c42f640458052006c01982690616041c05c81eb000210b40c680f50d1e15b42f385d70bbe01a42e686df051a07b406e80d904320112034c2c90682082413882388053006c099800109de10b40f580688037000403681bb0316006c2c581530b12072c0df858e803700cc0c581bb000210c42168093009a03d4347810f00da006c2d884690b3e072c0cf80ed05aa1ce436c86850f2e00640658091016a02740338079087e174c17d811a803700cc0c581bb000210c42168093009a09a40cd801b0b46166c2cc82fb047a0ef40df85970b3a09c410481c90b32166c2cb8271043616742ca84c3098a1a140d180288037062c0dd8001086210b40198093009a066c134801b0992132c2d685ab077a06fc2d485af043609c40a180d70f4e1c540d0831a803701340cd826900020f740e5819f037e179c2ed84d909ae06342e8823d077a171c1388029057210e41b983b108f211ec220845108ca11d422e86b103ca006c07881d1081e10340b9811901aa033c0a282b1049900a607a86850f2e00a431986310496181c39680af0f41024e07a868f000201b435c8093061605040da858a812715a42f685c9012608bc21e8188828303d435c868f00020c2c13481ef087a188c32681410ac616a42d6848f068216bc13f83b3007a16aa0a0c001028206b20e4c2b908720dcc15b83b102320bac23c41a38196068c15b831b07ed06fe18580be835b072c2478566831706ec000813309e613c4258871f035a072c27d843109fa1c440c5862e8377000409980f50aee13d43478431085a16f42e081bb009a0ef40cd85b90b6e133c24784ab07ea16ea0ddc5a70b1a159421e86f082870be400082c9028506de218842d0bd9020614c8081076106d62c4848f0396163a0d6c42d0a01050e1d984e881e3050c078419d8d8a0004214812b033a148428381f703d6144c28880010a1e067c0e5862f073a0dc43c2419d800210b428f419b80f21da2078c0f103ad063617c82fb0ba1060e18880790305062e0df869880b705fc02d418587c60d62036c3f300d9002e1bd837706fe002c18c41718dee0ddc1bd878b001619f20a5c2d9045904fe0d681b4823f0994238410781ea18d207fc08303150006099806d09fe01b42688107000201b407f85e4820f01b428e410587de10e41bd8377082211aa07fc4e3017f03d4386409d88b2118c0e881e5030a1822036c14b0256000407f809d0aaa04ac03684bb046607ba04ec133026202fc082809d096208cc2138068820b01b416d8133013a140c25883e503ee19740cd810506fe0dec18a409d813a03d416d868f0e7202640f481fd0d4e041608386ce813b04cc08f84b1020a109c03483c50d4a0bfc04e82ac823f02a4089811e820b01b40fc80f505b6140c27385a50b861b740f980970cb6043c137828d050a1d042da85d90b9e178408280b5033e0bec10d80cb00ce046c21f845908c611dc0e881e504ba04fc0b88778817f0b6c26d84fb017e1e6c0dd82df03f903fe0a5813100021464259818d026203fc16984b30daa041e1f28107079a0eec34a865c831b08cc28f414b800204ac0998131036e)))) (q (q (ReplayFast.packedGroup 6 0x59a061c1af00c90076026801c817b185c09f860e80c3016403040bb85e20c341998585048d0186030841880e7004c06380290c3e1062021c0c10f06010c03940b185b20b44072407d8006069400981a7075202c40d4829e806f019414a803700f902c6084857f01c1029e07b808c814b064c212406180c20c12051c0b5014e030a04dc2db0215022617282e70d0604e409381410849020e336840480eb076c1f8407184161a6c143820d077e090409a404f8a7a14e4352853e80930c1c038400b882205cc39483a7001500d60c980ba805307cc01a4019803207ec0758019029e07fa00cc2db002e000c07c801901d60ee41e2841d07861b8c07580f907d2000c34881490c8a001c1c88743031e038c0cb877f0832013c0148648803307340108108802f005c14f82db046e1994041808901d5005e0248003053e08dc16d80430df21ebc02686650dfe026c07981810276079c0738019002e02f41538075051d026e301805301e60ffc094404981360a7c001804907f61a4c33f810e81370a7c04d86f9046d026e14f80eb068e0fe41fd834d00060f1420f841d01ba18dc04d814703fd026e33086da81130b6c0018145033a0d0c04440958c72057430b409182b2024a047c0ff011901f6321861b0362191a03dc03d0a85019e0ca8134809f0fa416d8719034218340e98343082a05d41bc8245073e01f41af8106807b047401e8201009e03ac0338087000204b403d8504807b019c04381f501aa0234075804f00ce021c1f48001097e1a3429c8533025a141430a86e303420eb420e833f02ea0de43bf8245024a00f429b404f80ce013c043808b83ea01a2027c0f1019a019c08e8001010e03ac03480a906f6046c23e8067010e03ac000812f09d6047429c8069009e0fbc0748124809f019407883b301d6019c0438001025e13ac08e806901520d841b98537053214cc027828d030e087c369834b01450226067815680cf019c03280010a820414298408386a20f0203bc0db0031019e08e80010ece01dc29e806701d501d616d804d0ca6010c01980f3011e01d2033c2db039e019c0fd40778e7e1d9c077800100ca000c21683dd019a14fc298811106c21c84041853708c21b4c29982cd0569019e0a786d480cb000c095402b805607e40cd402b81d6066c00184ad02f201e436380650336000c2568067029a00ac07d81f7034e0f94048808b0332048c01780890192006409d800100d9019e0158301029a023404a806700ee0e3419784a880cf000c03c8067095102560cd8003095a07dc0a682890136025403c817d0d8e01960328327016a062c0104095833202c40b6815b01ae0462015c23f050202540cd83010822029408a802a833705340a8c0d501190226072820f078a0b4c3d4808907f901c6186824102a10196038811500c905360a680150006199a0a6c44505160e8c336819a80ef022c048836706ca00ae24f801900ee00ac12a40e387d2038c0f0814d0269012634c81c70c2900ce024803280e701cc019419b833600ca03ac075006502ce0598032827704ec0194181830200ca0bfc17f006505f60be803282eb05d4019406f80de00ca03cc079006506b6298819f0a5d04ce266852c82271d2c09940898112044a08dc089023501ce044807281bb022406e40b9811202e20d4c0890f5901d60448074817f022405f4077811201da0d1c0890eed06860448242833b022430c40d1811203420c6c0890565062e04483a0811f0224047418981121d0207ec08901f9061604485f6830702241ad407b811201ea0bbc08908d505ce04486e882c70224141415381121d920a8c0890461053e0448386828b0224382403f811200fa0a1c0890cf9050604486b482730224350413581120c6200cc089003104ce3a3839a82630cec30680e4825700042964017802e02d2092c0010a69046e20881f703ea02a41bb846a8203013411b40f781ee18f41c9864081ef0e5c07b409b864a0d5a036c52b0a4e14b4298878d0a5d00a63b780f90d221ebc1f480f90052157c30a40118022040200bc09b002d00de03684f7006e13f208cc4d30c5d044e198803e821f03cc34b402384fa008a036c06d0b9209dc2e94035806a05ea085c3470d39010e021810a81af035c237410588160f7c0ea409982a2053c187800f035100be07a87af07ca0b6c34584050d0600ba018c0f50d1e02643ae80308203001400780d081ef0e3c31f40a586021b0a040c271010101b6052806c81d7000c0f740e388260612068c0f701c5033600085c4813303e404c40ab87ce1b5a001c203000502a620883948113000425c4087800214ba001c003000209aa022c0450735011e0008522807300042984003821e011c00084b9091a14143a48001021e011c25c848d0a0a07c425b84b507ca07e40fb852b0cf614bc29c80eb0596021c293868d0a6604d401c84eb04d202ac29b80030a69021e1c4835106f60e6a023c0010151000e0238101020a022404380d1019a000a087c00100b502ae14580aa81030824163821b0101041e07c822b03c103a60bb857a815707c4074825b0305029e05380aa820b0bd43434069800201a2054c0a90a7503fe00084310a7903c6000853c81db108c05d40e1818a069206ec67d0c550366193829e81af00240d240d5800210ac2a040cf8c8a1c22061c00109d5) (q (ReplayFast.packedGroup 6 0x35c0d2813b06a6003c111807d02060b72004c0eb002e000c00c4007800e00740068003004a004c0108151040e00241cd815908320cdc03780110cd1004e0098025003e0024001801d01d61e140728645004e03cc049801b02b10096003800d004a0a7c00b8009005a05441d180b3020500b60098025053e005c00480eb00ca06cc00e8481005a0764018402d8872002400e821301210096032804103ee02f2003c02500d2001c009877301d5001e003801d0026000c0168041003e0024391823703ee000402d843d0d3201b2016c335002e01a40098335002e007411b80930012000c03281b303ee001c391809902b1001e009800d00ca000c0a88007036608dc0fb81a505fa1062003c15100260034001801f00761e1400386490831007e00183e50261007600e8021001100760b78013003a0dac047401d80260dac006839b02d20e8c01680b3046e01a40fc803c802700340108009003e00740b78419015a01bc009401d8042024c00f8009001a056401780b3005a12a400e402f812a011a00fc237003e0104010800903ee07e4022808e803f024c0208065046e07dc0758039003e021c0fc819f012e10f410b401b80360ae41f78154804f0034001872d004e039a00cc0190f0a0392009c04d01b2062a006c013001a05fc01a803700be028a009c02f00920034009801702fa00240ac8497006d00be009801702fa0024009800d009603d4017803680970034009801702fa05fc11b804d016a017c00480368093004c00b8207001b004c024800d01ea00be0c98322801b003401a817d0062003401a801302fa00ba006c0350092064432b800d0e7a00f4009817d020205ba024c013002e05f4004839b062e023201ac013002e05f40044013804203ac0248063053e01040fb841102fa0024009841f006a0e6c0474049853e07e4020c02100d100de1cd8150805f08dc026816a802700840048065000603ac01781b3034a069c00983130752104c0bd80a502a2064c1cd403182b201ea017c06500060102010c02104e603aa012c0170669008603280170042000429c80d30006039430740218002141200ec159011a0e8c1cd80b303221cf200dc66b0871006600b8003003603aa00bc0190006007400b80f505b60e9c25e401f80060dc200bc01f002e007400184ad01d600640b8802e803f005c16d801f003215cc0a980c10191007e00b80310031005e00b82db0716006200bc0eb0032005c34440198032007200bc0f5003a107420f83c50006005c01082db003e039c05580c1064e050c178804906da015c20c401d80060dac00b86150c1a0f8c24084c100ca192c2b84017803a0b8c00e8689002d007600e86d101d600741f1800307d2192c04d804d00a6012c012809f06d60d340b2818d006d009600183f9078a107c0a180e701821984024839b052a029a00ec0eb06aa0b6c20081e70e02026c001832d083e050c20e800700a21cb401281830182194c026801d0d860904149825280a30b6c200841d0136000c0a1841f06aa079c19680510096020c073841901820432028c2db08020b6c1c58016804f009c20c40478c021cec2fd40438c0a092c308403d83ee1252019c00300ca03ac01e83ad06e214f4282808707ba1604047845b08a201740698033005100f607587850a7a000c072850500ca135429c403382e60e6a00ac33f000203c428283ad010e019416783dd06d200e2004c0330012000c00a806900ca000401e852503ee010634c857080670054075800300d212b421082f30f0a00240658065004607dc000802907660b240d68454804700f4023401580d200cc075841d0d060054011864f0ce208dc028816703be0272011c0eb083e002420e8059022e0bc434183210006008c1ae823706c201e412386ad06ea02a40208055053d008e0bf816300460a3403c86ad073d008e08b8683004a000c03f80710172012407285610702129c0a54015801200cc075841f083a016434180250642000c0fc80fd004600541ae816300c201fc038804280c30a34345811f01c9005620f841d00b2000c01280fd064207e40fb817f038e0d4c0f380150c92018408f80bf015e02da030c6450c52039200ac1f90cb2005405c817300871cb405084a48047002401980eb083e107402c8003004a03f419081f903ee1a0c0bf864f0ce202c4030807f0172010c01183850ac20872021c0250006010c24940618d1601442ac8626806703ac20e841f06420024001807305da03041ff82590832018408b80690d06019c0fb81f905820af432b812104da00cc32786710c06156430e86268067106432b8009073e00cc1ae828d046a1b4419a403380060d4c148803301a101ce20c80eb00d2107420f832100ce04340a040678872029403180ec80ab037c03b400981d601a40048785000200a429e8065076618ea014c0010a710026190800301860f541d3841f083a069c004868300ce1212004c0c30642000c1d381a707b21af414f80c303820c8400183d5083e0e9c0d383d9035603140048013083a00a42ff841900aa01cc16882a3066201d4337407386ba08bc1978267049e02ec03f405581860c8400183d5083e0e9c0d381c107b206ac06286bd002600a420c841d0bfe002400780c705460b44066807300a9033600183a7034e07640b340c784a20f6c39b822903ba) (ReplayFast.packedGroup 3 0x4dc03283b30a5614dc0d6808709d606e4042844f08b211dc13186b2801701a4001800507360ddc256837b01d605dc1bf83730746001c0a6828d000200a429e80010a6e04940408532800b001c001800b02c21e44002811301161d0a005c007064a000c006800b07ae0dd41ec81c5074a01a40c2800f801e07dc0008065035a18ba007c57b03c2129c14f400b80d2000c2568683001a03ac08d800b08721b4400a400d8046003400780eb000e0c9400182ff054a10842608345007d003e003832500061c9c09e8345001e06341e9400f8f0a03aa006c06901d6001c192800d000612b40fb84210d0602241bf81a30386))) (q (ReplayFast.packedGroup 2 0x1dcc0058449000200e40148033001a014c39980d70c5d003e0018007000a19b41cd8377095a0dec0bb872302be008419481c50282003a005c00303ee001c3368189000200cc01c40058042008c002839b00d20ddc00184ad06f603ac0bb837f0e460dcc1d1826f03ee002c0008029007214f4006c001000e) (q (ReplayFast.packedGroup 1 0x1c0c0833500560cac29a804f0266010a005c08f000b010407580210046000c00380050cda0e6c1b983a304de12b4391837b06ee0dfc0fb8177001e) (ReplayFast.packedGroup 0 0x502a20004011800b01d601ac20d8009000612b436d801707e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12664 : (runProg 5 (evenMask 217) (s12664,get4 s12664 0) p12664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  intro h16 h22 h32 h48 h64 h78 h81 h88 h92 h93 h112 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u96 := (R u32 Z1625 32)
  have u31 := (R u64 (R u32 (R u16 Z1635 16) 32) 64)
  have u30 := (R u64 (R u32 (R u16 Z1641 16) 32) 64)
  have u28 := (R u64 (R u32 (R u16 Z1644 16) 32) 64)
  have u24 := (R u64 (R u32 (R u16 Z1645 16) 32) 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u41 := (R (R (R (R Z6453 u24 24) u28 28) u88 88) u92 92)
  have u105 := (R (R (R (R Z6454 u24 24) u28 28) u88 88) u92 92)
  have u47 := (R (R (R (R Z6455 u24 24) u28 28) u88 88) u92 92)
  have u111 := (R (R (R (R Z6456 u24 24) u28 28) u88 88) u92 92)
  have u94 := (R (R (R (R (R Z7643 u24 24) u28 28) u30 30) u88 88) u92 92)
  have u95 := (R (R (R (R (R Z7644 u24 24) u28 28) u31 31) u88 88) u92 92)
  have u54 := (R (R (R (R (R Z7648 u24 24) u28 28) u88 88) u92 92) u118 118)
  have good : Claims4 f s12664 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u95 (R Z1622 u93 93) 95) u96 96),(R (R Z3101 u92 92) u128 128),(R (R Z6843 u28 28) u92 92)⟩,⟨(R Z298 u78 78),Z2079,Z3708,(R Z298 u78 78)⟩,⟨(R Z589 u28 28),(R u109 Z2363 109),(R (R Z4896 u48 48) u112 112),(R Z589 u28 28)⟩,⟨(R u94 Z1138 94),Z2822,(R (R (R Z5499 u22 22) u48 48) u112 112),(R u94 Z1138 94)⟩⟩,⟨⟨(R u65 Z64 65),(R u107 Z1828 107),(R (R Z3205 u118 118) u128 128),(R (R Z7501 u24 24) u88 88)⟩,⟨Z349,(R Z2202 u105 105),Z3858,Z349⟩,⟨(R u95 Z764 95),(R u113 Z2550 113),(R (R Z5050 u48 48) u112 112),(R u95 Z764 95)⟩,⟨Z1261,(R (R Z2891 u88 88) u128 128),(R (R Z5644 u48 48) u112 112),Z1261⟩⟩,⟨⟨Z173,(R u109 Z1924 109),Z3452,(R (R Z7679 u24 24) u88 88)⟩,⟨(R u65 Z437 65),(R u107 Z2240 107),(R (R Z4404 u48 48) u112 112),(R u65 Z437 65)⟩,⟨Z941,Z2648,(R (R (R Z5186 u48 48) u78 78) u112 112),Z941⟩,⟨(R u94 Z1340 94),Z2979,(R (R (R Z5745 u48 48) u93 93) u112 112),(R u94 Z1340 94)⟩⟩,⟨⟨(R u65 Z237 65),(R Z2020 u47 47),Z3578,(R u65 Z237 65)⟩,⟨Z501,(R u45 Z2311 45),(R (R Z4699 u48 48) u112 112),Z501⟩,⟨Z1019,Z2680,(R (R Z5347 u48 48) u112 112),Z1019⟩,⟨(R Z1410 u92 92),(R u43 Z3019 43),(R (R Z5846 u48 48) u112 112),(R Z1410 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1742,(R u45 Z3115 45),(R (R Z7107 u24 24) u88 88)⟩,⟨Z319,Z2088,Z3715,Z319⟩,⟨(R Z615 u92 92),(R u113 Z2508 113),(R (R Z4947 u48 48) u112 112),(R Z615 u92 92)⟩,⟨Z1167,Z2830,(R (R Z5516 u48 48) u112 112),Z1167⟩⟩,⟨⟨(R u65 Z70 65),Z1866,(R u64 (R u32 Z3271 32) 64),(R (R Z7525 u28 28) u92 92)⟩,⟨(R u16 Z358 16),(R Z2206 u105 105),Z3875,(R u16 Z358 16)⟩,⟨(R u16 Z779 16),(R u113 Z2557 113),(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),(R u16 Z779 16)⟩,⟨(R Z1304 u81 81),(R u113 Z2934 113),(R (R Z5675 u48 48) u112 112),(R Z1304 u81 81)⟩⟩,⟨⟨Z179,(R u54 Z1953 54),Z3465,Z179⟩,⟨(R Z455 u105 105),(R u43 Z2245 43),(R (R Z4493 u48 48) u112 112),(R Z455 u105 105)⟩,⟨Z968,Z2665,(R (R Z5242 u48 48) u112 112),Z968⟩,⟨(R u94 Z1350 94),Z2986,(R (R Z5807 u48 48) u112 112),(R u94 Z1350 94)⟩⟩,⟨⟨Z256,(R Z2046 u111 111),Z3595,Z256⟩,⟨(R Z511 u78 78),(R u109 Z2317 109),(R (R Z4746 u48 48) u112 112),(R Z511 u78 78)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u113 Z2720 113),(R (R Z5408 u48 48) u112 112),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1489 u30 30) u31 31),(R u107 Z3035 107),(R (R Z5856 u48 48) u112 112),(R (R Z1489 u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1778,(R u109 Z3134 109),(R (R Z7231 u24 24) u88 88)⟩,⟨Z331,(R Z2097 u112 112),Z3739,Z331⟩,⟨(R u45 Z634 45),(R u113 Z2513 113),(R (R Z4997 u48 48) u112 112),(R u45 Z634 45)⟩,⟨Z1187,(R u64 (R u54 Z2842 54) 64),(R (R Z5577 u48 48) u112 112),Z1187⟩⟩,⟨⟨(R u65 Z127 65),Z1879,(R u64 (R u32 Z3282 32) 64),(R (R Z7636 u24 24) u88 88)⟩,⟨Z386,(R u43 Z2223 43),(R (R Z4032 u48 48) u112 112),Z386⟩,⟨(R u32 (R u16 Z789 16) 32),(R u113 Z2603 113),(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),(R u32 (R u16 Z789 16) 32)⟩,⟨Z1316,Z2958,(R (R Z5698 u48 48) u112 112),Z1316⟩⟩,⟨⟨Z186,Z1976,Z3564,Z186⟩,⟨Z474,(R u107 Z2270 107),(R (R Z4604 u48 48) u112 112),Z474⟩,⟨(R Z984 u81 81),Z2672,(R (R Z5287 u48 48) u112 112),(R Z984 u81 81)⟩,⟨(R (R Z1381 u28 28) u31 31),Z2990,(R (R Z5823 u48 48) u112 112),(R (R Z1381 u28 28) u31 31)⟩⟩,⟨⟨Z277,Z2050,Z3654,Z277⟩,⟨(R u43 Z532 43),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z4833 u48 48) u112 112),(R u43 Z532 43)⟩,⟨Z1042,(R u54 (R Z2756 u22 22) 54),(R (R (R Z5426 u22 22) u48 48) u112 112),Z1042⟩,⟨(R (R u94 (R (R Z1569 u78 78) u93 93) 94) u96 96),Z3047,(R (R Z5866 u48 48) u112 112),(R (R u94 (R (R Z1569 u78 78) u93 93) 94) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z1782,(R u109 Z3145 109),(R (R Z7434 u28 28) u92 92)⟩,⟨Z335,(R Z2176 u41 41),Z3773,Z335⟩,⟨(R u16 Z682 16),(R u113 (R Z2521 u81 81) 113),(R (R Z5042 u48 48) u112 112),(R u16 Z682 16)⟩,⟨Z1193,Z2872,(R (R Z5627 u48 48) u112 112),Z1193⟩⟩,⟨⟨Z161,Z1887,Z3375,(R (R (R (R Z7647 u24 24) u28 28) u88 88) u92 92)⟩,⟨(R (R Z403 u80 80) u88 88),(R u107 Z2229 107),(R (R (R Z4172 u48 48) u78 78) u112 112),(R (R Z403 u80 80) u88 88)⟩,⟨Z920,(R u113 Z2616 113),(R (R (R Z5178 u48 48) u78 78) u112 112),Z920⟩,⟨(R (R Z1329 u28 28) u30 30),Z2973,(R (R (R Z5727 u48 48) u93 93) u112 112),(R (R Z1329 u28 28) u30 30)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1994 u118 118),Z3572,(R u65 Z225 65)⟩,⟨Z488,(R u107 Z2277 107),(R (R Z4675 u48 48) u112 112),Z488⟩,⟨Z993,Z2676,(R (R Z5304 u48 48) u112 112),Z993⟩,⟨(R u95 Z1397 95),Z2996,(R (R Z5831 u48 48) u112 112),(R u95 Z1397 95)⟩⟩,⟨⟨Z289,Z2065,Z3682,Z289⟩,⟨(R u107 Z548 107),(R u45 Z2336 45),(R (R Z4878 u48 48) u112 112),(R u107 Z548 107)⟩,⟨(R (R Z1090 u81 81) u93 93),Z2817,(R (R (R Z5476 u22 22) u48 48) u112 112),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u95 Z1618 95),Z3080,(R (R Z6736 u24 24) u88 88),(R u95 Z1618 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 (R u65 Z1714 65) 113),(R Z3102 u92 92),(R (R Z6889 u24 24) u88 88)⟩,⟨Z300,Z2081,Z3710,Z300⟩,⟨(R (R Z612 u80 80) u92 92),(R u49 Z2505 49),(R (R Z4897 u48 48) u112 112),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1144 u88 88) u118 118),Z2823,(R (R (R Z5500 u22 22) u48 48) u112 112),(R (R Z1144 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z65 65),Z1833,(R u95 Z3252 95),(R (R (R (R Z7502 u24 24) u28 28) u88 88) u92 92)⟩,⟨Z352,(R Z2203 u105 105),Z3859,Z352⟩,⟨(R u95 Z767 95),(R u113 Z2551 113),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u95 Z767 95)⟩,⟨Z1267,(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R Z5645 u48 48) u112 112),Z1267⟩⟩,⟨⟨Z175,(R u109 Z1925 109),Z3454,(R (R Z7691 u28 28) u92 92)⟩,⟨(R u65 Z440 65),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z4449 u48 48) u112 112),(R u65 Z440 65)⟩,⟨Z953,Z2659,(R (R Z5203 u48 48) u112 112),Z953⟩,⟨Z1341,Z2983,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1341⟩⟩,⟨⟨(R u65 Z239 65),(R Z2021 u47 47),Z3589,(R u65 Z239 65)⟩,⟨(R Z506 u78 78),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z4700 u48 48) u112 112),(R Z506 u78 78)⟩,⟨Z1025,(R u54 (R u49 Z2682 49) 54),(R (R Z5358 u48 48) u112 112),Z1025⟩,⟨Z1484,(R u107 Z3028 107),(R (R Z5853 u48 48) u112 112),Z1484⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1768,(R u45 Z3121 45),(R (R Z7132 u28 28) u92 92)⟩,⟨Z328,Z2091,Z3722,Z328⟩,⟨(R (R Z616 u80 80) u92 92),(R u113 Z2509 113),(R (R (R Z4961 u22 22) u48 48) u112 112),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1172 u24 24) u31 31),Z2831,(R (R Z5527 u48 48) u112 112),(R (R Z1172 u24 24) u31 31)⟩⟩,⟨⟨(R u65 Z71 65),Z1869,(R u64 (R u32 Z3273 32) 64),(R (R Z7526 u28 28) u92 92)⟩,⟨(R u16 Z364 16),(R u43 Z2213 43),Z3881,(R u16 Z364 16)⟩,⟨(R u32 (R u16 Z780 16) 32),(R u113 Z2558 113),(R (R (R Z5110 u48 48) u78 78) u112 112),(R u32 (R u16 Z780 16) 32)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z2942 u105 105),(R (R Z5682 u48 48) u112 112),(R (R Z1305 u81 81) u93 93)⟩⟩,⟨⟨Z181,(R u54 Z1962 54),Z3536,Z181⟩,⟨Z459,(R u43 Z2246 43),(R (R Z4495 u48 48) u112 112),Z459⟩,⟨Z970,Z2666,(R (R Z5253 u48 48) u112 112),Z970⟩,⟨(R u94 Z1352 94),Z2987,(R (R Z5808 u48 48) u112 112),(R u94 Z1352 94)⟩⟩,⟨⟨Z265,(R Z2047 u111 111),Z3620,Z265⟩,⟨(R u43 Z522 43),(R u109 Z2325 109),(R (R (R Z4763 u48 48) u78 78) u112 112),(R u43 Z522 43)⟩,⟨(R Z1038 u88 88),(R u113 Z2725 113),(R (R Z5409 u48 48) u112 112),(R Z1038 u88 88)⟩,⟨(R u94 Z1563 94),(R u107 Z3037 107),(R (R Z5863 u48 48) u112 112),(R u94 Z1563 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1779,(R u109 Z3137 109),(R (R Z7238 u28 28) u92 92)⟩,⟨Z332,(R Z2100 u112 112),Z3756,Z332⟩,⟨(R u109 Z657 109),(R u113 Z2515 113),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u109 Z657 109)⟩,⟨(R u95 Z1189 95),(R u54 Z2843 54),(R (R Z5578 u48 48) u112 112),(R u95 Z1189 95)⟩⟩,⟨⟨(R u65 Z128 65),Z1880,Z3321,(R (R Z7637 u24 24) u88 88)⟩,⟨Z392,(R u43 Z2224 43),(R (R Z4104 u48 48) u112 112),Z392⟩,⟨(R u32 (R u16 Z791 16) 32),(R u113 Z2604 113),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u32 (R u16 Z791 16) 32)⟩,⟨Z1317,Z2962,(R (R Z5699 u48 48) u112 112),Z1317⟩⟩,⟨⟨Z187,(R Z1990 u118 118),Z3566,Z187⟩,⟨Z475,(R u107 Z2271 107),(R (R Z4632 u48 48) u112 112),Z475⟩,⟨(R Z985 u81 81),Z2673,(R (R Z5293 u48 48) u112 112),(R Z985 u81 81)⟩,⟨(R (R Z1382 u28 28) u31 31),Z2991,(R (R Z5828 u48 48) u112 112),(R (R Z1382 u28 28) u31 31)⟩⟩,⟨⟨Z283,Z2052,Z3671,Z283⟩,⟨(R u107 Z542 107),Z2329,(R (R Z4844 u48 48) u112 112),(R u107 Z542 107)⟩,⟨Z1056,Z2787,(R (R (R Z5438 u22 22) u48 48) u112 112),Z1056⟩,⟨(R u95 Z1615 95),Z3052,(R (R Z5867 u48 48) u112 112),(R u95 Z1615 95)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u43 Z1789 43),Z3158,(R (R Z7447 u28 28) u92 92)⟩,⟨Z336,(R Z2177 u41 41),Z3810,Z336⟩,⟨(R Z696 u30 30),(R u54 (R u49 Z2523 49) 54),(R (R Z5047 u48 48) u112 112),(R Z696 u30 30)⟩,⟨(R Z1197 u88 88),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R Z5633 u48 48) u112 112),(R Z1197 u88 88)⟩⟩,⟨⟨Z166,Z1890,Z3403,(R (R (R (R Z7650 u24 24) u28 28) u88 88) u92 92)⟩,⟨(R (R Z404 u80 80) u88 88),(R u107 Z2230 107),(R (R Z4236 u48 48) u112 112),(R (R Z404 u80 80) u88 88)⟩,⟨Z921,(R u113 Z2617 113),(R (R (R Z5183 u48 48) u78 78) u112 112),Z921⟩,⟨(R (R Z1330 u28 28) u30 30),Z2975,(R (R (R Z5738 u48 48) u93 93) u112 112),(R (R Z1330 u28 28) u30 30)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1995 u118 118),Z3574,(R u65 Z226 65)⟩,⟨Z489,(R u107 Z2278 107),(R (R Z4676 u48 48) u112 112),Z489⟩,⟨Z999,Z2677,(R (R Z5305 u48 48) u112 112),Z999⟩,⟨(R u95 Z1399 95),Z2998,(R (R Z5838 u48 48) u112 112),(R u95 Z1399 95)⟩⟩,⟨⟨Z292,Z2068,Z3683,Z292⟩,⟨(R u107 Z551 107),(R u45 Z2338 45),(R (R Z4889 u48 48) u112 112),(R u107 Z551 107)⟩,⟨(R (R Z1094 u81 81) u93 93),Z2818,(R (R (R Z5483 u22 22) u48 48) u112 112),(R (R Z1094 u81 81) u93 93)⟩,⟨(R (R u95 (R Z1619 u93 93) 95) u96 96),Z3092,(R (R Z6783 u28 28) u92 92),(R (R u95 (R Z1619 u93 93) 95) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 (R u65 Z1720 65) 113),(R (R Z3103 u92 92) u128 128),(R (R Z6905 u24 24) u88 88)⟩,⟨Z310,Z2085,Z3712,Z310⟩,⟨(R Z613 u80 80),(R u113 Z2506 113),(R (R (R Z4916 u48 48) u78 78) u112 112),(R Z613 u80 80)⟩,⟨Z1160,Z2827,(R (R (R Z5501 u22 22) u48 48) u112 112),Z1160⟩⟩,⟨⟨(R u65 Z66 65),Z1858,(R (R Z3258 u111 111) u128 128),(R (R Z7507 u24 24) u88 88)⟩,⟨Z353,(R Z2204 u105 105),Z3861,Z353⟩,⟨(R (R Z772 u80 80) u111 111),(R u113 Z2552 113),(R Z5070 u78 78),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1301 u81 81) u93 93),(R u113 Z2921 113),(R (R Z5646 u48 48) u112 112),(R (R Z1301 u81 81) u93 93)⟩⟩,⟨⟨Z176,(R u109 Z1930 109),Z3456,(R (R Z7695 u28 28) u92 92)⟩,⟨(R u65 Z446 65),Z2242,(R (R Z4451 u48 48) u112 112),(R u65 Z446 65)⟩,⟨Z954,Z2661,(R (R (R Z5217 u22 22) u48 48) u112 112),Z954⟩,⟨Z1342,Z2984,(R (R Z5791 u48 48) u112 112),Z1342⟩⟩,⟨⟨Z244,(R Z2043 u111 111),Z3591,Z244⟩,⟨(R Z508 u78 78),(R u109 Z2315 109),(R (R Z4704 u48 48) u112 112),(R Z508 u78 78)⟩,⟨Z1031,(R u113 Z2718 113),(R (R (R Z5368 u48 48) u93 93) u112 112),Z1031⟩,⟨(R (R Z1487 u30 30) u31 31),(R u107 Z3031 107),(R (R Z5854 u48 48) u112 112),(R (R Z1487 u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1771,(R u45 Z3124 45),(R (R Z7192 u28 28) u92 92)⟩,⟨Z329,Z2094,Z3733,Z329⟩,⟨(R (R Z617 u80 80) u92 92),(R u113 Z2511 113),(R (R Z4974 u48 48) u112 112),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1173 u24 24) u31 31),Z2836,(R (R (R Z5537 u48 48) u93 93) u112 112),(R (R Z1173 u24 24) u31 31)⟩⟩,⟨⟨(R u65 Z117 65),Z1873,(R u64 (R u32 Z3277 32) 64),(R (R Z7592 u28 28) u92 92)⟩,⟨Z380,(R u43 Z2214 43),Z3976,Z380⟩,⟨(R u32 (R u16 Z783 16) 32),(R u49 Z2576 49),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1307,Z2946,(R (R Z5688 u48 48) u112 112),Z1307⟩⟩,⟨⟨Z184,Z1965,Z3540,Z184⟩,⟨Z463,(R u43 Z2250 43),(R (R Z4496 u48 48) u112 112),Z463⟩,⟨Z980,Z2669,(R (R (R Z5263 u48 48) u93 93) u112 112),Z980⟩,⟨Z1353,Z2988,(R (R Z5809 u48 48) u112 112),Z1353⟩⟩,⟨⟨(R Z268 u22 22),(R Z2048 u111 111),Z3652,(R Z268 u22 22)⟩,⟨(R u43 Z528 43),(R u109 Z2326 109),(R (R Z4779 u48 48) u112 112),(R u43 Z528 43)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u113 Z2726 113),(R (R Z5410 u48 48) u112 112),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R u94 (R (R Z1566 u78 78) u93 93) 94) u96 96),(R u107 Z3042 107),(R (R Z5864 u48 48) u112 112),(R (R u94 (R (R Z1566 u78 78) u93 93) 94) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1780,(R u109 Z3139 109),(R (R Z7255 u28 28) u92 92)⟩,⟨Z333,(R Z2101 u112 112),Z3763,Z333⟩,⟨(R u109 Z659 109),(R u113 Z2516 113),(R (R Z5024 u48 48) u112 112),(R u109 Z659 109)⟩,⟨Z1190,(R u64 (R u54 Z2851 54) 64),(R (R Z5593 u48 48) u112 112),Z1190⟩⟩,⟨⟨(R u65 Z130 65),Z1882,Z3325,(R (R (R (R Z7645 u24 24) u28 28) u88 88) u92 92)⟩,⟨(R (R Z400 u80 80) u88 88),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R (R Z4169 u48 48) u78 78) u112 112),(R (R Z400 u80 80) u88 88)⟩,⟨(R u32 (R u16 Z794 16) 32),(R u113 Z2605 113),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1327,Z2965,(R (R Z5701 u48 48) u112 112),Z1327⟩⟩,⟨⟨Z189,Z1991,Z3569,Z189⟩,⟨Z476,(R u107 Z2272 107),(R (R Z4656 u48 48) u112 112),Z476⟩,⟨(R Z986 u81 81),Z2674,(R (R Z5298 u48 48) u112 112),(R Z986 u81 81)⟩,⟨(R (R Z1383 u28 28) u31 31),Z2994,(R (R Z5829 u48 48) u112 112),(R (R Z1383 u28 28) u31 31)⟩⟩,⟨⟨Z285,Z2061,Z3672,Z285⟩,⟨(R u107 Z545 107),(R u45 Z2334 45),(R (R (R Z4854 u48 48) u93 93) u112 112),(R u107 Z545 107)⟩,⟨Z1072,Z2797,(R (R (R Z5449 u22 22) u48 48) u112 112),Z1072⟩,⟨(R u95 Z1616 95),(R u64 Z3063 64),(R (R Z5868 u48 48) u112 112),(R u95 Z1616 95)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u107 Z1815 107),(R u94 Z3191 94),(R (R Z7451 u28 28) u92 92)⟩,⟨Z340,(R Z2178 u41 41),Z3830,Z340⟩,⟨Z724,(R u54 (R u49 Z2528 49) 54),(R (R Z5048 u48 48) u112 112),Z724⟩,⟨Z1254,(R (R Z2889 u88 88) u118 118),(R (R Z5638 u48 48) u112 112),Z1254⟩⟩,⟨⟨Z167,(R u45 Z1892 45),Z3433,(R (R Z7673 u24 24) u88 88)⟩,⟨(R (R Z405 u80 80) u88 88),(R u107 Z2238 107),(R (R Z4296 u48 48) u112 112),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z933 u81 81),Z2626,(R (R (R Z5184 u48 48) u78 78) u112 112),(R Z933 u81 81)⟩,⟨(R (R Z1333 u28 28) u30 30),Z2976,(R (R (R Z5743 u48 48) u93 93) u112 112),(R (R Z1333 u28 28) u30 30)⟩⟩,⟨⟨(R u65 Z227 65),(R Z2017 u47 47),Z3575,(R u65 Z227 65)⟩,⟨Z499,(R Z2294 u112 112),(R (R Z4696 u48 48) u112 112),Z499⟩,⟨Z1005,Z2678,(R (R Z5306 u48 48) u112 112),Z1005⟩,⟨Z1401,(R u43 Z3009 43),(R (R Z5844 u48 48) u112 112),Z1401⟩⟩,⟨⟨(R Z294 u78 78),Z2076,Z3684,(R Z294 u78 78)⟩,⟨(R u107 Z556 107),(R u109 Z2360 109),(R (R Z4894 u48 48) u112 112),(R u107 Z556 107)⟩,⟨(R u94 Z1126 94),Z2820,(R (R (R Z5489 u22 22) u48 48) u112 112),(R u94 Z1126 94)⟩,⟨(R (R u95 (R Z1620 u93 93) 95) u96 96),(R Z3099 u128 128),(R (R Z6818 u24 24) u88 88),(R (R u95 (R Z1620 u93 93) 95) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 (R u65 Z1723 65) 113),(R (R Z3104 u92 92) u128 128),(R (R Z6971 u24 24) u88 88)⟩,⟨Z316,Z2087,Z3713,Z316⟩,⟨(R (R Z614 u80 80) u92 92),(R u113 Z2507 113),(R (R Z4932 u48 48) u112 112),(R (R Z614 u80 80) u92 92)⟩,⟨Z1164,Z2828,(R (R (R Z5502 u22 22) u48 48) u112 112),Z1164⟩⟩,⟨⟨(R u65 Z69 65),Z1859,(R u64 (R u32 Z3268 32) 64),(R (R Z7512 u28 28) u92 92)⟩,⟨(R u16 Z355 16),(R Z2205 u105 105),Z3866,(R u16 Z355 16)⟩,⟨(R u16 Z778 16),(R u113 Z2556 113),(R (R (R Z5083 u48 48) u78 78) u112 112),(R u16 Z778 16)⟩,⟨(R (R Z1302 u81 81) u93 93),(R u113 Z2928 113),(R (R (R Z5658 u48 48) u93 93) u112 112),(R (R Z1302 u81 81) u93 93)⟩⟩,⟨⟨Z178,Z1939,Z3458,(R (R Z7757 u28 28) u92 92)⟩,⟨(R u65 Z449 65),(R u43 Z2244 43),(R (R Z4452 u48 48) u112 112),(R u65 Z449 65)⟩,⟨Z967,Z2663,(R (R Z5230 u48 48) u112 112),Z967⟩,⟨Z1343,Z2985,(R (R Z5802 u48 48) u112 112),Z1343⟩⟩,⟨⟨Z247,(R Z2044 u111 111),Z3593,Z247⟩,⟨(R Z510 u78 78),(R u109 Z2316 109),(R (R Z4708 u48 48) u112 112),(R Z510 u78 78)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u113 Z2719 113),(R (R Z5403 u48 48) u112 112),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z1488 u30 30) u31 31),(R u107 Z3033 107),(R (R Z5855 u48 48) u112 112),(R (R Z1488 u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1774,(R u45 Z3125 45),(R (R (R (R Z7228 u24 24) u28 28) u88 88) u92 92)⟩,⟨Z330,(R Z2096 u112 112),Z3735,Z330⟩,⟨(R u45 Z628 45),(R u113 Z2512 113),(R (R Z4986 u48 48) u112 112),(R u45 Z628 45)⟩,⟨(R u95 Z1185 95),(R u54 Z2841 54),(R (R Z5572 u48 48) u112 112),(R u95 Z1185 95)⟩⟩,⟨⟨(R u65 Z126 65),Z1877,(R u64 (R u32 Z3279 32) 64),(R (R (R (R Z7633 u24 24) u28 28) u88 88) u92 92)⟩,⟨Z383,(R u43 Z2222 43),(R Z3980 u78 78),Z383⟩,⟨(R u32 (R u16 Z785 16) 32),(R u113 Z2602 113),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1315,Z2956,(R (R Z5693 u48 48) u112 112),Z1315⟩⟩,⟨⟨Z185,Z1973,Z3563,Z185⟩,⟨Z465,(R u43 Z2252 43),(R (R (R Z4536 u48 48) u93 93) u112 112),Z465⟩,⟨(R Z983 u81 81),Z2671,(R (R Z5280 u48 48) u112 112),(R Z983 u81 81)⟩,⟨Z1360,Z2989,(R (R Z5810 u48 48) u112 112),Z1360⟩⟩,⟨⟨Z276,Z2049,Z3653,Z276⟩,⟨(R u43 Z531 43),(R u109 Z2327 109),(R (R (R Z4808 u22 22) u48 48) u112 112),(R u43 Z531 43)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z2731 u118 118),(R (R Z5411 u48 48) u112 112),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R u94 (R (R Z1568 u78 78) u93 93) 94) u96 96),(R u107 Z3044 107),(R (R Z5865 u48 48) u112 112),(R (R u94 (R (R Z1568 u78 78) u93 93) 94) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1781,(R u109 Z3143 109),(R (R (R (R Z7424 u24 24) u28 28) u88 88) u92 92)⟩,⟨Z334,Z2155,Z3765,Z334⟩,⟨(R (R Z665 u78 78) u93 93),(R u113 Z2518 113),(R (R Z5031 u48 48) u112 112),(R (R Z665 u78 78) u93 93)⟩,⟨(R u95 Z1192 95),(R u54 Z2852 54),(R (R Z5620 u48 48) u112 112),(R u95 Z1192 95)⟩⟩,⟨⟨Z139,Z1885,Z3357,(R (R (R (R Z7646 u24 24) u28 28) u88 88) u92 92)⟩,⟨(R Z402 u88 88),(R u107 Z2228 107),(R (R (R Z4171 u48 48) u78 78) u112 112),(R Z402 u88 88)⟩,⟨Z883,(R u113 Z2614 113),(R (R (R Z5173 u48 48) u78 78) u112 112),Z883⟩,⟨(R (R Z1328 u28 28) u30 30),Z2966,(R (R (R Z5720 u48 48) u93 93) u112 112),(R (R Z1328 u28 28) u30 30)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1992 u118 118),Z3570,(R u65 Z221 65)⟩,⟨Z478,(R u107 Z2276 107),(R (R Z4673 u48 48) u112 112),Z478⟩,⟨(R Z988 u81 81),Z2675,(R (R Z5303 u48 48) u112 112),(R Z988 u81 81)⟩,⟨(R (R Z1385 u28 28) u31 31),Z2995,(R (R Z5830 u48 48) u112 112),(R (R Z1385 u28 28) u31 31)⟩⟩,⟨⟨Z286,Z2062,Z3680,Z286⟩,⟨(R u107 Z547 107),(R u45 Z2335 45),(R (R Z4871 u48 48) u112 112),(R u107 Z547 107)⟩,⟨(R (R Z1089 u81 81) u93 93),Z2815,(R (R (R (R Z5459 u22 22) u48 48) u93 93) u112 112),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u95 Z1617 95),(R Z3076 u28 28),(R (R Z6719 u24 24) u88 88),(R u95 Z1617 95)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u107 Z1819 107),(R u94 Z3203 94),(R (R Z7489 u24 24) u88 88)⟩,⟨Z343,Z2201,Z3854,Z343⟩,⟨(R (R Z750 u31 31) u47 47),(R u49 Z2531 49),(R (R Z5049 u48 48) u112 112),(R (R Z750 u31 31) u47 47)⟩,⟨Z1255,(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R Z5643 u48 48) u112 112),Z1255⟩⟩,⟨⟨Z172,(R u109 Z1918 109),Z3451,(R (R Z7675 u24 24) u88 88)⟩,⟨(R Z429 u41 41),(R u107 Z2239 107),(R (R (R Z4352 u22 22) u48 48) u112 112),(R Z429 u41 41)⟩,⟨Z936,Z2628,(R (R (R Z5185 u48 48) u78 78) u112 112),Z936⟩,⟨(R u94 Z1339 94),Z2978,(R (R (R Z5744 u48 48) u93 93) u112 112),(R u94 Z1339 94)⟩⟩,⟨⟨(R u65 Z232 65),(R Z2018 u47 47),Z3577,(R u65 Z232 65)⟩,⟨Z500,(R u45 Z2300 45),(R (R Z4697 u48 48) u112 112),Z500⟩,⟨Z1018,Z2679,(R (R (R Z5322 u22 22) u48 48) u112 112),Z1018⟩,⟨(R u95 Z1403 95),(R u43 Z3018 43),(R (R Z5845 u48 48) u112 112),(R u95 Z1403 95)⟩⟩,⟨⟨(R Z295 u78 78),Z2078,Z3707,(R Z295 u78 78)⟩,⟨Z565,(R u109 Z2361 109),(R (R Z4895 u48 48) u112 112),Z565⟩,⟨(R u94 Z1129 94),Z2821,(R (R (R Z5494 u22 22) u48 48) u112 112),(R u94 Z1129 94)⟩,⟨(R (R u95 (R Z1621 u93 93) 95) u96 96),(R (R Z3100 u92 92) u128 128),(R (R (R (R Z6819 u24 24) u28 28) u88 88) u92 92),(R (R u95 (R Z1621 u93 93) 95) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12664 ok12664)
