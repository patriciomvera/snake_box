import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s23102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228676692) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 1071979316793688084) (lf 25841409253391) (lf 25841409253391)) (node (lf 696403) (lf 8560226092389193351210) (lf 696403) (lf 696403)) (lf 1135041811574325428)) (node (node (lf 10268778629) (lf 1135019264605519900) (lf 10268778629) (lf 10268778629)) (node (lf 16577454263) (lf 1098994320709419076) (lf 16577454263) (lf 16577454263)) (lf 1810635) (lf 140204578889919)) (node (node (lf 46731190509587) (lf 116554675683374) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 8707800026287440527368) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3309863)) (node (node (lf 999886538786652302) (lf 17046683760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99740291179273090748661770) (lf 9002947938064399990804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726093) (lf 3178861))) (node (node (node (lf 1089541) (lf 83565970948120) (lf 1089541) (lf 1089541)) (node (lf 102816485367955) (lf 1153037514090479652) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406036) (lf 7231979464182001549372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872528070710125199448)) (node (node (lf 42333143932939) (lf 100066161770526) (lf 42333143932939) (lf 42333143932939)) (node (lf 94905178124558541550665754) (lf 1153051261945249900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8389402717) (lf 70926889525345)) (node (node (lf 117110136316053) (lf 112162400469046) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412670172896167502018) (lf 8560054939110678544396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449927719) (lf 3440955)) (node (node (lf 1466531) (lf 950340894362599432) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 7010609514903689986084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 131407344877774) (lf 3424633))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (node (lf 64325524299813) (lf 950363986388828202) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777815) (lf 9445795918614033694780) (lf 1777815) (lf 1777815)) (lf 2072701)) (node (node (lf 43433863536647) (lf 376872) (lf 43433863536647) (lf 43433863536647)) (node (lf 68723570860085) (lf 6125057697579801018376) (lf 68723570860085) (lf 68723570860085)) (lf 1827023) (lf 3227913)) (node (node (lf 12282224791) (lf 139650460008506) (lf 12282224791) (lf 12282224791)) (node (lf 15503777927) (lf 8781695091172493295628) (lf 15503777927) (lf 15503777927)) (lf 66527500509225) (lf 3391821)) (node (node (lf 126455045701766) (lf 1153044109281198088) (lf 126455045701766) (lf 126455045701766)) (node (lf 100949364644900102929465414) (lf 9445795905419894161444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577380161132323242064) (lf 3506559))) (node (node (node (lf 11208417415) (lf 12214255644) (lf 11208417415) (lf 11208417415)) (node (lf 16443154597) (lf 1044951124644003900) (lf 16443154597) (lf 16443154597)) (node (lf 8120967257) (lf 9445795942803289505896) (lf 8120967257) (lf 8120967257)) (lf 139104664527037)) (node (node (lf 14026924169) (lf 138546787516456) (lf 14026924169) (lf 14026924169)) (node (lf 69823216705567) (lf 9445498652451324379144) (lf 69823216705567) (lf 69823216705567)) (lf 1892515) (lf 3408153)) (node (node (lf 12550660251) (lf 13825212494) (lf 12550660251) (lf 12550660251)) (node (lf 128107132035269) (lf 9445795893325266255886) (lf 128107132035269) (lf 128107132035269)) (lf 16846282987) (lf 3473751)) (node (node (lf 15771984011) (lf 1153037512479866892) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 9445615762534310641702) (lf 1712209) (lf 1712209)) (lf 68727597867061) (lf 1597480)))) (node (node (node (node (lf 1106053) (lf 1597536) (lf 1106053) (lf 1106053)) (node (lf 61026049810447) (lf 1004393987374891044) (lf 61026049810447) (lf 61026049810447)) (node (lf 1990867) (lf 9445804915917683802154) (lf 1990867) (lf 1990867)) (lf 17114783987)) (node (node (lf 1006739467) (lf 138546787516444) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 1044957723055947856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056415) (lf 9445881521099197104318)) (node (node (lf 29139004465157) (lf 102266661453876) (lf 29139004465157) (lf 29139004465157)) (node (lf 46734412161093) (lf 9445777875628221857800) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3244331)) (node (node (lf 8191210140077751713934) (lf 7600977402648716738632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893197963) (lf 9445804903823055896596) (lf 13893197963) (lf 13893197963)) (lf 16980484301) (lf 3162479))) (node (node (node (lf 4630585349) (lf 927825091356753944) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273753084066) (lf 1004407181648838694) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 729159) (lf 7674728343549600366652) (lf 729159) (lf 729159)) (lf 8523833403)) (node (node (lf 1207006482449645572) (lf 112160789856286) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015911276715) (lf 6936606350433440595976) (lf 105015911276715) (lf 105015911276715)) (lf 6241820701) (lf 17249059068)) (node (node (lf 954862087250813074) (lf 12214730806) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8412670172895966150788) (lf 7231970430594467725324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3547567)) (node (node (lf 10773348927598900822020) (lf 1004393985495842824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323589) (lf 8781496945983028166692) (lf 130306155323589) (lf 130306155323589)) (lf 62129856946281) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 138548666662936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12685058227) (lf 1044951123436044330) (lf 12685058227) (lf 12685058227)) (node (lf 1827015) (lf 9445804926912800079934) (lf 1827015) (lf 1827015)) (lf 68727329366077)) (node (node (lf 9961593105863866925062) (lf 13422362664) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11658900734477227950108) (lf 7674584199774221926408) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 106390194929471084095537232) (lf 3195149)) (node (node (lf 10330573011789929414664) (lf 13422559304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535120437257) (lf 9445804899425009385484) (lf 44535120437257) (lf 44535120437257)) (lf 15638249700) (lf 3408207)) (node (node (lf 57727112241189) (lf 950352989259120652) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 9445498668943998795814) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852679219) (lf 13087473688))) (node (node (node (lf 40134925950983) (lf 13690830876) (lf 40134925950983) (lf 40134925950983)) (node (lf 1499191) (lf 1071979319478042684) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 9445831973799331790956) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345000124)) (node (node (lf 1712269) (lf 837769590141796398) (lf 1712269) (lf 1712269)) (node (lf 69823216607263) (lf 7010609499510527197192) (lf 69823216607263) (lf 69823216607263)) (lf 1990851) (lf 3359007)) (node (node (lf 4093878299) (lf 139651802185806) (lf 4093878299) (lf 4093878299)) (node (lf 128107132035209) (lf 9445471637450629873684) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187) (lf 3490139)) (node (node (lf 1400973) (lf 1153044109683851278) (lf 1400973) (lf 1400973)) (node (lf 53331750412361) (lf 8781695105466144456742) (lf 53331750412361) (lf 53331750412361)) (lf 68727329169461) (lf 13087703092)))) (node (node (node (node (lf 1138823) (lf 1335416) (lf 1138823) (lf 1138823)) (node (lf 32439284441139) (lf 1004406082002976804) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 9445579740334361378866) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781943)) (node (node (lf 13624254603) (lf 900806791724859422) (lf 13624254603) (lf 13624254603)) (node (lf 1491096) (lf 1153044114113036368) (lf 1491096) (lf 1491096)) (lf 1728667) (lf 70927023841401)) (node (node (lf 83418980840614172431630340) (lf 116560312827956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681115943859833552900) (lf 8559928838321111941132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676901) (lf 3162419)) (node (node (lf 6509797401) (lf 927851481917931592) (lf 6509797401) (lf 6509797401)) (node (lf 59928820162629) (lf 7674593222366639472676) (lf 59928820162629) (lf 59928820162629)) (lf 69826572574799) (lf 3441009))) (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 1062965521677123622) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 8560226102284798001212) (lf 974919) (lf 974919)) (lf 16980599027)) (node (node (lf 1155211) (lf 10604118046) (lf 1155211) (lf 1155211)) (node (lf 7010609527555859234970) (lf 6051171642093026263048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14832804045) (lf 3227907)) (node (node (lf 3691241495) (lf 109963645616186) (lf 3691241495) (lf 3691241495)) (node (lf 4899528711) (lf 9445579719443640451084) (lf 4899528711) (lf 4899528711)) (lf 15503777959) (lf 3342661)) (node (node (lf 56628540153895) (lf 950373879711924232) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132676) (lf 9445615761434799013924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913489) (lf 3416479))) (node (node (node (lf 4764803079) (lf 327708) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460787) (lf 1153037514493132842) (lf 134702859460787) (lf 134702859460787)) (node (lf 1630359) (lf 8781713136357328388164) (lf 1630359) (lf 1630359)) (lf 114852675792889672121417788)) (node (node (lf 13892706439) (lf 917544) (lf 13892706439) (lf 13892706439)) (node (lf 16980091061) (lf 6936723444023752441864) (lf 16980091061) (lf 16980091061)) (lf 1892581) (lf 3162383)) (node (node (lf 14563877001) (lf 139651399532616) (lf 14563877001) (lf 14563877001)) (node (lf 99135164195684672269221896) (lf 9445498655749859262478) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638233288) (lf 3375445)) (node (node (lf 1333122667058069512) (lf 950367282910494732) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 113813078204559) (lf 7231970444888118886438) (lf 113813078204559) (lf 113813078204559)) (lf 16846315699) (lf 548892))) (node (node (node (lf 9740205143286557491204) (lf 917532) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512780695877238806) (lf 1153044112770859068) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1007709) (lf 2089087)) (node (node (lf 3422724115) (lf 13690830894) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833759) (lf 8707709954294892953608) (lf 140200551833759) (lf 140200551833759)) (lf 7315726437) (lf 3195173)) (node (node (lf 4093878285) (lf 138552693194836) (lf 4093878285) (lf 4093878285)) (node (lf 8560262138234951729288) (lf 8707664924895688933396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727060930661) (lf 3440993)) (node (node (lf 1351821) (lf 950357387842568212) (lf 1351821) (lf 1351821)) (node (lf 62127843418185) (lf 9445831935316424818726) (lf 62127843418185) (lf 62127843418185)) (lf 139104664461525) (lf 13087752250)))) (node (node (node (node (lf 1204363) (lf 17046986878) (lf 1204363) (lf 1204363)) (node (lf 92487031319405306755432466) (lf 1044957720103157796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704738771093) (lf 9445777898717966041138) (lf 134704738771093) (lf 134704738771093)) (lf 13872528070710259515496)) (node (node (lf 11476885643) (lf 837756396002197534) (lf 11476885643) (lf 11476885643)) (node (lf 34638710399019) (lf 1071986468652433516) (lf 34638710399019) (lf 34638710399019)) (lf 9224371956932425629850) (lf 70927023808609)) (node (node (lf 117108257235091) (lf 138550545711156) (lf 117108257235091) (lf 117108257235091)) (node (lf 125908377215173) (lf 9445471633052583362572) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3408183)) (node (node (lf 417827) (lf 1135019264605814860) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 9445498667844487168036) (lf 59928551661581) (lf 59928551661581)) (lf 110620845065368920025317422) (lf 3309941))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 1153037514224697382) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 8707908141265799938108) (lf 1777875) (lf 1777875)) (lf 17114816747)) (node (node (lf 13758472325) (lf 900806794409476126) (lf 13758472325) (lf 13758472325)) (node (lf 9224218816401005428890) (lf 6124985639985762959368) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 794719) (lf 3350935)) (node (node (lf 12282175639) (lf 12483035194) (lf 12282175639) (lf 12282175639)) (node (lf 15503794375) (lf 8560226075896518934540) (lf 15503794375) (lf 15503794375)) (lf 66528037642341) (lf 3457353)) (node (node (lf 88859811120685952352403462) (lf 1071972718918615048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 8707908128071660404772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 70926084186193) (lf 3383707))) (node (node (node (lf 13355786375) (lf 819754091852234780) (lf 13355786375) (lf 13355786375)) (node (lf 12685058213) (lf 1004407182454145074) (lf 12685058213) (lf 12685058213)) (node (lf 5973385289) (lf 9445777915210640457808) (lf 5973385289) (lf 5973385289)) (lf 139105067245757)) (node (node (lf 927828394254614662) (lf 109957605818408) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638576148511) (lf 9002758780282980319240) (lf 34638576148511) (lf 34638576148511)) (lf 1876131) (lf 3178773)) (node (node (lf 3959660571) (lf 13691125836) (lf 3959660571) (lf 3959660571)) (node (lf 114912455614661) (lf 9445579720543152078862) (lf 114912455614661) (lf 114912455614661)) (lf 7449960491) (lf 3490133)) (node (node (lf 10994736874783047434250) (lf 1062972117002059788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8191291231262545068174) (lf 9445579733737291612198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727329415253) (lf 10940039198))) (node (node (node (lf 9740205152083657170948) (lf 918844280247222300) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12282388631) (lf 1153044112905076798) (lf 12282388631) (lf 12282388631)) (lf 1007691) (lf 115457138711701987074490430)) (node (node (lf 12013723795) (lf 917550) (lf 12013723795) (lf 12013723795)) (node (lf 139650796011678) (lf 9445588724443871952904) (lf 139650796011678) (lf 139650796011678)) (lf 7852630117) (lf 3326245)) (node (node (lf 1302559) (lf 16912449632) (lf 1302559) (lf 1302559)) (node (lf 5302231115) (lf 9445579723841686962196) (lf 5302231115) (lf 5302231115)) (lf 13429734148749317144652) (lf 3309923)) (node (node (lf 1941645) (lf 950373880517230612) (lf 1941645) (lf 1941645)) (node (lf 14027448525) (lf 8707709972986590625834) (lf 14027448525) (lf 14027448525)) (lf 1135041812513980596) (lf 13691805772))))) (node (node (node (node (node (lf 90117) (lf 786467) (lf 90117) (lf 90117)) (node (lf 61026049810471) (lf 1098994317488193556) (lf 61026049810471) (lf 61026049810471)) (node (lf 679955) (lf 9445669807928862441514) (lf 679955) (lf 679955)) (lf 8523817079)) (node (node (lf 13490004101) (lf 954876376337989660) (lf 13490004101) (lf 13490004101)) (node (lf 12282290327) (lf 1153044113307729988) (lf 12282290327) (lf 12282290327)) (lf 2056413) (lf 140204578824383)) (node (node (lf 46732801122323) (lf 138546787385390) (lf 46732801122323) (lf 46732801122323)) (node (lf 1630403) (lf 9002947931467330224136) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3457321)) (node (node (lf 999903581552459926) (lf 16912449656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893214411) (lf 9445777882225291624468) (lf 13893214411) (lf 13893214411)) (lf 139104127590605) (lf 3244397))) (node (node (node (lf 872488965) (lf 10200776728) (lf 872488965) (lf 872488965)) (node (lf 102816619585683) (lf 1153044111160246308) (lf 102816619585683) (lf 102816619585683)) (node (lf 9002984002601856041108) (lf 8560145037491505184828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056315)) (node (node (lf 42333143932933) (lf 102265185058846) (lf 42333143932933) (lf 42333143932933)) (node (lf 94905178124558541550600218) (lf 1153052360651571310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510321693) (lf 70926621089889)) (node (node (lf 117110136283269) (lf 113261912113206) (lf 117110136283269) (lf 117110136283269)) (node (lf 7822338331541218279556) (lf 8560090967907697573900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3178813)) (node (node (lf 1351717) (lf 950349690455752712) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114897932) (lf 7674692301558441803812) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139654017663182) (lf 3449251))) (node (node (node (lf 11074183301) (lf 10201333784) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299797) (lf 1004407181917274154) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728711) (lf 9445804925813288452156) (lf 1728711) (lf 1728711)) (lf 70926889558125)) (node (node (lf 43433863667727) (lf 12080021544) (lf 43433863667727) (lf 43433863667727)) (node (lf 68723570860061) (lf 6272631650169745866760) (lf 68723570860061) (lf 68723570860061)) (lf 2089183) (lf 3293449)) (node (node (lf 12282159239) (lf 112163608428616) (lf 12282159239) (lf 12282159239)) (node (lf 8486430125394151096454) (lf 9003056020057410568204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 108807751488355205487820840) (lf 3440973)) (node (node (lf 1035927981061849222) (lf 950340894631034892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100948774286038799349235726) (lf 9445804912619148918820) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13577380161132323209296) (lf 89620398440472))) (node (node (node (lf 13356032135) (lf 1135007169977434140) (lf 13356032135) (lf 13356032135)) (node (lf 16443154581) (lf 1044957721713770556) (lf 16443154581) (lf 16443154581)) (node (lf 6510288921) (lf 9445804950002544263272) (lf 6510288921) (lf 6510288921)) (lf 139104664395965)) (node (node (lf 1712271) (lf 139646433361960) (lf 1712271) (lf 1712271)) (node (lf 34638307647519) (lf 7674647250169005228040) (lf 34638307647519) (lf 34638307647519)) (lf 1990891) (lf 3490073)) (node (node (lf 12550627475) (lf 13825343566) (lf 12550627475) (lf 12550627475)) (node (lf 128107668906181) (lf 9445804900524521013262) (lf 128107668906181) (lf 128107668906181)) (lf 16040943819) (lf 3490135)) (node (node (lf 1053944578863022218) (lf 1153044109549633548) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523156041) (lf 8560226090190170095654) (lf 44535523156041) (lf 44535523156041)) (lf 66528306045013) (lf 1335342)))) (node (node (node (node (lf 1138821) (lf 1335408) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 950352990869733412) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 9445831937515448074282) (lf 1728659) (lf 1728659)) (lf 16577880247)) (node (node (lf 2885787659) (lf 139646433361948) (lf 2885787659) (lf 2885787659)) (node (lf 12282405017) (lf 1062965524495695952) (lf 12282405017) (lf 12282405017)) (lf 1826971) (lf 9445881518900173848766)) (node (node (lf 46731190509573) (lf 109963242962996) (lf 46731190509573) (lf 46731190509573)) (node (lf 55531042086981) (lf 9445795890026731372552) (lf 55531042086981) (lf 55531042086981)) (lf 15638241445) (lf 3260715)) (node (node (lf 2080612377) (lf 918844281589432392) (lf 2080612377) (lf 2080612377)) (node (lf 15772246155) (lf 9445831925420820168724) (lf 15772246155) (lf 15772246155)) (lf 1135037413930598604) (lf 3285391))) (node (node (node (lf 1409392645) (lf 954846689523630104) (lf 1409392645) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 950373881725190182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974937) (lf 8560172059089269456956) (lf 974937) (lf 974937)) (lf 8255332411)) (node (node (lf 1207006483456303114) (lf 113260301500446) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 105015911211163) (lf 7674476113383164837896) (lf 105015911211163) (lf 105015911211163)) (lf 8389369933) (lf 2105598)) (node (node (lf 954862087049461892) (lf 12214796342) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1630279) (lf 7674692288364302270476) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 3178821)) (node (node (lf 12148056197) (lf 950352988990685192) (lf 12148056197) (lf 12148056197)) (node (lf 114912724033677) (lf 9445579732637779984420) (lf 114912724033677) (lf 114912724033677)) (lf 70926084202605) (lf 3219847))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (node (lf 12148170917) (lf 1062965521945559082) (lf 12148170917) (lf 12148170917)) (node (lf 2023647) (lf 9445669822222513602628) (lf 2023647) (lf 2023647)) (lf 114852675792889672658419804)) (node (node (lf 10671480971) (lf 13825065000) (lf 10671480971) (lf 10671480971)) (node (lf 12685107381) (lf 8781388844198808289288) (lf 12685107381) (lf 12685107381)) (lf 876647) (lf 3244301)) (node (node (lf 84122774184073) (lf 13422690376) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259970569) (lf 9445831921022773657612) (lf 57729259970569) (lf 57729259970569)) (lf 128108541542600) (lf 3440975)) (node (node (lf 57727112241161) (lf 950362884863918092) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 6936777503711955402790) (lf 131405666967751) (lf 131405666967751)) (lf 16846332147) (lf 89620801110044))) (node (node (node (lf 40134925950981) (lf 13825064988) (lf 40134925950981) (lf 40134925950981)) (node (lf 11437260579116744491030) (lf 1098994320172548156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564368537) (lf 9445831974898843418734) (lf 14564368537) (lf 14564368537)) (lf 9445872513899808129212)) (node (node (lf 1712265) (lf 12214255662) (lf 1712265) (lf 1712265)) (node (lf 105015911309471) (lf 7231970428395444469768) (lf 105015911309471) (lf 105015911309471)) (lf 1990819) (lf 3440927)) (node (node (lf 33537051025421) (lf 14227865684) (lf 33537051025421) (lf 33537051025421)) (node (lf 8560262142083443769540) (lf 8560036929110215540756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 1941675) (lf 950349691261059092) (lf 1941675) (lf 1941675)) (node (lf 62127843434569) (lf 9445777892120896274470) (lf 62127843434569) (lf 62127843434569)) (lf 112434676543674628493180980) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 1597560) (lf 1204359) (lf 1204359)) (node (lf 63225878470707) (lf 1004407181514620964) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762089264516544363790356) (lf 9445588747533616136242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144050111280365750)) (node (node (lf 10403045515) (lf 86868935114782) (lf 10403045515) (lf 10403045515)) (node (lf 1474712) (lf 1062977069569114216) (lf 1474712) (lf 1474712)) (lf 2056395) (lf 70927023841393)) (node (node (lf 83418980840616371454885892) (lf 12080382004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 117111747322053) (lf 8559955859918876213260) (lf 117111747322053) (lf 117111747322053)) (lf 16443547845) (lf 3227955)) (node (node (lf 303139) (lf 927853679867445324) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 8781397866791225835556) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574767) (lf 3457393))) (node (node (node (lf 4630683653) (lf 10200875032) (lf 4630683653) (lf 4630683653)) (node (lf 33538661834789) (lf 1062972118746890278) (lf 33538661834789) (lf 33538661834789)) (node (lf 581655) (lf 8707800054874742849596) (lf 581655) (lf 581655)) (lf 16980599019)) (node (node (lf 13758472331) (lf 10604183582) (lf 13758472331) (lf 13758472331)) (node (lf 9224227824150620029098) (lf 6124958618387998687240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16980353237) (lf 3252619)) (node (node (lf 10268893331) (lf 112162668904506) (lf 10268893331) (lf 10268893331)) (node (lf 6912860231) (lf 8560145011103226118156) (lf 6912860231) (lf 6912860231)) (lf 9076870068535266164902) (lf 3293511)) (node (node (lf 56628540203047) (lf 1044951121154342920) (lf 56628540203047) (lf 56628540203047)) (node (lf 8117504253868195217548) (lf 8560226089090658467876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 70926084202577) (lf 3441021))) (node (node (node (lf 2617368583) (lf 138546786926620) (lf 2617368583) (lf 2617368583)) (node (lf 99517816152213) (lf 1153044111562899498) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023575) (lf 9445795923012080205892) (lf 2023575) (lf 2023575)) (lf 114852675792886373586534460)) (node (node (lf 13892837519) (lf 983080) (lf 13892837519) (lf 13892837519)) (node (lf 138551150198964) (lf 7010510420318724866056) (lf 138551150198964) (lf 138551150198964)) (lf 1925349) (lf 3293455)) (node (node (lf 972861642219094152) (lf 113263388508236) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99135754527523827993837576) (lf 6936777490517815869454) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7449976939) (lf 3391829)) (node (node (lf 1400875) (lf 950373879980359692) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 7674692302657953431590) (lf 131405532717199) (lf 131405532717199)) (lf 9224480056519836713138) (lf 1597468))) (node (node (node (lf 9740205152082650513412) (lf 983068) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512784544503480342) (lf 1062972120357503038) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 778315) (lf 115457138711704186634747998)) (node (node (lf 82814444134824463330082835) (lf 13825065006) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015844192414) (lf 8781496930589865377800) (lf 105015844192414) (lf 105015844192414)) (lf 7852597349) (lf 3227941)) (node (node (lf 6241361933) (lf 139652204838996) (lf 6241361933) (lf 6241361933)) (node (lf 8560262142083443769480) (lf 9445534687845413175316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722662989) (lf 3473761)) (node (node (lf 1941669) (lf 950362885400789012) (lf 1941669) (lf 1941669)) (node (lf 62128917192781) (lf 6936777505910978658346) (lf 62128917192781) (lf 62128917192781)) (lf 139104664461493) (lf 13423108168)))) (node (node (node (node (lf 1335435) (lf 17047249022) (lf 1335435) (lf 1335435)) (node (lf 102816619602099) (lf 1062972118612672548) (lf 102816619602099) (lf 102816619602099)) (node (lf 134704470204565) (lf 9003074055346641010738) (lf 134704470204565) (lf 134704470204565)) (lf 13872528070710259515480)) (node (node (lf 13624500363) (lf 10603577374) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 1099008065611399276) (lf 33539064487979) (lf 33539064487979)) (lf 1810525) (lf 70927023743073)) (node (node (lf 117110136283283) (lf 139650057355316) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111478853765) (lf 6936723446222775697420) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3424567)) (node (node (lf 1351843) (lf 113257214640206) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947140) (lf 7674647265562168016932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773485263) (lf 3252619))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 1153044111294464038) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 8781695117560772362300) (lf 1827033) (lf 1827033)) (lf 17114816699)) (node (node (lf 1679501) (lf 900806794946347038) (lf 1679501) (lf 1679501)) (node (lf 9224227823600260169882) (lf 7674512142180183867400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 778319) (lf 3514795)) (node (node (lf 10671546515) (lf 12483166266) (lf 10671546515) (lf 10671546515)) (node (lf 13490512007) (lf 8781587004781436207116) (lf 13490512007) (lf 13490512007)) (lf 66528037642313) (lf 3490121)) (node (node (lf 127005875298439) (lf 1071979315988381704) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707854109071898083468) (lf 8781695104366632828964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 70926084153425) (lf 3408255))) (node (node (node (lf 10134610055) (lf 12080021532) (lf 10134610055) (lf 10134610055)) (node (lf 12685058197) (lf 1153044112099770418) (lf 12685058197) (lf 12685058197)) (node (lf 8120901717) (lf 9445795929609149972560) (lf 8120901717) (lf 8120901717)) (lf 141304224719085)) (node (node (lf 1171597) (lf 7516979240) (lf 1171597) (lf 1171597)) (node (lf 69823216705591) (lf 9445480638052814864392) (lf 69823216705591) (lf 69823216705591)) (lf 1925351) (lf 3227925)) (node (node (lf 3959676955) (lf 13691191372) (lf 3959676955) (lf 3959676955)) (node (lf 128106595147973) (lf 9445615749340171108366) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235) (lf 3539285)) (node (node (lf 10994736881380117200906) (lf 1071972719187050508) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 8560145025396877279270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 64329148440629) (lf 10603749406))) (node (node (node (lf 10268778631) (lf 927851479636181020) (lf 10268778631) (lf 10268778631)) (node (lf 16577388723) (lf 950373883738456132) (lf 16577388723) (lf 16577388723)) (lf 104576584825608356753915930) (lf 141304358985967)) (node (node (lf 12013756563) (lf 983086) (lf 12013756563) (lf 12013756563)) (node (lf 1144019321196298398) (lf 7674728314962298044424) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 7315693637) (lf 3162407)) (node (node (lf 4228112399) (lf 17046683744) (lf 4228112399) (lf 4228112399)) (node (lf 7181279307) (lf 9445588731040941719572) (lf 7181279307) (lf 7181279307)) (lf 13429788191944845590604) (lf 3342691)) (node (node (lf 15906152589) (lf 1044951121959649300) (lf 15906152589) (lf 15906152589)) (node (lf 14027448521) (lf 9445579735936314867754) (lf 14027448521) (lf 14027448521)) (lf 1135041812513849524) (lf 13825761358))))) (node (node (node (node (node (lf 548883) (lf 1335392) (lf 548883) (lf 548883)) (node (lf 34637770743823) (lf 1153044110086504468) (lf 34637770743823) (lf 34637770743823)) (node (lf 1745107) (lf 9445777894319919530026) (lf 1745107) (lf 1745107)) (lf 8121147447)) (node (node (lf 13490135177) (lf 113257214492700) (lf 13490135177) (lf 13490135177)) (node (lf 16577388711) (lf 1044949469739245648) (lf 16577388711) (lf 16577388711)) (lf 1810587) (lf 9445881521099734106334)) (node (node (lf 29139004497941) (lf 138546787581998) (lf 29139004497941) (lf 29139004497941)) (node (lf 1663171) (lf 8707908112678497615880) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3162411)) (node (node (lf 999903581552459918) (lf 17046683768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15772262603) (lf 9003074038853966594068) (lf 15772262603) (lf 15772262603)) (lf 16980484325) (lf 3309933))) (node (node (node (lf 1409359877) (lf 900803493189877784) (lf 1409359877) (lf 1409359877)) (node (lf 133603213631667) (lf 950352991003951142) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002017000365523092) (lf 8707718990081450033212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523849851)) (node (node (lf 1206980094170578948) (lf 9371783745845017919518) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 105016045559987) (lf 1153052361456877678) (lf 105016045559987) (lf 105016045559987)) (lf 6241820749) (lf 17249059068)) (node (node (lf 810731505810817156) (lf 116560447045686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8412634141899923931268) (lf 9445534683447366664204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3277117)) (node (node (lf 10773132748219717271556) (lf 1004392885984198664) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912724082885) (lf 8560136017098110894116) (lf 114912724082885) (lf 114912724082885)) (lf 139654017630414) (lf 3473785))) (node (node (node (lf 13221666949) (lf 10201464856) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 950367284923760682) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 9445831947411052724284) (lf 2023635) (lf 2023635)) (lf 70926889558077)) (node (node (lf 9961448981879698046982) (lf 12482723880) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 68723570810909) (lf 6936714436824497684488) (lf 68723570810909) (lf 68723570810909)) (lf 1826975) (lf 3326217)) (node (node (lf 1253401) (lf 113263120072776) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 9445777877827245113356) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3457357)) (node (node (lf 1035927981061849222) (lf 950349690724188172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465358) (lf 9445831934216913190948) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577380161132188991568) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 12482723868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859460757) (lf 1062965523153518652) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901705) (lf 9445831971600308535400) (lf 8120901705) (lf 8120901705)) (lf 9445872513900345131228)) (node (node (lf 1155209) (lf 138546787581992) (lf 1155209) (lf 1155209)) (node (lf 69823216672815) (lf 8560090965708674318344) (lf 69823216672815) (lf 69823216672815)) (lf 1925315) (lf 3391773)) (node (node (lf 12550627467) (lf 13825409102) (lf 12550627467) (lf 12550627467)) (node (lf 128106595131529) (lf 7674584206371291693076) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787) (lf 3359067)) (node (node (lf 1400997) (lf 950352989393338382) (lf 1400997) (lf 1400997)) (node (lf 53331750412365) (lf 9445669805729839185958) (lf 53331750412365) (lf 53331750412365)) (lf 66528305913909) (lf 1597486)))) (node (node (node (node (lf 1204357) (lf 1597552) (lf 1204357) (lf 1204357)) (node (lf 61027123585039) (lf 950357388916310052) (lf 61027123585039) (lf 61027123585039)) (node (lf 1744981) (lf 8781496953679609561138) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 2885804043) (lf 138546787581980) (lf 2885804043) (lf 2885804043)) (node (lf 1491124) (lf 1071972723750453328) (lf 1491124) (lf 1491124)) (lf 1728715) (lf 9408965512754617893054)) (node (node (lf 46732801187861) (lf 112162266251316) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 9445804897225986129928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413) (lf 3309867)) (node (node (lf 6509813789) (lf 918844282663174216) (lf 6509813789) (lf 6509813789)) (node (lf 8634004080183119200394) (lf 6936723459416915230756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999) (lf 3342703))) (node (node (node (lf 2483134469) (lf 83569326391320) (lf 2483134469) (lf 2483134469)) (node (lf 8929061900174174208146) (lf 1044951123167608870) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729111) (lf 8707746011679214305340) (lf 729111) (lf 729111)) (lf 8255266875)) (node (node (lf 9887797112474035109892) (lf 116558836432926) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 138001528610987) (lf 8559919828922833928200) (lf 138001528610987) (lf 138001528610987)) (lf 6241755165) (lf 2105596)) (node (node (lf 954862087250813060) (lf 138550679928886) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 5302198343) (lf 8560136003903971360780) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 3227973)) (node (node (lf 1026919682161262724) (lf 950362884595482632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323533) (lf 8560145024297365651492) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946257) (lf 3375485))) (node (node (node (lf 1006706695) (lf 900803495874592792) (lf 1006706695) (lf 1006706695)) (node (lf 12148170901) (lf 1071972721200316458) (lf 12148170901) (lf 12148170901)) (node (lf 1826967) (lf 9003056050843736145988) (lf 1826967) (lf 1826967)) (lf 114852675792889672658419772)) (node (node (lf 13892706443) (lf 14227767336) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021045) (lf 9445471630853560107016) (lf 139100906021045) (lf 139100906021045)) (lf 942147) (lf 3293453)) (node (node (lf 10268876937) (lf 13422755912) (lf 10268876937) (lf 10268876937)) (node (lf 57729796874249) (lf 6936714440123032567822) (lf 57729796874249) (lf 57729796874249)) (lf 128108541542600) (lf 3457359)) (node (node (lf 57727112224777) (lf 950363984375562252) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 8560090982201348735014) (lf 131405666967695) (lf 131405666967695)) (lf 16443662515) (lf 286748))) (node (node (node (lf 40134926082057) (lf 14227767324) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544503578662) (lf 1099000917242314812) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14564270233) (lf 9335178535360133824700)) (node (node (lf 114358739894408) (lf 12482723886) (lf 114358739894408) (lf 114358739894408)) (node (lf 140200551866551) (lf 7674692286165279014920) (lf 140200551866551) (lf 140200551866551)) (lf 8929278100447367282850) (lf 3473695)) (node (node (lf 1946329101) (lf 14227996756) (lf 1946329101) (lf 1946329101)) (node (lf 7969930299079227113608) (lf 9445498659048394145812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 3375457)) (node (node (lf 15906201765) (lf 950350790772703252) (lf 15906201765) (lf 15906201765)) (node (lf 62128917192783) (lf 9445795906519405789222) (lf 62128917192783) (lf 62128917192783)) (lf 139104664576213) (lf 13087719478)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (node (lf 92484965266054652776169490) (lf 950373881590972452) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 9002947954557074407474) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926621122665)) (node (node (lf 11476787339) (lf 86869471985694) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 1062977070374420584) (lf 1531963) (lf 1531963)) (lf 1663131) (lf 70927023841377)) (node (node (lf 83418980840616371656237060) (lf 12080513076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 125907840344261) (lf 9445399575458545303564) (lf 125907840344261) (lf 125907840344261)) (lf 16443547813) (lf 3522869)) (node (node (lf 319523) (lf 927853680941187148) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 9445480653445977653284) (lf 59928820162573) (lf 59928820162573)) (lf 62129856700463) (lf 3482023))) (node (node (node (lf 4630814725) (lf 10200924184) (lf 4630814725) (lf 4630814725)) (node (lf 33538661834773) (lf 1071972720931880998) (lf 33538661834773) (lf 33538661834773)) (node (lf 974871) (lf 8781587031169715273788) (lf 974871) (lf 974871)) (lf 16980598971)) (node (node (lf 13758472331) (lf 138549069316126) (lf 13758472331) (lf 13758472331)) (node (lf 9224227824150620029082) (lf 6936615357632695353352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16980353229) (lf 3293443)) (node (node (lf 10671562903) (lf 113262180548666) (lf 10671562903) (lf 10671562903)) (node (lf 98531217785703672605851654) (lf 8560172032700990390284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908841) (lf 3408201)) (node (node (lf 88859811084653856798556166) (lf 1044957718224109576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 9002947946860493013028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 70926084186217) (lf 3506557))) (node (node (node (lf 10134560903) (lf 376860) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573477) (lf 950362887414054962) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002143725928598) (lf 9445804930211334963268) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304224768245)) (node (node (lf 113810124955787) (lf 16912449576) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564735) (lf 7674593206973476683784) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3326223)) (node (node (lf 1269787) (lf 116561923440716) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877768) (lf 8560136005003482988558) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315742763) (lf 3424597)) (node (node (lf 32438747488267) (lf 1044951121422778380) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532684431) (lf 8560136018197622521894) (lf 131405532684431) (lf 131405532684431)) (lf 2007157) (lf 10939531292))) (node (node (node (lf 79791760605869319544422404) (lf 16912449564) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819292339) (lf 1071979319612260414) (lf 12819292339) (lf 12819292339)) (lf 680011) (lf 115457138711704186634616894)) (node (node (lf 10403094675) (lf 14227767342) (lf 10403094675) (lf 10403094675)) (node (lf 139650796044470) (lf 9445579717244617195528) (lf 139650796044470) (lf 139650796044470)) (lf 7047258181) (lf 3260709)) (node (node (lf 33537050976269) (lf 917600) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560262142083443753096) (lf 8560136008302017871892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727060930637) (lf 3490145)) (node (node (lf 1548429) (lf 1004406080929234964) (lf 1548429) (lf 1548429)) (node (lf 62128917192777) (lf 9445534699940041080874) (lf 62128917192777) (lf 62128917192777)) (lf 139104664330421) (lf 13423370312)))) (node (node (node (node (lf 1335443) (lf 116559172075604) (lf 1335443) (lf 1335443)) (node (lf 100617462112403) (lf 1071972720797663268) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002018649834406084) (lf 9445804920315730313266) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543863466164312)) (node (node (lf 7453250302387237781643) (lf 98966650126366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 67624059232307) (lf 1099008066416705644) (lf 67624059232307) (lf 67624059232307)) (lf 6510321749) (lf 70926889590897)) (node (node (lf 99516071190661) (lf 102266795671606) (lf 99516071190661) (lf 99516071190661)) (node (lf 125908377247941) (lf 8560036924712169029644) (lf 125908377247941) (lf 125908377247941)) (lf 7047274567) (lf 3359035)) (node (node (lf 1368227) (lf 9372081009808703979598) (lf 1368227) (lf 1368227)) (node (lf 100344237589254090412032012) (lf 8707664933691781955620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773452495) (lf 3375481))) (node (node (node (lf 10000375941) (lf 112160387203096) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 950357389318963242) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 9445777904215524180028) (lf 1777863) (lf 1777863)) (lf 16846315707)) (node (node (lf 1171471) (lf 1134993975838244894) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 8559955857719852957704) (lf 1548349) (lf 1548349)) (lf 1040479) (lf 3178761)) (node (node (lf 12282159251) (lf 12483231802) (lf 12282159251) (lf 12282159251)) (node (lf 15503843527) (lf 9445669791436188024844) (lf 15503843527) (lf 15503843527)) (lf 66528037642281) (lf 3293515)) (node (node (lf 100066766635142) (lf 1098994316682887176) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 9445777891021384646692) (lf 1695823) (lf 1695823)) (lf 111225898279995991999184976) (lf 3441023))) (node (node (node (lf 11208351879) (lf 927840484519739420) (lf 11208351879) (lf 11208351879)) (node (lf 16443220149) (lf 1004407183125233724) (lf 16443220149) (lf 16443220149)) (node (lf 5973385241) (lf 9445804936808404729936) (lf 5973385241) (lf 5973385241)) (lf 141304224719069)) (node (node (lf 14026924173) (lf 139646433230888) (lf 14026924173) (lf 14026924173)) (node (lf 34638576082975) (lf 6936741458422261956616) (lf 34638576082975) (lf 34638576082975)) (lf 1990887) (lf 3277077)) (node (node (lf 10671579283) (lf 138552156323916) (lf 10671579283) (lf 10671579283)) (node (lf 110514274869385) (lf 8560226076996030562318) (lf 110514274869385) (lf 110514274869385)) (lf 16846266603) (lf 3359063)) (node (node (lf 12550758539) (lf 1071979316256817164) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 9445588740936546369574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727597867109) (lf 13087522846))) (node (node (node (lf 13490004103) (lf 954873077803057180) (lf 13490004103) (lf 13490004103)) (node (lf 12819292327) (lf 1044951125180874820) (lf 12819292327) (lf 12819292327)) (lf 1827037) (lf 141304358985919)) (node (node (lf 7748434236364146507923) (lf 16912449582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 8560172030501967134728) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3211559)) (node (node (lf 86441664369572064459407374) (lf 983152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5167996939) (lf 8560172037099036901396) (lf 5167996939) (lf 5167996939)) (lf 139104127639757) (lf 3309929)) (node (node (lf 1062952877562298508) (lf 1062965520469164052) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14027432137) (lf 9445588743135569625130) (lf 14027432137) (lf 14027432137)) (lf 1103514964915290292) (lf 13826023502))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 786499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61027123585067) (lf 950350791846445092) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728707) (lf 9445795908718429044778) (lf 1728707) (lf 1728707)) (lf 8523800631)) (node (node (lf 900803497552822404) (lf 1144027563506122780) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015642841255) (lf 1044951125986181200) (lf 105015642841255) (lf 105015642841255)) (lf 1827019) (lf 9445881521099733975230)) (node (node (lf 46731190542357) (lf 1144052852273938478) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 8781695088973470040072) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3195179)) (node (node (lf 999903581552427150) (lf 139654889193596) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13758980235) (lf 9445795896623801139220) (lf 13758980235) (lf 13758980235)) (lf 15906676941) (lf 3342701))) (node (node (node (lf 2483101701) (lf 918817891967795224) (lf 2483101701) (lf 2483101701)) (node (lf 6863008549520194945170) (lf 1004406082137194534) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 729171) (lf 9445588753031174275132) (lf 729171) (lf 729171)) (lf 8389615675)) (node (node (lf 9887797112474035109892) (lf 109961766567966) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916399648923) (lf 1153055659991761012) (lf 103916399648923) (lf 103916399648923)) (lf 8389369941) (lf 17249059068)) (node (node (lf 954846693886673028) (lf 12214599734) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412670170696942895236) (lf 7010609501709550452748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257863) (lf 3350935)) (node (node (lf 10773348921001831055364) (lf 950350789967396872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510062301381) (lf 8707709969688055742500) (lf 121510062301381) (lf 121510062301381)) (lf 1144045712696983758) (lf 3506553))) (node (node (node (lf 13221798021) (lf 10201530392) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764670996) (lf 950373881993625642) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728663) (lf 9445777905315035807806) (lf 1728663) (lf 1728663)) (lf 70926889492541)) (node (node (lf 9961593097067773902854) (lf 102261024309288) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1423205656064114740) (lf 7010501413119470108680) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 8657838161) (lf 3178765)) (node (node (lf 1677893641) (lf 116561655005256) (lf 1677893641) (lf 1677893641)) (node (lf 57729796874309) (lf 9445795892225754628108) (lf 57729796874309) (lf 57729796874309)) (lf 128108541542600) (lf 3359055)) (node (node (lf 22542605918217) (lf 950350790235832332) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 8560054953404329705510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990771) (lf 10201096216))) (node (node (node (lf 1122313) (lf 13422362652) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1062972120223285308) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901657) (lf 9445804952201567518828) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345131196)) (node (node (lf 14026907785) (lf 12080021550) (lf 14026907785) (lf 14026907785)) (node (lf 69823216672799) (lf 9445534681248343408648) (lf 69823216672799) (lf 69823216672799)) (lf 1925283) (lf 3522845)) (node (node (lf 837756402512576650) (lf 138552290541646) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128107668971721) (lf 8707601874500905631764) (lf 128107668971721) (lf 128107668971721)) (lf 16846250155) (lf 3391835)) (node (node (lf 1548459) (lf 1004407180038225934) (lf 1548459) (lf 1548459)) (node (lf 62127843434573) (lf 8707908129171172032550) (lf 62127843434573) (lf 62127843434573)) (lf 68727329300565) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 983075) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 950362886474530852) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9002857882564526833714) (lf 64327135043605) (lf 64327135043605)) (lf 17114783927)) (node (node (lf 10403029131) (lf 10603528222) (lf 10403029131) (lf 10403029131)) (node (lf 12215287960) (lf 1071979320820219984) (lf 12215287960) (lf 12215287960)) (lf 2056403) (lf 2105473)) (node (node (lf 83417800140907063963435012) (lf 113261777895476) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97926681115941660810297348) (lf 9445831918823750402056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 3326251)) (node (node (lf 6509813785) (lf 927851480844189768) (lf 6509813785) (lf 6509813785)) (node (lf 1679437) (lf 7010510435711887654948) (lf 1679437) (lf 1679437)) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 4630618117) (lf 83570400133144) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 1044957720237375526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680007) (lf 9445615774628938547260) (lf 680007) (lf 680007)) (lf 17114833147)) (node (node (lf 1207006483456303108) (lf 10603986974) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 102816351084699) (lf 9445363544462503018504) (lf 102816351084699) (lf 102816351084699)) (lf 8389369885) (lf 3187075)) (node (node (lf 3691192343) (lf 139650191573046) (lf 3691192343) (lf 3691192343)) (node (lf 6912811079) (lf 8707709956493916209164) (lf 6912811079) (lf 6912811079)) (lf 16577781927) (lf 3293509)) (node (node (lf 30239724216359) (lf 950367282642059272) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 9445588739837034741796) (lf 130305886822541) (lf 130305886822541)) (lf 70926084202601) (lf 3391869))) (node (node (node (lf 2617319431) (lf 10603446300) (lf 2617319431) (lf 2617319431)) (node (lf 16443154611) (lf 1098994318964588586) (lf 16443154611) (lf 16443154611)) (node (lf 2023623) (lf 9445777908613570691140) (lf 2023623) (lf 2023623)) (lf 114852675792889672658288700)) (node (node (lf 10671480967) (lf 786472) (lf 10671480967) (lf 10671480967)) (node (lf 16980091067) (lf 6567788562548890320904) (lf 16980091067) (lf 16980091067)) (lf 106994141370981130044981282) (lf 3326221)) (node (node (lf 14563877013) (lf 138551887888456) (lf 14563877013) (lf 14563877013)) (node (lf 99135754527527676485877828) (lf 9445471634152094990350) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638249672) (lf 3490127)) (node (node (lf 1333122667058085924) (lf 1004407179904008204) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 131405532717255) (lf 9445534697741017825318) (lf 131405532717255) (lf 131405532717255)) (lf 16577880243) (lf 1335324))) (node (node (node (lf 9740061028098481635332) (lf 786460) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11437512784544503578646) (lf 1153037515701092412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 761931) (lf 9445872510601273245884)) (node (node (lf 1204243) (lf 13422362670) (lf 1204243) (lf 1204243)) (node (lf 140200551866527) (lf 8560136001704948105224) (lf 140200551866527) (lf 140200551866527)) (lf 1876069) (lf 3178789)) (node (node (lf 4093878293) (lf 14228062292) (lf 4093878293) (lf 4093878293)) (node (lf 8560226109437932765320) (lf 7674647256766074994708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727060930667) (lf 3408225)) (node (node (lf 1548453) (lf 950352989795991572) (lf 1548453) (lf 1548453)) (node (lf 53331750395977) (lf 9445804913718660546598) (lf 53331750395977) (lf 53331750395977)) (lf 139104664576181) (lf 12483584058)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 1044951123033391140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 9445669812326908952626) (lf 134704738771141) (lf 134704738771141)) (lf 113643749955258445950943320)) (node (node (lf 13624270987) (lf 819741997224280094) (lf 13624270987) (lf 13624270987)) (node (lf 34638710399027) (lf 1153049062921994344) (lf 34638710399027) (lf 34638710399027)) (lf 2056347) (lf 70927023808625)) (node (node (lf 99516071190675) (lf 12080578612) (lf 99516071190675) (lf 99516071190675)) (node (lf 112713432342661) (lf 6936714439023520940044) (lf 112713432342661) (lf 112713432342661)) (lf 15369543845) (lf 3359031)) (node (node (lf 352291) (lf 112157703012428) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 6936741473815424745508) (lf 51132458639373) (lf 51132458639373)) (lf 69826438094895) (lf 3506545))) (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (node (lf 64325524299827) (lf 1071979318001647654) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038938879508502) (lf 9445669817824467091516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816755)) (node (node (lf 1155205) (lf 139648580960286) (lf 1155205) (lf 1155205)) (node (lf 9224227824150619963546) (lf 8559928836122088685576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 138553297895628) (lf 3318163)) (node (node (lf 10268893319) (lf 116560715481146) (lf 10268893319) (lf 10268893319)) (node (lf 13893181639) (lf 9445615748240659480588) (lf 13893181639) (lf 13893181639)) (lf 62129454243881) (lf 3424585)) (node (node (lf 88859811120682653817520134) (lf 1062965519663857672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 9445669804630327558180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722695761) (lf 3359103))) (node (node (node (lf 11208302727) (lf 139646432821276) (lf 11208302727) (lf 11208302727)) (node (lf 134702322573461) (lf 1004406082942500914) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 8781695128555888640080) (lf 6510288981) (lf 6510288981)) (lf 139105067245805)) (node (node (lf 113810124955783) (lf 17046683688) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638576148527) (lf 8781397851398063046664) (lf 34638576148527) (lf 34638576148527)) (lf 1876163) (lf 3522835)) (node (node (lf 2080612379) (lf 13690994764) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527527676485861384) (lf 8707709957593427836942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449960523) (lf 3473749)) (node (node (lf 10994736881380318601250) (lf 1062965519932293132) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092566125297862) (lf 8707709970787567370278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306159701) (lf 10603487262))) (node (node (node (lf 9740205152083657170950) (lf 17046683676) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12282388647) (lf 1099000917376532542) (lf 12282388647) (lf 12282388647)) (lf 1007699) (lf 115457138711704186097745982)) (node (node (lf 12013707411) (lf 786478) (lf 12013707411) (lf 12013707411)) (node (lf 139650796044446) (lf 8560145008904202862600) (lf 139650796044446) (lf 139650796044446)) (lf 7047258149) (lf 3309861)) (node (node (lf 85837127663780156267462668) (lf 983136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 9002857866071852417044) (lf 1663051) (lf 1663051)) (lf 13429788193594314408036) (lf 3514795)) (node (node (lf 1941693) (lf 1004407180440879124) (lf 1941693) (lf 1941693)) (node (lf 114912858317001) (lf 8560136020396645777450) (lf 114912858317001) (lf 114912858317001)) (lf 1135041812513980628) (lf 13691543628)))) (node (node (node (node (lf 7158066364012550996100) (lf 10939662432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602945179827) (lf 1071979317867429924) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117540287063797563540) (lf 9445831941913494585394) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872528070710259417176)) (node (node (lf 1155085) (lf 6863008537417445982238) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 1153051261139943532) (lf 34638576115755) (lf 34638576115755)) (lf 6510321741) (lf 70926889590881)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (node (lf 125907840311429) (lf 9445480640251838119948) (lf 125907840311429) (lf 125907840311429)) (lf 7047274535) (lf 3391803)) (node (node (lf 1400995) (lf 950336496316022792) (lf 1400995) (lf 1400995)) (node (lf 100344827885064449117683724) (lf 9445534696641506197540) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139654017663206) (lf 3408249))) (node (node (node (lf 11074117765) (lf 113259898847256) (lf 11074117765) (lf 11074117765)) (node (lf 33538661720085) (lf 950362886877184042) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023641) (lf 8781713131959281877052) (lf 2023641) (lf 2023641)) (lf 9372081034555501134010)) (node (node (lf 43433863536651) (lf 86869472575518) (lf 43433863536651) (lf 43433863536651)) (node (lf 33539064504349) (lf 9445399573259522048008) (lf 33539064504349) (lf 33539064504349)) (lf 778271) (lf 3211529)) (node (node (lf 10671546503) (lf 138550948364346) (lf 10671546503) (lf 10671546503)) (node (lf 13893165191) (lf 8707908114877520871436) (lf 13893165191) (lf 13893165191)) (lf 62129453998121) (lf 3375437)) (node (node (lf 126456052375714) (lf 1153037512211431432) (lf 126456052375714) (lf 126456052375714)) (node (lf 61028331806735) (lf 9003074047650059616292) (lf 61028331806735) (lf 61028331806735)) (lf 13577380161132323242088) (lf 3473791))) (node (node (node (lf 13355835527) (lf 837769590141796380) (lf 13355835527) (lf 13355835527)) (node (lf 12148056213) (lf 950367286131720252) (lf 12148056213) (lf 12148056213)) (node (lf 6510288969) (lf 9445831958406169002064) (lf 6510288969) (lf 6510288969)) (lf 141304224719037)) (node (node (lf 1171593) (lf 8053981224) (lf 1171593) (lf 1171593)) (node (lf 69823216705583) (lf 7674611221371986198536) (lf 69823216705583) (lf 69823216705583)) (lf 1892547) (lf 3293461)) (node (node (lf 10671579275) (lf 116562057658446) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035271) (lf 9445669792535699652622) (lf 128107132035271) (lf 128107132035271)) (lf 15906726091) (lf 3408215)) (node (node (lf 15772115115) (lf 1098994316951322636) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 8560172046994641551398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093) (lf 1335336))) (node (node (node (lf 110511187370119) (lf 112157702848540) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819292311) (lf 1062965523690389572) (lf 12819292311) (lf 12819292311)) (lf 1810643) (lf 141304358887615)) (node (node (lf 1220629) (lf 17046683694) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 8560226073697495678984) (lf 614467) (lf 614467)) (lf 7852564549) (lf 3227943)) (node (node (lf 105014032031887) (lf 16912449648) (lf 105014032031887) (lf 105014032031887)) (node (lf 7181295691) (lf 8560226080294565445652) (lf 7181295691) (lf 7181295691)) (lf 16980484331) (lf 3342697)) (node (node (lf 34637770743847) (lf 1071972719723921428) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912791199944) (lf 9445615764733333897258) (lf 114912791199944) (lf 114912791199944)) (lf 9298262528114529304756) (lf 14228414548))))))
set_option maxRecDepth 524288 in
private def p23102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11440a94ad79ac21e923acc7770eb12b2e5838acb03922b5a6b3c7b90e8d0b3631a82cd1a053596216842b04e5358e200845b021a179425484149a1710146854ce1880a33826b0c5c30f271e543c94d5f896a19926aec53d0c3d107618c841c99c70bbc2618ce29ab713146714d5997ae0e5458d4d27880a12cc6934d57835e09ca6aac4051a4d354e30d8d499a921eba091cd3d0c35046e091811b003d3546262814102c206226a7c4b30cd935361c184989a97046400f4d3f894e34fa6a4c7b10f3d34fe31286030802116c2ef8d3e9a8f189c2f08d458582193a6a1c483090a0ad26a0c4010bbe1052677c4c519dd33661768cd89a03121423e8d009a7f10543a987590f621ddc3cf87bb0f6a185c33985a90c9534f6644879e9a77020403d801e8e3309bc15087191a731ec438f4d3788020c242084cf78c4a33da38bc7b90e2d34d667d879c8ebb1ee43ae84369a67182430684ec884311ac2104d318f7e1d363ca874c9a5f17d425986689a5b116c695c4af0802177c327816f082934a610882b298e713141778c729a4f04842104d2588ca348e29d861e9a43117c1fa84c89a3f034c6414d1d8a52152a68dc6310cd1346624b8668848309045cf471b8f461c6a68bc7b90e2e09ba68ac4090c6e174a689c4c30c760bbc3464d1181a60f62687c40509621082686c4050841342e189841c9a13101420e47758eee1dd2113c0f7044d341e2918d058a0a152a681c21b056934060a0818299ff057c065818099fb1db467dc7b90f6d33e60b084c518e60ad409d8141045533de25e860705ce19d267ac7b10f5d33c63d98cf108291d563aa864f0f461eca679c7530e6b1ec439a4cf18f461d52677c2eb028231ca676c7af19d71ec43dd46e18ea61ec43704ce98a461a12643cc870f5d1b963d886e499cf1dd43bb87a699cb18943274ce3826a31ca0d3c035034d33862588313083d337e03986fb8df61ea435e4cdd8a6214bc22a4cdb8aca167a66cc63b0a87183c34344f389e618542a141c3833a14c40e14cc3833a0a3414284550a62330a66bc4e309ce03ec11646e38eee1b8a66ac66f0ddd333e1188cce99a714241ad854c99a314146534ccf8c820b4a663c1a1198d333628985f899971564104808d03b133262948ca08f17016c22a47258f161c92663c0f704ae3262662c08d0402076237ac1a1050e06fa36ec6dd0f161bd2661c06303811cbe3b5872e9983141437f4cbf99361bba56ac1c915a932f62aa857a8aef16a42bb4cbb8676007a65cc08b015932de26e84d50a9115de2a98576996b149c2a44cb388d21152658c5050a9132be28385488387018c0e14cad82ca058c00f46c98f561b22655c6490af532a638486b319211e66271859e8e23159c24c46b78f361e0a337c7a90e2117ae24983b6822717ac08986b70f31199e33384830cdd329e294854886530c041944ca580c61152651c5230a951e1e2aa819701160e643c34ca180ba0702649c1bd037e004426d81e28f0f324c0ec46b98d721e1a64dc7a90df52c0e0cd80470a2e06b237fc5230a911ace35986fe96031c3c3bdc4cf0d721dea57dc30300be0f5429583428abf15742af849895c700640ee822c8e0f17342fc46fd8dfa1eac383421581e20852391c3bb0e452b7e1dd86c695570c04023851706491c1633f86aa8dbf0c040238517064d1ade35b86de87771ea438243b5877612041da46af833607cc0f781f103ca2c045768aab15be326c5818afb0a2e1abc0d64abb88da0dca357cb0315f6145c0f98b0103de2bb40f88aab03ca2b7c64d85550462097c55d86af04962b8a64ac0ad0db31e14366c76b0d991abe01581750602022c0cb829b01e2076c38286af0d8e1b640568113071e10341944b0383e22aac0f28adf011607cc5808555032e07bc57684fb073200bc64a8ca115c60a6c0ed87050d5e1b1c3c080ad0af605d43248abb04ce2c0a650c02f05fa094c12a8abb160605d420780ad0622327e3658c9d8f361cb264ac1f1155600bc0f98b01073213ec17e81ef15da079456f8c9b011615540cb819b035a135428a8b030c9215ec3c087830d5e1acc382872d03b60c4414a829b081e2b8c64a8aba9937022c2aa81970336003401080470356010c57d8abb05fa13ec1cc8175015a1b1c36586af0d661c1439681db06220a5414d840f15c62c0c64cc5cd04591bce3cd86f2992f13f401881a8992b03dc1164c938af21c143d487809923065c029820103691ba63dc86e8991f14242a34afd8a1e199245fc5cd04aa17f245dcafd160a0e6455648b9809e147c0da489581361262448c097093115462a88891117614f445c48938f4a1ce63ca87388aa3154444a853b1125154629f8541117d153e2a884d10a9d32062608c8086b70d8c1ad8454939f15942d049cd939a273c22a4c7998f206241bac15f003d0dbe1ba843d06dd32362b185610931322e3b78c898f621d4a643c7b10edd32161bc839c8e9f130c22a868109311aee35d874e9907130419b838307ee0f62640c33707b931fe31d86888b4b15940f145a38b4a136c2d14c7d8c2213b2159c159057e0a82158c2b3092e0ac263dc51b0ab2166263cc13b02ba062263bc5070a8d160e2be858309d931d62bf858509d931ce0b0818298e3119c30d40918b6216b461c408f811e024424c4c6f81ee08aa636c193034d) (ReplayFast.packedGroup 6 0x388e37683c69c4318a416f86749c3f17342fe4e1d80760ca270dc3050931386622981889b770b7c6dd42cd82c20b3270bc55b09d935163138d449c2b133c397830c9c27086c708c63b0569383e31286030c96185c2d486729c1b1cc437c4e0b8b3a166c2764e099a1a3424332811f1c0f143c1924e058c0a18723a3c53b08ca180c1bc832d0e8d380e1a184549c0310446d683a29bff12946428dad082137f62088dfb9a7a185a6fcc6170daf1b5c3d34df789ba17e26fac513064137ce1c383b89be3172c2fc4def8c761a326f6c33707ad37ae29e86209bd30de439e4de7887e114c0a94de580820c8a6f1c495076d378628983269bbf0cb43d14dab893a115c1f783091b553776193850f076d376e2a08d74844b08942e94da18c0e36826ecc5170651375e3a687729bab0f943d14dd386da0c1c2094dd199f6359c31285910ce610c41e34dcf860e17546844dcd85e2060a6e5c1230829372602083249b8f1d643254dc5878234c433943518e6e0d426e1c4930771370630782f10d1936fe177863b0d0d1bb63a686ec9b7b35fc24c4dbb8b2619da10fc60b043e174a23cc4790ce536e63dd8cf50f7136de31286030ce51ac6200837306de0cac18386b1191210426dac1610311087600c8124827b04f410e4db3860e0ed21e9cc8d07a60e326d8c33707b136be1c383b29b2b342c1898d949917322c20847478b221d1c1e0439b8612104c1cd8dad8e8a1d5a64bc49d0bca325a6d5c41319121dbc2644cf3894a0c2467984129b530f042de86bb8d761e5a6d3c34f0e6a0e6a6d2c13b003d368e3018da18c4a19d26cfc1811af712541ef4d3f8302058417a421d843a03f2695c5130649348e69e84109a430e0c1eb46018b2a0f1a2fdc60109aa17ea662c49d0d3e177c64bc4c919161052649c13b01f931e664685a08d1318bc3444ae38d46348a35ac6b5099d22e666a82168f7312bc31382c30c9d1ec631786868f5714ec35186208f5318bc34247a386f20f023d0cd090f370114192479587060f623c6c59305ca19e23c4c0370076107a0a1c14300b211523bfc0cd003d1de62508d2a8eef131463c476b8d2e34fa0d3c503034d1da60cf8c928aef13c42bb4767832a331210ac01b15c506660cc82148ecb072c45c47298326325a10bc199042d08660cc8218836b06540da41b9832a06e20ecc19703b1076e0cb81da83af065c0eb430d85fa0c32187c2fd061d0c4617e83108353064c0d443c389760f0a20ac401082910462008410899312e42644675897a19d20bec4bf02f919de25e86768ce712f433943c989760f221e3c4bb078d0f0625d83c0878b12ec1e241a583260692079c72901e51c56394871488f71ddc23d46d78eee1b5a39dc7770e75001e3cd80068db71e6c36d46c18f361b02378c7ab0de11d163ca87448e071e5438147638f461e82399c7b10e651d063d887408e7b1ee439e471d8f721c72393c7270f191d86393877e8e631c9c39843818ed60e0219ac76b06691b4e3b586d28d871dac361475f8f521e22368c7a90da1133e3bc84ce88f71da423d473d8eca11ea399c76708f510de3b084368daf1d8c21b46b18ebe10da1c0c73d07010cd6399833481e71b5c07940078d62001a0dbc195036d09e625c8d2081f3093c2e680f904f208aa685c4690962342a6a8c135030519e625e867898e31814638441d89661072674c4c319d1332e2368d7a844f06841134ca1832e332a64cc19d194122fe28a88be98ff068464c4ac9898631fa2d2c19f0b4906b60cd81ac86430c04190432786020c9a2e9c4090ba503f620580fc838b06740e241c1833a07020dfc19d037d06f60ce81bc884b1014212441f880a107a211c40508450e36182838c86470c04191432586020c921ecc4c107b10d0e181834283c7067c0f143db89820f6a1ebc4c107ad0f7626083dc87bf13041ef468d89861a32342c4c30d091a2626186888d5f1abc564422d834208b2117c1a1045d08ae0d0822a845306841144c6f834231ba0c3c4c5030d06062628180830713140c1468789861a1a345c4c30d1534561758d508c13182468a4cc9833a33226cec13302a50626262818886730ce422a4d9b866e0fec1b94d9987060eda6cbccff003d061626281849a030bc46804d958cb60ed26c9c12f04e5107620285f1083933a63068ce89b23130419b845499ff131467f4cf1860e15b41da472d8bd233c235bc6b70e5933c620084af058a33c23acc7590f691cd639a87409b1f142c2a54cf18c9e04346784cf399e60d3a6c6cd3d0c39362e06580cf003d32d61b7836d0a0e32d2695c4610d3e34aa6c4c6050c35361e30186910c4a12bc16285e11a57354c32747af8f3e185a3a9c6030d22189422d85df0c361e7c3d887530f5e34aa6c2c3f50b85360e2328d818a82187a6bfc6330c6213b26bec485092e19b239bc7a30e6d1b9e39486e69af704d404281529af3187c3ce87b78f7212f43db86748e271e6c3894d7799ce187a675c629097a0b6c30386748e3f33ac38f4d298c520b6c6944d11898a0cdc1fd8d109aeb181430f4d2788d6349a2a1c4c505e2150a6b9c0b9003d104e20084129ae31e843d187908e8f1d1c3dc879d0c3d35be184834e8d6b001c3b586b49a4f17d46934421880a12cc2104d6d82ca0e1c24c4cd9898633626b5c15302720a326b4c36d1ac3)) (q (ReplayFast.packedGroup 6 0xadc12681e9140a24144f1400583da08c424484c3098a11f417c82f70ef63b0c134827d052a07940f581e90d5619ac4cc8a3b14462a8466a8a5b13c60654290802d0aa613f413181a9154e1bbc37c85c90cde00124ccc4c1098622164428ea90b2a164c4ce49079d3a07b424484870986131423e890705f21dec13e81e503d607a43558a37143e2a644ee8aa50cd6071c4dd80eb151e0edc2dc83951331241e53481ed0916122423e8a750c860ad415b824f049a07ac0f48a010cda2774482c17510e9190e26184c50c863abc4fa49038a5a06fa442c4c3120e240c34c89048c8f01740de4643898613144fa856591460ba44a041ed83da159426084c30b461904354864313d22a9453880db13c605c432385970b262212323c4c10986221c2ca888a8c8719043218ea9098629b2321c6410d263aa22b2c64109861aa42b289e914e2036c54a89e283db191c0f686430c82130c354856514f1191e0f686430982130c3238a430412168c53a464794ba07ac53986471d3e29e2508c5530af1190e0f68a11098a289c16f82e905ca228c32188a0944f130c26288b70982130c0618968942307b44fac4c3098a3adc32188ff11360b9c47549d9877e31ea2b2c4c30ac9190e24584891a05159647b869511fd07b63bd8e9d098a130c17c827d0c821a9c0f68a630aca0bdc10d829504d208c40f581e90c86289c508826319aa27645338a57153a27d266aca5b1542281454ec72919aa06624ecc647153227641058a9582e22152531c1eb144e28440e48a9714c6191c54a4a6d8d4225ea508ca111445286e02b81c0942328443238a1a9467015c0de41ed83da28ca322c5290381190e3228a6d14e2190c5334a33946629c4533864304c229b2519c2610c8b38ec32386451539289e5138a3b0c8e28ca762c04d00dd3b0e26184c505520bda760c45f128d3afe44f80a49d7b06344474ebb918a130c262888f05c2235a75cc2e705b6228a75bc4c3098a23b444d82e111fd3ad64598eb3831a25da753c04f1d4d3ac616c89409d5f0b7416f88b69d5b14b40e04eab840a02340ec41b7809e06da74fc4c30d551dee26184c51d3e0be2002c219000a1dea754c4c3130225fc34a89749d4f14840da4ea5916e25ec751c18d10ed3a7e74f82f6912f130c26288969d43160427645658982130c2b285230b4d3a7e245848904360ae274ec4c51d37233c4478e99831a2142136c52d193109ae136843504d5327e017830d193e029a74bc02718d93a56031805d07b13a4e2ad852d079a1682748c02d18d90f0e19683e9078526562ca83ed078926462e6822a931b26444c683e9132926261f9898893170f9c1f5898a93130fb41fa898893230f941f789908297156c2c5408787ae03841ef405580aa052c0434da38d22368a6dec4b51b79317e22c8c5e9d1f117c1f484c89d1b03d4049801e9d17117c744c4a1099136ee3148dba8ce70fb42c88e870ce610ac21884c91bae0f02743c7bf0f821d343ba83c108521322742c46b0102047c0a94e8388be0fd40964e81807614241b2832491b314f429d88d89cff1e4c3b94e7d896612d41944e7b868a151a73cc50f0a26199a3a1c3ef0e8539de28a82610bf92f365918c6f16252b9657281cd03922b3a572cbcd038e2b92043c037010d07fe0ff81d69ce311841f98e709ceb059c24c4e73802a005c6994e718d4638da123c5e5048d2bf62c785488e2b12cc2f88afd1a11091e6b1810d0eb61c541234b8b84762e2a71ace350c3d006600c812a9cdf3424095403d807a04aa736c4d9064939ae24f84c89cd3127c1f984c881af127c1f784c881ab035c06a801e9cc714d47314e678086011c20f4dff89a6168223ac4750781362e1c4801e99c311a46704041807a010420f43759cb60dd2642cd7f0cd510de3a6843686eb362c09fce5b030e061409f83748ebb34cc34543358c4e193a028c47506f20dec3ae84cf00a20cd23a1c309065a12746ff8c850e861d0439b876f069e18542644e6582c20612731c44108a20dc2730c3fd06dd034619f80d107b1397e05e81869cbb138c2fe4e318c0638c272dc15d0276060a706ce0d0619324e0ae8c929cb3186c6a486529a5312d42c4866a8efb151403986c30ef91c7e694871f19d5395e0ae84989cab1a7c6224e5387ca39461bc83c49b4b04fc6d24e4f9c9a2e0a36bc6d70c3d363622d8d8d082939360b78c3c9c47189c2ba86508a3b147435a4e019c4605f262fc4a5061238023dbc69f09421eda60bc6390d1923a662f8c1704762eda44fc6f30d951ede2f087b6913313742fe48979132225c17482df113d225e44b82e111d1226645282db05ce2262452c2e305ae0b944524e4b808a0ca21cdc4a506f233cc2da839a9c9319e467eccfd0991391e252841486bf0d9c1af84549c8b149c29284549c87127420a4e419a7a105271fc4a5074236b420a458f8a0e163a718c6991c7d09067188e4104823042720c23704762eaa718cbc51c623112096c12d09910bee26284c305f538fe24e8dca9c7b17942528dca9c772a843248aa69c730c242094e378c3638d667384c89c67288c538823314b538c61198c1e9c5f116c2ef84a71b9538b669a8cea8f6f354c6a3412d8f6e1db2094c12d001a04a2715c5df0c3538a622c839a9c4f164c33c458f8a0a199a2abc5570b1e133a712c6250e59) (q (ReplayFast.packedGroup 6 0x129c7694f2396060ed2790c5410c31398618980851cc13c7e1f585c29e3b0c4c2348cbb00fa0db278dcd0b062602141fe8cb486a30d443b84df18926120c68583131be214341d84f19894238de2308e368d77170c35d83c69e2f0f2c22a4ccd883e3334686466f8a7611943b1862108623492173c2e70cdd3c5629e853b11913bb6776845b094a1042789c1370675397672e84988673184419c4f118c1e0bb46f74f0f8a1e0c82786c6051cb12ebe19b83fb00f12dee6098b7b04722eba785c5f30bde13b22a3cce90a8d37f622d8dfc9e130fc46b74f078a7a186272ec63b1cba0adc782c56907193c0e39b834e985330a41cc8b2a880714ec2014cbb860632ea778cd7f1de13c06287850506d5373e36486be8c431d8c39b86211b9e0d3a77fc60f0d093bf631286271281337e0ca804f19bd3bee2ef864e84370ae410d82b69df317c46864ef78be21614336461b92f21ab425585e10aea336430d897a99030fec6404ef58a760fc42e14ef387ce030c71846ed87ce030c0be86ed1c613bc633586690bda31d2777c17b07893bb63a687569ae318646b885bc8bf30de46b3873d085f10bc3d144eb89d617e2775c93905ba23da774c03f1d9137de2688df69dcf071419e852d07bd184e26f84e90c263812531c4df060613941828a629bd713642708548918f116c6e5465388b6194c76986271912231c3cf8dea9bb3011c6ec4ee59cf20c82771c6030c520b846bc4afd99d22bf2770cce90a913b7e12f8edd808606b276dc3690a9d3b6607b822c9daf18443058c749dab06f40df806119b90e8e04d81e286770cec54a439f873e11bc1d14ed388b63502288c51103593b463248c609d9f172c31f461b8c06189430d4ecd8c1e1a2a21dc43b09313a1e1bc83e50b2e3a1c33c4ecb87ca39aa325cc891a81186e325861a83bb077415b4ec98a2a06b2763c62f0cd53b0e260833715293ade230849f0bca322a758c2df02593abe2ef8c8a9d530f944b14e718c4a04b2731c50f1c95322e1f783091916132272ec4c30c76225415b4e3b89a6397271cc78902a538c62ca8e509c5b08b41444e238bc215d4238464b9a92192a709c6050c0624ba488ce130bc2177c4884e13923217944b84e058606101c22a4dd1893e09e26e6c4c3080a12cc317808e9b8f02c405b801e9b3b11ac08c8d9c99ab116c66a4db1867e0ffa6c5c2211aa5358621c844702a5354e09980fc9a4711b40428d6a95f32be462381cd175d29b621e8d60948702145368a4280f30dcc1b68509065101de20084a50e65000603b800100f1186630c842b0c41340e30185910cf234c47284cf3894a116c29d830919ab348c3104cc588b6177c2088621060e398a659c13700fe054a64bc3fb1b6131ee30186290b2237125f4c4a51c7119ce34d8672977711847184b938956388a583c6931ba12b8e2338dea9597117c5714aa588c2325a54ec45919e51eae22f87aa9533119c702498d931226324c5c3ed13151e36303878c827704ec0c04a1385da384a201c4671ae903ce20180f287030bfc1c0464d893a284a2e8c5130c990bae0a08dcc859b0bac16641a78326069a2e7c5cf09c613742d085d10d191076234841c8ceb180c33a43dd87ba0f6c19f8d8a8b8b09e41fa87730f26171254ac4051965048e2ef812308212a3e1f4832d07810f4e24c809707a50d763018d5319c9016602c835d068529de0b084c50c6a12d424c4a7582c20602539c6290ce529b626f84d70a911d5622b84a70bbe1a7c3aa841494d31eec67a8ce494b3296456581cb039a2e4a517c3fd145d299e18084e909ae11ac20f8d09024217e2531c59f07bd297624b866a94b32c1c5f481c71775295e302849f1ce1290e180830308da0dc2155c2ab09311b9e3738176946f130c2038303143f183c50f4a2f86020c0c042846d06d928a640986991035289e276858b1025287e09c845494331f240c887d28b171a8c404455d819a0e241ec414b8296162c2ae86849427115c2644653894e371c20a464d88360c9a238c64d08e2194a504c461198928062338e2d1ae926d60c6887093533a8c45b47658342067c15c4195832a1d924d2c9a9141228640e589a4935328044d481c9136928060e381cd145d086e10d82f893ef09f44fac529037d1d0e232874293d31bdc361806e93cf01cc4eec6c30ded225e44b88ae939b1f744ddc18d0fa5267634f886e93333afc0d44907920a21bc0c78822920b062c0c6884291731aac33448a5915e213c44bc1911061221649c818d10c91e1e4568309114d1dee75888b68cdf0b8448e464384920a2212cc4fb0f0d00c62aa81d8800b00141658e9d0462096412d824904ba00c426282e990aa085e47b818d113500c626284c305ee085c13482e9142629dc4fb8a590a0200c42e480f1117206a2174c4c50c860ba416f88a28c87130c26288b705ba250210bc4c509860bdc10b88a5112e24ba10bca1314ee27dc52c85010062172407881a90dde19bc10b81af1452240c0de876914ea0174521820913cd112e45a82c9831a21d20f6c1911091001626084c30b463a7c483800503da08c424584890892112c226847d08761dec335866903d607e41278263056e190c52e89cd13ee290c52c808b02ea156414d81db0e460b223bdc90703da13042618885120e00140f6848b091229c453c8643056a) (ReplayFast.packedGroup 6 0x13243b8846b0c411c6616c87191d52255c4bd891310de180c71e82d9051a241c7548949029612cc20e84050e3225ec301846d010a255c09c88cf1dc210a435589751d5e14f44b083e70b220de46d48dc518f615b431189391ddf0b3c3354ee1920e3aa44a48139119e052c20e84050e3225ec301846d010a255c4ba853d0c3e1e746b38cfb1d5e25841f3859106f23bbc33c4eaf8982366c72285489d531c642ee818d093e118443b855d10e2180c1f98e349d0f127c74347198e323aa44a44e3d92d6116c0868e3c9d530b64146890710de0b64489895712ea3aa44b585e5084d3aa648388cf0a7a11b409c860f0986101454a8d91065625841f38e619e8223da720cef311ed1c664838719010a38da38cc7190bb90b26230849d0bca0b2238cce41031a127c230871910e1390616c849f1c82398416c89b5031a0fcc483846d1ad603fc4368aa510b53986230890b1192252c4a38d690bca39662648ce71e0d3906483813908d6183c2028e371b2206347204e4d87e63aa2720c49f08c221c443583f309921db46b38ef310a938be5a2816d170537f63148cf69bf3376c4284d798516218216ccd79120e0a2c0c689270296349c4b5845b12ea0b643ce88cf1be314f46ba42d9920e0a2c4938717119e181416c4d8b8266045c0a94d858b2221aa6bcc8710296241c6bb845b10d221bc1f98e6b0ee21d8c2ae890705162184302845b0c3d35de693886c9557041c20a44259a1a10942348aaa9ad30fd41f989429aaf0fa44b14d4f8a1e0ca26a2c0f71a83010c0954c7799d2341463b86648ba301142e84d3d8a763612695c41f1a56343267bc6031af133ce25a80bb0b123ca236ec6dd03512ebe08b8d8a819b2ebc0668c82808311b408f8040998b04e430782ed160237bc2618635080a12cc2358a3708aa32b42958343079e1262580c1a1033a0a223b5ce7f0b851ba608586b4844b17b4112464b8342067c158447784fa1a1a238c5f51a9d0b2629e8e410c31052e0a582c912f1052e25f814b08ee10042ef845b120e1ba458089750ed6249c098860508e20fe41fe896112920cb429d8df888e3116c2ef84a70c96252429d84708c97116c2ef84a7010a11b4325476b920e2c044ba86ad0dd211dc25f876b0516244a3b5c45b021a1cb43b5862712f6336449c44278516233c21389129603063437449058516241a325c6b10a6a185c329879f01fe192a374c90708ee177c253886f10e21ba443382790f571dc43b187aa8dd3177c04289050dd22182482c46d08b6177c253813902a6214407f8f071a7a3502238c6171bfa1e7c1838c8919ea3cfc6a0816f08e111de483847711b325ac275c18d10d911de0a584bf096213ac48284af198a2c0423288d9031a244c49389750bc20b1409886051b1214ec72c879f0ada33d432780bb08ee1b5c1968f2912c12366356846b0242153c686818d12ea23645c1825d1c99331648284af029613ac356828b0a9e2c04232818d122625d446c85e1058a30f41ae82d319b225ea482c14b09d621bc4388461094224143b88763198a21843028acb10cd13ae1fe84ea998b0a2c42d88510bc23c1a482c4c904f20f8443384eb99c2047c0908d0b1cc2241428384ea960306344a4490588d612c42028ce1062602146f8811906da112465d808f070e3cb2329ca6d1e4a0db230dc5090a911576438853d10a1109e6b18d3d1e0d052e79e814b084e210c437895712d612bc4ba85750aba249c302845b0bbe12bc72c816f1c5d15762ef897519e6252423680850aea116c09c8153051603fc489861b0ca5109e2ee8f3d0296109c0c684a108c221b42ae8871010a11b41f984c914121dbc3b880ff19121d8c66281528dd318146b445dd831a21a22aec4a108c221b47578866884f2414411414b8296109c437895712260b142f089751c461ecc3b1847b9e0e233a213c14b08c20634250886910b61784356887107e613243b6876f0ee233ec67a87631a8a383c6c4886510ee3364430431b9b3a007a0a5cb01120a063414588cf124e18140a583198f3a1c5c16cc5dd11ed06c61f3896082972c044828121031a255c4ba828b119e249c0d889391b1614f42ba8805101211ac25781570d5a12fc6ed8d750c32252421385d5010a32cc68684231bce29b424183190636007c0a5897b0c4a33dc3dd873306f225841fd855c8297052c7708c60836304c429e8807100612bc0ab84bf0586189c16c81b11726376c6ba87ad0f6a252421386e908f605f41bb8379017a325c4b04b019e7a21bc411886910e21184250828b0e330fcc4288861099214f43028d768bbb04c41718d568363189c09882c302ae181416c8719042612bc3ce879f0dd21c5c38e8cf502fa09cc15187b90ca206bc0d88555011a07642ee8b009e83030c2ca86ba9e7f15b405d83b49e7b063c0c5886e9e77119c30286d68f2b0fe43ca42dd85ba23fa79cc18d10b53cde29d854111a13cd64328f33832220e274cc5411d3138de0c688669ad311b425084611c5e048c71b80ff060e0f846b44f3187de251a797cb030771180619686009e5b0ff418983b28f17017c3c54ddb88ca376a6c5c1631b1537766ee83b29e570eac6f24cf199e211c2794c38307f20eda793c4f703513c961838cd49c57116c7154eed86123bb46ef404186361e240208e670091377e1f18dde9da7)))) (q (q (ReplayFast.packedGroup 6 0xe441a4830c9d07153c28380f9049e17342a48e4508d217f2730c35f0a9d397622082830385187e30f8e150d461a5c4bd4e43811607162aa81da8387070c0e2806108a9323e1b28c8e9a7f34fc17c4e418d3e3c6271ec5ad14210d9e1b3854e9c73023465080c90da61c3271ac141196638c624b818880ff11b465d801f00fe0db2717c76d19f636ea70dc137019e06026d7c08508da12c41898ce107fa01041b68119197602cc6d7410f81e2043a70cce191c362da411a8b9e9c3708fc1198b729c332eac5bc8239182131be57a834b185d095e12b8c6e9c2b260434c89748c3f187c4bb48df91be233a681c009002604ac23948e587ce340a373c6e70eb5238607a816691bf237c351869f11c1237e46f86a111c91ede30287b69c1f118471a4095812a078a704c0390a1606b26fdc43304e537e6235811f1c7137a62e6822884cf099c76e4dd3809a372e01180729b8b13c428f834d0b6e15126d4c2ef02c2360631d84c31cb935de1e98e189aab11ac6aa43c59ace33ec1e24d5784c23b226a6c0890151351e66e8e029a6312ec24f8de899f312cc3178664824b03d409245ff880a10242ff4cb38c1e1a321e2c3c7078a10c423c456799b2183c0f185670d090f2633c8d31079131f631d86848a9b141c6fb854c97d3156410381d6978f216c489818d11392b2e0068009045613740e24a8984fa06f2539c34b06191ede23087b6945f25cc34d896c8bb713fc2ed8e14936b25042c8893a920b0f9c718422388ae390a0b1c163044515a622c8be888e711b4659413b82ba04ea1d1c56907450146239805091271a44707439b87d60e6a3d5c4b31c111dfe34d8e828aaf0bfc2ab47478c9633e238cc69b14e51bae1c2856a8daf14fc2e246518c4a1942358c9830d4225f230fc9850bcf1a6c4be45d98bb2261c35089808bb31a6c34a897e89d71764275894a8bb30fd430f44cf8bb2179c267466f8942351a1e1c0bd0785194e1c3809c8b7b101c70d457d8a56168225fc53b0b79088e1118d5286ab0fe41a8c38307b50c662c4866c82fb13046a6414b87060fdc6f640cd8296241c0be80cd063212fc0338351122602ec0a688cf0a8221bc1aa896b06af17943374355919e15044028809068a12d42358d0f083e17542f685f1060e1b5c195832d12c20fe46908e0b0d56153c717435186a20c6406689b507ea3ce40c6865310a10d4618c828d120e12fc0a6814b120e05f406684bf08d610140338465096a343c20f85d506020c1c1a886b11e6e186436b87a506561ce41ab83e107ea13ac1db880b098215f41aa46b1817605f21a8c30708ca0e0c35886d70a82214446584a307d20d4474746d788ca186444983528d630e141c1848706021014195832d0ff60d52337cd6319121e7c30c44bf863212fc48986b112d617944ba88cf0cde3c1a358c90708d60c646b5811f097e05f440288091b3a02ec358896107f20e0c07680d10efd1ac625f8975019a14ec19683eb1cc119be3cf8c891ac621ba25fc319097e0a32275c3f51aad12fe0c6817d097e0fe41f084eb0199194e43685e50c9a339c79044eb9e6e21c4435832d1e82215225fc907019a0c640be814b031a3cdc09c84bf10e2216c43683f50bca1eac32644bf868a153c05d840508d6214443883f51512330c2c48f23084f2bfc5d981c717c50d5609c846b063a11543058c7c863324141aa892712ea233c066860508ca0c621aac18d120a052c4838d27019a21b4438849d04f21dc43b18da885b337ec20a40cd920e05f41aa82d9010a0ff40668427097e244c493896b0bca116c6c4879f1912358c27544bf884e03340be82d907fa241c0428355031a13aa213c0cd06aa241c25f891312ea25ac2f2842710dd12fe48382d9010a11b409c815301fe03341aa818d10b621c443682c910a103361aa80cd12ea25ac22d89070516249c30288cf06330c646f840cd831a241c16c808508da0a2c0a5817d07fa0d5425f8d7710e22184437849d0262033407f860508b6100443888510aba37c436b879f065632246e940cd88b61f3c437808508da0a2c4308d8b07fa28bc6598a6d10a20db46f883170f4e007c3ba80cd0c9a0fb4435461f87da2512275c46d097e216c430886d10de1794098860508b612746e586b101fe14d43294355920e11ac0be8f1b05b338dc4a4417d89d61c640be82d9122621bc4b585e51ac632243cf8f21119d05f60be814b120e349c146417d89d6255c0a589070e3213ac0be83450a9e119409c846b096610144048805119e25ec35589750a820fc43a38ee3152e258449c82cf0c6a19a433585ed1dae31d40f0c33d08a905f60a584b3120e04e42358719068a119474284eb080a130c317860f146e201443784551e6e055c19589750a9e0fc4337874b1c82258419f833d198a05f43d2873906aa0d3c03383071b3a342400f85ed0be20e2463a84ed1c1607842b5417d87e2233c235866f0f221bac4028465080a3c846c085d5086a343408c801f0712126404c8ef511ee3bac0e0817d041608245e344eb8bba371430f87191d6e13aa30fc5dd08c2127c38c83ef0992187c3b8818d0ec621843028acb10e1371616c8f389b5337e4430461f8bba127c4838719029636a4751860307de118426487710ec63a6430f4da9896611ac09c84050986183c22a832b1e6e177423083ef093e) (q (ReplayFast.packedGroup 6 0x140663681a50a0213dc1188a4f1c52292270bc5231c2d38e636686c3014a01bc0c5888e8c3726ac2218439039a071c5248a250a9e14a430d836c9c4710147114e29881210146db4e178812101c2828e1689ff156c2d04001939213fc4f2800101c6291a711c34506960d345228f2b148d1436330850c86471234202847f1bba0c8a21dc439087517fe1cc8a7a8a1b14342ff4e1189a2134c2cf4d37872a29fa629cbf118ca072c5874c4b88b234da59ecb3d166e312c1ca8c5287a3130422183d109312cf659e8c5b07262d1a59ec39107322cf2706c2f31dfe0bda6ebc2ad147136de28385fc8dfb009c0d289dd00e9075e2ac820303ad0ab62ac82031d4e1bf40ec42ab855a0aaa2a9c053041602242a94cfd82c23842645c4a108c233f431e4c7b88a63972555c2091c712666016899885931a8c1644123894e048a1cdc32d07351ff601a87fc89ff008c762403389fe00ca53bc45d155529ce27d8e988cdf1a7c3374a6389fa32f2514c49f19150c462818310854b09d4152472988ba29ca348c23f0e5118f63488db6844b18f41124a1994c6135a4ddc0391aad0bfe04d8f0480a30bfc028462188ca188216cc45b05b117e625d85f8920f1a5c63d412388b6048a1cdc45907351eae23587aa91cb1a5c47248a58d3a388a400c4a51c5108963058224862300d418842fb8b8639fc32641c385f6070a395c1351d0a0dd20edc55501161cac397873107761e1436781db0af60b0c05647fd8a0638340d3405780ae3ab23fccc611782073458547e5854e227c78c42a7805a0e54054425184a20a9c07d8c7e8fbb08e411e8bc48c2713f474b458b8da21b1a274c8b5115a177c45944e5920e229226bc4d71376202226bc8090fba162c3f884c51bae135c50c813508d633bc30944d78ffa204c5148dd70ff2206c27484d70bee1a9c27284df1002205c2ef85a70fca165c63547f99bae28a440984610ffa0c142038a770ff21f4c400881b1d96180c3b78c891ac61fa416687ed1d0e1f926ebcdd71eff31cc22986ad1b7d375e182840714ee1fe41778e6514521ff440984611d961db46b383e5017a39442c68dd71a2528a62c5868f0fe228a47becdbf1baf114c639442b87ca127c21584310992375c3d14f7b817a3bd21e2c0bd078919ce24f83790c4a19ca758c60308c218a434c8eb091bb177c63548db91b62372327c5df0c9d3de62368a1e9e770ee407483b09c6b04bc79d4a43880e0c0c2358a1e8fc311ac259841e8b1720243fe858b14863de43f04a4387d2290a3f0c8131036180c3148a2908c204b416f87e48b17204c23087e10ffa20342c583ed1c6a3de426487710ec637c43f684e509be16847a34e35902620342c58e3494871fd45218a189c6b03343ee47af85e238d2327c64f19ea1eba7bcc4a30fa53dde1788141030d38c61788543028238c2645c45719153dd61618b929ee7125c33245bd8c6a13140b085bc9eaf11ac7ab4f71891e122422a4a5d890a29727b7c9690b2a23fa471c4950305237647186a311b91c9e393870e8b33183c35545538aa61662000c34d00013c3625d83790e7a3c326dcc6911b46177c6dc4f6d8bd2088a7b5c6051ecf14f47b34f6981a6344424a81849ecf0fb47074f6582e205bc5894f6381a6168a7b0c4b502f93b861f685911dc13d7e677828c9d0f0b947434f5d830212546884f5b8a7633da63bc62f18ed17be0868f5a843f17bc10f4f5b8952180c4634f598796168a7abc12108453c3639f83a09e0704d417a81829caf116c2ef8f0c997f32fc74b4d4785e23b32652cca51a8d1d2e2058e5684af173412b46158e96185478144f5805213d27aac3fd076d3d4e13e89029ea301141914e078752381a306c1bf120618343d447218e421c6c13546e18dc205227a7c66b04ba1992152c2a5049208a27a6c3610a951b56360806e8b3316b429083bf0192166439386d49e9711ac6844f49829a0a4a089c03b1c0d00ce207803301e2172411e81129e8f0bac24b8dc09dc33b843264f458c0e11e27a1c60308f13cb638d8d64843f18c410f44799d1e165c3b68d6719f611e45474f1d896a162476e4aab820e104a539c4a91555046e259849881eb29cc24a848507fa33847968daf01ea04940598f1d023529ce24a848507fa0c5c05c83b28e0f145415882550e0d099e28a826691b71a5c34c88da89eb13d45394c9b82c218ec17782b68997326c1dd8c9109961d9a7a0cbf717aa08045aa4b919e822e440e584269e83068c0e684269e7f12c418983b09e7b310c5fd820317b11ac6358869f0d4625fa463c5e5118d3ce6204822c9e4b04d40c04f238696327a50fc4c3143d3b4e1cc8c9e933313f44cc49119222260c4b785e9122d15f622a8c8d0af91ee6292835b86b6153a048c7b9012230c42d48c328f7330d461d85b7187d1d662ef87b90eb23b4a78dc15f03013b467688c64944f148c2ad8a2695fb18bc57e41dd803e32b40ee41b7804e06dc65f8c6c99873b541418cc29e3313f47484ef5826a29d2777c03702553bae6768b929cd7321c73542a18c4e0b0c0ac82a09dc7018c0e04ee1878a1db276ec6351ddd1e263c48d2a9ae702d46b94dfd85be37f2698c3e51cd634c43b64eaf9966183c1368288995332a43b34eab8cfe168a754c38b0ad6125c04e45d98bb225d44bd869312f13a8e2aa8eaa9d33) (ReplayFast.packedGroup 6 0x2a4c3a7c34d0e9d265e02781c700e631b41a284ef064124360e284fd14c60a5466781a8920300042028dd903fa225e04584051bb2353c7878e630a02003c010834502a6332470b80a90d961b1c36083bb103a207c4dc8a1d104f013c0e38072903f156410181d8903b269c4f6814702da209a3f4c9b1142a2a341568a2a872f131c4cb434b81be038c22a87e9136229ec06d848d08fe0ecc1b6839712860d2c54380df01c60db42a742ad8116071c15647b7832201ba1cbc0df01c611543f489b114f61edc1b684051ee200dc40f8397129207ac000840506960c24543881d1992385c5158a8d040624021cbc3970732037c07189b10812101444b834b06121714543868f145e14143ff8a270d09225e45e87f3112d22f671b88a6912f037c07189b101a623bc4a28595151a13fc70b81f30a5a2e44464481f92da0c244a547e988aa1edc06d80e3091a11fc1d980df06da1d3c44b89af069a29f43f4803707de0f8c1f8899b103e385c1eb47e981b6038c246847f07661fa44ac489781c6036c246847f07660e4c4ac80db01c6123423f83b30fd30fd44ab47b781b6038c246847f0766037c1b689d3133e27441a4874f928625241f9894a8e4312d41db46838046337a31cc63911ed1a06258817c8cfb142c2a4463991f21a8c47d455d8d42157214fcc2718220a7c5fd463787f20f5a311c89f015115761f98e6b17250ace2a78c3c851f225c5684095812a157424b82b304d20a3a159c4e505d620dc0c88926843b002c10e41c38272329414440958c46120c317863713ca047c08c863b1db211ac53387e905a615741598721012a3ad40e189c9115d070e2f0818d0d3e19bc3d98763111e3c1c4584095858618e431d84970926123c24184c3026a0bac6a881810cfa1a0c340874f0386025402f88bd0f6e20446cb47b78d3e1edc79e88ea917b249c47b8211181a24345e546238fd218bc31d82d30aba0acc39082c30c6e125c31189110bf627bc1758d51045219f46078c45117a084434f892693df3ad44f788ad115e04343aa49ef831a2726066869d12e926ae0c688b28fd318bc48b87e9122217ec317863b05a6157415987210586125c5e389131aa21a7c50547e98fce1fa431b862f092e120c4f28119023e2f1c4cec1351c36365a45ec917042224aa390c63b0aba24e431d818d13de228a2aec55d092e0acc31d886510b621cc347886f0f6e218417580cd109d157642d82b310e6178431d886505821c84411862f05a618dc241855d1db227944e4455d8c5e0acc31d82d30e42208c42d88650582288443985e10fa61f3c31b8639091e130c45e821110c204e42ae89ab1c8a13b4283899d1889288642d88730bc211ac4e4c86f0bf639524d5c85b10e6219416082d3133a30f22aec55d10e522f642d887310ca0b04169899d18211c864378145056618ec24b887310ca216c3db886105d61392159c62f10ea22f45208135092e26ac510862f0c7624fc15f82d31482289431b86390c46351c114892d042230344e482d505661c8447e49c99482272445e4a418c5e25e43178a3f831a22d251ec5090a0e342245eca3d032228fc51e862f031622f251fc49705d60a3a51ec62f1091289651286830c5e125c4248a3d1aa222d251ec62f147306344bc4a25832218bc4bc4a218c5e24620e1ccdd0385282e33e8c4493df125c175828c8e4324343904897912e2f524f3cd3b02a527962358ccc9393125c6a849ab8cfa060a486c20b04062d4c04a8bf2912f07345c6461b88163ce22ffc9eb038e27b201bc0370bfe2a2a2fbca391442071c4df457784d20a422a2c9fd1536103c53f451b805a00ac4f54501880a110c21c8d4f1e1e00ec1b94037872634da019cadf015100060008a0b03de12442478409081600cc125822d045609d415b40338002282c0f98a4b03de28fc0f889c9091a101423f8a3d006e097c13089ef149e05d43248033148a3764203cf550dbd00de0008a0b03de28fc51e803703e6292c0f889c9091a11fc5818a4507720e6448640378002282c11a823713de099c5274001880e27bc01b8000880f12442238501030200042468407081603944e4809d02da13943e78d3a8a03037c00044f3851617f201bc4050816053401b8126800326ac28d89e5009a009c000834509e6279c28044f389e6186a000c54f0001146e2798a47000226ac0138cc9144a071c02785010dee1b0c06d806f00e6051c1a2834913de2914022832289e7038c4d589e5009a00040138491088e03a44e48181011213cc0e38a250a5227d44fb81c104ee290451e817b0a3615140d484ef0a063d345224545846208ec7148a4e8a37022420286ef0dee1b4436680c7015202941de838f112e0ffc1458d0289e726ac01385011c721bda000ca491356009c0e685010df21d8437b86c30d9a13dc2a28a4709e629340008073009a013c4f2826d144900064d58e23139200041c780a901122942000c9ab069629147118345080a3d444f78147000113ce4d5802709ee073428086f70d861be43b08545148e1ae428d8df50bee292c2bb85a90c821ab42794df58a8a291c039804d14a3038c4f24545869a01cc026804f13ca289464c826d0a3229342d885448bef10141a2834b148a0ea478744f394a2123c204840508fe151427983450696293c52285131bea17dc2fe83a91e9d))) (q (ReplayFast.packedGroup 6 0x1ab2101c20312e61a5c4b5882908c239a43b68cfb031a23d445688971b76249467789368407080c416896b104a17e44cb474d85de39922fcc1351052118473487710ec61db46b3862f0bf2233449245f985e237040c3858d017a034c729895e896f0f9c7ba85950bf1080e4b8874d12d61ab441484611cd20e3c3b6876f096e33ec67a8f75126e265c10189730c7a164c47a44758976181429d83eb1a4a0cb43ce8e351ace11d22fcc5f90f5920b6416896a8e9b25bc4b6869d12e11cce29e87d4885f1eec3df87330e9a10ba46dc6071d0d0ad62498495056920be24084930cd120a64368719905e2554416899711b61c64414899f85d6125c3568542905325c4414896d12e6267c47a8593191625ba38cc719134304d4178858905d6061c24a80bb01c61c8238cc96d145e25cc38c876d19f636ec47a4719894609e438c894691b7265c4aa896d104a2494251896f08c2236c4cfc3f507da251c68f895e91b7132446d87708e33162405d8cf307fa1c844af83770e31266e24184930765265e0c688ac921b139c00f482f905e21b2480c3ed01c63172417c82f126d225e34d878c905f20bc0c6889719de22b244bc92511ea22b44b6896f104a225c230878d0f7a236e3b188cd9be2233244bcce312e50f7e1ef84d6909b1a3c66c861e905f21b4416c191108120a64b886a112d920964b686a312dd080e31d8161098a0bbc6df820315910f4e04283d29043242448c82c310b5207657a8bab039a30f23f4c48505711f563028e0e8f1311ac0a687888efb013c28f877c8f9718d415c43d786060c141eb84d6894b12946254631896618c42f686688237101408d47c389ba184471647998026002409546e7821a12a43738d628e9f0fc4184839e8dfb1a6c73446fb88c2132200cc00b003111f623e84890cc91bc67a3826d030d160646d88d2816b12c4262815f016a0e1c28084990b12160476746b789ba1e6233ac62514d219d218cc4b506311a4624a848503e23cba311c551188d17de1fe851b8b120ed2286cceb05863baa280c4b11be50f4e2368d9a86970fec2d040b9892a121405c83f901a60ecc01d80ec864313ec03886b70af5080e2228d76834b0f4c0c4418f89663be2093c2ef19f901e612a8ec880eb16a4508407189f600bc186404588aa1234202847f01c6036c1a58071008a27146ec81f3076d011606d80df133e038c2468405081611fc0c78045064601e41a28373076e07dc66489cb138e049c02781c71386051c11f86fc808b036c06f899f01c6003c02289c3028e080c0d289d70642332403a81c7138d0c864cf89d306e627542db834d109901d60138405199214244e38321009e0d1403a86bf0de2184a0d2c1a50a01080e06d80df133e01144e1814708fe003c07189d3091a0edc18b81a513aa0d3441d41a583d600040138cc91c2e271c4ed804f038e080c03786fb1d4d063e06d80df133e009c071814502a60114191834506e633244e3804f038e01d435f86f1080a102c0d28231025501c61a5845508fe038c06d80df091a3dc403883b703d6143c000808b03e6063c022832306e633242c486ad0a923304674861f137e17dc6eb8aa2831f038c06f80db091a11fc1db81f302a611fc06d80e3091a0edc0f5800101160e3c06f851b031e33241b9850d0d2227ac31189fa8d23146c045874f0d22188e31185fe8d23285434881470fd11d3e543814702da20b441783f5104917fe27b81cd18d9143628d808b134626844d980a90d961bcc7938231047e09144d6850d1379063e28d847f01b6038c24683b703d60004045838f01be17fc4d189a1134e05b405486cb0d8e1bcc1dd881f1372063c4d984f7039231b20c7ce170a461f543e184ff031e034c3e545ff88fe036c071848d076e07ac00080df0e9e17fc19183730a4613fc36ac0d309c917fe28d81eb0002022c1c7800f062e385c40e804f0daa146c04589f90bfe27ec1a680a91b9e372a36ac14702da20b44178825014e0fd43658b910da920764f68a2b145a051c0b687e9869a20923a7c38f1a421fa451a89ed112e051c3a747e9809e146c04580a90d961b1c36083bb103e28744ff81c7028e01ba038c34b08aa038c06d80df00f2003c010804502a601c42028dd901be038c4108001011620742808cc91c2e1fa444b80a510521b2c36386f30d820eec48081471372207c4d34901880a37644d089eb132e27b244bc69102da26844ff82ad13d920a641683f3105d207606f80e31039208606f80e303d6207640e8821028e05b4411482193fa0e544fc481d93620e544db474f905e20842ca882880e311541a580db01c6037c03c80450042225c03886cb015e05b40b881e713e51a460b689ea80e3225c0f580db01c6037c03c804502a600842028dd90de61b043488071064213442848c99103a265c3a74071880a37641a2837319922074027899700e11a464d189b713421a440f389ac912f036c07180df00f20084000808b01521b1c1dd889680f3101403c8322912f038c06f8001112e036c480808b080a37644cd89a3136e00b405486cb0d9e1bcc35c890c9337037c2028dd90002038c06d8901112e022c01180a90d961b3c37986c10d72266c3a78cc90a12281c1908e4b009e0d14038c9eb028e01c23a7ca1506e61d3c50b499b81c6037c202890d1516265c5188cc906e6) (q (ReplayFast.packedGroup 6 0x3284384870f0de6327435c81a91c7a298c1188c370c820eac6178311061a17a41a2854d1889044e1b48a88818f008c0448dd31b9e029a052c0c703e60d8461b8113068a2eac063811503f22cc40168a7f03d602945fd86cb0d8e1bcc3af86d9185e3a0461e84f71d2207245ec805718862764287c0df16b1044e063811503f22cc4437811310f20fd443f436181d6045606381f315ea031c5d58115186e0d845988a7f0da230f42c583450a1e30bc36cc50315191b4657a83611662031c53f81471755162e2828d1d03d62f645fd82ad1a0e310a1b0c1f9018d045657a8bab004e031c0748b31022a143c61785031525045606380e9166229fc57a8bab004e038c5ac804d022a30f40a3c0271535045606380e316b20ffc1de80e9166229fc2828d1d03d62f645fd82010192162c05240c79882289459880c7186e0e5443440c781d628945988c4115ea008c06380e316b202241b08c3d150e30bc28b8dd916063b7c206823116f2264c0a386cb0db604521b0ca251662038c5ac80891882153c1a28361185e13ec76940c7944a2cc457a802318822eac36c83ff01c60ef45ac804d0112264c36586c70de61b4478c80c7103a071c0bd8bd913ee309a36cca25166231041a286d9151630ba512cc4101d2039461b81f10ec1287614284548ffb16dc61b476197562bd43fe8c2f0ec220740e38509194e2f623b0caf5004e184c37b86f90d861d8450e84d10a1230f41a68a2500e62f6402581c0943b2bd46e4834500e60134413c0db16b11ff65d584fd15ea009c1a48391143a1ff4397881d038e1bdc5ec81a90a5227d4120c277195e0902287caf50a1e0d145988a7f1756008c05286cb0d8e1bcc36083bb0bfe30f45648b591992209c5ec4ac983d62fec65086ff188500ae045855516f215e40158c948db32eac57a80230db230dc1b08c3d0bfe1bdc366899301c62d6236ccbab09fa2bd401183950db202bc62186cb0de631b440e8aa38a121bfa549ca7f152630f454dcebf0bfd2a4e53f80a50d961bcc74b81c7151f33445ec4a8d8726327a545cbab15ea00bc1cc80710ffa1cc440e81c70d9e2f644c98cc916b12a262918d8e8db302bc36c8e3c950f13c41cc8f2294ff022c53dc1eb17f5044e1ca83931882044c6174a778a7e0aca539c2ad17b129a657a8bab103a071c2828d1d17b1264e04480a4931f249c47b81af119d262e4ab896b06122522445c86510aa0b5c43048579b0a215a443c98b131e0fc44c948579116215c2ca888694cf015c5ec4a5190aa219416f8876949f21cc2ef886c895712ac3284a4d91622604170893a8e230e8c388464f8c0618943274a4b927a033445147878f0e22a2286c8b10a1a22a2375c937127a177c49f40f788f622ba01ec0f7007919d64a5830912b101fe03f847b819a25da03fc07f028a0a4a05ac0b50b26164447940b592c6165c47c407f908619d448988af12f625dc3018a4b12263d7c259846b080a25ec49c871f124e18a40ac89770c0604d42628809100a23dc16f8e210f761ef469c87630546074c4ba86ab1a4a252420e83391afe01fc4ab842f12c23b0c76b86650baa11ea03fc41d1afe12cc02084050b12268c67083130bda046405a84ed00fe1bac1fb85a2949712a44b54a47879e1152396c6270e5919d65238a4912f223dc489897b12720b7c33a8976949333bc4574a4792f223dc489892712f612bc1728da10f7633d467285e112ed19d62f084af0ce9069626281a48c870504178860f0c8529163018e271a6a37c2520c9dd0bfd286626b80d314310c6e742831a947b098c6654a358492324a518c405067636c422a4a2f89623552463ca3d0a91185677686151bbd09ae0d7826a895312a408688c6945736cc1a743dd870607846de41b7838e06da1ebc3d707b91d9631a87649133134444c407589e201d22fbc0bb0bed1f9604487e493b316c44ec4a27888e31ea512c1cb1b890aee31d82ba8bff009c2ff4071873201c2510c4a914ed28760148a7280bb017454445db85fa176a50ac4a71cad0a9e04482a693b308244ec4a1180ce2e42505cb7502da2cb2503c25d1aa927fe65d837284cb33841328d0a86a714ec232835282c704640b149f9868600440b349ef8b2a29624f3cc930609093e23581211aaa0c141278c9283c3130430881e087bf13b42f8831d1e950c1609a8cff13cd0c0e181830507bd0a26661828888e30b4463a847093db034c64047a18ad61bac24087a11a1927962ca8f1e93b7335c646490d826a33fc26281610c6a271470d8499121a0e3245cc485092e22e24eac56d14b9274e1f78d6e939312440c449c798622e8c0e48bd2938b034c77a458388aa337477143b18a0a347218fc4b50b060c7c1d849bf85a234a22c3c5871d4109360a082f10c1e093414449bd8a4637fc37f49b7936e344a2fcc68b0bf21a322bfc7a90afe34ca4dccdbf136f0bbc2298db485770bbc0b082ba8ecb29743b249b1802604cc70144e389ba138a4d7c491030126b65ea85b517ad269e24281808aaf03ac1da43818702155a271c4e30b41268e2c48d5e932f034c1aa479581a61e524b6c53f0b85233606981868efb0d343be482d8b2a2a3a414c4851aa1080e101896c885f0de41f384ad0b2612f40ac8dbb0c5210ba101c20312dd20960d78d651be11eb6178818680cb033c03245f98c5e) (ReplayFast.packedGroup 6 0x154e58185f51bb10fde1cb8d28814f029c1884397890617aa08ac4831b85029e05381930c3e16bc317866b096612d46ec839301d6038c31c81e50aa6256408a88d0872713d41c98958814f0e5c46f85af0af2029a1cbc1930c3e16bc317866b096612d42f4828f01d60fdc27a8397138d143e2428de287ef0e4c1fb8e791c390fde1fb8d590a1e071c5d38395162d143e57883951551064e0f4850f17b22fec06d8b590402039457a8193038e2302287c0e501d207c428785af09ea2342287c50f00ea0fda2f4c8d1119e1a8c46945af8c3e2bf4188c311014d162e1a2854e8af30a3c07584f48ab314b448181c1002233642d245538aa626b22a6c54d187216ac61d45539e8216d45fc820116ad15362d785b5187d0a1614285828a1f0fdc2dc850e87ef0fdc576450f974e2f5c0e38af089eb13d461985b5186113d62dc85bb18710fde5d181c717a50eb61fb8c3b16aa083461143ab98622e8c0e68aec86c330ec5fb820916a904561d6811506c22f5a1c9c3ab18660e4c5974115875a04540e58c3907322cb21fbc3f7039a2bcc55a820d15d10fde5d48b4d041a2e821d7c769037a06fc0ef8c7d09a239ca147c28f075e07240e58ac487632b74579820915690ebe5d28aef038e2f521d6cc2b15d6072c5e841d983b2130c766868b087e3b521c9c39318590eae614839507222ca21b0c39916350c4635889770d3a25e2186cc21184a0e6459342419b4a0622057c66704c22c0c25a86670cd63ba46e140ab896a321201fc03f008e0ee2001c0ab000602ba0ecc445091e1a120d3c267034d06d657e861e834f098473b87e1052504565548af107322baa089c50b194d040e43788750d2a21da053c6b112e902965358a5f081e27ca03ac4c712e900c61a28324805700ac0f98031005602945d58075014e2bd402b8bd90392330461e40a79756156c03381c7103a29a45ec85231992320c2d04075975600ac01880a5071e01d457a80a717f607e4598802d036a1b2c3798c6d034e13dc6178c3d06ca341a03acbab006200ac052838f00ea2f640278113186e029c5fd8115166206d408186cb187a1b0428285231cf6372a08ac04f004e0e3c1d78c2f0a060d2418687310d8a01ca089cbab005602941c783a9075a30bc5988503014e2fec0da889f1d2d029e0f5802a80eb019c018802b014a14b427f838300ea3a540e04075805600c429684ff014a0eb474983f716622d641d88114805700c4052838f188201d461e84f102262cc40ec80a7186e0ed42db851703ca3b7c0158bfa814f029c0758af4814f029c0ec80a50062310403a8c3d02262cc41c7802303962f6413681e51ea62d645fd8c2719722b7c75140a783b200c46208075187a029c57a805717b2147c0f28bfb0aaa32a428740c78aaa32a2053c0a50062310403a8c3d02262cc42788023018e2f640538c370b6e1df2053c075187a031c5ec851f014a00c462081131662008c0ec838f01c62d6404480a70d961acc64881e517f5031e0528031188201d461e81131662008c0ec84f1071e09b40f28b5917f6264c2aa80c70d9e1ae42bc853b11a5076603a8c3d00622eac0ec881d0392299a0ecc0a50062310403a8c3d0226090459841138226064e0f88baa822707a45fd855502262bd402b8bd90392015c5ec851f03d22fec2aa8ca9104d044e278838f0bfe1bdc37c872f0d7213d42bc8c2f0b6e0eac61b407580ea00c4056c5230cf901d6018807517b2064c0fe807517b2044c5d581c715ea02940188193166200b4291838f139e037c5ac8c8300a602242a580ad0a121b2c0ec8c2e82270294018807517b2064c598852306222eac6c781e517f60d8457a811306ca0ed21b0c0a5071e013c01183610d9632e21b0c3450d82372a188c0a5006201d45ec819316623104120c38f005a090478c4193988207c45d58193038e039457a41d9806a03ba0c9c1f1175607a45fd852301b62d6426586ef0c26069c57a8c8f185d01d60188523014a29bc5388903038201842a484d31c22168430783831d2a0d9c2c14031806207cc03a4115987a02941c78af5103a031c1a68c6f075230da081c0a5071e17fc37b86cd0e5e06d427a8c2f075e2cc203ac075175503be64e86f303260bf42818311000e06a420680ef020608c47778b7880eb00c462180a5071e07e40f58b3117f629fc2ac81b50d961b1c37983bb03b2328479e8b59199230f42ff80df15e900c66218c41014a0e3c0188c3d00ea1e041dd811506c22bd40f28bfb1942143a1b0c115188602941c780750f0a1b34052838f03ca2fec0f88b310116008c0564115988602941c780750f0a1b343c083bb175604545fd8ca116b206d406d8b30836b00b465c4115814a0e3c03a87830de61e143668bab0bfe2bd4052838f03d22cc401680ad0112143a018cc41188602941c7811503e22cc40188af503ca2fec045836117b2207c38686cd015500c60f88b31188602941c7802303ca2fec04580ad0d8e0eec650803116b2332479e41159886310408a8af501ca2cc41b08bd901be2d642a981b486c314a450d41b59db630da08acbab09fa04545988361036a2f621b0c027014a0e3c0e38e9704831bdc36680ae836b2eac664852916b227d404482411331045627e8c43014a07a45fd811517b23cf402781c70a4232fc0da4115804e13f41c78cc916b2))))) (q (q (q (ReplayFast.packedGroup 6 0x92616582491e660b2c3f887ef057a0a2c12e891d0dd624dc091c6050d3e12842308d89142a048c720879f07c20e446448cf5126602ec1b3425d88d6048451a830484930644124857700e620da124c6270d3e128415e825d04920a2c49287551df603fc3da8ccb0eea247c13c8928849311ac090828b04921fb43f589e684bb1a7c15e8605075604d42358121140e054c258824904ba324c7ab8301007633fc6658e6d1a750eae10682028753083443643938baa28bc274436788b6177c678841086c3034c3ca8451030d0d7630284a8869724a448f853b12550c8e1848459065a1852173c62702b21cf2037c69300dd0b860e48ada82b7056c43242858c0a08362ef84a71c56352419a420b886a1872081c85710e1008e081802310e508266d18da11255081e31482a2804721dc011886c83f735cc1da41d991a60334447415782ae228a0dac59508e9065617082df113502d605a8f6e815f02bc3bd892e815f0b9c05740c9907a099441d40af9d722282053c6051b2501ce321814105e21bc2037c575095501764258849108218946d18ced094e3bea015cab7156607245584027928e25444a6894f0047129c2ef845b06b9005e47d88ff11fa23d4253845b0c9d00260448023188600ac61e8017001207cc40e88d10b62142a011c089005630f40048af5002e09b45ec81f9039607cc59888cf1756008c52080a68013022457a8009186e00ac61e834d16b2013400b81f3175620742ff89dd004d00ae04480af18862bd4044801703f20324598400981122d6400b802b0012310c0f58bfb0412022400b81f3103a2302004c089005630f400b806f17b207ac0048bfa8057022457a8b5900e6310c00b8505005603a4598816d16f22a3c044805d038e3b7c5d540c9802e141404481eb03e62fec6538a73175501ce106801680df02245ac801701d22cc453f806f040229ea037c08915ea072c0278017032a1a0c380834518de1b4c1d480c9077a0ffa02ec089002e00ac0748b31004629fc105804f1d4e1c0436186d300ba01ba013c089002e372c0398b31004e07ec5d540af9982005a044c20701be02240da82070bb209b40ec8646811302bc0da8207199209b414280e301121602186c60f08ed076613e81d8851f0a0c50e408987561a540444207840e06d400b861f0d1218e414281eb03e60a3c46f827d13ee28cc1b081cd07610a3e5d48b4d04122e5a142c5af0f51081e0da852d002e156c2cf89030c1e3d4c343862f062102b605683ef07ca25120dac311002e07cc0da85e9051e037c07589c703d6081a106c55b0a460d2c6834207898e25d42dd8f4111ed08164d58872837f25dc423819110e5062e4c48886827f00e40d64113931a25d2044c08912e901561b2803b0a960c8c02a87b8815f07cc00b40ad92920f8c4b040898b7616cc61d40618b0a15fa00bc01703ca022400b80af00c2310c0448017188202b446088d10b52164c61e88d70c8a27d40088566815b01846218089188229c453780ad0b5216b461e8c370a5227d41b38a27050902b60308089188600ac5388a6f0226207450d8a330a5e0a0c2c181510159044e66489f716b2309c10688f880bb062c0624017837e01740308bfb188202240898c43001314b40e08017001209b40ce8f5316b2309c09f820502f6226a089c5a9022630f20dfc0611882017404481fd037e310c02b80bb01d21d8461b41bf8b5a03a461b405d80c22fec044805d0a5a09b40df8b591ea609dc613829f05620814476405d80c22fec0448c4300ba2d6410488f880bb2fec323805d04ee309c14f82b1040e23b2181c18d116102ae16f897a80c3022405580af011202ac0f283030a9a0182181c5290c8a27d400885670a92163c2ec40af8a5a156466d406192ea234403080df01c61a52030c54d11a2022405588f903ca018430680ae80c315344688089015623e40f28a33037a0ebc1d680611a7d02be13e83ac81570c4427a81fd011202bc296826d12060704031867d002e00240ce86670a2a3b2430f8d7f0156087c7058e310c2619ac1c9847f07fe3de427240af811213d40fe8113062207f433380af01c60fdc2a98392815f07f4333851514ba15340ce83031aae02bc0048047038206f426d827d04ee25640c2875d0f962934186460d943614bc18887a90c3d069e6ab8047034d16be307860c89eb16bc04486bd00ae03a427a89750d3a234235fc28b09c91a2634483108d7b16bc072854d11a225d4074869d83e21a5626383aa8d171c9c4ec40758b7201d2309ce7d0cd517ae0c6819111623c9442242b38c5e34a212cc02713d2184a0c9c4cb0dde184a077c0391d9102b6422819112e9029e015804f0f6d022604480a703262cc45ec8c41056623440778af5015a03ac3fe8c3c81df008c46888cf11a603bc12c86bd0d7e1b240f28bfb0116132c0548b5907e6142e0718c3685670224053802b03262cc45ec8c4117563c6437b86c3119e234c07788c904b22bd40428191106509660278dca81df0d1479b82b28113064c0538b3117b23104015850b15ea037c0758b59186e05b45bc85eb072a02245ec8053175600b40e482a7187a1b2c2a780ef06ca30ba056cedb015a153c0f28c3718860d945fd8f3d0b5a0964617450b8056071c0e5850b175517ae12f8f488a1730f42858edf02da2de22bcc1150cd5) (q (ReplayFast.packedGroup 6 0xfd429f876a82ef20441fb829500ba128c355897d130a18a40bb892b1e061c7c30382db122e1dfc00b894d147a0eb20bbc98512fa204c355805d026a33fc0ac84a311f60b7c2c98dbb0f761f04372877504f22534665846d010a03fc14588d3122e0afc0bb809f08960a0413e817f0302386c05e80d3063625940c9896e82ff1314242849102ba05fc6c8830b01da168c1af8a588897061c7b18c488857034c7ae43f780ba0a5416980af0d5a0024042897d129a29dc46943e382e22d221d8c17116750ebe2628647135e3b52185c2671606010c737424982de05c458a417d880a1a0202ec05d052503d617881410c1e2c04175818701ea2bea085c3af1241032615f893e818312d43ca844302f902fe4848dbb11cd01760c8805c815f0b0c4c1405d849206444238461017e128c05782cd106e017442240af817e3dfc424884b108e118405f8295094602bc41a883705ca0ec46d140bf8322211405f8837108e1184251805d8192017205fcf330322211c23084a307c60fdc422805d0eda359c3e482f10282183c580862f0a861a3410f844b0baa17cc32d865d1c1620fc05f85f5108102fe4238461094601743b887630ede32243b68d67106a1f1c3e2868d0b1a056420084150822042c080830708b220f41858905085634c46ea80bf0182185c315862d0a39116605d88e30771112e178860f0c5e1a342c68141002e0c6441e8187017a034c729883e87ef06441fb443590321fdc40887e310160fcc75843f78946211c4258845106a1184717805c87c706444cf88351072211c23084a31096180c71083b18f821dd4422805d84f201721d7cdab123d0eb62428d18872716341b3432387c60c8a1c0c4591e110d9e3518d3c83271a6c770418b838e064a089c18b02250d2e00b807e8643005c697431f802e284a169c01705a50bee2de890c85eb134c3d042d189a20c7a10dc01704350b2e20589b08547186c4ed42a183e61a42132c399064109761728a4481131a3c04440b987060fe4068817d02be057405c801e84b7115c231882a849321143518846841b0f8427580d3070603b40408ddc837f06fc1fa8930840b202c351881083db256c3518958837f0fb41f989351a3e24ca096c91d1bb62312091c3a9127503263b887631be220ca02ece6900b901ce42788730d46033200bc2d1002d009e4a683e912c9008e42780cd10e5005e00b897900e6005c4bd8017004601cc2ec80f68047008c00b8073004e23dc14a82df01920a2c50382f510510326437896b1b7225da011c01710de005c0118027859624e2011c01700e6176442189750c4a0af447b8dbb05be25dc3dd8db908ce33d44b5806f12ae09947ad8948802f005c011844a802f01cc0118987004625fc01180730bb2005c064893f102a205c12e8ef5138a02f401340c9804607b40118874804f25c47708966802f008c03985d910ea128c0f68983102a205c03982bd04ba096c4a783f50a763ac400b402380460a2c013402380460eb44224023804e008c14580af89ca33bc79a4023804e0a2c05784a1057a008c4118847031a1184418855d107a0a84758883480470a5403980af0c4a128415e84630aba008c0c8887310d2180c132886714a21dfa011c191004502be0138073051621dc0c8884a80bb20f4151883a804f017401382cb05f5017614a8073004e02bc2ec84a1057a13944d482090f7633d46728205019a228442783930a19009e01380730bb2128402e80c90246189448e88371256180c2308d5b138a096c16a84eb0259048e013805d057a0b2c41c893d0fe221943f7825d04061bac09140c98596250202ec02705960922013c1bf00e6176401384a1057a218441b892f12561fac3f6846104b609741a5864f0405009e0df8073004e25f44c0884510162034438875304ba080a013c1bf0c4e01cc2ec84a1057a083416d860719d61dfc3dd8cf519ca2e4c2ea805d04b61fd41b3802680bb01cc15e884701920172106c627057a261440d8877109618141068779040617541b341bf80e617640df8381075b06444384381832221dc43988510a7a28020dfc19110c101ce03981bf12ed0cd622b8ec085f721940eac18d114506fe0df8073040906fe0df828b03a90aee0d0819f05761fba0eac1bf00e60af44bb880f130624ac4be86b1059621cc49e88fb05ae0bec4b7840108ae1574469825b129a14fc0ea42fb9026204412e42e79e621c62150c3f507da0a8441d42a389920fb4150cd1f107d0a161f6859505f507560ac8627094212e41fa82790b8a1db43b787730ae215bc38e82e719ea1e4c15082a3066a27942e185c903aa0e020dfc073037d09260c8886480e70924145824900e61392124c249059624e44bc8291062203344578809100a0af4145825d124e0a144b543ab82b2189c25784b68493092443a86b1031a22d40c8884904b6253c145892d0c0a128c4bf83a987ea14ec707425b84b6332a1b3c13508d6048412e8f571d0a343c6658e6c8493092434f84c309ca03341b3828b11410d9e165869f1496033415e860506ce08344564367859609a4179869f019a226c52582d709ca10142358ed51d3606bc3568bdc84930b2c124886506ce35e430287d30f9e1a7c15e825d07510d9e1248367133e21821b3c8230596219442a869f08c20b5c42881af014e1c5c3ce8df110e1) (ReplayFast.packedGroup 6 0x2b47af8021127a24dc2f78908815b017405789c500ba02bc01384d7017e135c02e8baf02c20cd4056811d133902b602e82cd094602e430180f502ee02b423c8e8f11e21db477a83791ace0f0a056c953015a232c2a08e0e82ef23bc4a2894311b6247a07ac4a3059a02e4301863500ba12d407a817708f23a3c47587710ec6376c4604177859a23cc49182e5119629144b140f58c06135c5d7816111de251448f8ef5060a0b942cb80bd087619e446483770f7a06bc1e4871b1bf502e64958965129a3d1447d40af802e009c010805d026a128c3f88937017e24c410680d3030212142488497017224cc51485d51171009e010805d004e02bc4a0881b01b902be013805d143202bc06e802100ba04d449f8daf085624cc49d8673126902be50c805d004e02bc06ec161026a33fc6778e851c36007c5d7828c815f286401385d90042017449f893d12623bf4395846105aa3cdc67b40278bb2008402e84a31432009c4a0898512e607b46778969125e384c1ae891b017e25441f480dc804f017401380af138a02bc02e80f502ee260c05f8cef12320d74496417780ba08243dd8c8919ea05da07accef01e905de312805d08ae389410240af8042017449e8937017e1184057402780ba009c4e2802100ba04d437589371262034c5148181126612142488176804f128c013898311fa253c7a18966804f128c010820d00ba189410487c1004e1dd44a382e71d1508266ad8cef05aa0822013c7bb0f82322467a87750c9a34b4013420d91da24f44988f431269081669680bf122d07b64e28940822f0fbc74540f591ea249438c88db12bd02be49f8e2512110086010820501ea0084057868f022d02be057802100ba349c18840af804202bc34780f5022f02542a1828c81eb187c01040af81ea02bc01086a3002e0224347805d1c2a040410182b3129607b433a83ef02de05c42b487430eae258c3a280d3073e27542f540f586220082057c021002e022402e80af01ea040609a842b09ae02fa07ac0f5002e25bc4ad894d00ba25f4044868f026a05bc0b8839b0ad225943ab80d30e8a06044ea874e81eb005c34782b30c3d039e08086e881bb383c2a088d6817f0214665846d026a33fc08e81170516088a010c0dd051a017409a8cff01ba02fc48a82bf101a202c0108295098a039c2368ccb010a10ac07f82c912c603d42028e850232330c03240f580ba080c2f28aa517760f944c089a112b1039e05f805d11f2037448a82bf101a202c010846102b2039c07a872b05e20b6c6fe898081eb252c02e82031d6e1b9c0868959013e2a9425a820c817f02fc06e802101ea0a32164c2d30d5a00220c7c3f307da1fec6d7895281eb017409a842b09ae02146658cff08da118426284a301ea13243b78c89031e080c2028e8502320ce466180650336139c6f587df0ff61f8c2d089ee831f358c461890f11ce042e29e828481eb017466580ff026a10ac1f983ed121e1fec4a988cb1b5e0b2410140bf81ba0a3402e802101ba039c14a81350946153c16d810b01fe02fc101846b023203d46b4818f05e2183c51b8b010e55063e09a8e8508d633fc26286ab143210d462c872b003e0a0451840f588d6101467984d7031e3d1c07a8a1e831f1aac2d180b518c502fe25180bf04f2242c16488c882170b6c02e8461026a1314251810b040610142358e85084212cc0c785d51a56107c30c83010f4e1dd4264827909d61fcc1ee8177892e02e2085c2db0a9e128c05f864d04f20ccc485810d170502fe3b6876f0ee633ec64487931ac6242c05f891b07263d1a073c29505a605dc356854f05b630f206ec05d01ba11b400b8021026a33fc6658085085603fc090811d022e0a2c13184d704061d64073810b1016088e1d78064821704d421584d7010a33fc236810b0a6a14f43ef8cbb003e0dcc1b88e1b07fa353c6be410b826a10ac26b808519fe11b41d780650fc60a143fd40e7894625fc46a89671ed624b206ec05d026a33fc01080dd01fe04841018759022e047400b82950946153c16d82df06160d7c085892910162034302801f1b1a383c70d85d501ce0eb2085c05d09460a54010801701ba03fc090820305b61d642a782df0616042c2ea822305b23224302876f04f2247a085c01705b60d7c31783191ad2383c302810a86bf1aac7818e13075a175416c430b8516017216fc6ad129e30f46d5817112ba02ec5a240dd8616005c010805d026a0b7c3568d2701ba039e1f084eb01a6061c0c0867f092a0f6a06ec02104061ab431782db0a9e01742308135094613243b887630c32175418c835f02de3d945bf80e701ba0ffc5368187030219fc6bd435f96ea282c2078de518550cce1f084eb1ad2034c1c183db0e0a0d82185c0210d560b7e00b854f1c9e0b6e78a8f37129505de14a82bf104100861fb81770c5e25f4010828d02ee0fdc317897d004224ac02e88fb1026204409a8cff0946005c693896f11a606bc16d83af05be332c042811d022e019600f8cbb00c90b7e469897d129a153c1fa853f17aa2f8c0b880e916390b6e09a843d08da253429f817f050a16344b280d31b3d008602e88fb1026203c408813509460bc41458dc1030e0dd439589170b1a02f4069802112de259422b810d07da13243b6876f1ace32244ca83c71ca2088c209837f065a0ccc2ed417f84f2))) (q (ReplayFast.packedGroup 6 0x3a407586ab109a06da00ac635059e04443ef80350c960bb40b0816508d612cc4638d270446023c2c481f90d56213400a81a90f1206de00482d902e21f3a0d4c3d3010a0364076408f859e1aac3b24035827211ac2598405011e0ce42618489091600d4167811103d61aac76e411185f60ada01ac40508d604e40478339091212cc74f8111006a07dc3344035822210142358139011e0ce474f82ff068a137469384b3081a19840db8ed908362a0c1118a231c6600d4281830f0e5e1bdc0d441b7880a11ac09c833914e228141118a2303f208fc4f1817510b50446202846b0272023c19c8e9f05fe122428c84b30c8219ac23e8aa1068a09a40a2840d03ea079c0f789e314a6288c2aa802d09fa0994541841b022209dc13a8a3b14f206dc75d89c103920d9454b42ff8986187a0ddcb09038e2faa0b9c5b10b5a2ee45f381c71609058e48982bf1271023e0478d270966088c27084df08d610141668173084234ac0f082ff0cb60c141a0833303761c8400f8163074607f2182ca1f0d550bfe693846b02e6078416684b31a56023c30881390b1219ac7b88333072d07860728d6a82e7023c69384b30272138426f82cd08d6101408c817305fe07843358a5d091218d44ce8cdd05ee1f0a17fc611143e14ac3d441e18b120782174cbeb177a071c58441e182e612cc30f8119011e11ac202813903c2184427084df09a20b34693832503d60ffc0898f4b1522195c22a82e9068202b465682fb84ea1f2a174c139080a11ac30884550682337408c87c305ee1e2418241738232023c69384b30446184426882cd027211ac20281c305d202ec74f845502e614ac20d850105f50ba616684d10386023c69384b30446184427084df027211ac20283251e96195474f82ff08aa07f41a08dc6838712cc32d8589064a3d2a0b9c66d0c5e1aaa047cd2708d61014047865f08420b3c347813903c2184426e8ed903ea153c74f86ab08aa070c178852b05d20c0406682db114e22c445788ab109e16544478b4102e605fa180c8b3013b3acc439408f8a9e349c2598223027218442358405011e14b4295845506160c0421086611d3a027407589a486033d24180430b84461e24180c9a51d3902762438e9d0e4203944d2408f8c2204e42358405011e0c0422a8533013a122c13b80fc8603023c2108661059a11ac2598d2b060218443d48d27044604e427084df080a07841a085310666187c0dd801f02c607d428780fd0616037c0c08275063602d45e18c6303922fba18dc97d149a0334311430b8a620d0409c830514b20b9c3fc82750b5a293457c41bb81660e1c390408f9a4e12cc09c84e109be11ac20281e1059a046404e8449068214c400f8f49060a06ec32c86610836023c18d850102ca046c04b83ff01d906ee08c81390c221344166846b09663d2c185879a813b0c0430887a91a4e12cc111813909c2137c166846b080a115429981bb003e122c243834b01ca037c04e434b8c3e0cd65118a97039a2702180c61102720b3423584b3080a0c0469583351d3a115219ac6110f52160409c8d2706823d2418281d8863738343e143018c220c6c330813909c2137c166846b080a3a7422a83410602046420d801f1ae61402180c6110f521604693846b1ad60c040ec433381d629b218dc4b30272184426882cd08d610847a581190f363a74185c4e109be12cc20284550682007c6b981f7070e1994390849701c602760f3809c860b138426f8cff06350c0627084df08d605344f382750e550bfe23584050272078417f861109c2137c19c8455093234ac1a080991a950bee26d81fd05f6078c78886aa85f7136c0fe8edd03c50b9e508842715aa1aba16fc02100fd0b665578b19039a2d12166c4b3027237e2088ca23140a2a8452d80f109fa08e436e81108593118c7444263870618da12ecde91a3608a2113c4b31de1088e2358b031cce3b247a5420d88ce3572104c71103c508160d7878d05ca097479687bc83db0af41a541dd8a562a520dfc211058230420c7c6a3075105de0448c11044e2de2096cc1305362ff2095c86310be0b0442c4123996e36da08ecb4902ea2e2206ec3d907b60cf466d40bf84be109205cc45d082902be044807e815b192c0ee405d8bbe224a010c02700ba04d4639802080830b144524021804e008449d8021127a1a8c23087f10576017425181bf09921dc43b180410e560bc448e8df1118901062518021127a118435181bf09921dc43b1876f191201743f882bb126e358c48480bf051604b449840278d56187c01389810042250402e81ed1dea25a42d180b51201009e01386990bcd009e056805d017202bc01380dd071e12cc0208405010a367417d40dd8ce228643558f1d0fee0372013c0ad017202bc338805d004e205435484e109ce202c2cf89c5031e02d462e87fb07fa19cc3fb40ad817202bc0b0867100ba02b40d084e1001e00740cf84e70ffe271466587e30ff6169c09582630b2e005c3e586a71022237440a40b9815e01744e280b881eb1aac62e40b9815e19c402e84a309d602e43fd87f310163a3c77a80b5078a1db205cc0b9015e017426b80dc817302bc338805d015a1fec3ff880b1ef6064a057c021127a180c23087ef0ce21fc402e8135094602b439582d5015e10ac49a893b136a06fc72440af927a180c0918930815b) (q (ReplayFast.packedGroup 6 0x21ca168c6ab002e162405d8d290cce0b3624984b50cae17d420383b88597070c0c042b790da009c4b540af804e058c05740b38166057c32942a3804225e2147c4c50e96066c00f81e1008e0eca144c01f04be092c649427b964a2c5411e8b4a84cb1774454424f915217744ab424192f2008451f422d90e225d4013830281b721c406d88b0844f3704178813519de396c0c380d309c608b475742259e36007a048c091044d035604880d480cb024403240ad812202b2111c0910481082e048847083f7024412741f981220b420f5c0910b0d0186048806083c302446b941df81223c2a0e1c0911b4906de0488ed6836302446e341a9812232b20cec09106e906560488e0a831702446bf416781221dda0b2c09118e9055604884ec803f024400f41438baa3632072c0e50aad044e04881fa822328e445a405b81221134223805b195a224400f40fd832a0b7445b406389d625244b083eb12e9006e40280630035035e3ee8b8b16d1025e2688dfe8127244c0108bc6812320243e98021139901ce22f80d680bf1594476405d8ee21d8c3b78cf50eda33ec02e4059894239c200ac60f0272005458082f100371f3c3ec818d1009005601a8d27096610142358a1f0c1e04e400a8ec300360bb4178805f00b22384089841e80b310142358a1f002a12cc521803500e6017c04c801b0cfe024c6e681431e960d6430781391d860164076405f80e6006c33f82ed0c1e005420e846b148600d431782cd080a287c261811b0746017c65d8dcd012e0e2c0a1809109d9030e0d8895680bf04e408c827501f9006e30784c3002a3c4c09c8ec3148600d431782cd09661014659801b195a31e200dc60f002a04e4761862f196600d469384b3098616841518154802b01cc2358a430c5e0b3469384b3080a287c2618139002a0cfc662805f018619fc1e583cf0932055408880fb0035044626184050c5e12cc24c8d27023223846e68c7f1db23d2c26a81110f350556693860f098604e423584050511044625983b7063a070a061c073002a290c202846b143e0b3401a833f018618bc25984c30222046400f83d71b9a0e2424c809902863d2c70384b3148600d40398015080a11ac50f82cd067e030c0888119003e3734261862f0712126404c81431e960f5c0aa84d507f21e6a0aac2cd080a11ac50f8015067e290c01a80730272017c06181110232007c6e684c30c5e12cc1c484990132050c17a8f4b07ae0f8434780e9065613b418e83011e2a033445788a7115218843b88dd0828717c42f6865b1d5213b2088c01508d60b3406184b306aa34aa061c2cd080a11ac50f833f0c5e12cc52183d11d1a33cc695405f9e8e0bc457d8776802b00d4202846b143e04e41a1805f0f5a005200dcc7f0841005600a840508d6287c01a83430022130c30782cb00e6290c31784b302ce046c1d18c7900360e341ef840508d6287c01a83430022130c317860f0596059c2598c790d1a17b4048c2750ba5006e261862f08d610142598a430abe0bd432f801a80e7290c01a862f096610142358a1f0c1e130c66c85430f520244646859b00e60b2c4fc40738c5e150c07480c300e621ba061c62f0966183c3d48a43080a11ac50f80350122156c33285d5098632340aa859b0ac6163434382d50a8603a41958111028617a431c818d12ee258429e80c302ca1e740c58e010dda0f8479f8956831710b410541659ace3bcc6d78956828704440c6847a822701646b54111915e22ac459888f09460fb435184611cb102462d08337012103a643880b18162036e0108974816322c40c68974812311ac38a84ed0bda268c3d5401b8036024401a801d044e0b341ba82f10d55024601a801b003a089c34780151a4e12cc11182cd08d610144638e9f1986044463a84ed03fa078407280b1017603a406d811911c227fc64683d702260b9c46880911186214415f8a4a822311ac2598035118e0074166860b0bda174c210866d04ea05340e186ab1b36173a00ec4b31ded006e69384b3044600d409c846b003619ac0fe801d0d55023e402806380421f3a00ec19d0966183c58088c70e0a039407487df05ce29640b9880a8037007400d80151a4e12cc1118035059a04e42358405118e1f7c0fc80631602023c2618a1f05e239d42c484e7003613641c683cf066e070c706408f8d56187c047814d036d023e0d08e190fcd018e0fc87df08d612cc01a88c71a4e088c3078063029a1aac30f81b680c7183c25981a11a4e088c210865b0fce187c70c4015859e089431a8035096600540cf81eb03be3b7433685f109da290c3554015859e18d409c846b0222122c1328e05027210142358635059e0444245826508aa005424a84b3006a231c1128d2704460b3463a8cad1dba19b40fe868f0baa17c4276856b0b1a018c02f833f011e3c4c0a188d1035203a446488d30a7635c457f8c0117c62d740c58bb2811f0b3431a82cf02220054656846b044a00d463a8495096619b42f884ed0ad6349c11181fd1dba231c047816484cb0a0413d82b080c7018c1474165891604e4235840502ca0ef42cc84551e26050c03182e7035302ec0894165891604e423584050b321aac22a8f130286166c03182e709d62582047c225006a005463a82cf0966349c11180e903f90056167846b096600d44638d270446192c17687df002a) (ReplayFast.packedGroup 6 0x2b921a4c4851ee50886110801e84a7094c6a2433383c6169460b431d8cfe240c5ed40b38d5a0c3c07286ab0166005c11340b389ca1a3c07b8349002e1a3c0c680b31166223c29e831d06660a321a4c68f00450436086820286870084436412b87e604aa055c8f7015624e21a0c8d91159049600b801b09ca049410e82ca847b08f41a08c1b04722e121a0c24504762dc211ecbbf16ce08f45ce41af90460084421415b846a263c01081ae82af056c0ac815682b7056c427411f90e21a8c437405d823e017219fc8af07e622a219cc01705450c762068027002e0d5c0f6831c86671aac35680150647080c436431d9d660a8a18dc8cf10a208d475e41af90c206bc42a430f802e0a4a0ecc55103b203344be41d98aa203344a6853f03b101fe30f807e855b30145848c6317d60ab45de4099813222520aac5f10bda00d40aa4229804208a4181c6a306050c2e694858902290c163a7873507010a8619185ab1b4d0a3e150828e85ff00d42fe42c18caa18fa15bcb451632072458f42a185422f6c0e38af68543073415b428f975a2e3c0e58ac684bf2ef45ca81cb159908d615088ce8467097c11989f1047e2832119c235046627aa12fca55141e08e44f941db85820b1443240a58e460b1a01bc037080a3764246847f03e607c47aa403785fe097c17f826103e20c140f982ff002e0a3c247840508fe19b40ed830b063a02944b8895d061e03ac01b40a5880a0c6c32480a512a90c764eb8a6502ea27f20edc40503b621b218dc31b07322a043248a5e8637272c32489de83b70bfc1a2854503b60c3c247847f05fe005c336828f014a15141a281db0c92220401b839906d229f442988890a7a22320edc017014a2a044ef802f00e213ec1cc81db03ca0002187c9c3081e2742185ca0313be05d453542ff880a102c6a082ff060b124421c844306da111c6b084e501c6060217fc44308723824075836a851f123423f828f03e60ee2147c19b080a102c0f0828f08e6097c681428f8922123c246844708fe13941fe8cff0302033c14742fb869a0d2459a42f58042244a049c09310b50b962b48dad0e9d09e63c787971ace1dd4416846f04f10b7622f89d2844f18bc11342058d2e08120fcc3eb0c01003e26a800e834306842e68154801f003c0fc42cd89061fa203bc37700ed0ade0e48ad28547213c45988ad06ae2272150c02110a1096e0d482b884b321cc4bb822983da26aa0fdc927004221820f6c977004221ca02ac50900a907ae14a81bf8c820b4a027c04f04b1064e661814f052506263778e9081fb1b34001405f81fa017a0c2cebf18d903e607c85cd04a20a940c14179812a150a0b3c16702f208ec5fa8b2515ce0ab45e7417998162d2c5f882ad161d059e60e823b18d504ae1f889488233130478b411394b6288c11d8aa681cb005c14640d781ae2e7c0728c1e81b7036c5da8b9b047a2d9206dc0db182a08e45c040e5848a2dca06dc23b048a2dba060ce4d07da254a04ec0cd013902ce4be868f019a036a032c957004221a202ec119003d009e00b8913004e05e40324027804e008402e4065802e2f1a02ec01710b5009e00b889c8017009c00581ab02ce19fc0f9802700ba0bc40608e3080bb066c05d81e503e6002c0d5805d01d6037c28780b30595017600581ab03360194067805c80cb066c00581ab03ca02cc0e1890303e604ec0c08065090a125479d86df03f60a42005c02703ca07bc64d81f30176002c0108b0305420ed407283f901c6138c1758185045219fc159800902262084169812b10ea06fc432416783360672089c8750d4221c202ec0cb0511016676f8152801707bc013805d09c60164089867f004e18bc25a819b0b120c640c480c1001602cc0c38515033611040e181ab1cce17f2005c4c50b4a0e8c008800b02be126422381668313009c09382550e8d044e01382b300b307cc356802700b2030417780dd01be002202cc0270d5a26e4718890300b10306067819b033a396c02380e30225017601383f901a60e0c3ca80d108a203040c9867b0cfe0624242805c8327034c4dc8e311dce016602c808901bb21bc49c82c312f1016643782a300b224e2060c38307f2034401384b50c5e030402ec15f051d0166161898f17b1009e013805907f2034c1c1879501a2114419e80dd0b3e02cc2b089a7051d01662d180278d5608b402c802712f6017416685d903da310c05d83e280bb16342c8899712c1016602c858d132e040a02cc87705ba08b435582cd0bb2066c02e886f10aa01640f585a310d60fb40c98c5d08be0ff443341eb87f2034c1a880bb03d5064e250862507da13243b68cfb160e19dc05e82d51b6a294202cc451026a05043ca882310c221ac23182e50c0e0fb402c405d8bb221bc258849b045a064c12d8823056e0bd402e887285eb126c24082790592219c1f68d1110d5064e258849b090a189411681351aa2060416a80bd01a619dc2d187bb0f8232243ba8279032621f444183fd07da31720c9c19310f6332c08080ff1eda217216ec2cd05b30a8c43a41eb8b461adc3ca8f29067a07aa168c4fb19790b3630f86ab05a221bc0f682cd1e3a02ba166c2d10c3e21bc0f686ab059a162433342cd8d5602ec16689be85a30b440108877045a12d43558589017633cc78e886b10ca0fb458185f70772219c1bb832d120e)))) (q (q (ReplayFast.packedGroup 6 0x470c4145800236a209fc0011dc904960008afc8247000473c41198002163a089c0011a8504360008b2c821300045304103800219a207cc001185d0396000866c81b7000433340d7800219aa064c0011869031e0008c42816700040fe40a980022dda04fc0011655022e00082b8811300041584081800230da038c00117b1017e4a4802110cd0176010896080af00042c480bb03f9015669381550519014e26884dd05fd013e47b802110a9011652c817305cd010617a885a8067222c01081fb11ee0b5c49c402d85de088a015c3450ba1009e00080888033141c0d0401781922082000c1ef002e187c00040178166039466c82d3000203940598cd90c1e07d40fb84c303ce009c00b82bd0c5e1ea43d88179061a09fc13a80411e9218e40168045002a053c2f482030032038c02789bd09c6025c2fe8033005608ec0e681668057072c0e4802b04022b0a019c0e503ee183c0598cd90002005c0bc87b104fe010402280150f5218bc1868f49029e07d42618019009e025c01983fd1c9626f401682030bd2055c01382bd1d6a093c37382470226071c45d404f805a080c00085e9004e0af408c83fb0602153c16d82471366071c516404581661ea431784c3002e04a410e8405096633e447084990832291c2be40418166039400b817909ca0394059801702f200b430787b104ea00040fa81f7004e00540868d230a9e010404080eb01b6378428d830105b60c0c4c58b7c80830394059801702f200b400a8203004e043400085e90c1e1ec413a862f061a0af42a78301048e0b6c1a681c7157900ce072854f000217a400a80b3002e18bc186860f0f52138c04b80630bfa0b9c4d183fe805b076c000c1ef002e0a4c029800101fe00cc0fb802d0166009c09a8ccb0082153c0728cef05a6294402280f916f609f41aa8850800300cc1878145098a07dc01681e70166005c02a8c0700022b845b6819303de2f240278b9880ab00cc18780e500a600b405981f503de015455f8ccb162a2da42a7808b028e2e0a02ac03319de0b4c0fb8141008a198c0f781f5098a00b40598017029e01545858a9f168e2f04045814718c23914463812280ab053c0fb8033028233bc169804503ea33fc059801702f200b402a8187030203b4140849104fa08b40f781f50066131401681e70166398422a8f5901ae16a42788b6314b22d245e1808d030901561168033002e006c05980cf01a6038c02e81030b46048c62e85b718c5011605983491e4a060c071804480a700cc00b82bd05be010601980b3002e05e40724033804607bc019403b9b122282019c259004e00cc29a8357002e006c10182930a9e36bc0668027115e22a445884a308c20cfc73487d51c1e1dbc450860319ea064445b80411062005445a4033805a02cc00b82931d3600cc169803b0bf608e45878bc5039a319201dc0e5016633640168335002e1014235822d198614f41744033816600b474d8335002e0a4c07282cf019a00cc202846b002a005c661805f05ee0a3a019c3390a7a22c2017c1c314e900b60fa802f005a02cc00b8033007226ec2888b0316960a4c0a8803b08460d2411c403b805a00bc0598b15002e00cc5818b3713762d2c207802704f604fc26a82a502a235442118340806700b4017814d01662c540138b19048a2d2c2e682a504a227844f18017061e354414682771d363a0c15b402f802e3d22016c0b3005a00bc01981f701d6037c62d8b610076319c1df8aab0096014c3228bec807707dc01681ef0066148c65780b31782005c0138c69048a3d245c34033805e00b40f780b303ee03ac5e08c6101be316c27b8b610066319c02b8bed0392132c0c440338d163282017c02d03ce02cc0fb8c06805b07bc0f380b301be03ac017802d17322d4460184fd0fca0e5415386cf0d7238f4604805717920724602850906ca328a016c02f007607bc05980eb01be00b41c783951d022edc62c8a9116be00cc5f28a33143613443088531064a0ca41418a9480670724063402d8aaa022c0f780b301be00b436386cf07761ae40e28295006606fc5314033969e32843b38bc300ae2e52016c02f007607bc04f80b301d6037c0138003015200b40848a2316d201540928bbd010a0b6c0f681d8805f079c04f856d01d6037c0598b3d055a00bc0198d4d0152022c5a8403383ce02cc3658c9d00e20d140198c03068e153c60240338d9e1ae401981eb05a10ab605981ef03ce2ffc5d88b5b0aaa00b46a686c7077632843b38c5500ae2f8211ec975004221c20c2c02d030908e600b891083b7047c4394167848e3ad20a6c0b3004e2c9458c82391629044e5ef839917cd035e1568b4480df01bc64386fc8193076c0648874808b005c149828d050209d413e823d045a187c00b8293051a04e40598027057a07dc0fa81e703de044c06b814d029e03b4022809d08860d2c16f80d30b46040c0b38bc2869702cc01388e902263a6c19f834b076a3914669423d84ea0a0409c80b3002e130c04a817905da1a1416981f703ea07bc00a80db003305340a780190f3203b402283d501b1036e059802701b6035c2638975047a16e406d40c78a3e031a027c1c7009d0d56059802704be2b941a6823903922e0a1a6cae504722dac0e68ab884772b04567823b15b100ce017808b1c860e64019434b8166009c12f8c530476) (q (ReplayFast.packedGroup 6 0x139442788af012a0962039c31b109e22bc27282590122349c120869f00e5024602f8027115e0fbc4278051012202c204ac28b1142115c32687710ec637c4058407f909e22bc251807f04b10246456864d0ee21cdc3b78741109e128c3ed87d700be1e1c6d58a2902da0e741cf831b06f60df42b9853f05ba0cc419780e70bae096200bc84f004e139400b86ad01d20cfc074868f109e22bc25184e504b21aac29e87d505460054450407f89ca22bc347828b114203a419f873280e7096445784e5004e017c08b87710ec6376c450828b178e1784790406f83aa24e201dc877004225ea013c95700ca099200bc093004e0afc00b89390076338c6ad897b05aa3bd405e89c512c2096447289748077005c01ac8af003b014404e40178126009c15f816f002e006c010818d114618d400e80b100a20fcc01d88ad0966107408180910baa00d412c8a57114100ee5528258803b014402f845f0c6a0e3c0398dab0ee222b43b1801d0f56175407a803b04b1009e00b806f0042063403f88b70146017c12c802700e61dc43b186031b060c6a03fc027012a01fc051c085001101fe1c7805f08be01cc3b8876300fe00543d588a10baa362412c407f814622b2037c027002e01fc03780f68103021402f406f8126089c0078ce31996249c49c80ff042205da00bc09304820b1400b8051016201fc00482df031a021445b88b500be117c037401780a202c404980170012021409580eb0101005e00b82c519c6044208cc36f00bd035e240849301ad03d600a80350d560242038c0510b4603d2031c3831bda017a007c04f001e018c0288119010e3ddc0ad8a330d5a01c2007c119001e0a5416c805f01ba014411e83f508be3a243b9879309420c6c36b896d01aa15d42c6805d132e0192031c0d3017a014411e805f00c601742ca81f91ace1e3c4b682348233013c08f800f052a00cc08c81ed03f6181402f8465047a14ec028831b02b6153c6ba831d0f3a1e943d387170e721e4c3ba80a704d609cc4f281af042210cc02e8041132e349c0328073070225aa08fcf4703da017c11e853b00a2047c031805d065a16341788141030e02f435d411f85e2050446641198c5e003c14a805f0a86047c2598321023201040c9805103f608f40f682110a76306208fc1ed02320144317805f047a14ec0e4805f027e0194627898b06120d0a08cc62f0232151a007c125057604c416c81ed19c606bc02f8051047a14ec0a1858d023e034c0078d1500ca07ec0958ad70805047e02f81430b1a08f402881ed19c606bc02e8475023d050e11e805103da338c0d78f47136e07ec069804f036a017602e886a826321940108938824b049449c80f9024b19047bf411f99de07ea07cc02110c903562ca83e912da05fc3c7846f1ace20b2007c2ef02c218ec7b083830e9a111420584090bf203540ca83cd001d017e4a4805f117903ce3568cd881730a2c11340a3868a0e3c184813f01f1028639282c6810f1ab40044061827204cc11540518d1e014430f81850621014612c811f00a21a8c0584051823e255c256880312ea021c2ea83110c3e18bc0308345004e1a3c0b781710142150c0fd8f7d0c0a24e415f89130642080c22d88f7006610543a88c890e2e1e7c0518843025e029c54c80b904de06cc29c85bb0b6a084c0288e3e8147201408080608143009c08f816912ae25d430f806106221a3c45784e50142249c09888f705c61bb44b0812507a50286013868f0145021e08f861f004e1a3c05886a3010e139405080a399b20a2c0b140a1810e1394030846d023e02c435188af12ae009c0b483110d1e062406d8927026223dc17186ed12c20cdc1fd83d31bda3c0437f4087823e02c43518957100a009c0b881690622187c317868f020612cc10184010936036c2b6818900c2150c7be893900660afc489810103f61814421812f1a2225841f383791e1a0e8414e8d170e7d0186030822903b50186188861f0d1e20140a2808702ae12cc0f380610b3a0592043c97512ee252429d846512ae04ac188868f12d6262c043856d01b61754252875719121ce43cf834f08621872043c087131625ac3478311027e05144ab81db095a25d44bb89490a7604ac402861f004e07d4219843106620cbc0fb817502d6028c050880106f603cc0308c5081e725dc4a4846508261d6c4ba853b100e200c402868f0b3a050c06d8d0502ca31342e386090bc61ad410780f283ef25244ab816f05c9021e4b5868f062205140ed897512ae04ac4a4861f0c5e16342d58685089e07dc62f82e50baa03fc08381891086021c6f341f783b605c401341f5953a05d4182414592ae076c256897512ee252429d8465025625841bc832d028a25ac4c582a0828b25244b0832d09760ffc0ed897512ee14ec232895702562014188861f0c5e009c3478405064212cc48981e718ee0afc542893900c233640a2858d124e22bc6ef8605026210da05cc6e101710006000857883df000411941eb80020c2a0f3c0011d8d076600082cc8397000412d41c9800234a2057c001015d06fe0008318803b000400e419380020972048c001012105de0008176815b00040564009800200220c4c001105d061600082b282f300046c04173800235f20b3c0010569055e000863082a3000414f41278002049a0a7c00114b905360008706828f) (ReplayFast.packedGroup 6 0x96407f8a08808700d401084e5077a01e4271809700ba00243178589002a13cc021407981d200d41f6859500a2020c03c805f04b209e41b34083814200d202ec035004203a41f68595077a168c02e805f011a01e61fe80bb0762032202ec0e9006a0fb42ca8051009309e44b6831a806b03a42ca8051077a017404a8079127200d42d1897b0d56031c21789570b1212d40e480bb01ae036c08a8f550ba2047201ac0791272017404a8259100a0ef400484c30c1e18bc01a81410122003c17880b91e8e06bc04b84e30092010408282bf0106080c09485fd0bca02a2041c40509660cec54a8469034a14ac0af815d139e13fc00f81b11cce02ca024c3bd001200d47a384e3001e050402e80950c5e183c26188050092080c0ee820a809300d400482f10282397c01a805d012a002405c81af020e096423383bd1e8e138c04b880500f202444ab82f1001e03a448287491912391c51085d5060e34040ce80c3010602dc0d580490a5a093203cc25900f2002202ec2590012017449c8079813e292202ec64104b203a42ca8051077a002414a82c3075601744ab8091013e22ba02ec0510b461a94063404b80763a92019c6bf0011005e1f58c56801302c403c80510012023c010825901de003c00b804b006604046d7804106ba25aa025c5d5019a342c4b540338042210c097825908ce003c1fe805118e21e7c3d38c890dc61ca44b5846919c20c4c68580ff0292019c65a4017802e1e443b1878f0e2e0024077800f04b2014403c805d00663da416a8825063500ce2c687910ec61e3c6b3806504b200840288961009600ca02ec0170f221d8c3c78d6700120194077800f04b20084028807913da2584025859500671e8c2148df10635005e00480ef001e005c2c6859513da017200bc017001203bc03c809d0096005c3ce8d670012019401089610f4610cc72880bd0e2e03bc03c82590c0a029c139827105aa00cc10780a5022605840bc40a782b6002204ec79d0e2e003c12c80d3192e125405f8f6905aa056c0534017801203bc007807904b21814028809d0096034c64b8495002e02fa04ec259013a01442e140ef80f2002401d8259040a0c6a004c01d001103362ea85df012a00e625a8589007100262728079115e128c00482590c0a22bc028831b031e3d9c02f88ab019a02140a5846d066e2aec551836c819b0fe41fe88ab01aa017a03cc92703f601e2061c18b018503166ec80470a2e39f40148b028187059407240b5816a08b2060ce9f023502fe79281ae814b111c4e440a18042023204fc0510199024e236805e8117092c045408d831a002203cc18d114101d634686aa809b1664146404b8182030a021c4b501c900e631780e48053098405f402582760892011c855063621c405d802300be009429f805110de16342ca83f508be21ac679826310ea0cac2508e8b0dae1dc42b687371455008e42a8871004616342ca814b10d5008e05d8855063621c4028886f004633cc01c886a804702ec437802900a2215418d88710f9e1f343e88875004621ac1f6804310da36bc68588230baa09645718ce70591008e0288c8301a6008a021c457071e0fb4142864d0a6e1dbc3b98c890f2617042b6856f076a0c1c2088649099e03f404f4039830a365412c810b10d900a6250849d10ea21b46ca8184804b21c402f805110de03540bf886b094233cc43a401390d60fb4437400783e207cc0f28b21167e15540098b03166a00945888007155a00e407581ad167213441c88a1b163a03bc3b3400783ca07c45908025162202340098b03166a0bf40cb81f3167e0434026802900862c8c14d81c50e121c2c003872501e22c4c1338b430c9208dc163404383e20094588804d03ca2c84046801303e62cfc2aa810d041e012c0888043163a3b240d682010ece2d0c26a870d04861b4c5e680c504ea05ec599404b8026024a021c043162600340868243168626442e68c7f04ea069c0a6402580262c0c0f880e301be2ce41b78aad05f6017a009c1f103e62cfc03a8b1d00262c44071826d16722d042d680e8802707c403a8b1d04620794590819703e62cfc086808d00262c8c14d81c50e121c2c3898725058e19245a18267162603c40cc821904d2133451981bd155a012c0128006802707c403a8b1d035608c40f98b3f021a07945908079168619240098b33053202940814013821a1bd414384dd0a5a06f45a08013194208bc3858295014101d60f281f11642043407b81e503e22c840f98b3f0aaa03d43b381d703fe2c445a08b3301c62ce408b811f00ea2d1208fc6d51d55045e07485b9168a3aac33f828b01a60be2088cb23021a08c40888b4304862c4c13b8edf09aa2f32088c23100f209dc565410397d23a8c5a0826d162103de14d824b164503d63858725021a08c407b82c681df155408680390e1e1ae407a80ef035a2d0c2778caa81eb043407a80f78c9209845a140f584621c2c392870f0d721554086857b058e13e414d8b4304aa2c8a073c1f30769028e19b805e813b14f418d4095848221d2048c60f05e23d1c00582eb092e057c2a1833300ae1ab203fcedf001a06b4125813d1aa60a42039c5f501b500de20280370dbd005e106831a8013002400b831a801301cc18d807f09ca11b40428d8b0fb2213c058805100120cfc04888ad024211cc0d882488123))) (q (ReplayFast.packedGroup 6 0x3764018800f000a0794028801901020a2c02c81350496004403b82f30019006600180c50d59004612581d9005100160018dd90a2e011c018800f000a00dc0148291090a01fc0cd84e50282060c008818105021e2c00f4003800613940f280bb008e066c00c81c302be032c329401983e602ec023819b0022006407580df0a1e0b2a00cc0bb03e600641308173037e06040718396803302ec0f9801904c20014010803706b5008607480510d5a00e40434019808e066c22980110032033c14440198336011c2298011087e145c165850f00420102008c0110049000e001802f0101000e001802f0336006409b813303c2010401140198a2e011c00c8058800700bc024804700060c1c18d80e900a2355c0df808704b2025406e853d094200b4191402f8a2e011c00c8020805b00f466a4021807e0172001c02d000600140238517006e008402083a7074a017424c8161005e139201fcd571dbe343a017c2611aa9008605d802101d900b60108003005a00bc05d81f303ca143c045402f975e145c0238019033601041d3805d00b604840a9402d8006001401b802d074e0e9424c816109c900b605d804d00060794045402181be000c002802f009e008405d8003000a011c28b8037033602045d7807b00ba02b400f803f0962026c1554021800a000c01080bb005e013c023819b005a079401fc1cb0ca60882016c0470336004401684e4805f011c01b819b074e0e940708d6d005d00860018005008e00dc0cd8021096235b401f83a501c200be24c802f035201ec272403f809e011c001803e809f02ec026c1f30a1d008600180470a2e066c02e8021035200fe05d819b01be079410d8653005d000e0018041007d00e618d809504b214f47684003809a145c2c586350c76187c18d80e90a7e092c352831b071e08c45848c1900d601b405d8b4500061b2c36d80391dbe2e0a026c0eb007f02ec011c1f3072d003600681508013002401140138012004a01ec009149d00e6004810e80070024001402b8012218200dc00910a90056004884e801b01f40968299052e2fd2003c3a3090e12343c580d9024e070c00640018036000403c858900be013c2898385010a2c0c02b80071132015414940078746068401c4001800e079400a808d000e000425a8589008202ec01583b903d60e8c01cc1670d560bb414640158012216c0468007000212d40f783f900a2051c32a86ab05260a3474f801500a6026471d89cf1e22078a00cc09308d60172003c5890072010402b83e1096a16241c78ee916060ee40f583830d1e0024074831b0a7e17540d182590b163c8400387a500060a3438187930d9609a40e881cf0b861acc034852103721654435400180020102006c495090e1234154857d1bdd000604684b50b12000424a80fb18fe0abc02b803f1d9100060468589000218d4319862f00de023c0008635011a31fc0068de90c66006c289805d02aa0a4a000c1c900020e94060808d0a26387a000c1c9011a0f84000817d1d3e027408d40018392000404685cd096a162400c8129198e095c01e825300c216641dc8057091a121c1c182a90afa01d200cc00910b603a40e4808d0b9a3a7c12c8e3b113222fc29d801900ae085404b804d0121025e4fd8109047e285a000c08d07c212d421c80010caa025c07d843b1ec202761bb82590baa0144074853b0c321e746b3809d013f0024435409d801203a419683c10b2a215204bc08d04b200042ea805107c231fc4c880e90d5614ec78886190b1a2b5a048c4b51ec21aac10485a1055217e2000c5cd0b1202440918515000207a402b40918b1217f420b808f81760002046c589007300e435580da80cb33bc03b404f8902124c07240098012013c032408991ee0024437408580be124c0e440839cf6149c2918d2080fb022403b4073870601ca03cc0bb0a3501de49c888501f2228a02fc0bb00bd0096065802480e7028c1ec402d82c200b2029c0531bed000625a800080df172c16040658012085a02fc5890e4101761a2832680930c4c02f4043862e017a020c3fd00bd00ee1b1805e806b0c5402f403386ca017a010c07d00bd003e234805e8017097c0dd81cd05c1002600e800b0066228c007889d00420254457800904b203cc2308d87116d00ce010809500660074005800f113a1f644578051032220c412c85e10cde02343d98daf0ec60c6c790805e8067008400e800b001e227445688af08ae014400480951c4a1cb445b80f300dd0086010801d001600d467988aa80430074005808d115d003e019800b804200240a0803500a22584047800b0076183c007823d1d8609644b580430082358c2f28c890f3e3c1c18d40438c1e0bc42fc859d0b36087c0ef816502e60baa01dc03b001600d4010896100a200240698d15127208f42c98dbb0f761efc3c9825901a634540578c890076008449c862902b233cc4ab84bd011e050435580430ada06dc0248ec31a2201dc4b5404980a2017c09584be808700840a780db00e602fc2ea872912d5002e01a802112c201440048095095e08f412c86ad133e00ec2c9863d0f7634e467a80d31a2a24e406e80ab02b23dd406382070ca2019400581d30ada02ec0594035806a00840468035004203a40c687d907da1654028800909ca010c04a805d0092017a02ec139010a11b46d781530406) (q (ReplayFast.packedGroup 4 0xe05d8003000e0012001c0bb0706000c1d980df06a2163424d805101d20004006831a8007014407480010176000c06f83510b1a0c6c0078d9909360032007c00101d2000c18d853f0706037c1a883d906561634033830700a215b42df87970e760d4c12c4003800600161c180d101d20004002831b1d5a004417340058706017c0688d21067a01443568004801b05fc04440018002037c039800d0012168a006c00101be01cc040831b01d2096429e800d0066003c27287af0521003e02880b50d56318a006c0e90176146c4cd86ad001a02d40098070801b3bfc14840078006039a000c01900c60c6c02880070232000c0008009016a2f0c58681cd18c5000601086ab000e04640018019063603a405d850f008a1ab405d8001001a0c7c32380ec800f006403180bb003e000c01a801d0d56006403180bb003e000c01a80430046007401d86ad0176000c059819f00be39f41c3800f000e03b200ec051063603a4005801c80470144031831b0042002405a801d994e0072010c5890d59007e02880630636146c1da899b03e632c429285290d5a1a1405a801d97862fbc0e38b0c803300242d1807301a6005600e801480230fd4044400f8a4a1522006c05f0b12000c1d180b28017006c2ca809e800b0c6c0e0800a80072c0c02385170006) (ReplayFast.packedGroup 3 0x540008089000a001c02582f11e8e05040c380030b1a02f472980d3013d00160008089000a127c028802b04b2118437d87710ec6002418d400380020224002849f00a2359c3b68002800f00540008089000a127c00d8051000e1f043ba8002800f0224028800b000e01940fd400b912e03a2004cdf101d1001e6dd80e8800b0fcc07440018002009a001c4c908c20962000c00100820fe4074831b00a2027c04480d5003500060008003000a03a418d853f0012002c04f85a3002d00162c580008007000c00080bb000a0ed42848082800b000c00085050105))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23102 : (runProg 6 (evenMask 217) (s23102,get4 s23102 0) p23102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h88 h92 h96 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u86 := (R (R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1252 u84 84) u87 87) 88) u96 96) u120 120)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u8 := (R u72 Z353 72)
  have u22 := (R u86 Z1095 86)
  have good : Claims4 f s23102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4568 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,Z6224,Z1160,Z1160⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7618,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u72 Z178 72),(R Z5170 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u92 Z1393 92),Z6646,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u109 Z2315 109),Z3250⟩,⟨⟨Z466,(R (R Z5572 u87 87) u112 112),Z466,Z466⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6870,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z3505⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5785 u32 32) u96 96) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1913,Z7281,Z1913,Z1913⟩,(R u86 Z2770 86),Z3810⟩⟩,⟨⟨⟨Z35,(R (R Z4907 u78 78) u87 87),Z35,Z35⟩,⟨Z1286,Z6346,Z1286,Z1286⟩,⟨Z2204,Z7769,Z2204,Z2204⟩,(R Z3078 u28 28)⟩,⟨⟨Z256,(R (R Z5248 u32 32) u96 96),Z256,Z256⟩,⟨Z1489,Z6700,Z1489,Z1489⟩,(R u45 Z2332 45),Z3278⟩,⟨⟨Z501,(R (R Z5664 u32 32) u96 96),Z501,Z501⟩,⟨Z1778,Z6966,Z1778,Z1778⟩,(R u49 Z2588 49),Z3593⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5962,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1967,Z7453,Z1967,Z1967⟩,(R (R Z2836 u87 87) u120 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5015 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1325,Z6418,Z1325,Z1325⟩,⟨(R u107 Z2230 107),Z7793,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3158⟩,⟨⟨Z319,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),Z319,Z319⟩,⟨Z1526,Z6779,Z1526,Z1526⟩,(R u109 (R u107 Z2419 107) 109),Z3353⟩,⟨⟨(R u107 Z557 107),(R (R Z5716 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1830 107),Z7028,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2648,Z3672⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6028,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2017,Z7485,Z2017,Z2017⟩,(R Z2864 u24 24),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1348 92),Z6582,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2248 43),Z7845,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3202⟩,⟨⟨(R u72 Z386 72),(R (R Z5413 u84 84) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1588,Z6817,Z1588,Z1588⟩,(R u113 Z2514 113),Z3433⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5769 u32 32) u96 96) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1875,Z7169,Z1875,Z1875⟩,(R u113 Z2718 113),Z3721⟩,⟨⟨(R u86 Z1078 86),Z6098,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2049,Z7551,Z2049,Z2049⟩,Z2959,(R (R (R Z4276 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1164,Z6296,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7631,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z195 1),(R (R Z5188 u78 78) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1412,Z6656,Z1412,Z1412⟩,(R u109 Z2320 109),Z3261⟩,⟨⟨Z476,(R (R Z5598 u32 32) u96 96),Z476,Z476⟩,⟨Z1742,Z6877,Z1742,Z1742⟩,(R u113 Z2551 113),Z3521⟩,⟨⟨Z776,Z5789,Z776,Z776⟩,⟨(R u109 Z1931 109),Z7291,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u86 Z2780 86),Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4914 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1302,Z6372,Z1302,Z1302⟩,⟨(R u43 Z2212 43),Z7776,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z5269 u32 32) u96 96),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1503,Z6722,Z1503,Z1503⟩,(R u45 Z2336 45),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5668 u32 32) u96 96) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1782,Z7002,Z1782,Z1782⟩,(R u113 Z2605 113),Z3620⟩,⟨⟨(R Z908 u22 22),Z5976,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1981,Z7458,Z1981,Z1981⟩,Z2841,Z3866⟩⟩,⟨⟨⟨Z87,(R (R Z5019 u32 32) u96 96),Z87,Z87⟩,⟨(R u92 Z1334 92),Z6430,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2235 107),Z7816,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3176⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5373 u32 32) u84 84) u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1544 u22 22),Z6787,(R Z1544 u22 22),(R Z1544 u22 22)⟩,Z2456,Z3373⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5756 u32 32) u96 96) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1850,Z7035,Z1850,Z1850⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3682⟩,⟨⟨Z993,Z6050,Z993,Z993⟩,⟨Z2022,Z7500,Z2022,Z2022⟩,(R u49 Z2902 49),(R (R Z4084 u32 32) u96 96)⟩⟩,⟨⟨⟨Z151,(R (R (R Z5149 u32 32) u78 78) u96 96),Z151,Z151⟩,⟨Z1360,Z6592,Z1360,Z1360⟩,⟨(R u107 Z2270 107),Z7851,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3207⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5521 u87 87),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1592,Z6848,Z1592,Z1592⟩,(R u113 Z2518 113),Z3460⟩,⟨⟨(R u16 Z674 16),(R (R Z5773 u32 32) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1882,Z7201,Z1882,Z1882⟩,(R u113 Z2726 113),Z3739⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),Z6168,(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z2054,Z7558,Z2054,Z2054⟩,Z2965,(R (R Z4432 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4578 u32 32) u96 96) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1255,Z6316,Z1255,Z1255⟩,⟨Z2176,Z7704,Z2176,Z2176⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z227 65),(R Z5199 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),Z6672,(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,(R u109 Z2324 109),Z3265⟩,⟨⟨Z483,(R (R Z5611 u32 32) u96 96),Z483,Z483⟩,⟨Z1756,Z6896,Z1756,Z1756⟩,(R u113 Z2555 113),Z3553⟩,⟨⟨(R u16 Z790 16),(R Z5798 u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1955,Z7405,Z1955,Z1955⟩,Z2795,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4927 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z6386,Z1307,Z1307⟩,⟨(R u43 Z2222 43),Z7782,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R (R (R Z5273 u32 32) u96 96) u120 120),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1513,Z6733,Z1513,Z1513⟩,(R u109 Z2360 109),Z3321⟩,⟨⟨(R u43 Z531 43),(R (R Z5708 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u43 Z1793 43),Z7008,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2617 113),Z3641⟩,⟨⟨Z945,Z6006,Z945,Z945⟩,⟨Z1990,Z7473,Z1990,Z1990⟩,Z2846,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1340,Z6446,Z1340,Z1340⟩,⟨(R u107 Z2239 107),Z7827,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3182⟩,⟨⟨(R u72 Z333 72),(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u86 Z1563 86),Z6797,(R u86 Z1563 86),(R u86 Z1563 86)⟩,(R u113 Z2506 113),Z3382⟩,⟨⟨(R u92 Z611 92),(R (R Z5760 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1859,Z7106,Z1859,Z1859⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z3707⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z6074,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z2035,Z7532,Z2035,Z2035⟩,(R u113 Z2937 113),(R (R (R Z4151 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1384 u28 28),Z6600,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2300 45),Z3211⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5543 u32 32) u87 87) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1617,Z6852,Z1617,Z1617⟩,(R u49 Z2523 49),Z3489⟩,⟨⟨(R u16 Z685 16),(R (R Z5777 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1887,Z7244,Z1887,Z1887⟩,Z2745,Z3760⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),Z6190,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z2061,Z7566,Z2061,Z2061⟩,Z2989,(R (R Z4516 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4586 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1279,Z6332,Z1279,Z1279⟩,⟨Z2197,Z7726,Z2197,Z2197⟩,(R Z3074 u28 28)⟩,⟨⟨(R u65 Z237 65),(R Z5224 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1468,Z6692,Z1468,Z1468⟩,(R u109 Z2328 109),Z3270⟩,⟨⟨Z489,(R (R Z5615 u32 32) u96 96),Z489,Z489⟩,⟨Z1771,Z6945,Z1771,Z1771⟩,Z2575,Z3574⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5833 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1962,Z7422,Z1962,Z1962⟩,Z2810,Z3848⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5002 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,Z6398,Z1315,Z1315⟩,⟨(R u107 Z2226 107),Z7787,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u72 Z286 72),(R Z5281 u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1517,Z6750,Z1517,Z1517⟩,(R u45 (R u43 Z2383 43) 45),Z3328⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1818 107),Z7022,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2639,Z3656⟩,⟨⟨Z962,Z6018,Z962,Z962⟩,⟨Z1994,Z7479,Z1994,Z1994⟩,Z2854,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5115 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1344 92),Z6504,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2244 43),Z7836,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3191⟩,⟨⟨(R Z352 u87 87),(R (R Z5385 u84 84) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1584,Z6804,Z1584,Z1584⟩,(R u113 Z2510 113),Z3412⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5764 u32 32) u96 96) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1864,Z7144,Z1864,Z1864⟩,(R u49 Z2694 49),Z3713⟩,⟨⟨(R Z1065 u22 22),Z6088,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2044,Z7538,Z2044,Z2044⟩,Z2952,(R (R Z4214 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5157 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u92 Z1389 92),Z6628,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u45 Z2309 45),Z3236⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5547 u32 32) u87 87) u96 96) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6862,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u49 Z2527 49),Z3496⟩,⟨⟨Z724,(R (R (R Z5781 u32 32) u96 96) u112 112),Z724,Z724⟩,⟨(R u45 Z1892 45),Z7264,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2757 u22 22),Z3773⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),Z6210,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R u72 Z2079 72),Z7601,(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R Z2994 u124 124),(R (R Z4560 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1161,Z6226,Z1161,Z1161⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7622,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u72 Z180 72),(R Z5172 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u92 Z1394 92),Z6652,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u109 Z2316 109),Z3252⟩,⟨⟨Z469,(R (R Z5579 u87 87) u112 112),Z469,Z469⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6872,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3512⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5786 u32 32) u96 96) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u109 Z1918 109),Z7286,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2777,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1292,Z6348,Z1292,Z1292⟩,⟨Z2205,Z7771,Z2205,Z2205⟩,Z3105⟩,⟨⟨Z265,(R (R Z5258 u32 32) u96 96),Z265,Z265⟩,⟨Z1490,Z6706,Z1490,Z1490⟩,(R u45 Z2333 45),Z3281⟩,⟨⟨Z505,(R (R Z5665 u32 32) u96 96),Z505,Z505⟩,⟨Z1779,Z6987,Z1779,Z1779⟩,(R u113 Z2602 113),Z3598⟩,⟨⟨Z883,Z5970,Z883,Z883⟩,⟨Z1969,Z7455,Z1969,Z1969⟩,(R (R Z2837 u87 87) u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1326,Z6420,Z1326,Z1326⟩,⟨(R u107 Z2232 107),Z7795,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3169⟩,⟨⟨Z320,(R (R (R Z5342 u32 32) u84 84) u96 96),Z320,Z320⟩,⟨Z1529,Z6780,Z1529,Z1529⟩,(R u109 (R u107 Z2420 107) 109),Z3357⟩,⟨⟨(R u107 Z558 107),(R (R Z5753 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1833,Z7029,Z1833,Z1833⟩,Z2650,Z3674⟩,⟨⟨(R Z986 u84 84),Z6034,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2018,Z7487,Z2018,Z2018⟩,(R Z2865 u24 24),(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5136 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1349 92),Z6584,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2249 43),Z7847,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3203⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5414 u84 84) u120 120),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1589,Z6833,Z1589,Z1589⟩,(R u113 Z2515 113),Z3437⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5770 u32 32) u96 96) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1877,Z7171,Z1877,Z1877⟩,(R u113 Z2719 113),Z3722⟩,⟨⟨(R Z1094 u87 87),Z6100,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2050,Z7552,Z2050,Z2050⟩,Z2960,(R (R (R Z4382 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4574 u32 32) u96 96) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6298,Z1167,Z1167⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7632,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z200 1),(R (R Z5189 u78 78) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1442 92),Z6658,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u109 Z2321 109),Z3262⟩,⟨⟨Z477,(R (R Z5608 u32 32) u96 96),Z477,Z477⟩,⟨Z1748,Z6880,Z1748,Z1748⟩,(R u113 Z2552 113),Z3522⟩,⟨⟨(R u16 Z778 16),(R Z5791 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u109 Z1936 109),Z7292,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2781 u120 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4915 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,Z6378,Z1304,Z1304⟩,⟨(R u43 Z2213 43),Z7777,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R (R Z5270 u32 32) u96 96),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1506,Z6725,Z1506,Z1506⟩,(R u45 Z2337 45),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5669 u32 32) u96 96) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1784,Z7003,Z1784,Z1784⟩,(R u113 Z2613 113),Z3632⟩,⟨⟨(R u86 Z926 86),Z5978,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1982,Z7460,Z1982,Z1982⟩,Z2842,Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z5020 u32 32) u96 96),Z88,Z88⟩,⟨(R u92 Z1335 92),Z6434,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2236 107),Z7822,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3179⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5375 u32 32) u84 84) u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u86 Z1550 86),Z6790,(R u86 Z1550 86),(R u86 Z1550 86)⟩,(R u49 Z2495 49),Z3375⟩,⟨⟨Z593,(R (R (R Z5757 u32 32) u96 96) u120 120),Z593,Z593⟩,⟨Z1853,Z7036,Z1853,Z1853⟩,(R (R Z2677 u84 84) u120 120),Z3683⟩,⟨⟨Z999,Z6066,Z999,Z999⟩,⟨Z2028,Z7513,Z2028,Z2028⟩,(R u113 Z2924 113),(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z157,(R (R (R Z5150 u32 32) u78 78) u96 96),Z157,Z157⟩,⟨(R Z1381 u28 28),Z6594,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2272 107),Z7852,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3208⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R (R Z5522 u32 32) u87 87) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1610,Z6849,Z1610,Z1610⟩,(R u113 Z2519 113),Z3463⟩,⟨⟨Z679,(R (R (R Z5774 u32 32) u96 96) u112 112),Z679,Z679⟩,⟨Z1884,Z7210,Z1884,Z1884⟩,Z2731,Z3756⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),Z6174,(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z2055,Z7560,Z2055,Z2055⟩,Z2971,(R (R Z4474 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4580 u32 32) u96 96) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1267,Z6320,Z1267,Z1267⟩,⟨Z2177,Z7711,Z2177,Z2177⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z231 65),(R (R Z5204 u84 84) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),Z6674,(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,(R u109 Z2325 109),Z3266⟩,⟨⟨Z484,(R (R (R Z5612 u32 32) u96 96) u112 112),Z484,Z484⟩,⟨Z1768,Z6912,Z1768,Z1768⟩,(R u113 Z2556 113),Z3557⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5818 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1956,Z7408,Z1956,Z1956⟩,Z2796,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1312,Z6388,Z1312,Z1312⟩,⟨(R u43 Z2223 43),Z7783,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5274 u32 32) u96 96) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1514,Z6734,Z1514,Z1514⟩,(R u109 Z2361 109),Z3322⟩,⟨⟨(R u107 Z542 107),(R (R Z5709 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1801 43),Z7011,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2626,Z3649⟩,⟨⟨Z954,Z6010,Z954,Z954⟩,⟨Z1991,Z7474,Z1991,Z1991⟩,Z2848,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5086 u78 78) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,Z6448,Z1341,Z1341⟩,⟨(R u107 Z2240 107),Z7829,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3184⟩,⟨⟨(R u72 Z335 72),(R (R (R (R Z5379 u32 32) u84 84) u96 96) u124 124),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6798,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,(R u113 Z2507 113),Z3388⟩,⟨⟨(R Z613 u80 80),(R (R Z5761 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1861,Z7119,Z1861,Z1861⟩,(R u49 Z2682 49),Z3708⟩,⟨⟨Z1042,Z6078,Z1042,Z1042⟩,⟨Z2038,Z7533,Z2038,Z2038⟩,Z2942,(R (R (R Z4152 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (R Z5154 u32 32) u78 78) u96 96) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1385 u28 28),Z6616,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2303 45),Z3232⟩,⟨⟨Z429,(R (R (R Z5544 u32 32) u87 87) u96 96),Z429,Z429⟩,⟨(R (R Z1619 u87 87) u96 96),Z6853,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u49 Z2524 49),Z3491⟩,⟨⟨(R u16 Z686 16),(R (R Z5778 u32 32) u96 96),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1888,Z7247,Z1888,Z1888⟩,Z2746,Z3761⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),Z6198,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z2063,Z7579,Z2063,Z2063⟩,Z2990,(R (R Z4554 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4588 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1281,Z6336,Z1281,Z1281⟩,⟨Z2201,Z7728,Z2201,Z2201⟩,(R Z3075 u28 28)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5225 u32 32) u87 87) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z6694,Z1471,Z1471⟩,Z2329,Z3272⟩,⟨⟨Z495,(R (R Z5616 u32 32) u96 96),Z495,Z495⟩,⟨Z1772,Z6950,Z1772,Z1772⟩,(R u49 Z2576 49),Z3575⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5843 u112 112) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1964,Z7438,Z1964,Z1964⟩,Z2827,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5012 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z6400,Z1316,Z1316⟩,⟨(R u107 Z2227 107),Z7788,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u86 (R u72 Z289 72) 86),(R Z5282 u124 124),(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1518,Z6758,Z1518,Z1518⟩,(R u45 (R u43 Z2393 43) 45),Z3337⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5713 u32 32) u96 96) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1819 107),Z7024,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2645,Z3658⟩,⟨⟨Z982,Z6020,Z982,Z982⟩,⟨Z1995,Z7480,Z1995,Z1995⟩,Z2857,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1345 92),Z6532,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2245 43),Z7839,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3195⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (R Z5408 u84 84) u112 112) u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1585,Z6805,Z1585,Z1585⟩,(R u113 Z2511 113),Z3415⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5765 u32 32) u96 96) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1866,Z7157,Z1866,Z1866⟩,(R u113 Z2708 113),Z3715⟩,⟨⟨(R Z1067 u22 22),Z6090,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2046,Z7541,Z2046,Z2046⟩,Z2956,(R (R Z4215 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5158 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u92 Z1390 92),Z6630,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u45 Z2312 45),Z3239⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5548 u32 32) u87 87) u96 96) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1624 u87 87),Z6863,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u49 Z2528 49),Z3498⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5782 u32 32) u96 96) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u45 Z1898 45),Z7271,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2759 u22 22),Z3774⟩,⟨⟨(R u86 Z1140 86),Z6214,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u72 Z2082 72),Z7604,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z2995 u124 124),(R (R Z4562 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4570 u32 32) u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1162,Z6232,Z1162,Z1162⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7626,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u72 Z185 72),(R (R Z5174 u78 78) u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u92 Z1395 92),Z6653,(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u109 Z2317 109),Z3258⟩,⟨⟨Z471,(R (R Z5584 u87 87) u124 124),Z471,Z471⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6874,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3517⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5787 u32 32) u96 96) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 Z1924 109),Z7288,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u86 Z2778 86),Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4912 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1293,Z6350,Z1293,Z1293⟩,⟨Z2206,Z7772,Z2206,Z2206⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z5267,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1493,Z6708,Z1493,Z1493⟩,(R u45 Z2334 45),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R Z506 u78 78),(R (R Z5666 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1780,Z6991,Z1780,Z1780⟩,(R u113 Z2603 113),Z3602⟩,⟨⟨(R Z904 u22 22),Z5972,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1970,Z7456,Z1970,Z1970⟩,(R (R Z2838 u87 87) u120 120),Z3862⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5017 u32 32) u96 96) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z6422,Z1327,Z1327⟩,⟨(R u107 Z2233 107),Z7796,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3171⟩,⟨⟨(R Z321 u8 8),(R (R (R Z5363 u32 32) u84 84) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1538,Z6784,Z1538,Z1538⟩,(R u109 (R u107 Z2421 107) 109),Z3359⟩,⟨⟨Z565,(R (R Z5754 u32 32) u96 96),Z565,Z565⟩,⟨Z1837,Z7030,Z1837,Z1837⟩,Z2651,Z3675⟩,⟨⟨(R Z988 u87 87),Z6042,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2020,Z7488,Z2020,Z2020⟩,(R Z2866 u24 24),(R (R Z4081 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5138 u32 32) u78 78) u96 96),Z139,Z139⟩,⟨Z1352,Z6586,Z1352,Z1352⟩,⟨(R u43 Z2250 43),Z7848,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3205⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5415 u84 84) u124 124),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1590,Z6834,Z1590,Z1590⟩,(R u113 Z2516 113),Z3452⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5771 u32 32) u96 96) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1879,Z7196,Z1879,Z1879⟩,(R u113 Z2720 113),Z3733⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),Z6118,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z2051,Z7556,Z2051,Z2051⟩,Z2962,(R (R (R Z4384 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4576 u32 32) u96 96) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1168,Z6306,Z1168,Z1168⟩,⟨Z2155,Z7702,Z2155,Z2155⟩,(R u107 Z3042 107)⟩,⟨⟨(R u1 Z206 1),(R (R Z5190 u78 78) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),Z6662,(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,(R u109 Z2322 109),Z3263⟩,⟨⟨Z478,(R (R Z5609 u32 32) u96 96),Z478,Z478⟩,⟨Z1754,Z6882,Z1754,Z1754⟩,(R u113 Z2553 113),Z3524⟩,⟨⟨(R u16 Z781 16),(R Z5792 u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1939,Z7402,Z1939,Z1939⟩,Z2787,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4916 u78 78) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1305,Z6382,Z1305,Z1305⟩,⟨(R u43 Z2214 43),Z7778,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z272 u22 22),(R (R Z5271 u32 32) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1507,Z6726,Z1507,Z1507⟩,(R u45 Z2338 45),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z511 u78 78),(R (R Z5670 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u43 Z1789 43),Z7004,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),Z3635⟩,⟨⟨(R Z933 u84 84),Z5994,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1985,Z7463,Z1985,Z1985⟩,Z2843,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5025 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1336 92),Z6438,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2237 107),Z7825,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3180⟩,⟨⟨(R u72 Z330 72),(R (R (R Z5376 u32 32) u84 84) u96 96),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1552,Z6792,Z1552,Z1552⟩,(R u49 Z2502 49),Z3378⟩,⟨⟨(R u92 Z605 92),(R (R (R Z5758 u32 32) u96 96) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1856,Z7073,Z1856,Z1856⟩,(R (R Z2678 u84 84) u124 124),Z3684⟩,⟨⟨Z1005,Z6070,Z1005,Z1005⟩,⟨Z2032,Z7517,Z2032,Z2032⟩,(R u113 Z2928 113),(R (R (R Z4149 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5151 u32 32) u78 78) u96 96),Z161,Z161⟩,⟨(R Z1382 u28 28),Z6596,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u107 Z2277 107),Z3209⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R (R Z5532 u32 32) u87 87) u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1611,Z6850,Z1611,Z1611⟩,(R u113 Z2521 113),Z3464⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1885,Z7226,Z1885,Z1885⟩,Z2734,Z3758⟩,⟨⟨(R u86 Z1128 86),Z6178,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2057,Z7563,Z2057,Z2057⟩,Z2978,(R (R Z4476 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4582 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1275,Z6326,Z1275,Z1275⟩,⟨Z2178,Z7721,Z2178,Z2178⟩,Z3063⟩,⟨⟨(R u65 Z232 65),(R (R Z5205 u84 84) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,Z6676,Z1466,Z1466⟩,(R u109 Z2326 109),Z3267⟩,⟨⟨Z485,(R (R (R Z5613 u32 32) u96 96) u120 120),Z485,Z485⟩,⟨Z1769,Z6916,Z1769,Z1769⟩,(R u113 Z2557 113),Z3570⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5819 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1959,Z7410,Z1959,Z1959⟩,Z2797,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4969 u32 32) u87 87) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1313,Z6390,Z1313,Z1313⟩,⟨(R u43 Z2224 43),Z7784,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u86 Z283 86),(R (R Z5275 u32 32) u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1515,Z6739,Z1515,Z1515⟩,(R u109 Z2363 109),Z3325⟩,⟨⟨(R u107 Z545 107),(R (R Z5710 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1807,Z7017,Z1807,Z1807⟩,Z2628,Z3653⟩,⟨⟨Z959,Z6012,Z959,Z959⟩,⟨Z1992,Z7477,Z1992,Z1992⟩,Z2851,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1342,Z6498,Z1342,Z1342⟩,⟨(R u107 Z2241 107),Z7831,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3185⟩,⟨⟨Z341,(R (R (R Z5380 u32 32) u84 84) u96 96),Z341,Z341⟩,⟨Z1572,Z6800,Z1572,Z1572⟩,(R u113 Z2508 113),Z3390⟩,⟨⟨Z618,(R (R Z5762 u32 32) u96 96),Z618,Z618⟩,⟨Z1862,Z7140,Z1862,Z1862⟩,(R u49 Z2688 49),Z3710⟩,⟨⟨Z1056,Z6082,Z1056,Z1056⟩,⟨Z2041,Z7534,Z2041,Z2041⟩,Z2946,(R (R Z4170 u78 78) u112 112)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5155 u32 32) u78 78) u96 96),Z165,Z165⟩,⟨(R u92 Z1387 92),Z6620,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 Z2306 45),Z3234⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5545 u32 32) u87 87) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1620 u87 87) u96 96),Z6855,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(R u49 Z2525 49),Z3493⟩,⟨⟨Z688,(R (R (R (R Z5779 u32 32) u96 96) u112 112) u120 120),Z688,Z688⟩,⟨Z1889,Z7260,Z1889,Z1889⟩,Z2748,Z3762⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),Z6200,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z2066,Z7587,Z2066,Z2066⟩,Z2991,(R (R Z4556 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4674 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1283,Z6338,Z1283,Z1283⟩,⟨Z2202,Z7731,Z2202,Z2202⟩,(R Z3076 u28 28)⟩,⟨⟨Z244,(R (R Z5237 u32 32) u96 96),Z244,Z244⟩,⟨Z1473,Z6696,Z1473,Z1473⟩,(R u45 Z2330 45),Z3275⟩,⟨⟨Z499,(R (R Z5653 u32 32) u96 96),Z499,Z499⟩,⟨Z1774,Z6954,Z1774,Z1774⟩,(R u49 Z2578 49),Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5852,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1965,Z7440,Z1965,Z1965⟩,Z2830,Z3858⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5013 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,Z6406,Z1317,Z1317⟩,⟨(R u107 Z2228 107),Z7790,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z300,(R Z5305 u112 112),Z300,Z300⟩,⟨Z1519,Z6759,Z1519,Z1519⟩,(R u45 (R u43 Z2394 43) 45),Z3351⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5714 u32 32) u96 96) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1827 107),Z7026,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2646,Z3668⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6022,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1996,Z7482,Z1996,Z1996⟩,Z2861,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5120 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1346 92),Z6572,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2246 43),Z7841,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3196⟩,⟨⟨(R u72 Z383 72),(R (R Z5411 u84 84) u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1586,Z6809,Z1586,Z1586⟩,(R u113 Z2512 113),Z3417⟩,⟨⟨(R u109 Z657 109),(R (R Z5766 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1867,Z7158,Z1867,Z1867⟩,(R u113 Z2712 113),Z3716⟩,⟨⟨(R u86 Z1076 86),Z6092,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2047,Z7545,Z2047,Z2047⟩,Z2957,(R (R Z4216 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z5159 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 Z1391 92),Z6634,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 Z2313 109),Z3241⟩,⟨⟨Z455,(R (R (R Z5549 u32 32) u87 87) u96 96),Z455,Z455⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6864,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3500⟩,⟨⟨Z750,(R (R (R (R Z5783 u32 32) u96 96) u120 120) u124 124),Z750,Z750⟩,⟨(R u45 Z1899 45),Z7273,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2768,Z3799⟩,⟨⟨(R u86 Z1146 86),Z6218,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u72 Z2088 72),Z7611,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R Z2996 u124 124),(R (R Z4564 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,Z6294,Z1163,Z1163⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7629,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z191 u84 84),(R Z5177 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1397,Z6654,Z1397,Z1397⟩,(R u109 Z2319 109),Z3260⟩,⟨⟨Z472,(R Z5586 u87 87),Z472,Z472⟩,⟨Z1731,Z6875,Z1731,Z1731⟩,(R u113 Z2550 113),Z3519⟩,⟨⟨(R Z775 u80 80),(R (R Z5788 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u109 Z1925 109),Z7289,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u86 Z2779 86),Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4913 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1301,Z6368,Z1301,Z1301⟩,⟨(R u43 Z2210 43),Z7775,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z269 u8 8),(R (R Z5268 u32 32) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1498,Z6712,Z1498,Z1498⟩,(R u45 Z2335 45),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5667 u32 32) u96 96) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1781,Z7001,Z1781,Z1781⟩,(R u113 Z2604 113),Z3613⟩,⟨⟨(R Z906 u22 22),Z5974,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1980,Z7457,Z1980,Z1980⟩,(R Z2839 u87 87),Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5018 u32 32) u96 96) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1333 u28 28),Z6426,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2234 107),Z7811,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3173⟩,⟨⟨(R Z322 u8 8),(R (R Z5368 u84 84) u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1541 u22 22) u32 32),Z6785,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,(R u16 Z2455 16),Z3372⟩,⟨⟨(R u16 Z576 16),(R (R Z5755 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1849,Z7033,Z1849,Z1849⟩,(R (R Z2675 u120 120) u124 124),Z3680⟩,⟨⟨Z992,Z6046,Z992,Z992⟩,⟨Z2021,Z7496,Z2021,Z2021⟩,Z2893,(R (R Z4083 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5148 u32 32) u78 78) u96 96),Z141,Z141⟩,⟨Z1353,Z6588,Z1353,Z1353⟩,⟨(R u43 Z2252 43),Z7850,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3206⟩,⟨⟨(R u72 Z392 72),(R (R (R Z5511 u32 32) u87 87) u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1591,Z6838,Z1591,Z1591⟩,(R u113 Z2517 113),Z3458⟩,⟨⟨(R Z665 u78 78),(R (R Z5772 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1880,Z7198,Z1880,Z1880⟩,(R u113 Z2725 113),Z3735⟩,⟨⟨(R u88 (R u86 Z1123 86) 88),Z6140,(R u88 (R u86 Z1123 86) 88),(R u88 (R u86 Z1123 86) 88)⟩,⟨Z2052,Z7557,Z2052,Z2052⟩,Z2963,(R (R Z4430 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4577 u32 32) u96 96) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,Z6314,Z1254,Z1254⟩,⟨Z2175,Z7703,Z2175,Z2175⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z6664,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,(R u109 Z2323 109),Z3264⟩,⟨⟨Z480,(R (R Z5610 u32 32) u96 96),Z480,Z480⟩,⟨Z1755,Z6883,Z1755,Z1755⟩,(R u113 Z2554 113),Z3525⟩,⟨⟨(R u16 Z784 16),(R Z5797 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1943,Z7403,Z1943,Z1943⟩,Z2794,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4917 u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1306,Z6384,Z1306,Z1306⟩,⟨(R u43 Z2216 43),Z7781,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R (R Z5272 u32 32) u96 96) u112 112),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1509,Z6730,Z1509,Z1509⟩,(R u45 Z2339 45),Z3318⟩,⟨⟨(R u43 Z522 43),(R (R Z5671 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u43 Z1792 43),Z7005,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2616 113),Z3639⟩,⟨⟨Z941,Z6002,Z941,Z941⟩,⟨Z1988,Z7467,Z1988,Z1988⟩,Z2845,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1337 92),Z6442,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2238 107),Z7826,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3181⟩,⟨⟨(R u72 Z331 72),(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u86 Z1554 86),Z6795,(R u86 Z1554 86),(R u86 Z1554 86)⟩,(R u49 Z2505 49),Z3380⟩,⟨⟨(R u92 Z607 92),(R (R Z5759 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1858,Z7081,Z1858,Z1858⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z3686⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z6072,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z2034,Z7521,Z2034,Z2034⟩,(R u113 Z2934 113),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1383 u28 28),Z6598,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2299 45),Z3210⟩,⟨⟨Z406,(R (R (R Z5542 u32 32) u87 87) u96 96),Z406,Z406⟩,⟨Z1614,Z6851,Z1614,Z1614⟩,Z2522,Z3488⟩,⟨⟨(R u16 Z683 16),(R (R (R Z5776 u32 32) u96 96) u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1886,Z7242,Z1886,Z1886⟩,Z2736,Z3759⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),Z6182,(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z2060,Z7565,Z2060,Z2060⟩,Z2979,(R (R Z4514 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4584 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,Z6330,Z1278,Z1278⟩,⟨Z2195,Z7722,Z2195,Z2195⟩,Z3073⟩,⟨⟨(R u65 Z233 65),(R Z5223 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1467,Z6688,Z1467,Z1467⟩,(R u109 Z2327 109),Z3269⟩,⟨⟨Z488,(R (R (R Z5614 u32 32) u96 96) u124 124),Z488,Z488⟩,⟨Z1770,Z6937,Z1770,Z1770⟩,(R u113 Z2558 113),Z3572⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5828 u112 112) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1961,Z7414,Z1961,Z1961⟩,Z2807,Z3831⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4992 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1314,Z6392,Z1314,Z1314⟩,⟨(R u43 Z2225 43),Z7786,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(R (R Z5276 u32 32) u96 96),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1516,Z6743,Z1516,Z1516⟩,(R (R Z2381 u78 78) u112 112),Z3326⟩,⟨⟨(R u107 Z547 107),(R (R Z5711 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1815 107),Z7021,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2635,Z3654⟩,⟨⟨Z960,Z6014,Z960,Z960⟩,⟨Z1993,Z7478,Z1993,Z1993⟩,Z2852,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5114 u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1343,Z6500,Z1343,Z1343⟩,⟨(R u43 Z2243 43),Z7834,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3189⟩,⟨⟨Z344,(R (R (R Z5381 u32 32) u84 84) u96 96),Z344,Z344⟩,⟨Z1583,Z6803,Z1583,Z1583⟩,(R u113 Z2509 113),Z3410⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5763 u32 32) u96 96) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1863,Z7141,Z1863,Z1863⟩,(R u49 Z2693 49),Z3712⟩,⟨⟨(R Z1064 u22 22),Z6086,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2043,Z7535,Z2043,Z2043⟩,Z2949,(R (R Z4213 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z5156 u32 32) u78 78) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u92 Z1388 92),Z6624,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 Z2307 45),Z3235⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1622 u87 87) u96 96),Z6858,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u49 Z2526 49),Z3495⟩,⟨⟨Z696,(R (R (R (R Z5780 u32 32) u96 96) u112 112) u124 124),Z696,Z696⟩,⟨Z1890,Z7263,Z1890,Z1890⟩,(R Z2756 u22 22),Z3763⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),Z6204,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z2076,Z7600,Z2076,Z2076⟩,(R Z2993 u124 124),(R (R Z4558 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4694 u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1284,Z6340,Z1284,Z1284⟩,⟨Z2203,Z7732,Z2203,Z2203⟩,(R Z3077 u28 28)⟩,⟨⟨Z247,Z5247,Z247,Z247⟩,⟨Z1477,Z6698,Z1477,Z1477⟩,(R u45 Z2331 45),Z3276⟩,⟨⟨Z500,(R (R Z5663 u32 32) u96 96),Z500,Z500⟩,⟨Z1776,Z6958,Z1776,Z1776⟩,(R u49 Z2579 49),Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1966,Z7443,Z1966,Z1966⟩,(R (R Z2835 u87 87) u120 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5014 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1324,Z6414,Z1324,Z1324⟩,⟨(R u107 Z2229 107),Z7791,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3153⟩,⟨⟨Z316,(R (R Z5307 u120 120) u124 124),Z316,Z316⟩,⟨Z1525,Z6763,Z1525,Z1525⟩,(R u45 (R u43 Z2395 43) 45),Z3352⟩,⟨⟨(R u107 Z556 107),(R (R Z5715 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1828 107),Z7027,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647,Z3671⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6026,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2006,Z7484,Z2006,Z2006⟩,(R Z2862 u24 24),Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5127 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1347 92),Z6574,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2247 43),Z7842,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3197⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R (R Z5412 u84 84) u120 120) u124 124),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1587,Z6812,Z1587,Z1587⟩,(R u113 Z2513 113),Z3418⟩,⟨⟨(R u109 Z659 109),(R (R Z5768 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1869,Z7162,Z1869,Z1869⟩,(R u113 Z2713 113),Z3718⟩,⟨⟨(R u86 Z1077 86),Z6094,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2048,Z7547,Z2048,Z2048⟩,Z2958,(R (R (R Z4274 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z176,(R (R Z5168 u78 78) u120 120),Z176,Z176⟩,⟨(R u92 Z1392 92),Z6638,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u109 Z2314 109),Z3246⟩,⟨⟨Z459,(R (R (R Z5550 u32 32) u87 87) u96 96),Z459,Z459⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6869,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2530 49),Z3501⟩,⟨⟨Z764,(R (R (R Z5784 u32 32) u96 96) u120 120),Z764,Z764⟩,⟨(R u45 Z1904 45),Z7278,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u86 Z2769 86),Z3800⟩,⟨⟨Z1159,Z6222,Z1159,Z1159⟩,⟨(R (R Z2096 u112 112) u120 120),Z7617,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z2997,(R (R Z4566 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23102 ok23102)
