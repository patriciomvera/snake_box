import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852565098911132447113276) (lf 6494001589552452780046) (lf 57349)) (node (lf 1400995) (lf 900827139401121836) (lf 1400995) (lf 1400995)) (node (lf 7010591510958326464662) (lf 139648178307096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974708232082422267924) (lf 954868682440998976) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 92918464454791) (lf 3244321) (lf 7231871364596804927524) (lf 92918464454791)) (node (lf 128105521160357) (lf 112161125793868) (lf 128105521160357) (lf 128105521160357)) (node (lf 34638576148511) (lf 1008893186003435550) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 122606552645644) (lf 1810635) (lf 1810635))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 9002857875967457067046) (lf 7600842263877932630150)) (node (lf 1062952877965025444) (lf 774698304637599760) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1630279) (lf 7527172396562072010796) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8707529810309797806088) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671546503) (lf 774698303698001936) (lf 9003074054247129382960) (lf 10671546503)) (node (lf 106114751766697) (lf 86871619387416) (lf 106114751766697) (lf 106114751766697)) (node (lf 990906280989769924) (lf 900819989085880374) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438324303) (lf 936838887815544844) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1335443) (lf 140204310388927) (lf 8707691943194918322190) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 100066497347638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362543145) (lf 7527046288075924013086) (lf 4362543145) (lf 4362543145)) (node (lf 581655) (lf 9371954905720602493000) (lf 581655) (lf 581655))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 7231916400593078714404) (lf 7379454317793297612932)) (node (lf 90068884532267570048622626) (lf 123156242071648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200686117023) (lf 7084369471799921393704) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 1062965521542905892) (lf 8389369941) (lf 8389369941))) (node (node (lf 3288473613) (lf 3318163) (lf 9002812842170206535722) (lf 3288473613)) (node (lf 61026049810447) (lf 100065222246416) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535120437257) (lf 954857687324721196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 8707628889501600137224) (lf 16040927463) (lf 16040927463))) (node (node (lf 972878684850667668) (lf 878288798956634136) (lf 9002866889763781591090) (lf 972878684850667668)) (node (lf 133053122240674) (lf 7379472332187444281368) (lf 133053122240674) (lf 133053122240674)) (node (lf 114912858300559) (lf 12214796342) (lf 114912858300559) (lf 114912858300559)) (node (lf 111830139851395719213236274) (lf 855777391849848844) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 26940786663461) (lf 123158389325882) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638710399027) (lf 100066161770526) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798002143725928598) (lf 112158508515404) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 9887797105876965343236) (lf 3506487) (lf 8707709969688055742500) (lf 9887797105876965343236)) (node (lf 59926672416811) (lf 6715299469142098378768) (lf 59926672416811) (lf 59926672416811)) (node (lf 11806208975238779568176) (lf 8265060171711282511912) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 1062972119552196658) (lf 1843297) (lf 1843297))) (node (node (lf 82814444134824463330082835) (lf 3162479) (lf 8707908131370195288106) (lf 82814444134824463330082835)) (node (lf 96218744414351) (lf 864770301345923088) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 105564793733166) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108608430249) (lf 8707691939896383438856) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14765490330) (lf 107212585238552) (lf 9002893914660080746552) (lf 14765490330)) (node (lf 7852236857) (lf 819738703118647320) (lf 7852236857) (lf 7852236857)) (node (lf 53331750395977) (lf 13690830906) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443654356) (lf 1098976173398310924) (lf 16443654356) (lf 16443654356)))) (node (node (node (lf 13355835527) (lf 3244303) (lf 8707664924895688933396) (lf 13355835527)) (node (lf 31339370061833) (lf 105564055994432) (lf 31339370061833) (lf 31339370061833)) (node (lf 68723839311917) (lf 7822320294045380313118) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101272217) (lf 116556555026516) (lf 15101272217) (lf 15101272217))) (node (node (lf 87420906365067) (lf 3195205) (lf 6789194543922755797030) (lf 87420906365067)) (node (lf 59927477723149) (lf 8264852992934283558928) (lf 59927477723149) (lf 59927477723149)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1099008065611399276) (lf 1892515) (lf 1892515))) (node (node (lf 14295441557) (lf 3375485) (lf 7010609521500759752752) (lf 14295441557)) (node (lf 26941189365777) (lf 123154966773776) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772278987) (lf 95665834098734) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 936826793187459084) (lf 16040943787) (lf 16040943787))) (node (node (lf 4362330129) (lf 107212987924510) (lf 9003056046445689634876) (lf 4362330129)) (node (lf 34638307680295) (lf 109961363914776) (lf 34638307680295) (lf 34638307680295)) (node (lf 941365585509941392) (lf 1015866) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164280) (lf 1098982770468175884) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 1106053) (lf 69826975227967) (lf 6936741461720796839950) (lf 1106053)) (node (lf 2751766533) (lf 13087637548) (lf 2751766533) (lf 2751766533)) (node (lf 9076653869361651826838) (lf 6420223629252828135454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 12885917760) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 84122371432581) (lf 3195173) (lf 6494019616045590200356) (lf 84122371432581)) (node (lf 128104984289417) (lf 14228414548) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823216705567) (lf 139648580960286) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 116010825220108) (lf 1728715) (lf 1728715))) (node (node (lf 1187857) (lf 3424597) (lf 9003074048749571244070) (lf 1187857)) (node (lf 26941189349391) (lf 774698308798349328) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893181639) (lf 900814491527741484) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 6936714436824497684488) (lf 15638241477) (lf 15638241477))) (node (node (lf 1253401) (lf 878307490117713936) (lf 8707691962986127622194) (lf 1253401)) (node (lf 864788446912544936) (lf 6420223625954293252120) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1062970472298815684) (lf 112162400469046) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13503516619794991923246) (lf 1098968476816801804) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 872488965) (lf 2080960) (lf 8781505941087655018510) (lf 872488965)) (node (lf 96218610196615) (lf 954870335600754742) (lf 96218610196615) (lf 96218610196615)) (node (lf 8120639529) (lf 9371720695450234617886) (lf 8120639529) (lf 8120639529)) (node (lf 1827033) (lf 109959485259848) (lf 1827033) (lf 1827033))) (node (node (lf 1006739467) (lf 3211569) (lf 6789203550022498926628) (lf 1006739467)) (node (lf 129204361732267) (lf 1597560) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551768223) (lf 819747499211669544) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843421) (lf 1004399485335765034) (lf 1843421) (lf 1843421))) (node (node (lf 5435957257) (lf 3490145) (lf 8560118005998136262698) (lf 5435957257)) (node (lf 61027123585039) (lf 864770297587777552) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754527527676485877828) (lf 139649520484396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 6936768480020026228744) (lf 16040911047) (lf 16040911047))) (node (node (lf 1269787) (lf 864780748853870616) (lf 9003056040948131495986) (lf 1269787)) (node (lf 4094107699) (lf 774702706844860440) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297862) (lf 1144014369366966326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 801737494051029004) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 882795696851320965) (lf 3211529) (lf 6789167512429386874900) (lf 882795696851320965)) (node (lf 31339370061863) (lf 10939760698) (lf 31339370061863) (lf 31339370061863)) (node (lf 94902964506261946789871642) (lf 864777994169171998) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 123159127523406) (lf 8120901717) (lf 8120901717))) (node (node (lf 9887797121270329483268) (lf 3440955) (lf 8707718976887310499876) (lf 9887797121270329483268)) (node (lf 33538124898317) (lf 684626316250775568) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691389105) (lf 8265096200508301541416) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 855785089840693304) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013723795) (lf 3359091) (lf 6789203556619568693296) (lf 12013723795)) (node (lf 131403384971407) (lf 8265042144118633463824) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 112161863598126) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 8707709954294892953608) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 4228112399) (lf 878296495940796446) (lf 9003056044246666379320) (lf 4228112399)) (node (lf 4093943829) (lf 918817891968040984) (lf 4093943829) (lf 4093943829)) (node (lf 12396576851988690042896) (lf 954876376337989690) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 936849882931986444) (lf 2023543) (lf 2023543)))) (node (node (node (lf 22541129293831) (lf 3178773) (lf 9002839851673342902292) (lf 22541129293831)) (node (lf 97318121824421) (lf 918844288233209928) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 15033401440) (lf 761931) (lf 761931))) (node (node (lf 96216999387271) (lf 3408201) (lf 9002803832771928522790) (lf 96216999387271)) (node (lf 103915460059301) (lf 9371657637358869921808) (lf 103915460059301) (lf 103915460059301)) (node (lf 117111747322053) (lf 7600878308063751618604) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 792708304429219848) (lf 1990851) (lf 1990851))) (node (node (lf 1237015) (lf 3506557) (lf 7231979457584931782704) (lf 1237015)) (node (lf 35737416605713) (lf 9664659472) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388921925) (lf 954863182198292534) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478797) (lf 765693303332175884) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6509764625) (lf 107213658472488) (lf 9002893917958615629886) (lf 6509764625)) (node (lf 93696104703966975552176150) (lf 9371864807339775852568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 139646433460282) (lf 696403) (lf 696403)) (node (lf 13872496542763149099064) (lf 1099005860212703244) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1597573) (lf 14093884494345342271550) (lf 6936768483318561112078) (lf 1597573)) (node (lf 774711505958748292) (lf 1144008874291871788) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 3825655849) (lf 8264898036627138740254) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 9371864833728054919240) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110511187370117) (lf 3162407) (lf 7010528450110397169700) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 116561319788628) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 69823216607263) (lf 94569274638376) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663131) (lf 950360685974847502) (lf 1663131) (lf 1663131))) (node (node (lf 44531361898509) (lf 3359063) (lf 7010555475006696325162) (lf 44531361898509)) (node (lf 61026184060967) (lf 7084333429808762830864) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486430125394151096454) (lf 112161729380396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 6494001586253917896712) (lf 15906676901) (lf 15906676901))) (node (node (lf 84628054252196339615170568) (lf 10939924496) (lf 7231970451485188653106) (lf 84628054252196339615170568)) (node (lf 864788446778294416) (lf 7600815246673852039192) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523106831) (lf 116560447045686) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452495) (lf 846767993437601804) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 9003074035555431710734) (lf 1409392645)) (node (lf 127005875364007) (lf 13087719478) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115288719529) (lf 8264925058224903012382) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728711) (lf 116561923440716) (lf 1728711) (lf 1728711))) (node (node (lf 11476787339) (lf 3375413) (lf 6936804524210208047140) (lf 11476787339)) (node (lf 1053937981860438178) (lf 1597564) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1581121) (lf 954855485616898088) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 950360688256548912) (lf 794719) (lf 794719))) (node (node (lf 114910844559503) (lf 3309923) (lf 7231970447087142141994) (lf 114910844559503)) (node (lf 131403519221931) (lf 1008885487811117072) (lf 131403519221931) (lf 131403519221931)) (node (lf 110514274869385) (lf 8264961095818015064110) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 9002803816279254106120) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 954852741401444376) (lf 8560136028093227171896) (lf 1269899)) (node (lf 4094058533) (lf 783709906099617816) (lf 4094058533) (lf 4094058533)) (node (lf 8781650092016033906830) (lf 927851479636181050) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131123) (lf 882802288551657484) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 6567833605142233874452) (lf 4764803079)) (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 94905178115550791936065562) (lf 10603675678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288921) (lf 113258020143182) (lf 6510288921) (lf 6510288921))) (node (node (lf 43433863553039) (lf 3350935) (lf 9003056033251550101540) (lf 43433863553039)) (node (lf 26941055082509) (lf 6346391609265000529936) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953559225) (lf 1008898683830009896) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1098994319904112696) (lf 1892581) (lf 1892581))) (node (node (lf 5704425491) (lf 3408249) (lf 8707664940288851722288) (lf 5704425491)) (node (lf 131404458745999) (lf 7600977371862391160848) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 954858786836348974) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 8707800026287440527368) (lf 7315742763) (lf 7315742763))) (node (node (lf 999886538786652302) (lf 900827138461597726) (lf 8707718990081450033212) (lf 999886538786652302)) (node (lf 11363716799950966112292) (lf 10201022488) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 123709085573321) (lf 116556286296122) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 855787287454646284) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 9002866873271107174420) (lf 40134926082057)) (node (lf 101716705222823) (lf 13423370312) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823350956091) (lf 9371864810638310735902) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007699) (lf 1015928) (lf 1007699) (lf 1007699))) (node (node (lf 113811198713999) (lf 3391821) (lf 6936804525309719674918) (lf 113811198713999)) (node (lf 130304007577765) (lf 7084306408210998558736) (lf 130304007577765) (lf 130304007577765)) (node (lf 125908377247941) (lf 819749698503360556) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1062924286097981448) (lf 1876069) (lf 1876069))) (node (node (lf 3691241495) (lf 3408255) (lf 8560172052492199690288) (lf 3691241495)) (node (lf 11215841098488869093392) (lf 1143993478646005776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535388872717) (lf 1144014369366425654) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1062930883167813644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1297089471254298640) (lf 107213658980392) (lf 9003074061943710777406) (lf 1297089471254298640)) (node (lf 105015777091751) (lf 954846691940007960) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 8523833403) (lf 6125057700878335901710) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597575) (lf 17114816703) (lf 8781442890692871716878) (lf 1597575)) (node (lf 1026915284114751620) (lf 95668450836526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66524816023607) (lf 9371702681051725103134) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 954873080219074632) (lf 729111) (lf 729111))) (node (node (lf 110512261243017) (lf 3309863) (lf 6567833613938326896676) (lf 110512261243017)) (node (lf 32438747504683) (lf 15033983072) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691372703) (lf 8264925063722461151272) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 950356289404665892) (lf 6510321749) (lf 6510321749))) (node (node (lf 3288473615) (lf 3359067) (lf 6789203553321033809962) (lf 3288473615)) (node (lf 25841409253391) (lf 7084369458605781860368) (lf 25841409253391) (lf 25841409253391)) (node (lf 40136939708425) (lf 113261241024556) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 8707610875103090622472) (lf 1892455) (lf 1892455))) (node (node (lf 101715094446217) (lf 107212048367632) (lf 8781496953679609561138) (lf 101715094446217)) (node (lf 7717969971) (lf 756688308603781144) (lf 7717969971) (lf 7717969971)) (node (lf 100948774286038799349235726) (lf 123157516910646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983726) (lf 792726996127137804) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 6567779561946705330196) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 109964249595962) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105565532897448) (lf 819741997492781086) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826967) (lf 1008918475039309900) (lf 1826967) (lf 1826967))) (node (node (lf 909820593553129611) (lf 3522869) (lf 9002839860469435924516) (lf 909820593553129611)) (node (lf 1417261) (lf 139651063988344) (lf 1417261) (lf 1417261)) (node (lf 4362592305) (lf 105564391079976) (lf 4362592305) (lf 4362592305)) (node (lf 1843423) (lf 1004410480854859824) (lf 1843423) (lf 1843423))) (node (node (lf 114361021636750) (lf 3228009) (lf 8707718980185845383210) (lf 114361021636750)) (node (lf 105015240155279) (lf 1143993478645497872) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035269) (lf 954858784151781422) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 9002812823478508863496) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14832607381) (lf 10939990040) (lf 8707718987882426777656) (lf 14832607381)) (node (lf 7852154917) (lf 7379517368183718068248) (lf 7852154917) (lf 7852154917)) (node (lf 44535523155985) (lf 109959216431162) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121131093) (lf 828760191729549324) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 11208302727) (lf 3260685) (lf 9002803822876323872788) (lf 11208302727)) (node (lf 57727649128485) (lf 1008911880586788928) (lf 57727649128485) (lf 57727649128485)) (node (lf 4094124077) (lf 7822284265248361283614) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 9371954912317672259668) (lf 15101272277) (lf 15101272277))) (node (node (lf 81605370651179753903570950) (lf 3506497) (lf 6936741474914936373286) (lf 81605370651179753903570950)) (node (lf 59926672416781) (lf 7084261372214724771856) (lf 59926672416781) (lf 59926672416781)) (node (lf 565315) (lf 92367299215400) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1098994320306765886) (lf 1876131) (lf 1876131))) (node (node (lf 10268876947) (lf 3506553) (lf 7674674293757002055728) (lf 10268876947)) (node (lf 8781505959783715651726) (lf 113259361976336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302214667) (lf 9371954891426951331886) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 738668406630367244) (lf 15906726091) (lf 15906726091))) (node (node (lf 8191210140077751713934) (lf 10940039198) (lf 9002893916859104002108) (lf 8191210140077751713934)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 123153356161082) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 1062952873400696844) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 6567788577942053109796) (lf 79791760605869319544422404)) (node (lf 101716705222821) (lf 954875284275494988) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356146207) (lf 954849990474891294) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007643) (lf 846751502306869256) (lf 1007643) (lf 1007643))) (node (node (lf 113810124955783) (lf 3408207) (lf 9002839861568947552294) (lf 113810124955783)) (node (lf 8707709976289488486564) (lf 92368640737296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7822338331541218279556) (lf 11543199788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 8707502788712033533960) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268893319) (lf 3539327) (lf 8707908134668730171440) (lf 10268893319)) (node (lf 97318524526737) (lf 6715326495137909162008) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323595) (lf 864791192335286326) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307833036972) (lf 792723697592205324) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 352291) (lf 878301994438541356) (lf 9003074065242245660740) (lf 352291)) (node (lf 105015642841239) (lf 1008889887468552216) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 113262583201856) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050675347548) (lf 7674584203072756809742) (lf 14020088513050675347548) (lf 14020088513050675347548)))))) (node (node (node (node (node (lf 90117) (lf 14020088509751603462204) (lf 6789149494732342476814) (lf 90117)) (node (lf 1466531) (lf 954870334929666092) (lf 1466531) (lf 1466531)) (node (lf 9076653869361651925158) (lf 83571206193176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 123158187999296) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 110510650499207) (lf 3277089) (lf 7674593222366639472676) (lf 110510650499207)) (node (lf 128104447385737) (lf 112163273277516) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216705591) (lf 1008893186271871006) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 122606955347980) (lf 2056413) (lf 2056413))) (node (node (lf 7600842271574581174410) (lf 3211601) (lf 9002866883166711824422) (lf 7600842271574581174410)) (node (lf 1433647) (lf 7379472327789397770256) (lf 1433647) (lf 1433647)) (node (lf 5302198343) (lf 7600959372857044434988) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 9002677715489687502856) (lf 6778560549) (lf 6778560549))) (node (node (lf 12282224791) (lf 774708755769425936) (lf 9003083061446384140336) (lf 12282224791)) (node (lf 97318390276241) (lf 711652312061558808) (lf 97318390276241) (lf 97318390276241)) (node (lf 1062963875027697860) (lf 900819989354315830) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438291535) (lf 1044925280483049484) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 9002839848374808018958) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 864791194952532022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362543129) (lf 7600833264370896437278) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 13422755912) (lf 974871) (lf 974871))) (node (node (lf 7379454317793767399558) (lf 3309867) (lf 8560081973902582349860) (lf 7379454317793767399558)) (node (lf 90068884478223274941366282) (lf 123153624596547) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105015642808479) (lf 7527091329569755938856) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369933) (lf 1062972118612672548) (lf 8389369933) (lf 8389369933))) (node (node (lf 5435957261) (lf 3375457) (lf 6936804527508742930474) (lf 5435957261)) (node (lf 34637770711055) (lf 819734305072136208) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333745221) (lf 123156845821996) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 9002776794681489833992) (lf 16577798375) (lf 16577798375))) (node (node (lf 7969822186296669536392) (lf 774708756306296856) (lf 9002893911361545863218) (lf 7969822186296669536392)) (node (lf 1089971177395601554) (lf 7527046284777389129752) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858267791) (lf 12214829110) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 1044928579017981964) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 9002758786880050085908) (lf 11074183301)) (node (lf 31338833174565) (lf 1335354) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638710399019) (lf 819742001653530654) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 1144026463994871884) (lf 1777753) (lf 1777753))) (node (node (lf 81000834017446539126980612) (lf 3522871) (lf 9002857874867945439268) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 684626312090026000) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691421881) (lf 112161460944936) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517712) (lf 1098994319501459506) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10134659219) (lf 3285391) (lf 9003056036550084984874) (lf 10134659219)) (node (lf 131403384971431) (lf 864770301614358544) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 109962840309806) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 9002839845076273135624) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14765490324) (lf 107212585271320) (lf 8560226100085774745656) (lf 14765490324)) (node (lf 3825508373) (lf 819738703387082776) (lf 3825508373) (lf 3825508373)) (node (lf 44535388905489) (lf 112158239719482) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615636) (lf 846777889042399244) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208417415) (lf 3260687) (lf 9002812830075578630164) (lf 11208417415)) (node (lf 57728186064937) (lf 107215269593152) (lf 57728186064937) (lf 57728186064937)) (node (lf 8389107757) (lf 8265042151815214858270) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 1144030862041350228) (lf 14564270233) (lf 14564270233))) (node (node (lf 96216999387275) (lf 3227973) (lf 6936768496512700645414) (lf 96216999387275)) (node (lf 97318390292645) (lf 86871082516496) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734412161093) (lf 819749694074175532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 639585914816921608) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235077) (lf 3391869) (lf 8560136023695180660784) (lf 117108257235077)) (node (lf 35737416622121) (lf 1008885489422041104) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893197963) (lf 864791188308705334) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1062927584632881164) (lf 16846250155) (lf 16846250155))) (node (node (lf 6509813777) (lf 1144003926154002462) (lf 8781713131959281877052) (lf 6509813777)) (node (lf 93694038668630720082395158) (lf 9371846792941266337816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322190992) (lf 17046683706) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13872496543863466033208) (lf 1062957271447273484) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 9002776797980024717326) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 94568939716652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9076653868811560468630) (lf 6715371534432717832222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 139650862661696) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 92918464454789) (lf 3227941) (lf 6567806592340562624548) (lf 92918464454789)) (node (lf 6789194545579406164104) (lf 14228676692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 34638307647519) (lf 86869741076510) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056403) (lf 122607894986764) (lf 2056403) (lf 2056403))) (node (node (lf 9346855575561) (lf 3473749) (lf 6567833617236861780010) (lf 9346855575561)) (node (lf 61026184060971) (lf 9371720687753653223440) (lf 61026184060971) (lf 61026184060971)) (node (lf 15503794375) (lf 9371846803936382615596) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 8560027915313891016712) (lf 15638241445) (lf 15638241445))) (node (node (lf 1677893641) (lf 900827137522073616) (lf 8781478939281100046386) (lf 1677893641)) (node (lf 797232803100295312) (lf 6715371531134182948888) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1695823) (lf 918834387863830582) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 765703198936973324) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 1409359877) (lf 17047486656) (lf 9002866869972572291086) (lf 1409359877)) (node (lf 100616656707719) (lf 1008906383028650038) (lf 100616656707719) (lf 100616656707719)) (node (lf 8120639513) (lf 6715398556030482104350) (lf 8120639513) (lf 8120639513)) (node (lf 1777863) (lf 1144024264971616328) (lf 1777863) (lf 1777863))) (node (node (lf 2885787659) (lf 3244337) (lf 6936777502612443775012) (lf 2885787659)) (node (lf 129204227498123) (lf 1015843) (lf 129204227498123) (lf 129204227498123)) (node (lf 864796144030826654) (lf 9371765736944066543656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 1098994318964588586) (lf 14832804045) (lf 14832804045))) (node (node (lf 5436219409) (lf 3514795) (lf 8707691958588081111082) (lf 5436219409)) (node (lf 97318524510375) (lf 900799095143612432) (lf 97318524510375) (lf 97318524510375)) (node (lf 99135754527527676485877768) (lf 1144008871808794668) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 7010555456314998652936) (lf 16040911015) (lf 16040911015))) (node (node (lf 3959676955) (lf 878307490654584856) (lf 9003074055346641010738) (lf 3959676955)) (node (lf 3825623077) (lf 9371720692151699734552) (lf 3825623077) (lf 3825623077)) (node (lf 8191291231262545068174) (lf 954868679756480570) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 828759092217905164) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1105927) (lf 3227913) (lf 7231889370199221420052) (lf 1105927)) (node (lf 26940786663433) (lf 13087244346) (lf 26940786663433) (lf 26940786663433)) (node (lf 94905178124558541550665770) (lf 918821190502924318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 13825409102) (lf 5973385241) (lf 5973385241))) (node (node (lf 1171471) (lf 3506491) (lf 9002866882067200196644) (lf 1171471)) (node (lf 59927477723179) (lf 684626316519211024) (lf 59927477723179) (lf 59927477723179)) (node (lf 12953575609) (lf 116559507521576) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1062950674377629752) (lf 843877) (lf 843877))) (node (node (lf 12013756563) (lf 3391859) (lf 6936777509209513541680) (lf 12013756563)) (node (lf 105015105872015) (lf 109960827043856) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262138234951729288) (lf 113261375242286) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541313192) (lf 9002857859474782650376) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 86441664369572064459407374) (lf 107212987383838) (lf 9003074058645175894072) (lf 86441664369572064459407374)) (node (lf 7852236837) (lf 927825091356999704) (lf 7852236837) (lf 7852236837)) (node (lf 114912858317001) (lf 13825065018) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523817079) (lf 1044936275599491084) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 22541666230281) (lf 3375385) (lf 7010609506107596963860) (lf 22541666230281)) (node (lf 101716168335525) (lf 927851487487967304) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356244535) (lf 112160789856286) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 139653010145376) (lf 1007709) (lf 1007709))) (node (node (lf 113809185431687) (lf 3424585) (lf 6789203551122010554406) (lf 113809185431687)) (node (lf 130303739125925) (lf 6420223621556246741008) (lf 130303739125925) (lf 130303739125925)) (node (lf 125907840344261) (lf 8264961094718503436332) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 828737101985054728) (lf 1990819) (lf 1990819))) (node (node (lf 2080579607) (lf 3539325) (lf 8560145030894435418160) (lf 2080579607)) (node (lf 35737416572945) (lf 9664692240) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551710789) (lf 1008906378532044854) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429645) (lf 792714901499052044) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 6510092313) (lf 918841537642201128) (lf 8560226103384309628990) (lf 6510092313)) (node (lf 93696104730989123407757334) (lf 113259898847256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680003) (lf 7600959383852160712768) (lf 680003) (lf 680003)) (node (lf 2056315) (lf 1099008059235991564) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 7010555459613533536270) (lf 1138823)) (node (lf 1026915284316102818) (lf 1144021519279570988) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 3825655833) (lf 92369580261406) (lf 3825655833) (lf 3825655833)) (node (lf 778329) (lf 113263120072776) (lf 778329) (lf 778329))) (node (node (lf 92919001391241) (lf 3211559) (lf 8560054952304818077732) (lf 92919001391241)) (node (lf 8560118009301034123400) (lf 1144030864524427348) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96111964126363120197550110) (lf 6715398561528040243240) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2056347) (lf 1004403881503293454) (lf 2056347) (lf 2056347))) (node (node (lf 1140973577) (lf 3408215) (lf 8560081977201117233194) (lf 1140973577)) (node (lf 61027123601455) (lf 95667175669776) (lf 61027123601455) (lf 61027123601455)) (node (lf 1646665) (lf 918828890037256236) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 6789149491433807593480) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122774184073) (lf 9664225296) (lf 7674692309255023198258) (lf 84122774184073)) (node (lf 1466419) (lf 8264898033328603856920) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 954863184614424630) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 1044926379994693644) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 9003083042754686468110) (lf 2483134469)) (node (lf 127005875298439) (lf 100066497855542) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115288719513) (lf 95668115193886) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023635) (lf 954875279242330188) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 3391797) (lf 7010591500505180471332) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 17046986878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4362592317) (lf 1008898681950650408) (lf 4362592317) (lf 4362592317)) (node (lf 778319) (lf 1004403883784994864) (lf 778319) (lf 778319))) (node (node (lf 114910844559497) (lf 3342691) (lf 8560136020396645777450) (lf 114910844559497)) (node (lf 105015240155303) (lf 9664151568) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 100067235512366) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755017) (lf 6789203534629336137736) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10671579283) (lf 954870333587488792) (lf 8707709980683172020280) (lf 10671579283)) (node (lf 4094058517) (lf 783709906368053272) (lf 4094058517) (lf 4094058517)) (node (lf 1712209) (lf 954873077803057210) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 1044931877552914444) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 6789194534027151147028) (lf 2617368583)) (node (lf 57727112241161) (lf 918839888039215168) (lf 57727112241161) (lf 57727112241161)) (node (lf 1548349) (lf 86869472133150) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 123159530176596) (lf 8120901705) (lf 8120901705))) (node (node (lf 25840603750411) (lf 3375425) (lf 9003074047650059616292) (lf 25840603750411)) (node (lf 59926672416805) (lf 6420178585559972954128) (lf 59926672416805) (lf 59926672416805)) (node (lf 12953559217) (lf 11275272232) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 855787288863948860) (lf 1925349) (lf 1925349))) (node (node (lf 46730922074117) (lf 3424633) (lf 9002812845468741419056) (lf 46730922074117)) (node (lf 7010555477762724118670) (lf 112159850332176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 123156980039726) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 9003056017858387312648) (lf 7449960491) (lf 7449960491))) (node (node (lf 999903581552459926) (lf 918841536971112478) (lf 9002866895261339729980) (lf 999903581552459926)) (node (lf 11363716799950966112276) (lf 83570937249816) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 114912858284177) (lf 116556554731578) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 882808885621522444) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 79790579942186610048679940) (lf 3522841) (lf 9003074038853966594068) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 109964249989192) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356211759) (lf 113260301500446) (lf 35738356211759) (lf 35738356211759)) (node (lf 679963) (lf 17046683768) (lf 679963) (lf 679963))) (node (node (lf 96217938911371) (lf 3457357) (lf 7010591501604692099110) (lf 96217938911371)) (node (lf 130304812916909) (lf 7527028265980833103888) (lf 130304812916909) (lf 130304812916909)) (node (lf 117111747289221) (lf 9371765739143089799212) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1098953083653816328) (lf 7315726437) (lf 7315726437))) (node (node (lf 3691175943) (lf 3441023) (lf 8707746005082144538672) (lf 3691175943)) (node (lf 11215908654132681310224) (lf 1143993478646038544) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 59928551661581) (lf 7822284278442500816950) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 1098959680723648524) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1297089473536049168) (lf 107213659013160) (lf 9003083069142965534782) (lf 1297089473536049168)) (node (lf 101717107859607) (lf 954846692208443416) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 900825486644019264) (lf 1990867) (lf 1990867)) (node (lf 17114816755) (lf 6493992582353198022670) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1204363) (lf 17114783983) (lf 9002803819577788989454) (lf 1204363)) (node (lf 30239724216359) (lf 95662008385582) (lf 30239724216359) (lf 30239724216359)) (node (lf 31339772715033) (lf 6715389548831227346974) (lf 31339772715033) (lf 31339772715033)) (node (lf 680007) (lf 123158724870216) (lf 680007) (lf 680007))) (node (node (lf 6198790635083801870468) (lf 3326247) (lf 6789194542823244169252) (lf 6198790635083801870468)) (node (lf 25841543503883) (lf 123156242038880) (lf 25841543503883) (lf 25841543503883)) (node (lf 140200686117047) (lf 95668786282536) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 1004399484933111844) (lf 6510321741) (lf 6510321741))) (node (node (lf 1140957193) (lf 3391835) (lf 6936777505910978658346) (lf 1140957193)) (node (lf 61026049810471) (lf 7379517363785671557136) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874311) (lf 9371873825534146887724) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 6494019600652427411464) (lf 7449944167) (lf 7449944167))) (node (node (lf 119309428007061) (lf 107212048400400) (lf 9002857882564526833714) (lf 119309428007061)) (node (lf 3959840787) (lf 6420241640352802766872) (lf 3959840787) (lf 3959840787)) (node (lf 100949364644900102929432590) (lf 1008906380142968886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1076488969238724782) (lf 801734195516096524) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 6789140490831622602772) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 112163272884282) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105565532897432) (lf 7084369466302363254814) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023623) (lf 13691191372) (lf 2023623) (lf 2023623))) (node (node (lf 42332338626571) (lf 3359031) (lf 7010609514903689986084) (lf 42332338626571)) (node (lf 26941055131685) (lf 5829855753602429288464) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362575929) (lf 864783495485456424) (lf 4362575929) (lf 4362575929)) (node (lf 1827023) (lf 1044951123838697520) (lf 1827023) (lf 1827023))) (node (node (lf 114361021636744) (lf 3309929) (lf 9002866885365735079978) (lf 114361021636744)) (node (lf 131404458762415) (lf 7527136352371890192400) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455598217) (lf 1008901980485533742) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 6936804508817045258248) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12617728148) (lf 10201096216) (lf 9002866893062316474424) (lf 12617728148)) (node (lf 7852154901) (lf 7822239225953552613400) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412361) (lf 109959484866618) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566549) (lf 846774590507466764) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13355786375) (lf 3293453) (lf 6789203541226405904404) (lf 13355786375)) (node (lf 31338833158153) (lf 1008913531800387648) (lf 31338833158153) (lf 31338833158153)) (node (lf 8389107771) (lf 105563719991326) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 14228062292) (lf 14564368585) (lf 14564368585))) (node (node (lf 81605370723237347941498886) (lf 3522881) (lf 7010528451209908797478) (lf 81605370723237347941498886)) (node (lf 33538124849165) (lf 7379409277394614468624) (lf 33538124849165) (lf 33538124849165)) (node (lf 1614019) (lf 6715398563727063498796) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1098994320709419076) (lf 1925351) (lf 1925351))) (node (node (lf 117108257235091) (lf 3539321) (lf 8560118009296671146032) (lf 117108257235091)) (node (lf 8781505959783715618958) (lf 116557896908816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893214411) (lf 11677925422) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 765690004797243404) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080579601) (lf 13087522846) (lf 8560226102284798001212) (lf 2080579601)) (node (lf 34638441930803) (lf 864774699392434200) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556881) (lf 123153624596538) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144050111280365750) (lf 1098981670956531724) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 79791760605869320014209030) (lf 3473695) (lf 6789149506826970382372) (lf 79791760605869320014209030)) (node (lf 97318121808009) (lf 1008918479804039244) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956079) (lf 954849990743326750) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584825608356753915930) (lf 1062924286098563080) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 113811198828687) (lf 3440975) (lf 7010609516003201613862) (lf 113811198828687)) (node (lf 1062946280693907620) (lf 756683910557270032) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8412634141899923931268) (lf 94566053527596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 9002650693891923230728) (lf 7315693637) (lf 7315693637))) (node (node (lf 12282175639) (lf 878285499884830736) (lf 8781695110963702595632) (lf 12282175639)) (node (lf 106114751783081) (lf 711652307900809240) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510062301381) (lf 7527172402059630149686) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 801730896981164044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 417827) (lf 94568939208748) (lf 8707908152260916215888) (lf 417827)) (node (lf 135802505322675) (lf 1008889887736987672) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 927847084408291392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14020088513050675347516) (lf 8560027918612425900046) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 90119) (lf 2089087) (lf 6494019603950962294798) (lf 90119)) (node (lf 1351717) (lf 1008900885470511148) (lf 1351717) (lf 1351717)) (node (lf 9076653869361651925142) (lf 1143997876692516888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 1008911877701107776) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 92919001325703) (lf 3293473) (lf 8560036937906308562980) (lf 92919001325703)) (node (lf 101716705222793) (lf 13825761358) (lf 101716705222793) (lf 101716705222793)) (node (lf 34638576082975) (lf 10604183582) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810587) (lf 116010288283660) (lf 1810587) (lf 1810587))) (node (node (lf 7600842271574581174406) (lf 3375445) (lf 8707800042780114944038) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 7527046280379342618640) (lf 26941189349415) (lf 26941189349415)) (node (lf 6912811079) (lf 8265042159511796252716) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733))) (node (node (lf 12282159239) (lf 774698305241579536) (lf 6936804531906789441586) (lf 12282159239)) (node (lf 106114751766673) (lf 711652312329994264) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062970472298815690) (lf 7822338321638029361206) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438094895) (lf 1062939679260966924) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 7158066364012550996100) (lf 17114603713) (lf 8707709957593427836942) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 878307492667850806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8120705081) (lf 94568603549726) (lf 8120705081) (lf 8120705081)) (node (lf 103367511432038938879508502) (lf 13422788680) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 7379454317793767399556) (lf 3326251) (lf 8707655926492527198244) (lf 7379454317793767399556)) (node (lf 90068884532267569981440010) (lf 123158389555296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200551833775) (lf 7600878305864728363048) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305045) (lf 1098994318561935396) (lf 15101305045) (lf 15101305045))) (node (node (lf 44533509398541) (lf 3408225) (lf 7010591503803715354666) (lf 44533509398541)) (node (lf 61027123585063) (lf 819734305340571664) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259970569) (lf 11543707692) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 6567833598545164107784) (lf 15638257863) (lf 15638257863))) (node (node (lf 972878684850667656) (lf 878296495538143256) (lf 8560226096787239862322) (lf 972878684850667656)) (node (lf 133052920774802) (lf 7600833261072361553944) (lf 133052920774802) (lf 133052920774802)) (node (lf 131405666967695) (lf 139650191573046) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 1062942977795899404) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 6494019607249497178132) (lf 13221666949)) (node (lf 22542605918217) (lf 1597498) (lf 22542605918217) (lf 22542605918217)) (node (lf 33539064487979) (lf 819742001921966110) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 116562057658446) (lf 6510288981) (lf 6510288981))) (node (node (lf 9887797121270329483274) (lf 3359035) (lf 7231979450987862016036) (lf 9887797121270329483274)) (node (lf 24741897609229) (lf 7084234350616960499728) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115691421873) (lf 113260972589096) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305041) (lf 1098976173398679602) (lf 15101305041) (lf 15101305041))) (node (node (lf 10403094675) (lf 3342703) (lf 9003074050948594499626) (lf 10403094675)) (node (lf 105015105904783) (lf 9371810759746200797200) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262142083443769540) (lf 900815591039369262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 7010609499510527197192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302559) (lf 878294296917508126) (lf 8707908139066776682552) (lf 1302559)) (node (lf 7852204069) (lf 9371765728147973521432) (lf 7852204069) (lf 7852204069)) (node (lf 53331750395921) (lf 112158508154938) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615636) (lf 855785088431357964) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13356032135) (lf 3293455) (lf 6936804515414115024916) (lf 13356032135)) (node (lf 57727649128457) (lf 105564056027200) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953559213) (lf 109961766567966) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627771322520) (lf 1144030862041382996) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 113809185431691) (lf 3342661) (lf 8560081975002093977638) (lf 113809185431691)) (node (lf 103915728511147) (lf 711647914015047696) (lf 103915728511147) (lf 103915728511147)) (node (lf 97926681079912863791333380) (lf 7379517379178834346028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 666607512983797768) (lf 1925315) (lf 1925315))) (node (node (lf 14295408773) (lf 3416479) (lf 8707709976285125509168) (lf 14295408773)) (node (lf 26941189333009) (lf 1008885489690476560) (lf 26941189333009) (lf 26941189333009)) (node (lf 8634004080183119200394) (lf 900819985864540214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1098956382188716044) (lf 15772246187) (lf 15772246187))) (node (node (lf 6510092319) (lf 878301994170105896) (lf 9003074060844199149628) (lf 6510092319)) (node (lf 93696104730989123407855654) (lf 112160387203096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229322158224) (lf 8322482234) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 113643491687329514818043960) (lf 1062963868517138444) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1204357) (lf 14093884496544902398014) (lf 6567833601843698991118) (lf 1204357)) (node (lf 95119098552453) (lf 107213927415852) (lf 95119098552453) (lf 95119098552453)) (node (lf 1515577) (lf 756691602709479454) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 105561438748736) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110510650499205) (lf 3309861) (lf 6789167521225479897124) (lf 110510650499205)) (node (lf 8560118009301034123428) (lf 116559172272212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 69823216672815) (lf 1144001175227400222) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728667) (lf 134154579509260) (lf 1728667) (lf 1728667))) (node (node (lf 1140973581) (lf 3490133) (lf 6789194546121779052586) (lf 1140973581)) (node (lf 34637904994343) (lf 6715398548333900709904) (lf 34637904994343) (lf 34637904994343)) (node (lf 13490512007) (lf 7600977387255553949740) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 9002749773083725561864) (lf 16443613413) (lf 16443613413))) (node (node (lf 3825410069) (lf 918841536031588368) (lf 9002839868166017318962) (lf 3825410069)) (node (lf 864788446912544912) (lf 756688304174596120) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535523139655) (lf 113261912113206) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773485263) (lf 792724797103849484) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2483101701) (lf 17047486656) (lf 8707800029585975410702) (lf 2483101701)) (node (lf 127005875314855) (lf 1008913531129298998) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524816023577) (lf 783713200473751582) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 113263388508236) (lf 2023641) (lf 2023641))) (node (node (lf 2885804043) (lf 3309873) (lf 8707664933691781955620) (lf 2885804043)) (node (lf 129204361715851) (lf 1335420) (lf 129204361715851) (lf 129204361715851)) (node (lf 1144019871287656622) (lf 900812289283145768) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810645) (lf 950357389721616432) (lf 1810645) (lf 1810645))) (node (node (lf 97316511015049) (lf 3162467) (lf 9002839863767970807850) (lf 97316511015049)) (node (lf 105015240155307) (lf 918813493921529872) (lf 105015240155307) (lf 105015240155307)) (node (lf 99135754527527676485861384) (lf 819750793585803310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 8560081958509419560968) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302683) (lf 900827138058944536) (lf 7010609525898806263864) (lf 1302683)) (node (lf 3825623061) (lf 7379481339386699038744) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092566125297806) (lf 12885426234) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 846773490995822604) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3260681) (lf 8707628896098669903892) (lf 1006706695)) (node (lf 57727649128487) (lf 139648916504634) (lf 57727649128487) (lf 57727649128487)) (node (lf 94905178124558541550665754) (lf 954849988058759198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288969) (lf 13825441870) (lf 6510288969) (lf 6510288969))) (node (node (lf 25840603766799) (lf 3522875) (lf 8707800041680603316260) (lf 25840603766799)) (node (lf 59926403964941) (lf 9371630615761105649680) (lf 59926403964941) (lf 59926403964941)) (node (lf 12953575601) (lf 954855488033030184) (lf 12953575601) (lf 12953575601)) (node (lf 876647) (lf 1062965522885083192) (lf 876647) (lf 876647))) (node (node (lf 1220629) (lf 3252619) (lf 7010564485504485965872) (lf 1220629)) (node (lf 131404458746023) (lf 900799098364952592) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262142083443769480) (lf 116559910174766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108407095464) (lf 8707718961494147710984) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 105014032031887) (lf 864780749256523806) (lf 9003083065844430651448) (lf 105014032031887)) (node (lf 7852236821) (lf 954846689523875864) (lf 7852236821) (lf 7852236821)) (node (lf 123709085573325) (lf 1008922871206674490) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 1062950674377408524) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 8707709960891962720276) (lf 40133852274697)) (node (lf 92919941079177) (lf 1008916278633300040) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356244527) (lf 918821193455861790) (lf 35738356244527) (lf 35738356244527)) (node (lf 761883) (lf 123153624793184) (lf 761883) (lf 761883))) (node (node (lf 96217938927759) (lf 3457353) (lf 6936777503711955402790) (lf 96217938927759)) (node (lf 130304812884139) (lf 6715371526736136437776) (lf 130304812884139) (lf 130304812884139)) (node (lf 125908377215173) (lf 100067101294636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 846751500762972168) (lf 1597603) (lf 1597603))) (node (node (lf 3691192343) (lf 3359103) (lf 8707718983484380266544) (lf 3691192343)) (node (lf 91880723694654925561987088) (lf 139647641436176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 42336231399437) (lf 12214288438) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 801722100888010764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6510092305) (lf 11275624488) (lf 9002947961154144174142) (lf 6510092305)) (node (lf 105015777091763) (lf 8265096191712208519192) (lf 105015777091763) (lf 105015777091763)) (node (lf 942163) (lf 7822320312737077985344) (lf 942163) (lf 942163)) (node (lf 8523849851) (lf 1099009158747635724) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1204359) (lf 17114816759) (lf 7674638246268285353998) (lf 1204359)) (node (lf 8412490009117514285188) (lf 819750800632234030) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8120639543) (lf 756691606870229022) (lf 8120639543) (lf 8120639543)) (node (lf 729159) (lf 8265096218100487585864) (lf 729159) (lf 729159))) (node (node (lf 110511187435657) (lf 3227943) (lf 8707628904894762926116) (lf 110511187435657)) (node (lf 8560118009301034107016) (lf 1144030866671910996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96114251527134608856891438) (lf 783718698031890472) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9224371956932425629850) (lf 1098994317085540366) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 26939175854089) (lf 3424599) (lf 8707655929791062081578) (lf 26939175854089)) (node (lf 61026184060943) (lf 783705508321542160) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453701) (lf 9371864818334892130348) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 6936723444023752441864) (lf 16443547813) (lf 16443547813))) (node (node (lf 101715094462613) (lf 13087408144) (lf 8560136024794692288562) (lf 101715094462613)) (node (lf 3959873587) (lf 92369177608216) (lf 3959873587) (lf 3959873587)) (node (lf 61028197556239) (lf 954863184882860086) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 1062940778772611084) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 6272631656766815633428) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 105564055535674) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101717107875993) (lf 783713204634501150) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 954875279510765644) (lf 1728663) (lf 1728663))) (node (node (lf 11476885643) (lf 3424565) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 1053936882281627786) (lf 17047249022) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 35738356228145) (lf 11274764328) (lf 35738356228145) (lf 35738356228145)) (node (lf 1040479) (lf 950362887279837232) (lf 1040479) (lf 1040479))) (node (node (lf 96766755192968) (lf 3178857) (lf 8707709972986590625834) (lf 96766755192968)) (node (lf 97318524477583) (lf 79172890738704) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 819750797746552878) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 6936777487219280986120) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671579275) (lf 1008913529116033048) (lf 9002857885863061717048) (lf 10671579275)) (node (lf 7852236851) (lf 819738698957897752) (lf 7852236851) (lf 7852236851)) (node (lf 44535523156041) (lf 1008916274136809530) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389599349) (lf 1062946276330831884) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 8560081965106489327636) (lf 9597689991)) (node (lf 31339370061861) (lf 918841539252813888) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362575931) (lf 86869740568606) (lf 4362575931) (lf 4362575931)) (node (lf 5973286937) (lf 1008922872817385556) (lf 5973286937) (lf 5973286937))) (node (node (lf 43433863667727) (lf 3408193) (lf 6567806593440074252326) (lf 43433863667727)) (node (lf 33538393350157) (lf 6715326490739862650896) (lf 33538393350157) (lf 33538393350157)) (node (lf 12953526449) (lf 11275305000) (lf 12953526449) (lf 12953526449)) (node (lf 1990885) (lf 1062965523153518652) (lf 1990885) (lf 1990885))) (node (node (lf 5704458261) (lf 3449251) (lf 6936804530807277813808) (lf 5704458261)) (node (lf 8781505959783715651750) (lf 918813496874467344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 1008901982096457774) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 8781713103371979554824) (lf 16040960235) (lf 16040960235))) (node (node (lf 999903581552459918) (lf 1008895937332641822) (lf 8560172059089269456956) (lf 999903581552459918)) (node (lf 11363716797751540088852) (lf 83571205685272) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 123709085573265) (lf 1144030862041055290) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783975) (lf 936852081955274764) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 6272640672762163413028) (lf 79791760533807327459983364)) (node (lf 128104984289447) (lf 1144024267454660680) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356211743) (lf 8265096195010743402526) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 17046683772) (lf 1007691) (lf 1007691))) (node (node (lf 113810124955787) (lf 3490125) (lf 8560118003799113007142) (lf 113810124955787)) (node (lf 130304812884133) (lf 7600815242275805528080) (lf 130304812884133) (lf 130304812884133)) (node (lf 125908377182341) (lf 900814488306401324) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852597349) (lf 6493893499862860808200) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268893331) (lf 3473791) (lf 9002893910262034235440) (lf 10268893331)) (node (lf 97318524526761) (lf 6198817661073102192664) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947140) (lf 105565330604086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233580) (lf 747687700647411724) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 303139) (lf 783720904101576748) (lf 8707800059272789360708) (lf 303139)) (node (lf 135802102669479) (lf 9371900836136794882072) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 7822338327135587500096) (lf 1728659) (lf 1728659)) (node (lf 17114816747) (lf 6936714440123032567822) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1335435) (lf 17114783935) (lf 6936777490517815869454) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 11678277678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66524279136297) (lf 774706001218994206) (lf 66524279136297) (lf 66524279136297)) (node (lf 974931) (lf 1008916275747618888) (lf 974931) (lf 974931))) (node (node (lf 7379382255801213173892) (lf 3162411) (lf 6936768495413189017636) (lf 7379382255801213173892)) (node (lf 58827026571307) (lf 123158389522528) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115691307167) (lf 9371729708147047514152) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389402717) (lf 950357388916310052) (lf 8389402717) (lf 8389402717))) (node (node (lf 26939175837705) (lf 3440987) (lf 7010564482205951082538) (lf 26939175837705)) (node (lf 34637770743823) (lf 7527091316375616405520) (lf 34637770743823) (lf 34637770743823)) (node (lf 57729259986953) (lf 116559775957036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 6789167505832317108232) (lf 7047274535) (lf 7047274535))) (node (node (lf 828746454143238280) (lf 1144021517400522768) (lf 7231979458684443410482) (lf 828746454143238280)) (node (lf 133602945163411) (lf 6715389545532692463640) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644899552838074382) (lf 1008906380411404342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696787118) (lf 828755793682972684) (lf 1144045712696787118) (lf 1144045712696787118)))) (node (node (node (lf 10000343173) (lf 3293443) (lf 6936714443421567451156) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 116561319460922) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101717040758936) (lf 7822239229252087496734) (lf 101717040758936) (lf 101717040758936)) (node (lf 1630359) (lf 13691224140) (lf 1630359) (lf 1630359))) (node (node (lf 42334217707533) (lf 3408183) (lf 7674692301558441803812) (lf 42334217707533)) (node (lf 33538393350187) (lf 6198790635077291409424) (lf 33538393350187) (lf 33538393350187)) (node (lf 4362575921) (lf 7527172394363048755240) (lf 4362575921) (lf 4362575921)) (node (lf 2089183) (lf 1062965522348212272) (lf 2089183) (lf 2089183))) (node (node (lf 1204243) (lf 3342697) (lf 9002893906963499352106) (lf 1204243)) (node (lf 131403519221903) (lf 8265006115321614434320) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595131529) (lf 11677417518) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757367775272) (lf 7010591485112017682440) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14765211796) (lf 13087473688) (lf 8560172056890246201400) (lf 14765211796)) (node (lf 4094107685) (lf 8264961083723387158552) (lf 4094107685) (lf 4094107685)) (node (lf 44535523123217) (lf 954875276826345530) (lf 44535523123217) (lf 44535523123217)) (node (lf 134706416615636) (lf 936846584397053964) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 6936777493816350752788) (lf 10134610055)) (node (lf 57728185999397) (lf 12886237248) (lf 57728185999397) (lf 57728185999397)) (node (lf 68723570860077) (lf 864777997927317534) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 14228095060) (lf 14564368537) (lf 14564368537))) (node (node (lf 81605370723245044590043146) (lf 3547567) (lf 8707628905994274553894) (lf 81605370723245044590043146)) (node (lf 59927477723173) (lf 7526983229984559317008) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630403) (lf 783720897055146028) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1062965524495695952) (lf 1990887) (lf 1990887))) (node (node (lf 14295408787) (lf 3187075) (lf 8707691961886615994416) (lf 14295408787)) (node (lf 1450033) (lf 954842293893496848) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 11677958190) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 792711602964119564) (lf 16846282987) (lf 16846282987))) (node (node (lf 4362330137) (lf 107212987891742) (lf 8707800054874742849596) (lf 4362330137)) (node (lf 31339772796967) (lf 7822320290746845429784) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085524113) (lf 1144037459110920250) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528306077753) (lf 936853181466918924) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 79791760605869320014209028) (lf 3490079) (lf 6936723459416915230756) (lf 79791760605869320014209028)) (node (lf 128104984289445) (lf 13691805772) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956063) (lf 9371900839435329765406) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827037) (lf 1062924286098661384) (lf 1827037) (lf 1827037))) (node (node (lf 6420178585566483398790) (lf 3457359) (lf 8560136018197622521894) (lf 6420178585566483398790)) (node (lf 1062952877965025450) (lf 9371702673355143708688) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8412670170696942895236) (lf 1144008871808286764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 6272559592575707807752) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671546515) (lf 734173610343907344) (lf 9003056039848619868208) (lf 10671546515)) (node (lf 97318524493969) (lf 7822131139562495524888) (lf 97318524493969) (lf 97318524493969)) (node (lf 130306155323589) (lf 8265042165009354391606) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307430383788) (lf 828752495148040204) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1351843) (lf 107213926907948) (lf 8781713142954398154832) (lf 1351843)) (node (lf 105015642742935) (lf 10201530392) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 116561118134336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14020088513050675216444) (lf 8707601871202370748430) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 69827243663423) (lf 6789167509130851991566) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 11544059948) (lf 3020234789) (lf 3020234789)) (node (lf 9076626847213796245654) (lf 1143997876692549656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 12885884992) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110511187370119) (lf 3178789) (lf 8707610890496253411364) (lf 110511187370119)) (node (lf 128105521225897) (lf 13826023502) (lf 128105521225897) (lf 128105521225897)) (node (lf 69823216705583) (lf 10604216350) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826971) (lf 116010422517772) (lf 1826971) (lf 1826971))) (node (node (lf 7600842271574514024582) (lf 3391829) (lf 9003056034351061729318) (lf 7600842271574514024582)) (node (lf 34637904994347) (lf 94567664025616) (lf 34637904994347) (lf 34637904994347)) (node (lf 4899528711) (lf 109962706092076) (lf 4899528711) (lf 4899528711)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645))) (node (node (lf 6715326495144419672198) (lf 864780748316999696) (lf 7010591508201761865778) (lf 6715326495144419672198)) (node (lf 106114751733905) (lf 9371657641756916432920) (lf 106114751733905) (lf 106114751733905)) (node (lf 1062970472097464516) (lf 8265060179407863906358) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584176538450182190) (lf 1071946878649925644) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1089541) (lf 2080992) (lf 9002857862773317533710) (lf 1089541)) (node (lf 100617059377319) (lf 918834390481076278) (lf 100617059377319) (lf 100617059377319)) (node (lf 3825541145) (lf 774706005379743774) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 139651399532616) (lf 1777875) (lf 1777875))) (node (node (lf 1138699) (lf 3178801) (lf 9002803831672416895012) (lf 1138699)) (node (lf 96218878664843) (lf 1335416) (lf 96218878664843) (lf 96218878664843)) (node (lf 140200551833759) (lf 8264961092519480180776) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 950356289538883622) (lf 15101305037) (lf 15101305037))) (node (node (lf 3288473609) (lf 3440993) (lf 7231952432688632627242) (lf 3288473609)) (node (lf 61026049777679) (lf 9371765723749927010320) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 11543740460) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 6789194527430081380360) (lf 15638257831) (lf 15638257831))) (node (node (lf 972878684850651272) (lf 878301993096364056) (lf 8707800049377184710706) (lf 972878684850651272)) (node (lf 1089971177395601554) (lf 94568200896536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813078204559) (lf 100063880609846) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1098971775351734284) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 6567806583544469602324) (lf 13221798021)) (node (lf 57727112241189) (lf 13087211578) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576115755) (lf 9371765731446508404766) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 954876378753957966) (lf 5973385289) (lf 5973385289))) (node (node (lf 9887797121270128132100) (lf 3391803) (lf 8560145024297365651492) (lf 9887797121270128132100)) (node (lf 59926403964965) (lf 83572547584016) (lf 59926403964965) (lf 59926403964965)) (node (lf 12953575613) (lf 9371873823335123632168) (lf 12953575613) (lf 12953575613)) (node (lf 15101272273) (lf 846777890585935928) (lf 15101272273) (lf 15101272273))) (node (node (lf 12013707411) (lf 3482023) (lf 9003083058147849257002) (lf 12013707411)) (node (lf 131404458746027) (lf 7527172381168909221904) (lf 131404458746027) (lf 131404458746027)) (node (lf 7969930299079227113608) (lf 7600977388355065577518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542568) (lf 8560136001704948105224) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 4228112407) (lf 774708756708950046) (lf 8781695115361749106744) (lf 4228112407)) (node (lf 7852204053) (lf 900803493190123544) (lf 7852204053) (lf 7852204053)) (node (lf 53331750363153) (lf 1144026463994478650) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443539668) (lf 882806686598234124) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 1122313) (lf 3391763) (lf 8707691946493453205524) (lf 1122313)) (node (lf 57728185999369) (lf 1144019869408149568) (lf 57728185999369) (lf 57728185999369)) (node (lf 12886450348) (lf 900806794946347038) (lf 12886450348) (lf 12886450348)) (node (lf 778333) (lf 15033368672) (lf 778333) (lf 778333))) (node (node (lf 87420906365063) (lf 3375433) (lf 8707655927592038826022) (lf 87420906365063)) (node (lf 130304007577771) (lf 711647914283483152) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115941660810297348) (lf 7527091331768779194412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 765686706262343688) (lf 1925283) (lf 1925283))) (node (node (lf 954846693886673028) (lf 3441021) (lf 9002857881465015205936) (lf 954846693886673028)) (node (lf 35737416622097) (lf 9371954874934276915216) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 918834384642457654) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 738671705165299724) (lf 1941613) (lf 1941613))) (node (node (lf 4362280977) (lf 92369915953192) (lf 8707746012778725933118) (lf 4362280977)) (node (lf 93696104730989123407855638) (lf 918817895189413912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229187940496) (lf 139646433427514) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13872496543862660726840) (lf 1062977062656868364) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1335429) (lf 14093884496544365527102) (lf 6789194530728616263694) (lf 1335429)) (node (lf 125905692598437) (lf 107213927448620) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543159) (lf 7822176178857304195102) (lf 4362543159) (lf 4362543159)) (node (lf 9002984002601856041108) (lf 112163608428616) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 92919001325701) (lf 3326245) (lf 6936741473815424745508) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 116561319755860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 69823216672799) (lf 1144001175227432990) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 950356287928270862) (lf 2056395) (lf 2056395))) (node (node (lf 26939175854093) (lf 3539285) (lf 6936768498711723900970) (lf 26939175854093)) (node (lf 26941189316623) (lf 783705503892357136) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165191) (lf 8265060173910305767468) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 6272640657369000624136) (lf 15906676933) (lf 15906676933))) (node (node (lf 3825410057) (lf 1008913528579162128) (lf 7010609522600271380530) (lf 3825410057)) (node (lf 864788446912512144) (lf 7084306412609045069848) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 44535523139599) (lf 8265096208204882935862) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203773485231) (lf 828753594659684364) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630585349) (lf 1835200) (lf 9003056021156922195982) (lf 4630585349)) (node (lf 100617059360903) (lf 12215148598) (lf 100617059360903) (lf 100617059360903)) (node (lf 66524279021593) (lf 7084333437505344225310) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777815) (lf 8265096220299510841420) (lf 1777815) (lf 1777815))) (node (node (lf 10403045515) (lf 3326257) (lf 9002812838871671652388) (lf 10403045515)) (node (lf 783720904639398026) (lf 1015875) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1144019320927797406) (lf 918826688061063208) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810637) (lf 1004400585250062384) (lf 1810637) (lf 1810637))) (node (node (lf 114908697059465) (lf 3228003) (lf 7010609518202224869418) (lf 114908697059465)) (node (lf 97318524510351) (lf 954842291477364752) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455614661) (lf 7084369475098456277038) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8707655911099364409352) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269907) (lf 918841536568459288) (lf 7231970454783723536440) (lf 1269907)) (node (lf 7852204083) (lf 95667712540696) (lf 7852204083) (lf 7852204083)) (node (lf 8781650092566125265038) (lf 918844280247222330) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306159701) (lf 855780690384781324) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 9002776801278559600660) (lf 2617319431)) (node (lf 31338833174537) (lf 139651063988282) (lf 31338833174537) (lf 31338833174537)) (node (lf 94905178124558541550600218) (lf 1008893184392511518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967257) (lf 139651802185806) (lf 8120967257) (lf 8120967257))) (node (node (lf 43432789811215) (lf 3277119) (lf 8707908128071660404772) (lf 43432789811215)) (node (lf 33538393350181) (lf 6198817656675055681552) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115557171377) (lf 123156577386536) (lf 106115557171377) (lf 106115557171377)) (node (lf 106994141370981130044981282) (lf 1062972119954849848) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 46730922074131) (lf 3375481) (lf 7674647272159237783600) (lf 46730922074131)) (node (lf 131403384938639) (lf 9371846788543219826704) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443753096) (lf 954858786567913518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 105014031999119) (lf 878307491057238046) (lf 7231979464182001549372) (lf 105014031999119)) (node (lf 7852040213) (lf 1008889885857628184) (lf 7852040213) (lf 7852040213)) (node (lf 114912858316945) (lf 14227767354) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800631) (lf 1098979471933243404) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40134926016521) (lf 3473689) (lf 9002857866071852417044) (lf 40134926016521)) (node (lf 128104447402149) (lf 13423108168) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356244511) (lf 918821193724297246) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 1144037459111149664) (lf 680011) (lf 680011))) (node (node (lf 113810124972175) (lf 3375437) (lf 7010564480006927826982) (lf 113810124972175)) (node (lf 103915728511141) (lf 756683906128085008) (lf 103915728511141) (lf 103915728511141)) (node (lf 117111478853765) (lf 819749698234925100) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 855758700151930888) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3691175955) (lf 3383707) (lf 9002866888664269963312) (lf 3691175955)) (node (lf 11215908654132681343016) (lf 79173159682064) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 59928820162629) (lf 100063880101942) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 828743699054886924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1297071879068254224) (lf 13087604776) (lf 9003056047545201262654) (lf 1297071879068254224)) (node (lf 101717107957927) (lf 116558433779736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 8265042170506912530496) (lf 1745107) (lf 1745107)) (node (lf 8389615675) (lf 6493920524759159963662) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335431) (lf 17114816751) (lf 8707655914397899292686) (lf 1335431)) (node (lf 1026913085091496068) (lf 878301994572759086) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35737953558553) (lf 756691607138664478) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 116561655005256) (lf 974937) (lf 974937))) (node (node (lf 110512261177481) (lf 3260711) (lf 9002776810074652622884) (lf 110512261177481)) (node (lf 1400875) (lf 15033720928) (lf 1400875) (lf 1400875)) (node (lf 106115691372719) (lf 7084333443002902364200) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 1004396186398179364) (lf 1810525) (lf 1810525))) (node (node (lf 44531361898505) (lf 3490135) (lf 9002803834970951778346) (lf 44531361898505)) (node (lf 34637770743847) (lf 819734300911386640) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259987013) (lf 8265069181109560524844) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845))) (node (node (lf 101715094462601) (lf 89619862323216) (lf 8707709977384637136946) (lf 101715094462601)) (node (lf 3691405331) (lf 756688308335345688) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929465414) (lf 9371900852629469298742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 1098969576328445964) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 6493992585651732906004) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 109962102112314) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115288604825) (lf 783713204902936606) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827015) (lf 123158993305676) (lf 1827015) (lf 1827015))) (node (node (lf 13624500363) (lf 3506485) (lf 8707691955289546227748) (lf 13624500363)) (node (lf 1053937981793255562) (lf 13087244408) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 4362592313) (lf 1144006672785031208) (lf 4362592313) (lf 4362592313)) (node (lf 778271) (lf 950367285326413872) (lf 778271) (lf 778271))) (node (node (lf 114358941237384) (lf 3211625) (lf 9002857878166480322602) (lf 114358941237384)) (node (lf 131403519221927) (lf 79173159174160) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 864786790262194222) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004648) (lf 7010564463514253410312) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12684845205) (lf 10200834072) (lf 8560145035292481929272) (lf 12684845205)) (node (lf 3422855189) (lf 7084369463003828371480) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412365) (lf 13422362682) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306045013) (lf 1098975073886666764) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 8707655917696434176020) (lf 10134560903)) (node (lf 26940786647049) (lf 954868685058244672) (lf 26940786647049) (lf 26940786647049)) (node (lf 68723839311931) (lf 1144001175226892318) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901657) (lf 1008922873085821012) (lf 8120901657) (lf 8120901657))) (node (node (lf 81604190059559036492267526) (lf 3440961) (lf 6789167522324991524902) (lf 81604190059559036492267526)) (node (lf 59927477755949) (lf 711647909854298128) (lf 59927477755949) (lf 59927477755949)) (node (lf 869299194305118384) (lf 139649252048936) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 1062972120223285308) (lf 1876163) (lf 1876163))) (node (node (lf 10182981044251920580612) (lf 3473785) (lf 7010591507102250238000) (lf 10182981044251920580612)) (node (lf 8781442908838841073806) (lf 9371864802941729341456) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5167996939) (lf 1008901982364893230) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 9003074032256896827400) (lf 16846266603) (lf 16846266603))) (node (node (lf 999903581552427150) (lf 1008913529518686238) (lf 8707746011679214305340) (lf 999903581552427150)) (node (lf 11363716799950965997588) (lf 1143997876692008984) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709085556937) (lf 15033172026) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783927) (lf 1044938474622779404) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 79791760605864921497911300) (lf 3408159) (lf 6494001601647080685604) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 927853686511222860) (lf 128105521160359) (lf 128105521160359)) (node (lf 69823350956087) (lf 116558836432926) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 950356287525617672) (lf 614427) (lf 614427))) (node (node (lf 96217938911367) (lf 3359055) (lf 8707691956389057855526) (lf 96217938911367)) (node (lf 846773498580123812) (lf 8264898028930557345808) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8412670172896167502018) (lf 918828887084318764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 6936615357632695353352) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671562903) (lf 3506559) (lf 9002947953457562779696) (lf 10671562903)) (node (lf 106114751783085) (lf 6346391613663047041048) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 864791192066850870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 765702099425329164) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 319523) (lf 819749701120606252) (lf 9003056050843736145988) (lf 319523)) (node (lf 105015642841255) (lf 123155503644696) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 112163071557696) (lf 1744981) (lf 1744981)) (node (lf 139654823035114) (lf 7231862345302922264590) (lf 139654823035114) (lf 139654823035114))))) (node (node (node (node (lf 1597579) (lf 17114718399) (lf 8560117990604973473806) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 13087653934) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 66524279136281) (lf 7379472335485979164702) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 1008916276016054344) (lf 974919) (lf 974919))) (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7010555471708161441828) (lf 7379454313395251101828)) (node (lf 90067113590792198824411146) (lf 123153624596515) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140200686117039) (lf 819747495050919976) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820749) (lf 950360687451242532) (lf 6241820749) (lf 6241820749))) (node (node (lf 44531361882121) (lf 3490139) (lf 8707664936990316838954) (lf 44531361882121)) (node (lf 61027123585067) (lf 8264961079325340647440) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729796874309) (lf 954857687056285740) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 6936741458422261956616) (lf 7449927719) (lf 7449927719))) (node (node (lf 972861642219094152) (lf 734173610880778264) (lf 8707718984583891894322) (lf 972861642219094152)) (node (lf 100067571941522) (lf 774702702684110872) (lf 100067571941522) (lf 100067571941522)) (node (lf 131405666967755) (lf 9371954895824997842998) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712428351662) (lf 846770192460890124) (lf 1144045712428351662) (lf 1144045712428351662)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 8707601874500905631764) (lf 11074084997)) (node (lf 1384489) (lf 123156241842234) (lf 1384489) (lf 1384489)) (node (lf 105565532782744) (lf 8264961087021922041886) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023575) (lf 139651667968076) (lf 2023575) (lf 2023575))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 8560136017098110894116) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 6346364587667236257808) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362543153) (lf 109962437656616) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 1098994319367241776) (lf 1826975) (lf 1826975))) (node (node (lf 3422724115) (lf 3244397) (lf 8707800044979138199594) (lf 3422724115)) (node (lf 105015105904807) (lf 105562780467216) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107668971721) (lf 95665565155374) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757233557544) (lf 8560117987306438590472) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 120958896783508) (lf 89620399194136) (lf 8707746009480191049784) (lf 120958896783508)) (node (lf 4094107669) (lf 100065759117336) (lf 4094107669) (lf 4094107669)) (node (lf 53331750412305) (lf 1008918473160097850) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443654372) (lf 1062947375842476044) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 11208351879) (lf 3211535) (lf 7010564470111323176980) (lf 11208351879)) (node (lf 57727112224777) (lf 13087801408) (lf 57727112224777) (lf 57727112224777)) (node (lf 8389140541) (lf 864777998195752990) (lf 8389140541) (lf 8389140541)) (node (lf 15101272265) (lf 139652204838996) (lf 15101272265) (lf 15101272265))) (node (node (lf 81605370723245044590043142) (lf 3178821) (lf 6567833615037838524454) (lf 81605370723245044590043142)) (node (lf 59926403915789) (lf 7822131135164449013776) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663171) (lf 95669054717996) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1099005860212703315) (lf 1892547) (lf 1892547))) (node (node (lf 10268876933) (lf 3219847) (lf 9002839867066505691184) (lf 10268876933)) (node (lf 35737416622125) (lf 954842294161932304) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 139649654702126) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 846754799297871884) (lf 16040943819) (lf 16040943819))) (node (node (lf 6509813785) (lf 89620801880094) (lf 8707908141265799938108) (lf 6509813785)) (node (lf 34638441930791) (lf 8265042148516679974936) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 983098) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13872496543863466164312) (lf 1062953972912341004) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 84122371432583) (lf 3211553) (lf 7010510435711887654948) (lf 84122371432583)) (node (lf 101716168319113) (lf 112163273244748) (lf 101716168319113) (lf 101716168319113)) (node (lf 34638576148527) (lf 123155906297886) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810643) (lf 116009482878988) (lf 1810643) (lf 1810643))) (node (node (lf 7600770206283894702214) (lf 3490127) (lf 8707709970787567370278) (lf 7600770206283894702214)) (node (lf 1062952877763674276) (lf 6715389541134645952528) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8412670172895966150788) (lf 105564659515436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 6936642379230459625480) (lf 7852564549) (lf 7852564549))) (node (node (lf 12282159251) (lf 878288798419763216) (lf 8781713125362212110384) (lf 12282159251)) (node (lf 106114751783057) (lf 8264852997332330070040) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854109071898132676) (lf 109963377180726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 846766893925957644) (lf 1957999) (lf 1957999))) (node (node (lf 1368227) (lf 900814494413422636) (lf 9003074085033454960744) (lf 1368227)) (node (lf 135802505322663) (lf 10201563160) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 954868682172563520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14020088513050138345532) (lf 9002749776382260445198) (lf 14020088513050138345532) (lf 14020088513050138345532)))))))
set_option maxRecDepth 524288 in
private def p36356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d66281891192de244431253578fa21f5437752758bde49d246dc8dd11b54d564ba88fd928e23f29a9c7b50fc54d463e6841524214d3e0d6932ca69b1c9c3a4534b807a01fc9a4d23103814d1e0798024a5a717bc96953458d4e176c364534387ce22fe4aa88bea683234c260533f8d7a1284906533d8fea1fcc37747ab8be61fcc3d5533b81de16aa306c5ef0c1918262748608a6731abc2e7855b0b014cde3828774a66b17bc3044929925624a2052c50d0c81028e051800901491e3e3c787930ddd4cc61ec848126614cce3f784570ff94cc61d0845b072a463a997c41307cd4cb635f84992657060c0e9532980fe02249185327835a0702920c18124814c960da80e103a1230e46e88c2a647117c9805309a612241a990c96f12d94c7e35a87cf08ee203298ec161037d4c6e35a87cf091e203298cc7cf08ee4c3298bc15f02b2009298ac5090a994c4e4b28962921324243fe895512cd4c461ca83d2a61f2554484530d8d6a1fb4980880d2617258c984c96512e14c1e0bb81a0a45348a44b1487d925621f2982c92912562562981c17b0fae1012980c7ed0ff91df635c877c841706d40e9403b8076082a97fc65b0d5a182a97ec6ab09d2182a97dc077112322444ae8846a5f31cbc3968640a5ef1d843cc52b383fe1cbc95952d183fe10e41fa86410e5e4b4292ac6e30dce495297ac95910e324ac43852b58e264ad2979c7050e8d4bc63868774854307d422382c705414bbe36e87bea5db1b8c3df52e58e4e4b92975c0b50d294aee10192baa5d312dc0e481eea5cf1b8c3ba52e580be08f2971c70525c31c9c13a8746a5bf134c233526d840649b296ec81f10514b6e3a98321015a0a8a96cc3350e4e09d494e52d7828e0e7e101839ea5ab02b418c82a2a5a71a9430652d180ca08e2967c167259b1ab40e052cb81620cbc15952c9a52e221a963c2030daa0e8a962c70d0f7d4b0e38387bea583143401252bf89b217e427343a784060e9a95ec2030db61b8c11e83a7802a0e9a95dc013003608f436e83a6a5731c1c94552b78cb6190295ac6070f8d4ace032823aa467011491949399156253449c485592be2152958c96f129d4abe450883b24c120c64188006906f20dc42a80bea5431c84950436d91222574453836c906b20d400352ad8e221dd2902d28f06e521ce0fe9204908b2114439421783fa1c2c10b52ab8e224aa60fe8216a54f1c9c3a352a580c2190227fc4db09fd4a8e0328640a543207c3cc529f8e421d2294ec05f04714a6e42a895f11514a6638a821383fa084a94bc95d112124ce0fe80470e2e085a44ac7210e8d20ee41d8894907f1b3c41f89329107250c44142a18ea20a8294ac77325271d5c3ac8694a52306e434a528f9122257445342338dde009411986ef004a1f64946c185081108660fe87150f4e086400683a2a5171e9c3df526983fa49a21b7c4b506dd4a26449889f92be227a93dc26903fa0cac94482150da21b4c93d52898012002c11c86db05654a1e0fe800b04314a160fe8218a5072274429526383fa498a940c4db008e1c5c27d527f89b6011c38b84fca4fb07f43858212913b257444e527b8472004c15945898c5e10222c1c5890d02160a93cc4db09fe0094357855f0b09216e490885aa4ef196c93ac6ad0c1920ce419889ca4cb215c471c94d11c520ce4199264a4e7052c0dd421183fa0842938c1fd008e1c5c10a493f927e222e4a6888aa4df1d9405b82b4a4db051c935c7a7074949a638a87a7074a003410c52678eb61dea932c853018d24be41d892f0d9d498e1cf83a1001a1b5410c477d8d4a196436447798ef21b4c3be526183f2014c18c822090eb25bc43a525f8e121d1292ec6910b010416312887912aa2452081c1030026041292dcc8516d2033c72552598f4e1f0a928d25924a22d4c2da8b58a4b32d2c70785b91c25495e1019255835e0e92929cb5d0f762dba928c5c30b7a38b2927c04f0e3a0882926c203246200940a381bca4970a4c145870b0e894926059869491db02c43ad82b69087254c4aa88d68e9b1d34632484192ae2564420884311da21c429586210321491e4ab9245928e23b2921c6b90cbe1774364524181ce48e23a6cc130e6a32123a5c74d0da21d2a91fc6b90bde1964320523d849a0904785523b8d7217342ad85aaa47306b40e852218d76488291bc3431d731d843cd4eb79d723adc3205235874e1b8c15b454f836a00922a4c54f0c561522919c4db0c0e1c4c27f475f83fa1c5c10c475d8ebe1d7434a5231835e06c4012522f8cc60692916c9250e7f2594483473d8e7e1b2c39e522b836a02e2914c9651249489e2b185b0a44b07f40ff8290a4471af432088150d2923fe42188fe8b971aec284855b0b9616aa910c5090b5d487e28486b90ba216aa90ec7a90749486e7888f2704a23cb23cfc761056d1e763cf86db0f39069e43e892b12ed06760d3862f0339486605a82b4920723844af8902a42f1c6c3a98788a42b1c1c3a25213881e11ac908c39507cd483e1ca845507a5381632b841f0fc531760b0819f0342024c21c46678cce317464081e116c531760f281ed15c9199e62e8e0503c62d02309c5e90c26199c2ff520d835a074a905d20b0846104c6bb520b97b6103c5e052098d361ac42e286510d85481e37386d3240b010c10c5203828e0e8a900c1f50415) (ReplayFast.packedGroup 6 0x5549db54238fae129c411542191fa21ea052c05d0149507e328815527c9507631187e28abb1574377541ba6364d6c7025419807a02724b7c96f0d29505e4188886a73b107c9ce54158a1216aaa09c55f0b0150462818598a81f010427c540d8d52490a4a5c1851295502e3f687f8a45b48b42fd54098d5e4de2a03c1d703aa18fc3498822a80b4d542cb48f38aea23cc485540391764d429f2c6990f724f92a00c59b26aa203a9ffc5fd0e7e249436153fd835a06f29fdc14503a14fe63549378a7ef05f401253f58f964fce3f6880ca7e318944b98812a7df1c4c27d53eda6f617ea3e3c55b0b511f063e386d50f814fae35486c8a7d31be490053e78d321ecc9f2c6c3245a17fa9f1c1ad27c31ab40de53b78f7617fa9d3c73f0bf920f641e8918a71f1fc440652df844e0d6a946c227081108ae115928ca49f493c3ef52d58ec20ad293cc7b31c091d7e023875ea49f187c294523d8aa6165a91ac04509f5483e3b3858498bb089c200496f8abe00924b2c00710ad257e446885b0191257601e80410c1525560c2895380b619024a6c7670ff1252e0bf80249293011493c415b8cba056a4a3c65d18b9251634e93a69083195442049438f9e4e3a4a0c203246924f6207920e92630f349db403b8e0600ea496c1f725a90bce17992de9257092c91e48dd84a6493a10ec1f7043908860fb8220844b07dc112421f83ee087a151c1f905450a7e0fc829e854b07e415244e589b21392273c4d909cd18062f486008b331acc2cc45ff8bd217fa2fdc5e90bf51b0e35886c2901b1ad440641cb8d6e072a407c6b5101d202e35a880a90271ad4409459d8d6616722cdc6b30b35165e3598596919b237446648b991ba22e248bc92b122d219e4958866800f2534003484b929a212a41ac95f106923864af88e09113257c44448f3928e23ca312c9550c4924864aa8952916b255445a491b92ca246a489c965122505064b2814091e3259447848b392ca22ca3d0c96f0f4124564b78914918b25bc46248d191a2251248fc8d11279239646888e4910b2484442486592422192427c921109d233e4a188ce8d9f2574367483192ba20c248ec95d128121764ae885c8f4325243d0491b92961e82367c92d0d9d246649886ce8cf7247433d4917923e19ea48ac9190cf5244e48d867a8c4b24543124867922e189241cc9130c4905064338140800f20e400353df8e3a088e0fb8222a7bb0ac437182af27b7006c1d246098cb61aac30453d9835a4f5e0bb81d290231ad44084e058f9a38129a2c6b926894e8e33193a284171afc10552ff8bde4bfa972c1ff25c94b6e0fc92daa5970804965529d83fe4a72920c6bf248148e635f923891db0804476526b840649aa91bc72b246d489e35d9226a43b080c90e479f84021e7a27bc4db09ed13f626d84fca433080490c421583fa085211dc1ff047508f60ff823c855f080415746c98d721b2211cc1ff047108de0ff8236846b07fc11a46118bde1842305c5ef0c15183e2f7860e8acb137c2b244f989b613e227dc4db09f516ae35d85aa8a23137428842b784020ada158c20105610ad610082b48567080415945ad8d7616b22d4c6bb0b5116be35d85ae8b631aec2d848238d7a208a1d2c20307490e8e10183a28743080c1d052038406480a0ebc6bf03ad074635f81d083a71afc0e953af8cbe4eba3d5c7d10f554b660ff92d8a4df0804937527b85c649ea9eac025262e05d40cf525da4ba4f2a9e9c0410b014f460d681830946076635f81d8a41b1afc90653cf8d0606fa9e6c50b0c814f2e35781bca79314242e9854ca78f00540b353c58ab616120eac6bf03a94f0e9ad87e2a77f1af49df467d894e19f29e0c69d0fda1f2c9d353bf8306129c90653bd8d5a05940de53bb8c7e06829dcc6bb0a1219029dbc3c7079e42c243bc8c710ed056e0d081a502b64dda992c6bf26494ed62708546a75f1ae49d748f5925623d29d9c90d12d14ec63858748920f241c311896510da0642073c0e101ce00929d7c6a70bae1b229d6c63d0a994e9e32793a6a757100c3fe53a98d4e17342bf53a792c61ff29d2c9510fbd210e42184c091d7255447553a382ee02540cf4d0f8b6a343a9d0c7e7129e25b64b786b512da20329cfc7f10d6a120c3e7880ca6771afc28485d326754e763e687e68bfb17a42fe539b8e6a341a295c5030a5520f6003892110794e660ce819f02f610e29cbc547272b18f40cf486fa48a21ba486c92b12194e4e030810091ef25bc47b538f891a4e3a304c5ef0c114bf62f792fc80df1cd4329806f0a0616f4295507fa1de440c1dc907ea7234394133921aa71f086c1f549638fc6100e2018962a71b4dec3f1538b8c7a18ec2025389a5ea1f8a201c96512a11006200863f08054e1e3f787b5270b116c3fe538382c205ec32e81a0a70317a43d985fea6ff1694081532b819604d233ec6850cfa4caa9bec095245d4dee39f8950a6f348c40de5377811201fc0125375884a13029b9c42526e31ee43f1536f8d7e06b40e8924101c204bc98b819ea61b1f2c98652778bde49da9b6c3e726d711349b4c8bd118f259446353678bd2138c2fd53658fda4c6a9b1c5e90c921a842ff48bb92de22ea9b0c9510fc54d7e35481ad0d7e05dc90684c703814d763da87fca63b1ab498e52b18fc64ac445d5329a65206729add321129d)) (q (ReplayFast.packedGroup 6 0x14fc3e68c468a7f14fc5e28dd30f6a1c92623ce590fca536462394b3178a320a623d4c5188e120ca784e598fca54bca6294e329e61a743508e58aa5f52cc6ce8bc58d322f12a6cc171090253cc335952f12e62034a6294d8aa5f22fc9a854e38f96538c5be5529aa5254c4a97910f05b63e62a98c2bb05a20b3c7cf552f85860b147d65529aa5242747bc82c9211154a6a948f7705aa423aa96c2bb05a60b3c89a552b85860b1c8b25529857e0af47bf552785760b447d341438286061a9e3c009278d549602195238e2a4a12a90d5210922121c61c5521985612246964c5798ae120c2478c2c98af122c23f848d18ad5456005801b02cd35c65e98bf583be314a5becd710f965452392c64f0f9a54145fa8b7d0e4a2f325bed39f090625cca9088bf16fa05c4a5f4bf597ea31f2a8bc7b91b1d538e24495228a7f538c29f8d6b179e37346278ddd0f72545ca0d47e58c9e14fa28ec7251b9914662f48519120a243c39f8911108a25440c8851d0fc9548e61f948d187954566b58d69291b1ee4a8253f1808a13fa4add5151b35184e28193f08a3317a430986010a32064443588451222256ca4645198a321494488894f0fc954860b681df26a231f45f6c8bf12e64e7a392c1df189914fe324865717d914ce29f85330c811c8e39287230c81547e3cb8356aa3b1a642ff531188b24c42a8dcbf10ca23952a84cbf72a1231faa8ccb5b17de076c63b4bc198862f040ed8b22aa2f19aca1855159886544e0ef8bc0aa23309ca87c1df175125b64b686c2aa1b2ef461f81db163d542e6278bcf03b62cc2a84c1db16c1541e3e587cd164d541634c9430a9c305b49a854dba9c2536aa81c14702cd540632494ff8f721a7ca184c478d42311aa7ec64929f71a7ca7654f989c617f2a7bd3b326012fd60ef8bf4a9cb1a843518e3296e7076c5b94c47a9ca1f2c3e68c46a9cb1924a7254f597e239540ef8c78a9e72f146cb8e590c9e53ca72ccbed1cb2395c6c78c750fda1ed4a0d54f3a9e62fcc0ef8c7aa9e753c40ef8bf5296e4f0aa78cc7d29df1ed49e1c7ed27862032a6fcbbb03be30f26cbc7cb0f9a365a5e2c64929de53c4a6f87cb0f9a2f140ef8c46a9e31924a7554ef8c92538ca7254eba9d653b63e694e4a9d719246d487b90f9650c2a74c9290d85539e3f19305a60a1b0a5e2c7cb0f9a2f12a72c7b92861538e3e587cd1b3d5386a708b8303c62fe2a70c1e903b63202a6fc7b5286153760f18b80a9b72b2457281df16c5536673286991cdd535e64581df1cd9535623187b50c921a842ff890f261e22e44b383d705a62002a69c1db190d534664581db16dd533e7368c03299b077c64554b18d5e0702762c7c117e21eeca5848c3918625e2715c5e90c92526c6d48c071bd21f340b68e05072a50c44a789591d8a468c34c869f122221c47378e43285e4ebc28c8e2aa93719243e594310fc61a6434f894f12a22564990873f10e2203430093210d6a17a4a54949b273e50bc0b694c1122214646dd549b88d21ad46b78d9d1b1612249d78c451b06074c0b4949b0321532e32494c98f6634e63509430965f1ed43e5814d086e1034a638bcd1c0a195ca0d894f12b231349908871101a50bc234848d03aa34e41bd80ed165e046c0938fb6a98f52ec9cf932111615316a628bf51b2e37543da8e05297622e44ad54c58c921ecc35094310bfe1f349878d7112ce4e1aa61c90d116d53066ed93af1b8952fe2419350a97b192c9db890f117236846ef94bb88b64c42a58d4b1180552e63dc87b51b2952de3dc87b517e552d63dc87b51cb94f3e34993ce9cc737447318bf0a9532f0c6018c0717aa1f3432487b9295152c65e9845b29614d0e4b193869cc7364c731939f090605b41ca87cf268552ce5f98d951cca39846e9816d0f9a4e7c241839526874d0c4b954b1980a2f042418395295f4684261919aa95b227c45454ab8d261a0c0de54a9a7864e7aa53c099086a05ec91754a589de059497f5493a92615124b6c96d1245528e3d987e2a9431c9c11e549f80160272a3fc37b28fd15b62b68914a93b02c4012549b8a322442956c75b25595266a10859aa92f1fc4243880ca92b0eb42265493808213faa48c4df0d29523e3da9432a91b145c3f2548b89c21602a44c7bb2709521e1178024a90b1f2c3f1548386f65206113828c8e831d043a186eea8ff089c14953858fde4e123c8c00904751e363c8878d0ddd51f638784faa8f71444320537ba6f61f7aa3cc7ef122951de4338958a8eb05c49b294738f9e51c63128972a8df0184288546d8e0e4bbc90a48cd889a23344b5546b8abe161aa34c7a50f7d519e0bc809ea8cb10543f1463b8c761532a31c17b03495186042945f82f2067aa2ec6750aed516e1a48eb8a8b302540ce54578aa62452a2ac62d0c7e067aa29c6910b095146281923ca7ff1a6432285c109c64ffaa27c0eb0049513635793390ab6512e27e870f0b0903ce07980f7004951162e084e30d86249439f9444a7fb1abc9fe544981260672a23c177264a490498b54458f7617eaa21c7cf27e5510638b84fea87f05dc91c543d8c7e0692a1dc439034950e60bc93d4a6df05dc9b7543780b20a32a1ac4a703a550ce21587e2a8634e342ff542f82da104c0c8542da7661fe2a15c59726aa202aa14c95d0529509e07c9238a84b1aa40e053b78d42) (q (ReplayFast.packedGroup 6 0x31ec5af81ad02fa075407680e10376119469082af073e2df2400c801086210dc0698d9317e22a345478051081a2fd40d68dd1072a07a45ae92411cc612840be81d5073e03b40708d4f004a11fc045905f03163cda5fac801086e505ca7a417d836605f40e9480180a21a6432280d3086e10c467587bb0f822ff40aa93b7121e4c3c45c896710022fd40d684d103752006206845b0fde52ec83783d71002133c232905905a633ba675c05101a610dc2188c031b4e0554a6681ad1bca0e54a9c84c303a607540be839f20be07a423f8b6f01da358261ec39518a50146a0b8437086210340288d9b17f23954736864b02aa1eec9db94c318790146a0b80d3086e10c43f2805119d606b46c787cd2a663732675d4170862014429fcd8f18ea3734a9f8e5680a354ec069823f086210dca0b8d571bae1f040aa87b90fca103429f8ceb20de116c6418d9d00a249cc1cf4ceb8f72103426784c320b241c467584812686320a675cd9d08ca1fbc6754d57aa7605543dc941701a610c42068d570f8236746b5845b0fde41bc267846520b233aea6a8cea9aaf355c3e6953b02aa10dca0b87e5081a376c3508de89aaf54ec0aa87b9282e034c21883950f82418c1d0839f02921b743718015003606cc0e984c3099212748379059047a0adc22d9043209e0c146ab55418576452aa9fc1ab08b61fbca62553d8f8245baa9dc437282e2fdaa9bc4812a6d54e60d681baaa6f05c4a4c81ab118221f40e555358fc6100c4015533881a13440df86971a72395aa98c1ad037d54be16882df20ad545e5e1839517a9543639c807729e7213c49d54f18a2e17ea9fbc18127ed53b607681d4a98b0e54240936b29312f76324865317b952f624e80ed03ad52a6a3b87e6a6b31acc9ac549b81f60752a4cc17129d950be0ed8b36a82f034c35484d103854c461ca848108b6463a715d499039533c60d781be8e4b1aa40de43d58f7210346228c3916f21fbc22d815520de133c23294a920b1034ea5e8cf10e4a10dc21887e501a605041ea8c4518722de435093b7165f4ecc9c343d5886210dc3928cf101a605043f287c1029a10341ea8d9d1ad62ef4a8b86a10fde116c9db890f261e543445c8967070e0f5c40082050ece2cbc675846506012cbea6a82df1f6d0f5634c87b90bfe4c3c4b383d51547077c5e143d58d324e1c0ef8bb48283537c6c740d3886e1c943f28cf1165e1f0421892d7029a10343e694c501a605041ea8a9f83be2fca1eac69d1a72077c5e641419cae373471587b508b6526a069c437081a08fc028840d268501462f481710d6e1f34a788a9f17f62a8c6ed87b9072a06ac2409351234222f4460849f11661cfc0a0887110fa219c6ab931107aa1804a1781cb01a600ec0178051282d53c634c81710f7217fc48288bb03be2f54a76c48126a153163e687e5298a5362a75cb8529c707a457354d998f631d462694c98d3a34e2a62c7cd2983532c64354bd904a2cbaa57c91712d152a6a6a8c1aa9371204a57548d820e175407e53438f9a532a737c2af056a0d2468fc7f5104533c621b8b2f094206b40ea933f0c7e05f40b380431a3e1c942188e6f19e10f4e2ff94c307a542467db82c5222d2df66e98d951aa20e545be4cf1a67e05f40b380430c7e06b425081d52a2a053420684d109aa209499387e50d061a5c4118cf12a523b161a482ae99e333c4a768d209cdf10dc59784a1035a075499f863f02fa059c0218d1f008a00f401387250f8210c496b823f0f6a39bc35781b90ef23b148cd8f4b1fb6476486191e503f6046c16f8573019200ec7ddc88b10ad3b1622d846319f138ae6e683951b1d37a6a658d391b991c962188da11bbe0e543924d6f8eda1ffa45bc299212244441688fa08e4b39c459787c108624b5c21b814d0e4a22dc5f88c7903be209472a48b788b6103435087bb2976466c45b84c3121a46842ff84810c962e0a392cb2f086e12840d6933f03aa18fc0be816700861c9468fc38108ca0bdc18081c111da1a0c1a488228e4b39c40a68437081a35bc5d487251a3d35be738845b086e2cbc99f817d02ce010c250951508624b5c0a6840d1ade0abc5be8d4f17621c9632587bb0e4936a6a6194ba9adf0dec2688fbb22960b448554b7d88fe0a6488e4b2f965e10c421b8e7125ae05342068ec516fa396a61ed4bb1bb12df63dd94bc965f2df436087c108624b5c21b814d081a2cbca5986491b5230f46b78de917aa05b43dc86b52862146434f94c11b7530f661e8da98f9a1f2c6d44c3da9521ee432494310fc619ac4a7895111764c8439f860109c238ac0d68c3d1b52323c1ca816d09020f9a61ec80d273e12246224b2f96fa053421b8431081a53143e594cb165e30f432b8bbb0f6a531a61ec40d029a53143e594cb0fda1aa43da87e3298e253c990880d091230f4737c4d1264d34e63da9342965f10340a687cb29961fb421b84311ad22f3459787b5035a506c6264b7d886210dc0a6840d0fca14fc0d68d3916fa1f3473794c529922cbe3f687c1165d39be3f28b7d0f9a52cca468dda9a7310c421b814d081a14fc0d687e51a7252cca6c8e6f0f721fc4a4d54d98d3253aa69cc431086e05343f2840d298a34e43da845b278134e63e58d39273e25cc72cc92126a534e6a8b8d391b1d311e62a8bd5178b077c6ed4725a976530c9db453f9cb2) (ReplayFast.packedGroup 6 0x29a653485b70b8229aa534ca770b7629a286fc65d21bd57e626d84dd012a198c2a355f79f563f341608f9cabeb3c1479690a3048a4392af9c6ad0c1557c60bd8640abdf077c4e055ed83061022af5c0e50ac616aaa16c6450d854d8e350942d0bfd181e352860a8897181c27e4449889619e422447fb829a05849b18c768cd71fec3358802a7cf193c9f34ec581623b12af4c48f0912338aaf3c45d17755796004800b020d576e15782b10016576aaf1c4fd0b014a3e029928e91bb07dc46e55e180b2026aaefc6db0565577610082b50dca0092aedc6d3042957661a28134abaf3acc16c8eceabab0fc43938236aba709641688c90aba31c2c141803f0429247648e8934ab9f213c44655cd8db61ddaa56c2bf2959572e94192daab9311a426b55c7892e135aa43c2a7290d5716574846f1671570e02c823aab831cac11b55bf80be08d290bc593242d56f601e809eab77016411c55b980b208d2adbc727047156d6085804d00e556ce1c284d6ab633eec05f55af8392035aad6c04f2b3956ae3958238ab530f7c10f55a7809e088aad2c71b0e71568e02983272b39568602c8024992b325464e84891811567e0c78072ab3b1c7c110559b81621e7aaccc84b11552e4e39c8b75923e226a55ecabd18222dd40f48ace957b2e4c0ef81e315792e4e5c981db15ed47ce395929ca28f0efc1e190c2860f0c1c8b79117063e460a1f2d0b9239209648af4307860e47cc185913a860f0c1c189914687c70f9431183e2ab2f064c0a1559581620d041595265806a139493280c0927f00b4900476f8dfa564c49f876ea95b02aca56559380664802ac8c53b250152b63a9830b06e252b4151558f80a6563a94dc3712536030aac7c71d251f0c3c1b8928f044156364728850ab171274a7655898cc24d12407c785101d561e28185bb0b31561633081a0ab070dfc26b55818c9e1934711557baaf6383c2dd8e2caaff0f0c1d69098aafb55f41e183ad215955f685b83b7231155ee2db85c11c2555e63aa8772aaef16a42d8812f0bcd55d632685bb0d8555ce0a280af004955c6326956f8d3a1b0a30ac1830932075a2cbc97512ee23f449485970c2a1b0aab6c65d0112058c0cf556b82c24f82ab4cfad213a0b7c8b2554d86020ac25bcc0410e1214f427d4ac19582078c5bc52738f9649ca88ec3310565437e0b0860aa1ab435485a9085049e3c2a86ad0d50486096c78b50d59e7e091487a4f11840207fc10190df223a4354186910a9e0b3c4412c824d04ca3c12788d54d04be091c788554daa9a3c1a9cdcc9127363492ab3c03d0141557eab3955f1f3e0b1c7bf555f859a557aab3cfd921820b1489a4fdf9fbe0b2416d90949fbf3e941618f849f43559c7d0913905923f7a7d0c2cb05c23e82ab3d1d1225e0b347e8556583be26f2ab1cb9503be304a9abc01700324d5aab0d5612ac6432416b90baaac70b3c16991d0aac3427c8b682dd22c144de89b913b088a474a89bc447088244daa85c9f7072a27ea5ddd50b177607a40ef8ad6aabf0b7c847555d80a210f2aadc2bf1f7155668a49157088e4432aabd09721a60b0485355559f12434c16c90a6aaa70cc4aa8c7610561553e0478085004955361299076aa9709ec1084c3d987a310aaa4cdd9072a366aa9dc1ab29321204a9d50dfaa920c1c18b90deaa93453418290eeaa8f078c629505ba0b6551c85783c72071551e1e283c320c5416e8c6905b079e42a2aa2d5451ef60aec7d45545858a0afc84c508b9f36442c168908aaa871c44109553b917a231c2245539958e17145f2538f8f964e3aa99c69b0d8553d636c94df8dd61efaa6cc6d70dd21efaa6ac4a101cd533634d85c10d85530e07c80f5004953060ff81fd051d52fe39883d4a967010c023860aa8bb1b4c3cd541f847a1f5439588228117022c09d54058d5a4cd21f4c1f703f60fa29adc5b3027521ee43d88fd10f21adc06785030c4a19bc2cc534782fa4f8c90681ad03aa05940c09346a5fb1efc389860aa4e71f8c9ad880aa327158c01250718cb64bf228dc51b1221070e35681650385417e3c285030aa6501440950438d5a4c9a073c17d01cd3c6e78d818b20893cde1b08299221d398e91892cc81cf039c2a7c17d03ae07540c0854e9bd3038c07480249bab06c40d78d978116020401241bb83761a140e14d578fde1ff2690c5d9027533ae3fc80bd28b92fd636a83a097e703bc09c488f8e72247c4474bcd835a1abc0df48018fe225b21eac62f0c7a152a0a0c50f01a703ac2d54051900205043dc8bcd02aa103402881df086e505c3f286990bfe1cfc4a884cb01a610c43e083d50f9a49e4a60817d073e418c1ca8de087ab1f943dc869902aa17fc4878845081a077c39f8bf30322019c4a883d5241a18bc31e941f0fd216cc398852709a215348378d8308b635925f9c16902da48341ea4bcd80a205044008437282e1f94218840d177e2f4434c87cd1a722ffa5ddcb7b03c62b0a5afc6e30f852a7e22c9192951b1f2ca824141886e505c400805108622a343f2840d177612843f281410f9a53645af8a9e977710346cb8bbb1cca1a7469c8dd49777365c234840d29de52ca5bed39f118652fa546c051151a200421b941701a610c420684d12a722d7ea6f87cd0d3a1f94a6c81df17762f345aec7cd1a712a3602880d3086e10c45f981df03d2)))) (q (q (ReplayFast.packedGroup 6 0x6aca5753eda7da1fa26ddc1ab28f1360e3dc86491b0636ec958c7cd25625262a57c69f0bd2389470987ef295e4e1ab1ecab52c5e55b49f7563b8f9a47dab1cc17b012610d40d254bf8c921ecc2fd87e909c252fa9b1c64926c54a3625287d702f610d494654af8aa652ba4f0c46f08ea2c5a4efc9df13c20092b1bc179010e067ab1ac161037947de329869f09c61ee48fb5633811201fc9fc563196b6078463b562f82c249d2b16cc6503c22d2a5afc6d316bd58ae2e99414ac53197c2e886c8ac4f1db461256258d46138c8fc56238cae0554a7f5621a77a0d6c1178227014204d2b0ec6a30f66138c999961ba76617eab00c5d52b92576631586c8ab9303c43ca85aeab2f060c251920cab1f1754364862b0c5e16ac34881d0a9f31a7ca7c408186fa03a404081348edf0b7c3b7553b849a563a546c64f151954ae1ca953aa98b06aca624e6f816239ba9f2c64f27c9451e1e39146aa430aeca95551b8fca546a62bd521100a315a9cec65727391e862f687a0923717b448d542d8d3250b2225c71308954c7e3f6931eaa97015cacb511d8ec24472a76c03f2a952f7632b8bdca8271abca095435830650d29dbc64b276d00ee0fa803a8c0f196430354178fe211c49c653a9886605ecac2538d8f9620328c9c5af0b5a143c8c952b78bde4ada8fcc7b323ef4e342fd49638f96258c98051e980b614c4288513782ee0694992937694ff136c37486d70d5a58024f9c38513e529ce0d694ec949706b4ac548b7890a22da4f9c46505f927ae4f989eb07820f2c85b4a3b870a0c024f5d1b323ca0f14860480389b62ad437486d70f8a27ac2328803037527c60e086a9104d27ae26d8ab50dd21b5c3e289eb100651224f5c6d700224a144e286e50ef6136c55a86e90f8a280c4f58a0d156e2a3c53f89f1040e1eec3b690d293d71b5c0089285138a1b943bd86e90f8a27f44f584d313e6283e86f8ab093e7472c86983bd23c927ae36b8011250a1b943bd86e90046007c5078c9113e627ac3b691cb2302434c1d582bb056a0e9488f4a0f8dae0044942842907c9280e36f86d70e8d27f63dc87b5152127a60498748938b1b9436b87752065200e4e2814d09b62ad44018a91149611644fe4803829a136c55a8463141e28f44f48a030f7617fc987896710061d9c3b690331475283e0a689fd09b62ad454549fd940627f43f78ab094071a8455849fd93d22ac4484c7bb121127a632286490c8e2a742a28a7293cb191435087b3121324242ff49c5829a136c55a89c5140627f450787ef0f76116c4f249c58dca271436b91e90ee60e1423284db0d5e4ce4993961a938b053426d8ab5138a114c2328a0313fa283c3f787bb13cb1a843fe8969121a17fc3248a0c938b0dfc372801f0dbe00648fc9137056a47a48fb84d727b210cc21b819904764bcc49589f113ca27a44f9953f138947e61bf80110dae4a1495491e9086e135c8fbc49f0dca1b5c3b99589104d44de1bf86e900460e9426d8ab505ee280c4fe8a0f0f76116c8cd8395226e125c4fc51e980221b9400f86d7070a119417e8301056e4aa421b80932bb2135a86fca7d0eda2822819c6af2c2940be37486d70f893bee4b893130ff12ad635690de93df136c26f93a88f2f47a452784db0dd21b7c36b899515522ac4b0c81db0d521ef454589bd0d4219243d98661104a1b2455a87970ba217343a28a7114fa138c8fc91f70bf61db439a8905141227bc9908465282e0e04ae493f48f2f47a4354899503b626f44128ab50cc21b245588aa92c322a2c3d986490bd21b5c37487bd149e1b9400f86df00321adc0e280ff150e1e5c067903120661e1450f8efb14fa4ebc3a28a71205e140c39a947513de28c41bd8227092e0d6a77dc99500221b5c2b3876d0bc228241bb901b024e3bec2a18099205e27bc12c92a91ffd47a652784db0dd21b5c35b88250a8a5874b068a87155229f45388ab1156a16d42a985030f961a8c32987ed28561e1450f96190f7a2a2c2f487b309c651d42fd8a31120a125c48881c723d1587e32c86a52669583626f86e509ba1b7c2ea960d0b55587626d84df0d4e176c2bf561989b61ba436b86590d4a58022a2c4db09ba1b7c36b865f0bba15142a380970e8d585e26d86e90dae1974b00c7bf26694cc63fb8694949f1b5c37287750ee61d9c26d84df08ca1abc0dd85812662176c9d78825029a136cb0089bd21be2ac45388a4f0c8e194c5474a4f949e585c55493631515293eb0c8a4eac03076c4ca5331a662077c54c53638f664d8a998c4db0dca1b5c3b986af09be1dd42c088272c024ce42ec89bd070a11940dd80110dd21bb436f86d7003207143a2961b093e560c0cc843708664aa411d892b13e6279499889e8ac370044372801f0dae006415b810705ee04d404992a8ac331fbc54a87bb26c5585e3f887ed1495585626d84df0b0d584e04c9604ac23193c5458a7d27ca4ffc2d995f914e1583e3e58800ac1b03c43cc85a8ac1717642c05609a0b641a41d59040ac0f1e642d855f584f60852782cf05131e076c4da4f0583be078c4bd492b9e0a57d4495908504ae3c5ab02c4db09ba198c2a5560387aa48bab00c9952bff078c54c5565aaca2a62afec2052abe0b747ef55fbabe244ac169910cabe30aec163915caa9b553417c5541aa8242aa53bc6bd0be21374535c7d72be1) (ReplayFast.packedGroup 6 0x684571814d28cb17149f247fb92a21cfc98988f10f6a1fec0dd53c98f9a193c3da94648667209c19993c908664e0c3da87c10d46159c24d930307265884229846511e2375c3bc8d2312c206ac3f7876d118a11448e582990852354c9468cceac4310cc9c18e530c9206ec0a693812af34c3c4b393871bad0cce1998826a77310a457c43338c9e4f2421993830f6a1f040bd86b70d461f5c199846511e225844b48929121a54cc2e085c50b6e4ee49be8db71c2e06ac3f785e90bf615a448a53b98ace1de43519621160e2d64331876d1dc24ee2199c4330fae05ec24d840926064e0c351856709ae06ec0ac815f243a208c199872b2af258841c383850ef208444f5876d2d1d58860f18b5b122e2d2aabcc17b294e48bc0438238a7934f24abc8d98a9ff5a34a6553c98d46159c32793c911e225a4494890d2a6616cc2e285b729fe4ed40a6815902c2057cb0894e90f6a54fcb4953b58c9e23c44b489292a6616dc2d98967124224349da8ab50d5a1974b1796170e261efc375956b035e06c49bb813b099e06729dac64f0d461ed49168d912d1636342fd8663012a14249da54ff8f6a5a1a9e4c64f0d46159cb3d81bb029a05640b0815f2c224f243da95330b6617042db96930f9a588433180952c8e18f4284922f1c8a1034a7f5693ad163634b4995eb8a1257aab10c7cd0c9e588470b56938ace28bcb458d8d26ee198c2849646ad1f347448b8d06ad17364448b8d7eacf7193c35181bb029a05849e495330b8a2c845ad87cd2c431054a7f53c98f6a2494493873f12424e046c8922d8f9a51922b5c059013d01f6989873f0d4619243d985fb0ad601f248bc5c109c648b436140d38a021a8c0698b8118fe195c48b8c4108564f2464487cb0aa94f265c0865713b627643eb81e915c64f24478896912522434a9993b70b6617042db8c7718ca31cc2f794a50cb614249dc95eb12954f265c081e915c61f5c35e842b0f6a195c4ed89d90d4631449c3896912ce24a448689212a664edc3f085c10b6e31dc3988c6518e617bc0e1865b1cc625549e44ceb8e2a1efa48bcb810a02107c3e686570d46155669c8c5081a7140435180d317ee195c21585551cd61f2c69c8dd68aab14045fb95791b3210ac32b86b70d4659ecb45845308ca23c46eb8d2312c225a40d587ef1a722314486861d276e245c729855519d6354a2aac5531c921f5c24d879506fe03c441185550d265882b45d5791b321f5c24d86bd08561ed432b8a9715321adc3518dd703561fbc9c38d3912c225a44b3861d122a24344908553276e1f847248e530386398c0c2850f256e386c39a8ccf086208aaabcd53f1bad347e2d685b10a12179a460d5791a3e1dca069c5011182077cb3d80d3104d57264b0848902a74c849fa40d3937a26e432786b70d46126cae48153037605345e881ab0fde4e1c22d8d3912d2242430e892917de245ca9981651cc615442a985b30b822fac5f0850901a55726327845308ca23c45e88ba712c225a40d587ef118a24a4a9985b30b8216dc5f08beb0a125724a95cbaf19d7121428348f188a611944788cf90f6a1db433548f18d464e1a2b5c56b0ff1230632785010d46077c5df87cd2cfe34e45e8452da62623c4351876d19d514067348c870d36193cb458bff0a0210cc0bd93831cba078c5b5937d1c4a17049ff84e30d860534493819d289223ac0338cd50e6a14b2280c64f0d62368c3e6817103c62dacb47845308ca3784693949916fa54aca6288c11cea0a64338892910ce3574a9985010b6616dcae48e4cad1f5a3c72e969182c206eab47cda3082a1f34a80968d829a06eab45c1df1cd15a269408610ad0f2c8459992b1882a4ac2a7dcda529f6397ab42c5b32c8d5a0e5908b5b2a0e5a0620a9500ac5717045a554e98f6e373aa3fc65d2c5d1ede3dc85fe8f5f125cac145fd886251fa2abc5b329d115562a885532c563922283c299089d1416041854c82a7103421484d7070e2e520a7c5fd02a6053c03e86250bf615542ab85070a0a1edc3d7883cacff10ac20a8bbeacfb1224400567baa12077cb3cc1e3158d59de0b096572ceb25740cf567388061f829aec45f26b94c5632f85d1262959c60ae8165004959be3b68de0acdb47dcb35c4151ae959a620187f8accf08049fc5665a14a548488a56638f6a1ee4700551f8dc20804373951ea33f06c40e05139acc644e48cf844523a1598eb3191350882447ab31c4470886465ab30c2b50da64a12b2fc4dd0be21902b2ecbd918b6076c59f565b8db21b843a294c0a7db19249f65659a5e61c14ae64333866e0ccc4115657956a19749f7962ea87318bca1c5557aaae595c16982bb2289595e8c082c7222d59567db85f91ed5594e313863503414eee31693baaca31a3491886410dc21442b27c1b10ac602e2b26cf711ece0b4c7b5564b840607fc20346338c6617cc1d28406a72b18ac9ca5649ac92458625d84b7097e4582b24d64922ae12f48d65649897212cc8aa4a03812a280cb0256478a9a151c38484feac8b198c0cf81a1013210e2b21c1af04060e8c3749230a6e307940f68ae69d2719249b84e919d263a4432056418cc62ad40b0853b033d58fe4b888c7089901f62f4869f122501ee03d800100f91f863f086170fd158ee712963b1b4552be212864928f247dc3e68da32c3a35b2a3cc6b71b6e)) (q (ReplayFast.packedGroup 6 0x12c406986a9233e159c3f486a31722574c51d89f303fa1c540e0923125521efc04096c58dc60adaae9d6c320435a0c765c1db16651fa6b5692c48adb12c406988250d465b1425880d3104a1a8c5c88ca50fd2159c3bc92330f5a1aa435b87f912c207040d4842b237e3b2c2b68fcc91e31e943fb86d328d11fa6a9284b101a6159c3bc88250f5a0534351845311e2134c263926d172225a44b3865710e2248470296c92d8a195c3d6902108563f348ae87e92ba642da810c4010d520714b638227281a58a4081842b20415b26b3f89631b495b1e0b58657080208b490a829500ce10ac0c856b780aa026a77dc7ed1df523d63da91ca87f75adcb5483fb11ea134420688250f6a5afca3296898d46159c3bc96892d8b1db467c940b1a515a26652968923ca1f2c22d8de291eb5adcb5488f503754f262448d2927923472b61c1db16d923d623288250ace1de43da86a3172223d4b60d073031a472ab5fc6490cae2fbab3dc7cd2cf55af68e290b704be3d02780c18d031e3c02b5dc1db174d40868dc81c920415ae6200840902fe0e92b5bc3fb0f815ad6b56961087f75aa4b5383faa837076c59c4cc79bc654fc6d243fb87f606ea652c7ef0fda378a5c8cbd1281630021fdc82508ca0fec47ac76d0aeb34a4b418cf887f7119432c86ad25a6181c38981bd0f7e1e8c3d386eb09a6114c2b385ef14fe0fec27087ad0efa16cc41286a30cd625a447a85750cea154cb5a86b9246213ec94296290a1a14ec29c8641052a0614031892b198e3294a0d8b90ad6b1ab4a5996b3aafa419c81f83ab20c10fee38996ad0f7d0fe61fd83f90c813bee77d93f4ad6318a434a56af8f4e33aab56c6d50dc61dcab55d06703163d02b54c4b101a55a9e26881baad4b194ca9a56a38fae5a86a5588229b771adc6dd569f8c92194c70a569d840e10a485c569b80aa038cb3856998eb60ac2b4bc1e915a95a4e2db9532ad1f21d40e5568b8e224a12b44d6690fc5513e072944ead071a8ca0556818eda118c33556238e2a4aa2a77c7cb29dd58863569277a4ee5a22b08c70d0f79583e3568694ab93076c5b24e0b8912382aa7dc42b2c4553a635692fda5fa49d29f6c7350d3e138c9f6548781620d6a9c7d38f0529519623281baa86f119451d540b8f6a57249c2415382a625829e4c07d12e24fd29e0c1e315954ed6462844e950b1fbc54245898c5a16229c7d43701392c6e2e085c51635382e9fa87ed26162a126b7c489271d2a361ad948706b12a1622e8d6e92db1ecc3b6940a81a7034c546896d14ba380c52f8a85029a0584a238dfd28ca2cfa542c64f0d364f640d68a850d86249c4908e0b1aea1f3420a8e932ad637f2542c5c10b8a37c49d18b3e92db05dc9a7933f27821f349da814d02c225b4b408e5292db05840a687cd27b211a40bb92390ace1a6c32793c912da17142db96832c2203bc542944692db193c361896d124a1fc439f94e8a7931054a7d53b5a7821f340bb933f27b211a49da8dd71cd639a420a8b7d0c3253ba9dac177267e4f043e6934f27b211a40d6960f2ad658849e493b503755886327869b1c4a397448b93ff078e47da9e4c7cd082a4f22b07c64f0d3605dc99f93d908d2198c9d19307081a4f246f08e7516d61fc42e2896ca793193c3da87e3129e2564990892927ea54cc2e28b6ca78305dc99f934f27b211a46cc8a2f146235b46d2869b0c9e1f2c3f8896d0b8217146bf8b211cb3511c9d14e0b9c1636b2546c0d3151a380c327869b17b239646ba87cd083e3824904cd391b5939660698a8d1c062f640c1869b03d2483491c8b3f1b5a03bc70585b71bf1382e3278469094e583c7054a8da69e2a3472c8bf71b32107c3e696232c41396690493c12792396472e8bff15622ab4982816503d212840738b6aa60b2ffc73a8de102da2df272cd3c90f9a4824327934f2cfe4c144788e5912cd4c163da81ad259a193c34d9304a7934824327869b269e36446bf86ad0b821b0c49293132792368ab3dc7cb1b494f06904968f0f6a48249e0864f0d3659ec356930597de385c70285c126094f069a78d911b461ab43da967aa413193c34d92090f72245a904d34f27821f349048be0a78317dc327869b2d161ecc6d14a8d951a2fdc9e096219ca61ab4b1087b51cd158869a78d991c0a254498993c91cd14f069a796211b31482620f9622951b2a3490493c10f6a39745ff8ab1155a3784a52816d03d22df45b594d51ce94f069a787b51b4548263dc8a8d8c9e4d3c54692092cfe59ec9e087cd0fc625444ac9313125254cc2e285b727925a4c5b5569581de48e2b49d24115622ab472e8e4d2ce2158c99d53c991e24c9a9e0d34f2cfe28bc5188d91294a4f2492080e71cc612842298da52782368ab3dd34f2cfe193c0d681bf2cf61f343f18951262623c4b47d3e31cb959ee9a793e31b21482632786810d5a2fbc6c88e0512b224a4a9992090b6e2d6c99d8e44951b4d3c5468bff1b46588620f87cd2c452a36327934f035a58840a693e70b8a16dcb3f9505151a1f346d28b211b1a59b625080ef03a958862fb864f269e59fc3e0955d20d258840aa8bbeac431f343f18951262623c40dd53c9977e1fee0f48b208a0337c43e6966c81a7034c4174333aa7e36b2069c5010d46034c1998c7f0c9e1fec9e48c41086605ec9c18c770f66245c632866326fa) (q (ReplayFast.packedGroup 6 0x5bf44128e0b2d4e21aab1dc6e70ee60be2a8fd1c90e6a385a883d5d31cb9408697c823a8adb1b442b64d8387ca4344121910690d720944358d832dfa0584705c14d2cf65a0a6c1c86b2dfa1aa433086c9034206740ba8179073e360c29d8091156a06ec412856708ca131cb5596ff04225c045038aad0eda55f26c1c1bb10d6159c5c896fd0cc206840ba839f02f20674412845308ca131c705809f007e5bfc3e0967b2e0a416c32487b9075a40848fb8d829c17159c2638465172221acb7e8661034205d41cf819d104a1aa4364812f01120844b7f87c11c1521aeb7e86a90cc2209435c97092e1621ac0c98099010a4d24a8f919f07020a3498b551f813205342b3814f2c754d2636f86e90fb6597a435d70b2dfa5c240af814d0ace053c3548661104a07140d2816902f24d24921962910d6467c1c080ff09ae12bca8f879727a9547e0ff951ea6631ba437284df26614d2633081a502f2057c35497032e1e4d24b88c6d90dc21d12b87c6d70dbe1d12b81c661034a05e431e815f104a1aa436492252e06467c1c093d509ae0a4c26f8803095e17841a5834d0b615c0e9128661034a05e40af86a92e060a5494286d726915c0e9128661034a05e40af88250d521b241c3837b2e061782b85d709029a159c0a796fd104a1194b8580992c75158e26f8563262d5c363918744ae175c242b384652dfa05340a78661104a06940b4886b90d6368c6f08b7d1ce958ee4358da31cba1054b1d52e585164b9414a57098cc20674a30808f013206ec269828d2e031e5c9fc4e0bae0a416c3dc83ad1c155bf6412843327064ea40a697010cc21aa4b7e86b902f606940e097070f925a0ab83c1b10d1a05ecb25965f12aa4c5ab41d7052a0210a466b8cb52d063352b82ce5f1cba5a0c6e757018cc21aa4364882527525bf40af815902f610cc0d281c50ace529cb1c80850bc25c0426b828d092e5c0e0e081b124625234b035701899a09cc3e956078dbe137437284df2c0d5bf60ac814d08664e0c0bd846509a6131c3e996fd2dff1f044358cd51cba378473a84290f7212248dd56fdac72089c3e0886b1a4e2dac6ae8e5d06c202f43dc8fb6adf71b643708746851b1b6437081ff03fa1d1414656f78f9a50c63249430ade310741b2915e80fb1adc0d587ef00f9363e6e6953f1b1d5b9602a80fc8fa7102420087d307494de6a5296370d5a4de2a20c4d12d214de63df86eb26f12e460b08ab52cae5a4402084d10339053e0b08ab5086e067404c80412cad02060408b91029e5aa29c6c53b0a720a54557c04728812aae27c80450375053e0a78bfe8cf7189433d414fadca05ac32b86b7281a2aac72e8aaf1c4a17a434f882509c639d43e58de103561fc4244938d12e225cc39f814ea7431f2c3f8848927415b8636986db0e8d5b2e02192a8aac3150c3a55433812e0a4a982c34511d9417e021968a97230204a1996a90f5a587c32c92752dee159c5c880450efa16cc41285671cea378498296e50912368ca0696e10baa5b2cb78905f1a4e125cab04b918f5a196493a961f008a2e44b7256f78ace209423284d12d56134c26396f6adf31b4c36a87f6adef39d45ff8de11a4e122421591b922ae0b647e256f5828e0e92b79c2d11fb150ce04094332d514e2632b93892db95bc6a9296efa502587ab76c7a30f7e1b443ed56eb846a08dc03192f8add32df460356e78cb24b4c9f78606a36f46dc0e4901eadcb2ffc0ed8b6aadc7134c0dd56e18efa16cc412940d0baa0dfc82fce751bc238947268d5d0f961fc4244905eadbf14ec4ae84faa867209473a8bff1bc21f2c3f8865709124e344b989212865462ea9b9149062a462ab6ec65702d60642b6dc0b7056d5b6628692b6adaf49bc34a56d58eb60ad2b69c1fd04020bdab55c4650ef13c0678096aaada3135c24d8826845f08bc20556cfa43a1a52b66c37b09ad4e063249380ad131fbc9b143fba2722eea040c08107f5408e2d086949c1746ec0e4902297231de43f496cb2c3d23ae3ad87728aeb1c143a2856d8db61dca040c4b101a6209404084b101a6382cb5f814d0d4615d43d98dcf1cbe2fbc0d5848902d6076c2b693f516b625cc4bb940d070a23ac43e8e170396032c09c81350b6617540338e4503221f742954a3b86ee571a2bac081278e1a8c0a684b101a6382c23285750ece1aa45c88797147607040fe80432461382e25880d3104a0534040886b8d4621ac3d98d1d1b9e382c72f55d38eda34729e4c7ef1211020604084b101a6159c0b2961f104a574c25880d3279213440408825081a5a229e4c4b101a60204b0f882502ca159c9e495d3ad962e4635195d317215b2e232940d09f64a043878a3aa79312c406988250d464f242158b90a79312c4069882501024f24b44c6a31722195c3da9688a7931a8c2298b910cae1ed4810c5670ef21a8c8e589630eda34a2040c0810f81331e316862f080921ae35186b7194a15d43b68d2919f206ac9e44575994a4d8c72f8dcf09123bea2b6c86b10da4c8439f93f52702397a040d2ed0962034c2b684d50d52196426885670fd2209453f81650d462e442ba919f03820c0417e81fd0e2a0adc91892a9010210c48108cc68aeb4bb43549525038206c415a95290ae95b1e2ea8564a5db1b4c976456d8962034c412865914fe0594b63856cad93033c2cc56c788ca) (ReplayFast.packedGroup 6 0x2ad40d881af09e600949bb945e8667163c0f08b6b066607742c78e3d2b122ffa4a3c4e90cb64b0404185468b1f47b42c783332e46251c3309275275e1a9cac486c90b9a10940f086b7038a2c84b168b59242a2d6a93ac66103c21aa43648b53084a50342ea86b71b12383c7168e31242b1f340b886530a0617a4a3b8e92928f5c8c2c787b5128e4ebcac49686928f07841998947163a54fc59649478d4a19842589243128e2ad4a3f96d924ea595c0bc928125de485421c819703865ca423357238b1e07745df94a9aa7e2f423b7c7510edd14568fc851529515a3e42187e0ac6313a483894132881163e2c791ed896220ba2c7d72d0f825c8c35393af0b1e1984ac486c90b9a47b423c842503c20714b188b3316b2192435081ab01aa34e49c386232d1e25828f6c7b503c20714589962d16661294946846f0e962be439a91ee8b1f5cb4b9193af03ba2f742c7847908be10945f78bd10d4206ac3f78d39270e188c4b0896b10ea231446d81cb089e0c24260458fae5a1f04b9181dd03c24ebc5ee86a70f6a10945d78bef158e2f4425296010bd21a842ed81ab08de2fac69c938723da188c4b088751b76163c0e5572dae461f5c3be86590bb61734b96817b247e51fc0b08ab525de47a40cf572d83ba0784563572383c20cccb91972d084a07740f08be50cc21ed46e08b531c6258e4350972b2ce64e1ab96d40d16a55cae707873519855c8e0ee81e106661a9432c8b5317ca490c0bd963cabb31a9c2e695d90f8d5b1e2e686c8acef17743be551f89e2587aa20d4a5288259c2a73c69d283b193ca7352d3850e1d2a76fd1e911ff4fe40bc923e91b31f5c117461b8bb65b1a2f6c6192839140630c861a89eb23fc46c433383ca13d2040c5ed26f2198428081610ace2ad435486c925a61c4cb6f819f02f613d40408d7506663822280c4f50a0202046fe44f5884a3b7c9bc86a90bda198404085672a3e59dcb918ab52cae058496992752502002402084f503761eb4977874508ce5a1cb94c383051e04d417d834104795a1e0e281e12c5a194cb43572788ea35b2b91cedf0a0239746c8953f1b9d59dea8f85ed26f219843549677294a2ad40b092d32c2e13b4a3087bf2e431bac9fc56778a024de43549243295d547e76f85010bda02042b384392cee1d2cb6c87c1199652d4a8f56d9956a595c0b08041033959de0408edf087217b49bc86610d521b2492196d9156a058429d819c9dbf159c9bc86a90bda19840bd97212cee14040f08edf2c722d6a76fc1e10ace4de435485ed0cc205ecb9096770a021b2476f85d516b53b7eb9085ed26f21984354874b0ace05ecb3b85010f82373c6658e5d1c8a52d470b89b70e6a1a8c2a989611dbe36eab90c5ed26f2198435486c902f6590492196d98a0252be0f08b5aa8f3138cb8f4501a8f24de42f6866101021404a57966aac3b105458c54af881a17dcb31869f0c9205ecb91450181024de42f694792e42198435486c9295e2cfc2ee85011ae952be04085f726f217b4a3c96632e42198435486c9167e1774b1c8df127da32e2a3cc7b926f217b433086a90d9251e4b0e85dd0baa52bab0ed72128f21924b4354798f721094b6c85ed26f21aa4b9097270c921984364947927da587465a9639166551e65a585d528f15b662f693790d525c84b93869f0bd2490cb148b590aa62cccb6c89b6ae4f1984364866116d61774b1c84251c4a4fb466a5725882a35e2b90d72103c25c9404083331ae95c960f080811c115c860f093790bda1a7c32485f70cc202040bd96632e421034b91c1a1029a17fc98789671c124e1c6d65721810217b49bc86a903c238242fb966302f61a7c32485e90cc21b246d687ef270e116c4b089091b7605342a981a1086a32e46fc93ed0ba237c2b8fc6490d3e17ea9e6c7d9279918763d9861cae3b0204701571b8e1e13da30ec6530c395c4e21291baad5305ec21a81a29377198c0b094a52c6e2ad426d89ba8ed322ec3b455358f9a54d2b17c4e323b14de6040882ea49f4b042a549bba46255aa4dbc6a3266524be55a86ad0cba0584b1796170e264de2489c7b50f72395a485c9211d251da64a78e928e67154448945ed81025aa42f6971317fd18762fd890b0e7e49144a8924e8bdb5c6c0f085ec8acb1d942b245ed8bda5c4ca068ac68bdb5c6c0f085ec8c372484a0e45edae365c4c5638be12e3a2fbc3be85b30baa2fac5e887b50aa6194c4dd89b72e3e1db43b4876b0fde115c23781ab0a06154c32986a30d6e4ccc4b08967118a23dc6dd861b1242113c2cc861d0bda4b6c3ef88a10e6624bab8fc7ef08ae1a8c3ff89611b7618742128d38ae3b194cb0e8bd0ae375c4c5ec54938cb24b4a960c4dd25814c562e885090cbe524c98a5719850e10fab89c1dd2e255c5e3eb84a510455c563da9680ae2738240e2965d0d46195c6d6842b270e34e44b089690c3a36ec4868553276e37e46fe947d8baa1df293ac7e9266a49d4022947cae17055448447e38f9a10643f157098e0a1d12542c6a315095c1646e804f25f55c0e3d987fcae031f5441156ff8ba6488291ec79f2db606c434a461b8aa623dc48a861b24795bf609d85a502695b666dd8960ad53020470181dd17ed5a0e92b81bca5df1b44977544192965b62705d1b5079242e2466c7ef10d723349c2408181025aa44359441086e))))) (q (q (q (ReplayFast.packedGroup 6 0x2046fb422b8e6a32e203ec22b00fa151c27584f10a9a1ed472986a10a2a0534abc93808a2b200c27887c128ca06ec28a8a0509a632b22a6c40d0866363c2a6814d2d4d15363509381165e37322a3c33300fa5c7471b44eb80fa0ccc701407d845620bc03e84f1116a198c04a85d91a4228e41c2838728b24df40ac863d02f2151c2a684eb2df61d1c4a4892f8db61dd245ac7b5105e01f411584f10f821a74327892f1722200c45a86c327ca24940a6931328ca067428a8a37270e27ec0998cad8db207f410086e719471dd4aab48b590061abc2d98a37029a057c45a944d1b6e16ec6e54b918f6a1a74327840d086628e42d986c3283a24943e69313270e35b251cd6a70332135409d492f8f6a20bc03e822b09e21a74327892f14721b0c4918925124e23dc9898921270e48b46d98d6924ea32c40498387027604d42e780cb1b925b44ac384532e4528e640185b3146e057ca268e170b76391251bc6af2796067428a869101121b64af1492f8f6a13c434e864f081a10cca9584330b665a9c0cc92d70276133c2648dcf2622364245ad381120a17a434e87ef1b7615449074515a6524f2a1e8c0d31c6103963e694fe80fb20bc115833300fa198c04a892f01ca034c1e8945926fa05340af863d2d0a4f921e8c6630f6a1a74327840d08660f443e68d670fde116c9c3890912d2259c0a6890d124252fc0cf43d18cc61a7432794cb23f250740a684e10b664e5a072c0e50866034cb0d40e5812a198c3da869d0c9e51649be815f0c7a05ecb2385b30d862494493931312424e1c9168d6880fb20bc34e864f04562e442fb87c100fa145407287b50d3a193c6e087ef08b64e1c4848967029a2484a249275198503963da8daf01ca1fbc22d9387281624244b38e11029a22d424d946528924c0c6808cbd0726081c21483d08a2b1ed434e840d086610dc0728a371ace14547154a378f6a54fc9c393d3194514562f4869d0c9e1adc6b38caf0f9a05c439a851481cb36bca9f8d7a80fb1ed434e864f122e01f451c8a371aca32b41c29465029a05649f285b30b6e04ec6d880e5027132b63da8cf52d0225a44869381029a0674a248089195a0844b4e4d65881a10cc9bc8d6480fb17a43da869d0c9e01f29bcc7b50f9a54fc916950112a2053498994652d0233d25c8c82f04564de45c896d91c612e462198b912c373614a9f8dbcaa571b0ca0e89250f9a4c4c9c38d688fbf25cc49087dea9bf0ccc6fe548b9252243436185fb0b66522a278c6af156a51fcb0b91ed09e2537a072c0e526ed49d62149274a7a71cd4214967280fb4e1c03e896112d224946dd890d0d8615a4b8f5363a70e358a984c75b243138ae3e6941c975b4fd49849380916f034c5f2422b845622dc5fb49b18d42242245bc22b26c64de434e8be5116e2eb43da869d0c9e2f443f7938712d224a448686c30b6604ec09c8055136205349c08bee936351944e293cb2c3626c45dcc6af0d224f4c91848b7a6c608ac34e88b7175b0dfc1c28bd10fde116c9c38961118a06aca958ba6916f4d8c115937917ca5b74357869d0c9e2f44a9f9387281625a449486c30b6622dc23281c10d2216145278e2a916f04e409d815d02ca271445b860909d22eb497685830db21dd245bc9b900aa05740b2969b004a504c07280b109e24a1445b957517d52eb62ec84e91a42020ca098024916f2f8c5dc8ba1175a126c45b56dd8376134ca3289c5279638ae34e864f17a226e49c38e2b0aae25a2a20c691038138aeb9e813b00aa04e2115c22b03be195c71551b78d421fbc22d89089c5738ac22d8dd6a24b1b9c3ba4e2b9ca6375c3508155279108ae0ef936326f238dc1158e2a90db24cc2c3422b829a1ed42158dd703561fbc22d822b06fe0e141c38d531a46333c2428299040e113c1eb88b5119108ae6eb953f1b32195c21597411cd61f5c35e845b152e2a640ae8165029a1ab42f787b5045611948cf8e632da251042188e1b199e1d2c39a807123c23d1c30289548457195c2158dd72e8239aca9f8d9908b61ed4691822b00ce5b7443688b326260f5c33582d305be081c7d58431199d08ae69187d709362a5c6eb8a990856348409a8e6f236e10c4115802501c6354c242829922495cfe3b395f7059a0b6488651b79c36348c667874b04221cd410380711e1538ae9bc936303be38dc215865702d651949e59071295606ec4e281a90f6a375c54b8e1b2a7e5d046cc8e6b09361f5c41184d109a638ac6ea973f199e1d2c39a91b69c571dfc70d81350276032c2d285b31c92140c2cd8e2b11f612144908d530fc21e4c1a787352496333aba0c48929dd5cfe09780552e7b1abc348923109e61602a3bc62f28ed4d8e9b1973b86662f62b9cc6a12e154d8e19981df1c05483e9f393630b66483a282d2c10a0937366b593431b99514ea2994b0ac371abc0dd93cb08a61a442c087fd09c2586aa51c649294558963299624a897512c2c057379aba0d9c5b5573581260e0c0d28295051605e4a5057338bb61df2b98c7b326655cbe36b802488f311e4696572d8ab6173c2c257238cea1ff2b43c14d299513be02f80fc809313bc4ae94b3009151462da9450ac5b1e3cb8b5477844e1f5c2528408a8bf05349c0c6a1270149d639a87e0a42b13a455a458f896220a2199c4b110520794199858f1cd147b6ab5865d02c2) (ReplayFast.packedGroup 6 0x2cbc64149873e4b5c0a4819e8a9751942a58437140629040ca8385012a04d4232815f02b25e1cb408de911d9152e52080950cc648bc0bc854b14065e2a2a5c095033a0534917817b02f218f4ba6854b148227b41c28d210cc619e4b9a820f041a4fc4b2383d50bba1194401923103821cc434b8e6712261d0c63a80811c5d1d0e32485ff244a4c3c3e689671b3a4e146b54679812a0e1469089ed245e05ec0bc81751b925d342a58a41026a04ec07185dd271a0f543a188c1041a28b4012454b8a9602541c28d2113da0144917817902d25d343318a410276174c33c8d8e91830a2c1a5834111820bea33cc64f070a04ec2d9813501960674bc784651006057c92792310382135c3b3869708d21b0c491892510ea4c4c0e58679035637843da87f8af1f193c0a684651006057c91881c10d2e1b0c492931327ca31ec9c38c4c9b1f54ac1c2813b0b66363c738454b948202543318a030a9605e4bc5c385026a5194232815f2f1a4f526c7ce5b1bbe392c71d8c850bd250b42a98dbb12452a960af94648a970254331819f02be280c52089ed012a0e146908663154a5e2c6c7854b0a1a11949ea81352f1b02c4b40578b94825e1abc4c45b2c355e1e04a8663033e0e14a1b89f302b204d4bc080b12581493e1c289f327aa02c409a4aa5954a1c2c3829436954b02541c28d2125522a942b69436918323044134aa5812a0e146908663033e27b49f88a4108ca056409a96810e8e02c49274a41870a07f4100846505ed27b64dd81fd03fe1b8436c8095070a373421b8747125627b2516ca41145a2a74552953f13ad5666acc807aaf0b01ecbc1d5cf0075539e3da87cd29cd5e0649992a90e16152abbfc0b1056d5df63da94e6986f1f346188c37185a1054a64558d8dee149403d958d09c95dee00f801d0026398abbcd2ab05fa0842bbbc969125250b2bbac177267d5cbe0fe972f25515dce01f8216aceb02c415741638cba058cb3a57718f4e0e82bb7c1ab02e212040e5522b8d5a17bc35f81ad24824c9c52593cb2ce21194070855f24565d3c34a576daabe0bfc648576b809a00a40858076a60b1bdc46e84e511c2224a7bfcf7f06024c1417b4f7f80864aac95482fd0da602c41a282b6859f0b3c7bf54878562521c15a55a9849256a2bb4c76305695d9ebb390af23360ef48c65767aece430c1d591b4aecf0ea41d890b8953f0e5454f544d833a06940af86350c7205e4a26576583c62c82bb1c6bf035a5162bb0c41104360e54875575f82be06eabaec43327055d6e9ec953109864c1abacc2e904215d5e029830f04415d5602c826d01415d4e84d90b5049a41eab79c26305b23e0a81dd03b077642e2ab4c1ad03a90b3eba99569059e5bcaab4d7531f6a0b6cab4575385ba0b7c1698fac9eff5d4c7bf8f7905c255a27bfc2d71efd5d4e8528f8505aa4302a3dd2f928f55d46258842524155d3e3b182b0ae9b05dc91754578d661a6ca2b574b8bde17cc3e25749896201f2ba3c7d71045563e106828e8ce703bcac786810d0a16ac31e81d08ce310cc9be4105820a20344b989770c4a21f433981ca820b19e4338810503955d160bb81d6ae470fc4b9140bb89b2224c44c88e1106a213c27280bb00ed5d0e006800b05d20ad437183a4ae7b1494272573b815a0a7ab91c34b04d608d2b8fc05d00c219040cd843aae3b419483483cb20755c2e0f38cfeadf71d9415954c98c9e5322a82c4152a095b763dc9504adb7069426b805904e608e2b5cc185080958b699e962cad3f005c00e80fcaabb557421d551d8c8a54729bcc64526f158de327969ea9f3191ca7c52bd8cc658da95dc7652db50fde1fb833f25764af415b45198caa146243dc5bd10f5398e0e18e62aa0b1924a8254758d6a51d2b4ec2272d715a6e3dd8dd0ad0b09d41c7568185fa4aac17b4f7f85b23dfab0dc69d0c8a2422af5c0230022059aaf1c70b10e5561e2fa85f3074555e620d8942aa571a7434c8e60aa03006400f84dd01fa16aaa7fc36716411ede32787b6834702640d14bb7885610545db54df8ba657aa0d1c66307aa068a6b1c4851ac552fe3d6947f2cc5526634e9386a9230d9c69e54598be25242a26d2310d2950f634e93009b574e146d5540b92aa027a9f7c55b0b594f4e3dc922c8f6f1a643db537ba4521ffa9bcc6990bf54d4e21293528ee31abc3b883010e2e161a994c37d256337a409a444f889e25c2912d37b0bfd483e34881bc9c571cd421487e6834f069c0e54e118aa62cba6e6c16103393726316943c9b67032c96f4db1844e0a2a227c8c7089d36beb8892249b1f1c3c27f4b8f885610a45c74d7b801a1b541d24cc1a81a33026b2c21112660594308460b8cba518430584f3004933062ed94b10d22512a225c045089511e623a8478997b234444d460d8c164fbc3064cb181023302657c043042132b609a813b0ba6041a024c66302c601223b4c7cd0ed252625c8c37902692cbe09a813b019616cc2cc4a398c921ee49584a37849656b24a4c18511b113ae021962280fb0ccc704894900fa13acb9d407dab1201f2502d2450a5525261998df700fa22d6360808090df1c3c38693348a9b1ed491644eb866613ac7044547832221bc29544eb89d60ccc35086571b5a1fbc22d970a89d701f427593450cb2537a28ac70f0ee913ae19981df09d513c639f93b689d7)) (q (ReplayFast.packedGroup 6 0x1f040d690590e9a23fc0f097a4815f02bc0d680fe8f4f15cc932472d8e9a4e6c3d38f79206e42840868b5b0bf2429c5af872d056a4294497c2cd21111e9e34887a70b0e24bc16f82c71f623e6490c8b5f2caa2a3e72e95d31c6124be8b98fb520ae04341628b5b222a17e490c8b5f23011e9e98487a70956207c1ab823b10d31b4449747a78f4e0b140e48fae8f4f0724888472d96be4bc2192c82306b61cb4ae14157864a1984bc886bd02ae406440f87930f2a206c4348a8f156a29fc0b0819f0f4e529427981350bc12a3e35e832502ae40643c98795103621a477a87c120363d7409a97a6951b1ee45ad48ffacc638343dd8dfe90d33a3cbc886610f3e19040cb900f03263fbc3b287c1078e406a3d3c1790c36599c0ff83528f3f14d402d85108ecb1aa43308ab514fe53a44ae91e90dd623fa30dc17927f1055e1928303104a198435497910efe1e7c30d901b25de1f04a6c85f7156a0584a7487130f461e9c806815712ba5b7c2e68ede82af3fbc09f81891dea4e640ce802b047e055c43492972b5a400413583b71fe5186e192877f0f3e209433087ad28fe186c4fe94bf0eca2a3c252928d20264e64259815f02b240445468466951f1eb4a3f94b902921ee43da900d072a374a3b2c661064a1eb4a3f861b104a52fc547900f13fa1e7c0cc94ab2e2e1d92547c419096e52e425290128c37186c3d6947f02f605dc4128d37191638345478da69a6f05ec0bb87ad28fe20943dd8dff1b2631e4547c40f03c2403c92981970269186e3d6947f064a1e7c30d8a17951e1eec55b479f83fe08041ab461baf22198441292390f5a51fc3548325142e162c74786bd0c361a3c34988151032488c1ad806528f6503429a8d368c37198441283252e2e186c0d0819f0ecb10e4a30808f27f1186e19297170d523a3c35e92d7201a186c34a81b7076a404230dd7910cc2209491c87ad28fe0c9450b858b1d1e1af430d8013016e0d5c1ac8f5d25f208ec40e947b0132503477a811b24a5186ebc88661104a1eb4a3f83251d1e1af498b879f06b60d5c40e87650c82186c02d8d37a4a634be77a811b1eb91e7e114805928750c9674786610d525e4435e83250fae29dc3cf87c1142a406a50bca171ca2322c70685d503c2494a50bc7bb1bfe391c63c85d5295d2856a5a8e710f76396a3cfc16129d21bac3cf49e18f6a1ee46a8479f82f659049c1816113da058c21a940b033d0c961929011037605640b0839f0f8240341da901a8b3f34dc61784811a5d0c9641297ab1d1e198435497910d7a167c80c832520021e7c34981b724791e7e74796eb2f56404c0de815902c2119c1cf900d0f3e0c7c80292bb05d21a543b182b7002608f497c8727032a064c14a479f8f82406c4f083db201e09ac1dc8ff2864b19843549791104a5eac2cf901920260c943cf81bd02b205841cf87c1201a406c1f089e1a97234d23cfc8252f56404c33086a92f22167c80c83252e8a1a4c0db81af10461f44a2a83a3201a0f846978a17142a30ac0f0963313c1167e8098e8f0d7a205c2cf81af036206dc3cf9005247a4004696839f201948f635e941f28c25baa696c4471a59167e74781bd0eba1a5496b923d0b3e4034802879b088e1cac8008d2d862e0f8469657abaf5248e425557a982f605dc25557a782365e965ad87b924a55c760ac815f03320264042828d004a158c2af85e0a0470734811568f884a1ed4b475521ae3a54b4a90910eae3b427486082c1211d4fee20d806b032144de0bb81a5226e04b49fd47df8f961f7c6b74e0b84b6093c83e4931ae3a24c470557a3879642a2bd0c3b52ecd5e7ebcf83af078a42aabcfd0b107724612bcec27d24f95e660cc9798a59300b4ad392c924015e6e17794ecaf3300f4142812d2d6d4b46b7583f325a15e5e37e82df2b255b1e35396c6ac7f4ebc3bc55b784ea56da914c64d0b822a149149532a7270e54b1f939e8a0f1fbc22e85068cfb134426384d322ad165e3c285530b2e203a105c66103061ae43eb84a7286a19f4ba2820b0d1a1b2432085a327255e560328238af271f34a64486b8fde0e5422d886aaf2319849f5578f83064832bc6c179010e48ba306c95d0c19515e352895d2dcd4f360c181d2a56716dca99945712454abe957892ca1870d04393929ca15f1c2427e477785721dda831c62f07e6018a56fc17b0cc64f32031d2b30476018c3204adb89920e3a30ecadd15b62b9c56f84e30c390f26009800b013d0ece0cc81ba87630ecc1e4978d07960ec483143b3af1e0ecc86183bb21550ece1d983cd215d5e3e81c903d076a4102bc6c3c920ba0ee483743c9879e0f241db919aaabf004c005809a9fbf3f7caaf576d99225db4afe8fdf9fbe0b841658f76af0700bcbc18076af1702b496d80db10ca228aab9c89b114a251e11080050545020e09d8139038206ec04680832ae513a62ec94a520e213a4a09815d128e59c2bc3c465264d526e24e949aa7931a849e4574d8bb63304a5881bb0d2201142c04cc1ae663302b9ac0f50cc61abcb23d3172eb5519e0a693a8836705dc0d29137025e06cc0e846738baa19ca927d317037938be0d094670339363ea3f8ab50e260584356865d033a5b7c3be4a418d7a1f5c4aa49ed8cba26ec8f6963c91db05849f148c1898610ea1f6c3ed073d15862b085b08e87005400d81008cf3) (q (ReplayFast.packedGroup 6 0x2c62237c47908de30e42368c2a88df11ac2398c2c87db31042358c50879711bcb934087810e209435e83cb0cc210e40d281770c7a18d49cc81610f8205640af818907da23fc28897a50f4e5e045208f07078a3c9a520c1a50c7a05dc3d39781023629047bc825b1f5529060f08c128f4f1d2c617451191fe10e4a0681350e9634dc50b8cd30f4e144490d47a783fe37a4b7545118842456c12990e087db3edc8af8f310236144449992ab22ea0fb48c045119f6e3cc408d86c11482429ca0693af04b62bca1f6c0290df615cc1f6926509ca0014472885100e90fb628985250e9645f21e5c661104a021c9cc81610f8205640af83cb03fa4aa449992ab0de20fb428997812582029c2888fb71e6245d48c0811b0f4d2366089810d1dd114463308825010e4e640b08a1487db209433080872732057c1e5817b02b21aa41f6919f2e5e467c95486d50da60704bbc9257056e129446c43ed904a1984043939902be0f2c95486f10da24aac499821702c21f040ac9791036e5d64a1a83ed064a21646f585e10a22159c030815714d63edc6ff917c94d729ac47f4dff8f8202a408697a51e6245d46fdc52524c937ae2d1964f0a1e5cba1f6c0872f221984ac485d5026a51bc3eb817b10b23adc7428ebb1d7a15cc76f43cb904a1984043939902c20fb43a583cb036e50d46f588591d3239dc1928ebb04be1d346f9c07d19a537ae3308825010e4e640b087c107da0f2c0db9435148223fc53b815f2f2229acac485d5026a018428886e10ada119c9ea80b105f529ae3a58dea87970fb43a58661010e05ec53b87d7104a4e640b087c102be1aa4bc886bd079621640e081ad148223fc5358debaf4a30be6178fb302363cb2617c1e10e9929ae2ea813500c25942520c74b1f6e45f48538f310e9a046c12f8cd300fa2be21e5cebf1d6a0f2c74c43ed8cc22094043939902c2057c3549791281a4ebc1f68a770fae05ec35e83250382216429981b10a1a4f5436c81ff04021b9c49582f70ee65db21f6d3af281a1f5c0bd8661104a021c9cc81610f825e4436086bd036e50d4192853307da3edc8be90a71e62097c08d8af287db2094330808727320584a0697a511fe5e440bd87d70d7a0c9429981b7286a05640f083ed1f663de4774825f19a61ed460b43ed8cc2216428697910d7a50d42e8940d0d52046c0868f0702ae03fc0598695243a0ee479243258f823a1475f97a71ced021e3548325029a06f43308325029a5e441f6853b25fe1f0404880870a6a209434681b1035e5cbc42c8439073e053482d957f076e40ea42cc6bd14d51cb60d689cf139a48c21f6c325029a5e44ab086610d5206f40d881af0e5a01fcac4808928ae0fb4b9787c121460f3c8be43ed8cc20c943969589029a515c04484f92f2204bc0ab8edf104a1aa40de81ad0e9a01f40e4885919a601fc0d781b12ac25cbc3e083ed142a429a1f6c25d079e0edc1f283ed22a521660a681bb1f5e45a42b9916d0ef25ad417a916f0f170f3c84f472d864a053435481bd0d1a2094330872d013e38bc52084388e5b1e2c0ab8325029a1aa40de81ad10b21d340e488250cc21b044ae8041185e3b7c3968faf22d204345ad85f92a7930be0408b69021a07847d88dff09c637ca396c81f00821984354895d004e0c940a681bd035a21643a6878b02ae06c434881bb104a5e442b385cd0b0e1cb461781e1019e37ec1158dea985f1b4436d877505721b743de8c2f1146216cbd280c91f6d1cb640e881f007e01044ae80090d1a1af43cf864102f65ea4396806305da0d5a617c6d10db61b743ba87bd05720bb4bd2911725b6460a42cc78b02ae0c940a686a9037a1a34bc895610cc2062436086bd1f66043401880a91d1e159c0608859110607c40e4916b103a254c04f895d008230bc5ad495382f2254a747c14d28ae2d6ca078c2fa2e217e43e0917c95e7334c567808115e51e2e192814d0d5206f40d681b10d1a5e44ab088250cc21b0435e880500aa02bca46809f0b1616942e685a3060600fc617881d068a0d2c32081971d1e3bd47d9915b21ca45ec88982430e3e1d4c162878b11a255ca77ac74d1dbe0204669824704ba438276fd72b1c753a3e851909b20ee1d341288cd301025caa617c14d29565c5c4118439277511e62378478864b0c9461787658d525e44330816128fe53a44ae965725de1e8c2e68764985f1f0450a8c2e9a6f23fc03e94b90e9a10648ad4c2f864a34dc0ab97912ac2209433086bd1d7e45f482c815f0326066491c915f0e9a07248b7881d0c82016c04f807d0baa334ca3d825121d10c9669b81572f22209433086bd281a14d429d8ab50f820c943468e0d1f6e41640868193033206dc3208c2f22be1f5cb0e8b409c1b23fcbd28e0d032606640db8c2e9c1b04347b543258cc25e4429d8ab50a6a503469b8157104a1aa40de87c1032606647068e8f064930be35e9649103a190475884bb1d690c9635e8ebf22be488c320868f103a1f5c40d916f064a460c0e484b7065230ba747c6bd11fe5e947478641103a04347d584b71f5d3a3e0868e849a6f5e44ab088250cc21aa402a812f1a6e14d429d85d1156a02bc3e081bd0326066470680ff0166488c75d8eb11d7e1f7447f842119a538360cc81930d7a50d490692d7103a19047568eb1075e3afa69bc0552b7a027c82a895d037a) (ReplayFast.packedGroup 6 0x1fcbc8812f0112024c33086bd2c6613dc0c99317054e02e434483570d7a1f5c25286e08adb04d42b680e901c64a349cc8a77262d1b860bd97910baa50343308089025e01fcb1984f702b2066498b87d3054e51ec34480b886af40841ab881f06a5182ea3f965729664bbc3f4946d2e510dae1b59639012615b62b68c8518a231046438c6b18ca10943e686a30ca634e22b6c135019601f471d8ddf1c96388c6d0976f0aa6140ca108b2e8a6734941998c248a5f31441ca8c4086d711e41b1820e86d31af40d693d926de2064a2c434b80925e44330835f06d20d2c9ec84a9143a287c9b78b12869701241b4835f05722094354836b08f2055c1a5850b88ce07021a5c2b908ce5d7c0d781b1069613de0d881af09eb4ddc95844799ab60ccc619436b93b22a9c03e899086970ae400c86d70dca585c81782292bba4a1465143259bee316c147c0811c0d065e0cb820f98260ccc669419786d6055e5b4808f86662b8a043c4a927b1012e6fa808118b1012604388250cc21aa435e804900961f040ab81930332023c26e85f10dd2137c53b82292cbe488c92b915f103a06dc8a9916122de0f6c512408f810e012404c815703320a340c98159029a198402587c10126023c04288250d525e4435e92312e3a070422981971d7e457c34a81f10fd6206490e916f22a612dc1ed8d771ae635e432489b0832f5e440ab8049010e024cb8e815901320664146808f010a48c40c9804b104a1aa447f97a5032e50d44af41f18d7a1a549118819243a4e2a0cbc6bd032e561cb6741978d7a065c40c86951d620ebc7564197a41a257a0abc661010e012402587c1012602640478085104a1aa4bc886bd037a06ec0d881ad08ce07c49fc924d2cce1b6437081ff03fa1b9c14682fb032e10d43b985cd015e1e7cb288157103a0d4c10788ff1c1a11bc3c5420fa2a6445c8748d2d22dd07c63e086e924ae08a482c9153075a457c13f83b7214d012e04c87648093021c41286610d5211e40258a7f02c251fca749461037a06ec97687e90dd606c491884672966012417d946d056e0a3c19f83430a19012e23c80872f22209433086c112de012c10785d52c7207c447f83250f4e0d2c72084758f7638ca1a5c34b1b4e39447148e61081e11d42a98503165e23e4480873f11b653e41e684c08697117c3dd8e471c32364c2a98503081e11d459784f5098107c608487c1047e06247db8f31005213dc03e81f1110221fc425885500e6001405f80c105720d2a27bce3b0f823cc4b1c834b0292454c27b91810ada5c6cb84917522fa14946c083951b7113de7db87670ae645d427c84f72502002436887092e510d2e7db8779230215cc8ba84671555083e02580870f8211e411f979103121b042f0858b041e055c46c97a51f6e3cc40548029009a01cc423884910ba215406c80c101022da2107c96f08f21b04285820f064b1e9c3da87b9010238d2107c50b08f2012cbc885e10b4a083c2d085a3064a25bc3e088250d82182c1a5851195b2020459d434b8cc21f04354842522be0d2c8b784b322ce14340ca81b724451436a2a96a08697021c025965b12de19843e088250d525e4435e881d1032190434a8179032a06c491881bb14d65234233834b2b1d142e3e0850b0c162da2285d7a5104a23fc4b7895e841f1f04107822993fa285a107c60b1329012e4b78087047e5e440c486c10a2650342e8822902ae012c00c801f01fd012e3608189010e08fc4b78513281a5e442e8822902ae0c9423c86a9009605e435e80ff015e2bcc00e81bd0fea1fcc0ca8741271a580a025c661010e503419297910ba2144c4b787c108f208fc41286a903121b0435e819f02be08a40ab804b0d1e1a4c40a81c1244614cc233852f0a16530415c933d041e2664798860b22ea5e1485342298f822364bd28fb71e6202a4014976b1092213442a8883018207c4040925a80970c9411f86bd02062bcc00980170096029428682290fa2207440d83550aca488c0db851126ae1d04a43820f051d144628987c10da60aa43ad93f1250a0b3c67f85111e62182c8ba9783214d2bce07f80af249125be23c8087104a198435497910d7a06b49ec817703a206f4a1a84a9103a20640d2965f12de50342e883252e3e1a54520c0b3020125be0bb81ad03a24f64b2d936f064a408c2f04479810e209433086a92f221af42eb95892cb611e40d693d902ee07440de9435103a20640d2815f02b20584b2f83252e3e25ba23cd7910bae11e4520946d28fd2906bc885d708f25c3c043965b104a198435486bd14821f047db8f310c1629ac0af90af15e606940bc94392462157c0e085872e12119c39382f505152bce0148ebf047e06240ca827705021c8c87490a72e12013c8c080732b9e5e5a535c19f033a5aa482c81750502429c1cf83b722a52906ac48825133323fc288c95f2f4911e604397910bae562411f8825031211e40af81610a221f0430588ff12bf07843d3c7a719161eec63c47a78f6a1ee463d460b9f6e046c79845118f82159cbd28fb722fa3cc4014958d22ea15f427e91810e2e429c16f895f2f2d11e604397910bae596c2e69589104a1984354819f033a51840de96a902ea10340d880af073e055c46c847913322cd4591860b072a1f04bd2915288f32b8c23c899b164a2cdc305876916b511e61998b292a7e)))) (q (q (ReplayFast.packedGroup 6 0x5840de81ad18d50c961928339064a0a9c0f8806f009220943308c4b1b7a021c105838f1ace0da43e6968686730a9c0f8806f00961aa4bc886610672178463593d9010e082c23c846907da289a19cc2a703e231ac025845f03e201bc024835d104a4f640bb8087041611a4b2284c107da053446a8d850e7e4e02192c2a703e201bc025804906ba1984354979118de2a046e293d902ee021c105842508f211542348d8b0bc213043e6964111ae242c71a42a78096071403781e102ad083e0cf81a107960e3c21c81bd29561a34b8b88590f261e7a0f8c04b009220940f881610cc2159c55a86a92f2251fc38996df033e05ec0bb8d8f081a1eb4360808106ba4e640dd845308ce0dd423784c111aa4c4c64389b718a107c636080810ace01bc02580492f2216cc41286610d52083c2e882a70d461f040f8838f0e96021c3ca87b50e9a18741928425239206647a9811b1fd10c963da835d084a117cb4791c908d25a8c21c41f18f820c940f88369079605ec0ba97a918820ce41cf846f083213dc13c87b523420edc86544f78f6a46ea1e5c19f050a06821b4c177260e0a140cf41f18f82159c35e814d02be13e40f8833927b205dc23c92391032408c54487b31db6138c53743399882106419c41f182b21af40bd87d7086a592c0d29707010a09cc2b1840703e217cc1d243398f9a532c63b43258f821a8c2b3808706ea4a34620962708321f34192814d29961e9c630845f2d490c961ba87790f2a23d41428325272a16c43488467037d0c963ca83390a190a9e10786c1010219843548aad08f2321a107c6c1010201bc02588252f220a9c19287cd08320f642b385e1041e4f6423494b52c8a05341b48e5d07da373a1b4c69f28610c963608081064a368c9df8c86864b2094025806f054e159cbc885e10d460c940d694351b2235b432484570fde59141a5c14d12110c9635186c10102012c3548c7318ee1acc2a985e90c92117c62887ef291224244b0814d122a06a40de42a78d8202040bb817b188205dc3608081041f1f3420c8c77190e192434f855480df012c02497910b662094330813102665624a0685d5287e01bc0bd82a7041e01f46358c4108321f3403e8c6518ee5894643420f8cc2209415397910b66012402581332b1250342ea8131287e01bc71d817b041e103c6d042a7a81a56243308a7f2cae003c153420f82f6083c0af819509f21f047118e5b142a138c8e0420f86ba06ec2298e4b1ce2321472d8ddf0796154c35185e91b764d02037c35d2c7a067c0d2814d081a01bc7118e4b1ce238ec6428e5b0aa6140c22f94f9120a243c47b88db0b320724260406f80fa31ac6328c77296a47dc9f687cd041e58e4620404b80925e4441286c1009604c4ac4943f0649012e41286c100de4ebc1a583690096381a1b4d2bd0cc229fca52972129d1012e3608825009201bc9d7834b06d2020427b964502ee30ec025864918be1a8c3e684151a72312227bd4a7071e021c27b436980de20949d78df686970d2c0a681611c0e37dc040836918be38040d694351af25c94a7e436986d225a448693811bf90da635184f7035a36aca1a864927024d8c39f87cd2cd64d82037c8252f221aa4360806f0bc20da4703444d890221aa037c82500de381a0cbc661032d0d2e3d6947f11fd01be33088252f22173452e80490b6652fc1a58b3f1bf237c4704850300de35d43378c5b27b211a4226406f8a062cfc2d98501010e4a3462d8cb9019e36b42b6806e8a0305ec1c784351b5a4e0c0d087ef08b61a246fe44f3a48e01ba1a5c6610c92194c5288ded032f2ad40b0876509e6186c0cf40498092065cbc888250d824ebc1a5832489ef37dc0408c5a869706b40bb94352c8a59040a688ff1c0e37dc7048d752cd637f435196f680930d2c0cb80492f2216cc412866109ee173428081ad27b250d42348e07297e11366f88e091b5a35d4b3586530fde116c3e683951a7219b422645019c0e52fc59f8df91be2382462d85030ca619bc6ba817b0a0223e447d873f124249d465c843527060684a2f8dfc8a032cfc28180cf1c125b242cd86770cea19a46d6845b0a024e146a08961090a0c2c9da466f8d661f340b8922d129e23dc488866f2d9114062818b3f019e3824280856d1aea01bc9468cb88d1305344d8460b90f6072a2b6c8e711d223dc98985990cd24e1a280d53f2a6e04645a144f7832e2094703834b2f2217840cb88250d521b041b444798d7a06b49ec817703a203d440e80f92cbe493a1b4d4bf0d7a37dc0408c5b035a4f640bb81d1286a36b4b1a8819204635d41ca87c12b0e3b0a1a5c197104a198435497910d82562452e836906490a9ea0695890d5219840b089ed0eca06ec0bc817b2732182c233419786960a9c36c81fd04021b9c0cb95890ee60bec50342a7854e065e0248197035a4f64a1a84a908d25cdc23c84f707da356c1b38b6889ef52445994479a9fe34ca1f6c7ef0f6a117c21283950f9a14020cbc04902ae065c1b38479251a13dc0f083ed18a23104643852f084a11543f787cd0f6a1406226866d26ba34e44b08619280511363e6844d26da140446444f783c232121b5c1e118a231046438c6518ee10943e686530d4234e21abc9db06662aa2153c34b0092209433086a92f225624a0685d506d20dac299856d054e276c03e8aa8854f) (q (ReplayFast.packedGroup 6 0xc5423484c08b2f109423894ee8aab01244144537809635d45178a310d3a07940f581ed18822efc59081ad1cb2158cab58d7f1b12364432694448097012c5df84f1188214dc0ef8d988a6f368c29b88251b4914de0258bbf1b42195c29b8b210d52490c6bf86c109e231040b586b70f9602046c497331ada36446b785e90d421ecc4b889730fbe1cfca7886248a6f13c4620804b03b62efa278c04b177e14dc6cc87fb0b2e1554ab4804b177e14dc6cc8651035a52c407792cd1b1236346c8869b0b6e1b0c6d184f11249165e2aa85371b3206b40258bbf145e28c42298d6d1b461fbc0f48b2101ce4ef46c881552c3515560258bbf0a6e36643fd81ad0a6e366424e84a11b4a155426392cd1b2236246b687f11a6611a42b68d8d264e06ec340814d26764ffc6bf456d8d3616dc2cb4555894236946b687f10a6e36640d68a2f14621554590922b29624f2c6c88453029a586c6d145558a6e366402581e9177d14de5188a2f1ada012c5df8da10cae2094b3d8da51b4659fca778d3908d2121c3508d33268e3642025c04b1b1214dc6cc856d26be310229bc6c10096362425880d31b41012e29b8b210d5e012c0b0865d2eb6310431b8193832651fa025cda31b2215546208537164212c43508da10f66192431e8d992f224ebc02585cd1afe36946c687ed0a06033c2f6814d1212116c6b645ed8962012cb3d8da50d6e35b46b7848912e6041449081690bda1034ac2463d9b22155462085372ec918de0f18d988aab18742aa8da28c671334887461d8d5e5e1a2aad3d91ada05dc99f8da50fe24d7c6cc8ced08ba586c0a684c7179914de2aa8a2f1462362429b8c411cb24d7ca238d6d1afe368c6cc9465245233b229bc5371b11186ea1c81a48a6f14dc2b6c0811b4115565178a310ac6155462045638d5e06b4a2381bc8aab56246cc85379b42193c3608a2f1462078c0f281df16422efc6d1869d01a6362435791ed1ada364450a85e9291225844b48dbb0aa2522a286d1ed1376595a285c4870f0a1fc44094501a16643cc120915689f316943ce44f78d5e51042c3447988f212142438c1888f330342488cb687f3326c65a848719ad0f2e320853703490dd65758c9903c607a460493d917110dae10181ff08010da637b973c8697046c05f43398e3e1d4c18d8946864b4a5c44e92610d9a24b2172c6370c5618f43188723051214dc3a442a184422dd439b420f846e5704b8041d9895203ec411868f0d2616c431e81d884171a843d9930c83e30264917419580be0d0411a40c782f2509a05cc7b9085650c2057d26f0eb64bac15a406f8bc618242f24049832a02e4037804b00920d7441286a92f2219840f8845f015e031c9ec8087041611a41c7836902c2539410784c111aa4c4c9998dde841f05dc206840f034a28cc04c84790bc1031e05c82a7190902be330819328fe5e442e685d7054e012c0f8845f032a02e40378049104a1aa40638303015e0e3c59a8ae5169a2d6c3f783690c8e1a22063c0c70d4231e40438d4e818f117c063808718ce31e462986470fde24240a6820f037a05ec0d48c3d188611ac46640c7871e30d469f8d451a9e0da43f78647069502be0c997910b9a012c0f8845f032a01bc3548303015e07047ed81ad021a040c81340af80920654330819300de2094bc88303071a0e3c15c85cd0bae1aa417982e505de031c086811b015e40c47ab90d302061d0c142820b073e472c148c3ab2355031e7d380c71eca044c18c8ef304e63e5a063ce8d06061af408193d902ee207c40e8fed0c820c6c030947b1f2d02be11f85670d7a043408d8291018e3c347528fff010a040c057810127b2157c40c86948523029c0558f232016021408041f1817239c20cbd69b1bc906563d6947f142902e619280b903275e442eb86610f8253640b081970dd653a205cc66100960a9cbc886a9104a012403783250bae173405c81ad032651fc0ca81b7041e05ec1b58156832b51fc0dd814d18ca321c6288c770ca64f220c9c45508be315205cc6612f221aa44128049009601bc15383250bae17340f881bd02be05640b087c103261a2c3478815103248749ec87a701720c0c3e081c105e6119c172858705720dd417790af0e9a450c7f490d123fe46a48f780ab006620cc15040b9a7b206f40b0815f071a0e3c08182b9047e070417782f305ca58542c380b909fa42bc0ca86d90796488c98b8065081611bc8f883f92205064e33097910d522094024806f064a17340de81610f82012c15385d703e20ce450a81bd02be1af4a2c838f09ee0e340e082e505e60bbc11f82b90796064c21a827125ae0a449ec810308de41fc8f883f9a05644ec38e8751255d0a4635e881d2f560a4434a971f0abe0402148cee11d1a3a943b78eaa832706f40af86bd28b20e3c27b838d03820bbc0ac8193034a021413982910fae1024203863307f20e9436e879e85231af414897ab0202157c34a84251da10a469ec846f2e25064e0bc817b03265ea4a0f829089ef5c441438289034a51342af94388797450c7f490d123fe02ac063c6fd006648047dd80c6867305843e08303010e0ce41c8874b0e9a0ae40e082ef05e60b943d38fe921a247fc8a180330ea202ac063928305450ce61ba850a832b057c0ca81931b5e50e2192c3cb054e07c419c83248797109402543398d52) (ReplayFast.packedGroup 6 0x6b49984d818d82297c4ed8aa9010229f40ee89bd2b1207844ca435794be0d5c02496190d525d8c008802302ce52aa6bfc1eb138126ce0f589b29af307ac4e14d7583ca07b44bf4d738d56585a69fcd3f131135b632d8a7e8c0f181ca92961e9acf1ff498993a49acb07a452d4d3f83d226aa278d34f09e1245e322891698df31bc82d83af077240ea69bc4db09be1abcb054d0f8d7e17c46874b21a41a2c8491c4a4f949e40ca69ad5fd1fbd317e0bb8c5e9a675d9c69997a32f3d34cebb383c12f3d34460db929098bf007c00c8c5e9a1f1abc9984d058f764c6245cc8b912d534060c1801f0032565c080923899db079c4c74ce182da51cc9cf4cdd89b6137c357857e9947192c22f973898df416cb0483ad076e42e2630c2832ee5317e9ec9239093a0402534c5b32bf229a262ccb6d1912033c7274c4b9efa3e741638fcc988335642368ddc98730bbc94c48d1866a4a72452c8d1114930be094852700f530b6917866327592fd6171879e977f09fcb114bb18ef21d543ba86d10e1e4ce43cd4b758dc65ab4aa64b478d3a5ddca4446b38c924f4a2bbc6b30aa624542bb4499893a128424c8d5e9213140ca3844998932165c24e8d5d12124e7c4848b47107f1a8441f4b47968e12746a64b47893a12846af849d1aba242424c849d08d22dd49fa87cb12e6165c45f8677168e2eba5bac499093a34d43e7939f12e622fc5ba867717612dd624e84991a6a11a45a34909893a34f2442cfab1efa0aec7ce483fa6165222280c7bb2a3907ce44281f2888b07dc38f883e88372fd495443eb835a52c21acc35920ca063c77f4359831a062c79d415b82b60fac1ac8469094212746708b9b16ea33721acc3eb07b2337c35f80ed2b1652f41bf841b0d1a06d4317863f00c61b6c39582b506b1106e076958b06fe0d4c1ad81b525a90fae20d815b19220f64181821b07d624242088445087a43ca222c47f19f10fae648815b08d21284222841107d511165cf8cfd02da55e445f89732886349a1f5c4a108d2324410d815b088a349c5d5816d177e34ac1f586571176253ca47444588d2324410d939f12e622fc1ca83e28837056c64889a302da106c50587cd185a27d410d844508d212841f58a1117da27ea222cc2d13ea32440ad89a3083608040fe81ff040627ec480844509a611fc22284d10a0130b610081ff01da12741bf835282b728240ad8a6b89964f620adcc91082205dca5e8cdf04360f649be874b2736056c330865d0f8229ac87a882709422422535c20303fe07f453589f482b705dc9be939b0e9652f464883d9034a068404495b925ae08440ad86d90dd627d43df8a6b84361044535415b82ee0684992815b226e1f0450a8d8298570a2ca508294847b1b7c11e924a9833120c5bac7cf16e92f364ba88fd28a12efe3e787cd1a552e4e121915a971334940408d1096eb4e7c4b988bf168f05b41ca932e968747b4b6c4b3b8f721f34a824af38866518a4b2c965017d23be19e838c8097341c9d7804b15e61b046928d1101024d7c612457791de15da597c17703a60744590c0ed09592bce2aa804b8096341a539c4a914e523fe32487b32a69012e0258cff174e50340f38b068097341c47f8825275e4d3c0258d1319ce2e8c68a816d16fa33da025c8ff1a4e4d3c41286a300963494b3d8ba7083e195c69c8cf891ff30949d78af311fe50340ed8b0491ff4ebc57986c1281a020447f4af38d822e8c0408ba88dc3019c370460b819e182a540d4b32a4529de951947a94df0cbcb3a459d8f0a1672535d0f920f60ee4875494782e2251a50bc6a1142d29760bc81a494a30e548c64a3382da55e2518c8bb24250d2e054834a945f1b743ec83a50809289e0f58ba886d300bc1b44a25870e50ca0c3c0190046061cb2f4a1f8f7605549db84131b51287687a825921c1285e32385fe93fb382c78a49998bb21612222c21b08fe436c22290fa9203086c480499187e257024b7c1af007a059a4afc49d268d251e1ca81ab08b64db2485d36b07c5242611b95bf046a1b7c004854e920311fc87748ff83b62c2247dd2991ac923e645993e3029a52ea47ac8f50b76343a47acd050b6e3402474c1dd1751239e18c805324c2239606b88651131235e19b95aa90ff1c6c39c8935252e0c6c46e483183f202b4026883090f7197499a46fb84a61c7429286fb10a32e4c46e483380724afa111c04f0e3a094c11147fb84ea4d323fac8e510a201e23f5c851123e1ce2150c71d05411e861428199087d1e7e01f95f48f275bd4b41478b805215c41b4477b8ae2047c5a3476fa5da1dea3b2c7cd0f620e643d04749835a1c92277c33509dd1d0ea0c81bc8ca31944a7c4741a86a1a4ca11472381da4f4237ec4330fae1022370c5031c211ade1c380930269182e0b887cf091e182a2cdc5030b7a166a347c785280119de35681610cba5d6a33ac4570fde1f3420c89450f5a51fcbd2466d8f661f2c9e146699d623ab41ee8ea68ca3241447b94508c7b03b4073895d026918de35385cd0b0117b601f819c8b330b647a445978096368a29bc6a10c8e2422025cd6d009635d422b87ef145e28c429b8d990d5236843da8333084a31040d68555177e079c32b8b21248619cc6bf8d8d0a06165c6d297391b221df49de97330b66039c6c484a90aa626dc699896112d623dc46d94510b32))) (q (ReplayFast.packedGroup 6 0x10c4a414ebd88625a7275dd1bb09a2474a4f2c45b13c93ac621581550f7241a248ed19922960c2c18a8eb08f0f1c2438393348e9f003404f467182f619c239bc6f30e9e1cdc48e87869d6f197497e4eb58b2e53146f04eb1a03a5dfc88d4ead868a59d273bc3111ced3aae29d940e9d4f043c18a83709d2b3a540e48ed89d4309347234e8f861a56a2746c4c725b91bd638d86f504c61f7439b4e8584da56ea73bc71f043d398631a862703493946393870b0e8d391e38e97569c831c7439c4e35800a02fa51bc311146d38ce0e48ae29adb14946b6479b8eaa1e6a715c18f13e538a6026811500ed3866383974a8cff1a3433f81c08be717cc2fa83a4843b014c191821c9207189cb5845c989ca240c2e44cbd90aa03023c4ccbd0f1138362c98e01ab4637fe44c886501b537e615e8fd89beb0ae416088731ed137b66f68df51f320b2c7d64df585c20b348874ded9f6a445416491649bd75cfcafb82bf225537a6b9f915c85770aec16882d9057e425215dcde51f0a0aec7d24de585820b4c7bb4dbd85a20b647504dbba50213ac99a488f8e3600b412f8527111e4802148c3c5052136be36886d30f3136ae2e38e0e9b5317bcb0740fd8032007c07e4da58c8e4d9a6d1c6af28951dee211842517f91aee290877a8b4f1aec31885a70d2924c64988da3228e40f41e2906e9a6734ccbcf97669a675e846994da39262451c1de83c12081170e2e18e369b431d4c18d95ad25120a8a6ccc029023e01da46bc27311ad0d9e5b083671aa522164428d9921360afc8464d9985a20b148864d918f6651e26c6c49927b1362629284e69b07081c6674d798c7e418a6bac3212f15167e237859e9adb00bc9824d37805e5632543c6a1150d27ce01495b486a30d444f946fd82f61bf2660c4152f2513a669b84e893231a9c66049178d36245a175c2eb25590d361a689909a1f1d5499b48338dfe20ca534c03f2ea909de13b95d49293137c53444a5894a2522682d607054d3406b0682a6977f00fc5df456585da4c2205bc0b70ac9317e05b96fa93df27bc1534b9386824a7436d9594971f1914a45423386d608ca2a3c6550a8d2a46324922492db1a8c4b64a878c9247e253dc6531c5529e632b948e94d354041534a298d42522250ec425171d202e405859ba6aa166a118c2310811283e0bb956d01cd13fe35786ad09fd235e02c88d694070d3c8f949f3903e13e20a5c14b24d5276e85b82d91ef9273e4e789db2722098c1308f1693b7273c78990e104ca43d24e7c9cf13b6092c1268f3e93b7273c793825322b5273e1248251049e3cb24dec9cf137a5d4c12482512145273e4e78a1d04aa097487249cfa0f641dc1319084937b09041238b9281ef08040be898f2bba0abc00c80f70a9d26d635f86950c6a074a4d9c5b716b12676a9c8bf6931f0804005801f0162153a4c6c21304221b4c00582b483ab59d415781b503a925367a18f03075a3ce223ac7b508e924467b78f73075e3db2408c3492b351f9e0c187d283b31e540ec47c3810229ea2f8c5f126610a9e1538a448f2f1f340b689108ed31e1423d8810888311044e7461d8d42117c682444183d626821abc1df13b90a9e55482a708825594220879706ad0a9e22083570f2e136c55a8357054e200c219840d08820714516861d15225e4c514461d8ed2165a153c4db156a11041ab8a87054e1e5caff861d13390a9e15387c3038a28b40f189948f871ba4011843309360e94981461d8f961fc40d584db09be263c5ad864f0d3217a4b3e92b31ade16cc4c6897113361abc2bf93130f6625322f2c1e913ad130e14096ca88830d5c2f884410d721aa44ed88251b0511064ed8357003e00649a784c30fce1f0c2508a7f2ad2110402885e509ae0e1c4d945e58dd21b5c3de80230746004423292852bd631ba220c6d70dbe1d1c1ab87c30c3a128499f80230dd24d3c1d184b109b6004400c89b501360f542f28cdd24a226f48f591fb234a1104507846523b526f6069972a936b0d5c3e1861d0fce29fc25080230dd24d3c1d186e5003e292c15b89b48c3b1b9436b87730c3a1dd24dac6d70dd21ef41ab8011206627cc50782152272134426995eb04525b04aab89a48f870d5c36b86bf0fce1ba40d685f1266229fc3de86af0f8526ce1bd81008fcf0d5c317933f035a1afc2f887e70d5a4cc23f3d02f035a343c3e1c0230022059c36b934f0dca51943b98a0f2aba08a4b3f91ca8987008c3748357269e0e8c35f84db00221b5c55a93d902ee317c250880326920144261819b25521f0c1d8435794be0d5c3f38a03136604240f389bd13ae26d468086631b1126f64148a5f1366079c02489bc93670d5c3f389b2940707844d9c9950a8a2a623f3c35714be280c3f3897b0cc636246ba497b83d625ea3f3ca031552193c52f8357150e34dc3f389b32d2629f24d9ca691ada26ca534c92526261a64b988d788fcf34dc32784db156a025453496050e62109453c892712421f843f387b90f9a28a253cd533285a29e2501ca5f06ae07ac6c68a03137936366808d7492f707b44bd4ced99da26d26c4c01f00321afc0bb93d9247236249a44d8b8cb650126c4c4a9020136163d98d669407198cb1c8a029b0305dc9be435786ae297c5438a7115522a6455885bb0fde1a74ab8892526264d721abc6b90be21aa41ab8d811b07) (q (ReplayFast.packedGroup 6 0x14ac0b6879707d217ac0f989188a572ebc31e8b808a530e1c21584150b2e58e45d784970bfa04bc96f43f99c1e38b432983f9085610545f296390b2d0fe61c387b50fda53bc93984690f0a352431e8c6b09123702050c7cb2cee5ccc3be85d50b6602846618e0f1c5a5cac329850314f6255c922852b0a5201c42708ab517c90286b3b86590efa5ccc35285d50e4629043e587b50fda1fa435183f90142384c32987351ace118ca1b8d1881430fe439196770cb21df4b9986a5104a3404507900f148236ec3f486c119260204a1b8c651a0e06cc9208f650142118c3b682072d7a402e26890c099270fe439186a32cee19643be97330d4a1754412900f14821f2c3da87ed1b7616cc2f786b90ca6140c53d873529de49cc4ab8d6708d21e14922845308c614ac294806709c2587c9778c9306fe0e1466f4c9389ae24ac6bc8a7707ea402a1fcd6770cb25ccc35288251a02283c391900f0d8232fc32994ef08d20fe41bf863d1925403e2158429082a2e54bae8596a01b0fd41f98a769b771a9432c946d0f0e3c8a347c49101aa1a3a391ce710e4637826afc0b70d292906a598dbb2c4649da391c8250efa17542d997332cee1b0473a8e251c7a39343e587f10a06154ca1587851aba357c60c85970e4629026afd7331c7a1b045ff8677148302046434a0f8db253d479141b3941e132c0d947e98cb21fa44378f228c63378c3548a4b035a0704739846508a613c46af8d2902da0e5423f829926a24da422445a780c218c434a85a714810ec610181fd0761400e12390f09e730b347a043098612403c18c90e086130c141849002972f28742118421172d312e79c912b18960b1485b500b8f461f6a148d00b200a0b4c148500b87560ebcaaa50059ef6426416c90aca00310dca244fefaa8a422a7d2c8851f4a3cb27f6d5bf2b7204d27d2c3ab075e3aca723c24d061e48147234ea5809e1c74a86493992720dca456c865115939de26e84df0b520a9a15ed5211cee3a9415e82d721293a9685282cb211139dea90952d05ba59926d2cda51cee3eac16b8fcc9cef0b8416a915c9b4b45547e182d92365345e34f8da491eb23d468b8d0d0b82340a6fcd2051ced37b66f68ea51f4a0afc6fc4fa59d4a44d416a8fa49d4b0b5c16c82c11f3d327e7528c9e9fbf452485482d3231103ce079854e9fb74ee45b44c9f993e426a7ddc17b18ba089c3e98409028e4eea77ec211195e204a497c92f0316063478e492f9dfa063c82442bb857624ba7d8c2af2cea02d40e84fad857e414482c83af20a53e9e01f826d04213e6616c910a9f2f3e5c824912d077644627cbcf97209e0eb48904f97878e0ebc8234f85875e3dc688b8fa705b245127b5cf6b057e0b3482b4f6b9ed60b047b84f7390e61b54b7a4ec185620abc36992869bd73da4ba192849bd337ac6f44c4995024cd2497cc491d820b7c4974ec19ef20b1c7cc4ea5abf63a92759cf89057e425a752d08d058242da74fce9f1d4a3a02757c2d31f7e0eac7e64ea59d4a0b4c76083ab1d9d3a9675983ab1d5d3a7eaeb8e9f1d473a8c16c8e9a9d3f0eac16f8ec09d3b3a7474f43b79d4a3dcc82983b722913dce1e183ab20a13a9684d957f206d3a7675285f3075e3a724edc9db21353db616c90b69ed31b4c36a93db056932de8ab916f075e4532655c26f24f9329e01f821087430e841cf86e300360ad264fd5f1221932761ba84d694070dd464846fd89361bf23a0c53908951016200872b080906d63eb8183036a1022345c68b2e8d06d63a08a0303ad040602a8103020206d49eb955e90db1fcc3d188228fcf4be4add4375899a0dd2342c6910d0a21b223ccaf90b8a330a202c23704721f5cb5c437589a613541bb8385070211e417889330fce06ec27b8b8b09d6101464e83751826327c653847f072a463c8c383c12341329e6558aee993f2bb40f18ca6993b1b046698c959986324e0408c12880b010c95486d109d624cc2008e85047206142028dc9157a587c9e34b8b80865bd436a92a88fcf11e4269817d27b206b40dd8043259d11e61c0838506ee135464a8cb508f21f9c649882506ea2e2c23f8aec9927327c64e8c9297170dd49ec847f171607a4653447988f220941ba8485182532ae0f18cb2992b13542698381145e335422d8cb4945f46b485d8a2f078a0f0c8e9926d20d528be8d690bb0756463a3f3c17d0306075c3f38a2f253911e623c8c94993b120c64e4c9f993e121c23f8caa993f327c2468cb6902702240ce41a78b5216ac3bf80cb034e204a7b2c1ad27793d4e21b954f0339358e0bb89ec98930aec8529115058a3ed261dc6a10fda10b43e587b32756528a2cfd2192dad11be237859f187611fc2458c489877358c61d4f3998960b3416f908c9e5b3cb479c91530756429a79cc3c5075e4262798cfa9075e3eda796d15f21360ee48a44f25a29e45641d7917686c710841b184c09e47587c91a94929e2f0d2402a85a5025e02c4080489180e62244ad64cbd997a2122789c6f904be4802786c75306360a8a783c6d12b993c0e01497049dff1aac9e247478e1609f43a342f58e220bd443947e58c864bf4a8d87e50c8a192c5fc4ef5868204d2779ccc1175130c623f8c309dc324c4b7a8d32921710441ca847f0436242a76dce670b2e54fc63f4ed999d65bba768d31329313b0e9bd86c29d7f) (ReplayFast.packedGroup 6 0x42b61448727065656ea854c2892ac1428e15c8210a0f7015483d509b8332559a84cc02d2b62319a714c02f0dee38a4a7995a487eb0fd4320506fa0de36ae2e28daa936726cc5a94d998052216c4278d99017d1fae3f5976aa12f0ae43af50958e220bc43cf508b815204448324e4184a63902844c043037541fe08f857124c937fe0548ea100a637fa83dc12f013d41de3dd8d269b3300146cc506fac562d4a835c681288141a61d980a2a0cb147c2b886f724c937ee37985731bf5418e15c8778843b0f7c10e505b87be4f7a82cc727276124662128918a0af100c9ae4ddd995e06ea6cfc5a528b525e6a0b897911b64dd21c8c2b9072135666ee8d9f08fe356282ac0d31ccd413e0ed8b40996332c4669463f98da18fc63c428f851e37da824c08116ad411e3ad92bb25d60ada820d19f056d40f692a869495271eccb3941579526055c0f38b80952707740f08a93159140ee2388ad6a04739a48118d22a06745148d591f11a5a4422818c76d1c7d40be36a92e68ec71d8c3fb4d858f961fb46c2502b931e5b52814cfc321620b7c8d950238eda38da810c7ed0c953db61688f6ca017329c108804303392a0615c900a90f7081c21483d68fb319743af8a8110f508c63ec8230a03b2ffc3b68be492db25b49d98d90a0371eeca5b8c02a0330eac7d45013a1820eac8cb500f9be2138c6fb500b859e54a443792669e274aa4180455daa3e15726f3c7ed0fde379a279c4f324e93b0e0ef8c549cdf1ed46934a058ca64d4c4a788f7140929ee15380ef1a091d9653d8764904339bc58f45b18d7e137426f82a72cbe03bc2d8882103ad0c16182894e9cdf2cc41f68b64940b2814a284de58a062d62421c6490f661e323f1c41910861f8a6ddc24525912d0e3f88b429b6739dc8c94b9789622e5a0dac4a70369362616c8de49af313544174d678dee36226aec6a12e6119b6324866c9a8b18d46bc4c939d5a39ba318c49b0c61319e0168f129883017cb914bcd867a04c49bf40bb805202ea1e5c66307952e3e34c8b8e91ff1a8447f487f84a621fa5a1c48327252c3616996f288f711ec62048e7815a239a3b7c70d0edd2a5619092168c97192cb9c40b982aa02e2502c31514092a4e1998aba94f711ac2398b0e94ef1e1cb8646078ebe181a3b4c785179a1da2502c553140928c626e84df07fd283e1c181348a6314c404f4a058b6a50424f4c3ad11991d7692a875c901f1e145e6880e92af17bc4379294928f16ac15344ed89da183a49ed2930ee924662118b8291d7138c6a248b18e7a53cc03d447b88f611c469d45a78b4e19023ffc03d18551fee0bc807f03491e5e5b58c871aba033473a8e4d0f3a040c3c290288f1f190497c97948947128c9e6478da9ee17fa3c1c7050ff50c1645d88c506091e063dd8e6c8c7f138c63344a985b21ffa0ecc9171b7103ee3eb84a72bd903ce25480fb02fa0a9c07940fb8952076407d863f03ad0bb617696988ed71e54153878e8c2f11ac30b4765962e11b458643e38f1a040a1f0d18521e20f848d6430587c60c14224461788e634f21e9c395127a0f4c45886190c2e28c2391c1330b0516ee2dd8be08dc34a5c46e463d8b82385a318c4332605166e68f85e28a172d6c0f18c4c834f06ac3f88489034d0346285878501a2166a2f5c69d0fde116c761452b952a2a4c0124529812a27a21e6c3bf079a52121ffc5b1054d0ff602896cc87d312240d587f107d10fe60f18b5a87db11ac1f643e988b64e4a0f9c1f307d242fc1708f8287d30b7416f8fd683e73f9c86782db23bd06ce18082f710de23aa082c3fd07fe29da050c8251a025cccb3b8a0f03662d0c0d987230d4a5ccc41280a11c7e39cc3da877d0baa393cb3b8e270ca636ec2d98659180210ac0f98cd7070e0fa4b73814d020a188c1fc896112d223dc43886e103210fe641280a11ce61c8c3da97331c7e1a8c9c28de2820b209405096771c4e39cc3918c0108565ccc71f86a30ca604120d9c723104a028473997331c7e59dc36081b3180218c40408c8883e7194c39a927500e228144ab41b3881a38fc3518e270ca610ccb3d81059a72378a050d6772e661c8c50788251a021df432c87ed014204140d98c8503e6103421985970f9e123c4a38dde83e759dcb998105104a34045078b42820b02845fe81f3084e041466943e9a96650a20f9c6a52e66028471d87232cee1fa432c81051482334ca1b8d2508c61db4103900b216d04163be85d50142392cb3b8e230a061c8c3f697331b7616cc1c381050f9e165c2788431190a1a3c6ad84972902560c94084650c0d04161c396770142388c5fe86550efa175472585032e6638ec2a987230fda1ad450788251a0216cca15877f0f0a356c4af8c8502d6377c60c84890b2e041424b8db281431c8cb3b9733141e1a944128d010efa175432c87cb01420fe435181f31c26194c0a78beb085634e46e541f3acee5ccc05081f30ca6195c0a78be083e71c8cb3b86590d4a5ccc3be85d5104a340450780a107f21a8c3e581f30c42140c1f485972c722f842158d391b6d0fa65be8db683e759dc32c86a52e661df42ea88251a02283c39180a107f2154c35183870f961ed43f686b51b7616cc36084b1021250ac3bf87810f0a1e0c29494ef290a11a44a7895111764c8498987f90ffa1dac22984d7086e10c42cb93650eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f430f8c892d86300230fc7870f6a095c97688f125e2167c64f8b0719f2187c612478796d6321c30f8de084af14bc7a1915f2172095c57c447d87ae028426384d1104a2da433e847c87af131c26984d1104a052423284530f8228542978ebb0cfa123c1eb8e751cbe3004652864a87af5afc8af8f430d82114ca42895111661dec0c583d702763f3c2ed82d117111dee5ff896317dd123e2478b6a8cfb39cc6ef8489190902ceab481ad29ea23c49f19671016626d2256c6070efa19642f786a90d7212b414a87872c3e1efc97688f128da40bc2cf85131bd2012a30fc48908f914be7a1812722bd123e3da8f4322be049c5ad896323322b320a4c4530cc24f64579819d029205843e08597142a3aec8c6852f0902123c6f14617a626461a29cc07d18b512b614a828b0a721c9c92f447d8cfa049c79e42f38bb604ea073c47d20750386258855517221aa417984b108a647e430f81ad095a4ebc8f782a7117a4d142ed97332796039c321919302762854a1a877b08d223041ae859725ae119c3f180e117f912b630f81ad23f22e4435482f30962114c45e940d0ce6039ca1a8a730ef6165c21d8467037a4b5c8ff8617054e03843da865707da1f343f18dcb1b8236dc5028d3c81c349045538e231bbe0e5450f8f331cb601c4b388cd301c2283a073c673054e49040d686a909622acc6008d2911aa06f46528ca31cbe3d94b3880e7264a060c25648bd8c3e06b417984b1105250d42cb88bd23ff2f441f68bfc917b06b4a1a8597117a079c45dc3ed16d1187e8fc84b10ef6187c0ab940d0bb65ccc8f9853302761f0450a8383117610fc3a5807d1c231d348e448f791660f5a30fd1f90ef60bcc3608b89240a22ec32b91ff0d46020462887ef270e34e44b089670c3e23dc49081570f6a328c3f0940d18ee1d34a3e83831c2231ca902c60117f947fe0ee8c6a97132e2461251f9896247de15c8466a3e72e048f8c33317f947be2ad96c72bb220a440b8902a3d32da40408ae29c0b31ac1998e3a972312c44abc805105123560768b9091a71e145f548bd97a2079c59942f385e612c42aa48bb83ba3212179c2f31ce11a9e6e791f71b6d18065c0808117c90bce258882905e610945ff84c18d5212c435c86c108a638f42c781ad277e165c3e6816d29f6397432c895708ce37841ca846b242622f445d88c711a6253c22484c11c0a0a5c0f3835d0f5a2daca02940d25020bea2c7cc87010238f2179c2f30cb24d145ff81e716d50bce258858f084a1a9c22991e9035a4efc9d781bd08764b5c5ee814d23d6079c8f785db232604ec234835d05e613042c188d311aa138445d873f1bc247c46ca94b90c0147c63e6816d242147be3e08b252f4a294459b51eb8f8252dca8b918ca3d32ffc0ee8c86a3b7258498051a9891e1054a7751a590e20642594c489165146869d98d16a0af1fb43e5905726a546665ad8b390fde192a8c2c6a31c611e3632487b30d421e3279cc7cb230a4fd2775ceeb1e723c728c9c6a9241a18bc36451878d425c0a8c2c973124229e2564cac903ce07845c14ac99592077457249638d421ecc32489629b0b19246c242e78eb60b9c19588e30ee90db61b682208b530cd408184ef016616a21fac3f307e940262b380c09feb26cc5b042c5a0120b147fa4d67805e359a8c1c26d026945eeabd8e1b1c6e16d47244837906e21228bbc1df180545d6ab18cce9fa73e447eb8eed1ada3f4a8b9c03f2551251e26e84df128d45c6a43849f056145b6009949ea2d700341cf45a18b4202da4b7d46512de52c28b4c00f0042059a85dd0bf1fae0b148994fd1a17644bc1628fd0813700f404d50db8f4633aa84ed0db213a3ca412f916295bf09bc2a1803f0ad5238e36886d311c608e254ac03f00b2101c56f809e914b229454a51618622481451b4e2bab4622644278e2aa2b704a48ee51598e42169475c50eb809e43aa77bcef71ebe044c7765157849e46ca705cc5f0f3a4bdc7628e0aa29f0ddc1bd8ddca29b1abcb9651478e164a7a89dcf49226f0b347765121a9ba2b1a1ffc6e909be1dac1ff4f09848646ca705c7290b5527f670589fd21e1382e78482451c1642c2784cf0904863cea877c6d121dd444e3579452a17b42f488991b1048642fa82ec3ab07864172889d11321792f6e5ed9115a17e3c2413390b097b7445412d825d1e8d109e50e8b97084e2f6a88ad1b104be3cea889c251048e42c277bc10d02363bda888c7bf1a65443e6d487c4a21b08d411b80132bbd42f687e907d04ba43c27ead1dd217a0b7c7ea4dfb8152042c6fd42a180a60a82884c13f000d3bfe9408eff24fd41063b086af2081440e15c82b0a1f71d7c27b50f5a7ee48e2877d3c70471438629a85410c81073e05881cf020d238e00982b29067238c4194407807e5782064c94b080d03160628003019103fe07f90e1254943a614090e881374f1c04d50eb805201da874d6cb0375047608e8fd8a1cb20ec85950e180ba03fa19cc89d0671436e86d8f0904ca42fa86dc25904ae3d1a13bc33f04ed433e09591dca1670c44ace4e298e361c7c87e43ff89ba0ffa5e6c5251c511e2638f87892b59045608a8370820304cc19e85a5179a13e41c784a1020142be1719550927f00b449f888d109e42ba501c28714060e3a857c04f0252567a08bc04d022e036a43fc52710fd) (ReplayFast.packedGroup 6 0x195c9df86a30b2e2d746d6455d8312381c6fe80f70c01108e3509184813b062418486a901c202cc03386b91052108c306865912ba29fc9d7809d002e015c3e488150fae1f543e888c129d2413c0a681b7271236a43d6855c8c1b17d40c4830901c202cc033860d16822d6c35386008c1b076c211c0b30312108c18480e118b5180632b86a10ef517d618480e11c11108e35493af08110c2618487970eba038405984230aaa20a48f984c1a77e47fc2cb44239ce201f45ff80490c023222184c6a90f2e17d4b9980b3281a1964306814d0982062418481dd1232019c6428c6b0cae1ed43518c510846188c69c45f58612077426085f50f2d0326b2595a1019117d6a068c8518ca314463b86570f6635744b4890d1b22260c702430981c220a40c48797281a1aa405981ad11e249043398a73277e3a3440c843b2ea2119c0de803d2ace4b5c11f838312121aa40de803d029a062421d940d0212019c35c85970bea1fa43be8da9025e02dc17d928114d2587c3d6867d1bbe356c1ca8309223119f60b68657120d17d60b3867d0bea357a484c1892ea2503408497330bb6368c95d867d8f8228548af91cd1f9e52b489644c183ba321c0c4867d0981241e0c892f5245913063ae8e71085a130473a467d8f2e19cc15380b3281a0384b9985db0cfa00f4a818829277e5d4441487c1142a4efc21d859714a2378233ed3cb0cfa1a440048da291ab235460148f9a3d22d4a45dc95d20e2015c04e47978f2e11f402481568f2f11f402493bf2ea21aa40598409275e165c26091ff03ce22ec59944c180922ffc2608e708ef705549db89070171108e6358b8118ca31444db8655084646944b4475d81c2255a3a1c76d18d519f69e586911772003c6d14601af2204bca1f447d81c220a202bc05700b648fa204c1ad081200643a14409835a1d0c8b68009002e015487a40e18d82114c26384d1104a1aa40708e711cea378435a87cb08122ffc32b842b183213c42cb858f190e4ebc1a7848902d635bc7128e4d1d922422204ce751bc21fc473886c10cc25e449ec81930b1e321c50a85db275e5b1c75a848916d63894726879709e63eec66a40e1904a131c0598453194a19f407080a111e228543e084090eba50340508bdd08fa373c5f78c770856122475d447d8d82461c4b4890d1306408430044099ce62ff48108e5a81c319f44128ca508ca134426984c70166114c23e80e108121d7672f864b1801038635486b901c11026204934f09e259fc4b1877b1832373a204d519194a258c325840888fb209423e8b6917fa4d3c3ae467d904a119426884d3098e02cc360845327b2064c50a87c113d219f404995891dfa5aac5c49555140a23e41038cca940b081c66949e9994a39cc6f18c891cbe54fc32489b58b2e519c4d8467d89a2064c3e08a15098e4f6426984530cfa23e46e78c7716b612244da48f992c61e340a693a911f119f626881930f82285426393d9104a134c5b4867d136b45bc0908fe093071aa42ed893d8d424e042fd814d09c2497207fd18105a23faa070c6590c0e03fcb1f80e08327064c6c748f1aad204bc8c94579885615e207fc6a90d7217bc32c877d0c0e0384289853b0096587c97688f10b3e0aea070c95d0bde028c04e938f00ae29da059c0ff016610340708e072cd622f407b46a78d4e2b12313c6b519c103de07b8bd881ff02cc20686c1098e134c07f80a105e624f4179940d1ce2377c71d8e23142a396ca7291a1270903fe26380b3081a1b0407f8627127b23e4bc788bd0856481247cc4150b2d23665c3808117d123565c2808117cd189e07f8465104a02cc20686c116d234947388e731bbe38ec542896126424e7c2788597190a22f40ed920481ff119441284d3098e02cc313842b098e03fcbc780b309a6209423286270f332da43aec1db190918d60ed8c8c81ff02cc26384d3104a1194313842b0166131c269882508ca103407f847d88fa165a313c40d01fe4ebc22984090cb25b1c31a978f17fe2ff431a877d0b66181c2068b8118022fac5f08ca50852140c3478b951b622eba204c6352f1e2ff45ff94b5170230045e88bef0f1a12240d586a113d10d3e35c96c72bb2189c315862d0c5e331c91d84090eba1cac1a787988c6b59fc5fe4579882a2f0a07fd3af0d521ae4330979127b237340ce8dc9034a5b1c0db815f0c6a0a9c46a926f0af2157c30d80ff03fa14bc15d898291ab1a54b7c84fd127a161a460cbb7241522f633094628d4f10ac5a040f78856381a059c0e1016603dc02486a71c12381c5ec807d0cae316c9df85970f9a1e1c6fe97331bee1a8c90446a781ee012405980e10d4e4efc7048e0717b2165c3e687871bfa1ed453c8dad11f225423c3c6a101711a9e07b804901660384b2e448f83b6123a30fca93230d17c69fb920c8a5f14bc46c8d2e8a5f049c08c81211dc514461a0948c895b12b409081271ddd12b67d7811b1e55123e2888b40889f1fc422743d782922d1212bca8d168105265948ad881ef20a4059c6a90d72114c26384d309a22094232814907ae4d3c0d69193241a05f4278839f0be2060423e967b091e028430384ad0166095ca49816501ee2214737448f8f822854297918d091e0e54a0685db0d4e370223ece731bbe30645fe43d7898e134c26888250292119435486b907ae17bc0508607095a)) (q (ReplayFast.packedGroup 6 0x2b140ed8c12958b2b3cba08afc9567196432b8ab303b61ed464487cb1a721a8c63593af2d8e31942798c7295672b8c30fc6c1010228b422d861e945b1cd45a993af1695187e32b86c1274229449d780a30e962d3c0388f46895b2ccc0ed8c5080d7039421883ff00d612b40ed864b18ed12b63258b5a80d73b2c6268ad700d630321ffc0e508662e044a786c101ca10c4219808107fe196441284cb09aa187c56386c1240a30049d78489014612b230fcac3171a2f243da93af2d8e2f1c2798bca87ff253c36080e5086210cc2068bd10fde2fbc9028b9508b64ebc1ff861e929f03944a78433134f54244adc1df15b1253e072843317ee03942198b8101ca10ccb3c48b391662b145a248b395962acc5fd464b8fde192a21ec43317ed039623280e51a5e22cc4a7838528ca070cbbd80a12da6057496b89cb12b610f44d394d7072a116c2659311231e277423f8d97265230d24e5cd711bb1269e6018bd31706132c988494f916603945e088b31a5e03944a789a729a220944e58a2d18323232516c4cb0d5a1194678931093972cd40ed8c52934f20946018bd317060fa4602494f91660394a6d48b381ca22cc1c284651a5e5dec05096d328ca057421e840d029a22ec2cb4557976a2f0c4d38bbd2932365c327869d12d2155c09d48bb8d5a07040d481c316e622ec64387cd129e330476d494f989e272cbbe8d9726b522ee4a78bc503be54dc51688ba929f1ed4a9f816d0f9a29e40ef9389129e28b40338875026a4ca40658d3b0916072a5b9cbcf17da52a45ea89c32a6e22ee6cb932a9167165c69786ad01ca119469e88251a8a05b45b98cf1116631545be8c8e916705b441286590f9a103453c87b512a222cc9898c51072a116c5be94bb270e466c0a6818b0d465bb479a88bb18e12dce0b688251ab650bc5be8b729ab7195ca9f91a92835351641280e5081a35145bd8b850c322e1a6a2c8250d8203940b8808117ae5ba45ea4bd7aa7e2f245eb93af2352194c5e34d3d9a7a31fc69e8d4503b62d7269ecd4501ca103456287cd1a793516072840d179e35145f6cb7b19822e125e7cbed179d35163e693c11a7b53245dd4d2f81ca5572041c6af0bb2020a682d4eb03c62b1456540e588ca5a440724ce1a57a48c2661c1e32f490396232840d19861aa402484cb19e203946708d2e99e34b5c678839e99c3165c0688c8718fb05c451c8b7d1cc903463e6845b2a7e18640688c7c81cb377c2cb8de101ca373a661c43708ca1034661850b070a51940a692d7033226dc09a813b019616cc6708d051a5f165c73883950f82116c98887a7233534169f28597198254dc63d4ce19bbe4f946e994e71ad1330e6eb8cc31cda366caa48c811caa116c0d584810d421eec4664cc3881a165c63acc75190628e472b4c758f9a116ca9f80d118e9142e2858c9f151a32966528cb19916078c5b74ca5aa563214651c1ab0902078cbd2886a993f165c618ccc1190e28e41fc450b8a16551c59a450b8a16165a615c1e318a9142e23281bb029a2cec2854bed97f62dfc5de953f17f12fa6a7a83b08c97116c3254be783be2f4a5e6cbed07cd106e8b5841a97732ee461f84851a612ee62408c308c33120c5be861929dd2ede6608596972312346ac4b5d96622d94570953f163d174ea0e87cd0b2d023604681350276174caf2436586ca354a46cc7cb2995230e46c8c048dbb165c5638b1316d6230c5b6406b80d605221b2c36516c10e9e97a8a76846b08dc11a86dd074d2d16ae48c82965332c46084ad983d22b8a564c0d319852b160ef94e29567078c5c24a9383be5a5a546cc4303c62c8a53bc7cb14f128ce3e587ed0f6659a4a5148c394661234461944294e7076c6444a51a0922ba2507c0fd1a091e3e0bd86bd0fae1e3c37e45998b323ca21ffc73517c103c615380f107fd281639a8db6846308c4b16474f802a1d3a1ffc6d707fd17062e09570845708ac6f849e9966a2ce45d68b36936f3dfc09a467d841a30aa2ddc5bb17d5180633e8be4829310ac30040e781ce05224c8c26f1ca1109e11f84269307148483f495d821e37fa48ec5f720351dee16c877a8e6f1c6c39b4919adbe3aaa484c34922b10ef61de905c869700a41a5490784ca2f320e7c05d039d23c604e882e880f09b420348c18c72351243bc09d1321205604e81ba87a711541e9429186ba0a423f4c6a50fd11f56181891c8fa3094c7524797886a3eea3bdcdf51b111da624b8ebc8d0b094c78142f185e21a123aed5271d651a9ea9496d5059d0d4e96f822725aa0d4a33ec5b717d519ee1c2838702b5184e82382f68c1b1f2c3b445fb83be31122cac64702e21f3c2f486b50b2a184a2fac1ed169d16560b885e90356191c28186250cf621e42ca976e8aef07b45b5455d83c62daa283c1e5190d13b60f28ae2891f078c4c343e58356123a147c7cd083e532a12ac3e521a209548be40cd890206ac066828f0a0d123e242850688fb4cec5d24403890a2eba184c65b09d90a3e43b976e81ef1db42bb40e18d46138c32387bb29ee17ea047c08f159103463d986a12946100c6ab40b38f96034204ec09d0612038423e804917b1027618480e10d82027414780f7013b0274b9985f50612038405980670ab9027618480e10d82027430681c5091d183604e80f78bea0c24070847d0312381c62d80f71bee) (q (ReplayFast.packedGroup 6 0x12b428585d306ee135c234944312e21cfc04181932f4a2d6c50b8bad1699174e04d846503760534256850b00d652c40d493af18ae2b1c33081932d8e2d6c3058b688a172dc4574953f167112b60248ac6887b29445b8436582da4fea117d4b1037606a40b08b7b08b62d0a074c06b1939026e232809b0d5a4c9c074412b96e2306459a40e98256026c3568465264e08bc63f80e9045e12b45e7422f845e2a4c11780e9158108be4ad822f01d22e02117c0e92782078c6608ac2825703a4a6d409b904e04ac074846503761f0403584cd013605f40b380431089026e09584cd070203a423281bb01360dd41bb806b0a16122c11788cd042f3f1408d8f3c841b330c3d3412b81d2119403584b109ae127c2508217025652c40dd81af278e059c10687fe825704ac2cb85471ccd04ae095843c842f119403584d71032127c35e867f06ca1abc49881bb0086184c18040e9842e03a441341d9832e37440ec8dc2842f1194b4840e9aeea01ac23280e90702135c23482170ba6320472a8e6d2a9237640d586a10f762042480c5471b39174ebba85970a8f105463a8dd6842f5dd410b843d996254ac2e989551519085e0748381042d04ae4f287c10256144210bc7c12eea01ac23281bb029a085c4a7843d03c6311221ecb3b1862374a10bc2170257165c3da869d0255085e5ad8b3b0b2d03a6413843d06ea0ddc232806b13c203a43e09775042e23342a38e551cda552442287bb083646322a3c8cd09161f0448984cd2375085ebba806b08ca2784074843d06ea0ddc5528547042e32c43e088452552106c36882370ba6078c61a8c43187a314c26689008ba72b945918ca31669085e4f285470f8221143da842912660b8c10b85d3238244b47e791c9024602ac83249e1887a119403594b103760bc40b087c11089272e20e91bb21e6086c4f0443d88ca01ac26b843d0cf3127c413443d88ca01ac26b8aa5126203a43e08365095e50fc33c884525521b4c15b977882571f3420a812a86cb1f0426b84a1087a2ca4466836522be1e0648987811ca903a6a3f96d9263a53d4a6c80e8887b135c250843d129e29744e58da694bb135c25089e5929e078c64f8c54929f2cdc5ad8b6f15ce28e4592443d89ae1284258894f087a2a344e5c4d7094225560f18ca518a510f62cb84b109ae12844a787c103c61e9c21e96f1186d253e2cb8511194a2cd2498c6af2962467cb408691056e1d6c3b88f12921f361c3598e30919b10a42088d9a8257457c095941c908b34cc96b893090371ecc77d4085810a29720a9c1532931204622d88cc8fc3356424184871a61122e5dc8c4f177234ec2458d6a8f3335645c884831a751e3e21494ee8d171bf4bc686632b561a2c3c743cb87961d2a311c09d09ae2094257460b975a19246438e250b2e39343058b6a8a8f1a6c34c8e308a3b034c635451181a62d4a256c1db045d10f660a8c111816330460643ff8cae29443e594ef1a7212243518adc845f2d745b140e982c2529467040e59bb2313c0408dbe81072aec56183e9159901ae0358a6b08ca01ac9a790432ab901ae03580e50862334c041806b01ca10c421980e908ca1aa48cf838528ca0284a0696d3038257ac9e3874b2462426c021813502760bdc288892a81d310cc3cc8bfc810701ac0728433299e01ac072843119a601ac072843108661194a6d838528ca19fc4e5808308b60ffc35681c32ef60704b4084ad0d0e1a4c117874b286e42743b390472136016424b80e906b604e4413881b0b66255432185eb1ccd0ffe3258e5a810703942198bfd00d710f41ff80e5086210cc0358c1719a2077c5cc406b887a0ffc0359465029a0e1423280e5086619fc218840d01061ab40e1977b03825a0425686870d2608bca1b9047092e209cba388110f2a04d409c80670b662ffc6438e251c9a05ac39a8546810710f41ff806b01ca12c404180d31c79129664180811c7110f60359465070a1194b6980e5086210cc36080a10d525034a8a95eb278e07043a5923121360bcc021813502760bdca468341125632521ffc3ff00d651941c284652da60394218843d094a192c28e81c32ef65a04256874b0c461d340ef8cce8a3b33240ef8c0e894b32cc0ef8c0c887b01aca32838508ca5b4c072867f08620ae421e86ad03865dec0ae81c12d021a1c34984ad0e9614741179437208e125c413974701e220441a18e63094a49ac08487b508b6188c8b390272a764402117c15d086224ccb1196cb2e5e2e2ca0286d3030a18b415b8497045d188e3da845b23c25364976926d104e398c25282b68a3b0ffc6eb81df18a112b635696d309d2196c0d989332c46362a21ec3ff00d651940a6838501ca1034258843d0106034c3258e30810710cca3293c72bd60e1423296d30cfe10c4a58896f01061a1c918813b0cca1d2c02185cf201a24aa21ec6570f6a1474a6593810c46243c39f884512a206443f0806701a637046908a0487ff01aca32838501ca10c4219840d07fe1b04050940d17ba4f1c84d82f3104a2f442118d390f96230a1ffc0e5086210cc5ca806b28ca05341c284652da6039421984b107fe2f445fb80d30f6a52645f2896709d2248493a8be087ff10cc5e887ef087a27945f7406b81ca01ac1ff94d316d50ffe2198bfe80d70ffc32b894f01ca10c42198465081a01ac41284ad1566) (ReplayFast.packedGroup 6 0x39c4360934f0b1d01c602b8b6b0146032403840a388ca020c0dd806b004a28ec412805716d64d3c507840500e3076c5ff4057804a4d3c02b8c85004a4d3c041806b08ca28ec412805700e2028c1ba8657191230cc62884870f1d028e038805700d60094041882508ca4d3c26b8469190a3ce4644407180ae00949a78071032e2e02038c05700d6020c0128465269e209426b8469170232149a793a92eba05346448bad18ed015e05981db0106015c0598025269e209436080d080af020c02b8375070202cc0358025269e11942b393af104a076c5b4818901461d2c516842f0c3e3cfc0388b2a80af02cc012846500d6020c51d86c1269e135c24d805703b603465998b6908560ffa02bc6a9233e085ca5896d303761a443b881db16d205349d78a0f08d2062433f86b90cae034432c967102ca5b1c08281852e1a4e3c149805721b62ccc070c7b5025502ce01280830d824d3c05980e1240a065e23280830d52467c012806b14764d3c9d4817b009222f40ac84cd141e0dac98b80590fa50386059838101c20094232806b010628ec354934f275e209406480a317a2065c266834e832f040c22d8ef68193119404194b1035e4ebc1c0802500d60e7a059c0e1004a1194035808314761b049a784d708d2126c059841d240a01ac041802508ca28ec9a784d70936283c354919f2752032414683c881930094bae842301064ea40ac814d00d622f40bd8aa508ca28ec9a784d70936283c23486c101921f2421e8de71ce620344b8873f2626065c50a9384832f370c0cb8db91a2e374221ec42301025cac23a8a911c6110760358465004a4d3c0418a3b01c2135c234849b0166283c360920508ca1aa48cf806b154a4ea4a53978d02b24c5cb9786d9040258ea059ca0f0d52467c10b96d303760f245fe81bb029a1aa48cf82172da60f249d78c01175a2f445f78baf17c2196405996c717d5038623280830d52467c012806b14761ae49a780e1070210745638d8f275205ec33088bd2f4a1f040ac84cd2dca3a543f387d2883b03841c0806b0106009423293af296206bc563839f954a05ec45e856b099a1f4a070c46501061aa48cf802500d628ec360934f09ae11a424d8a0f073e2b1c9d4975d029a2d6c4f48405087a2eb45aa8b4d08b60382202c6a9233e085cb6983c98cc2021498b439f8d824d3c9d7843d158e4ea46c7978d029a2d6c98b8bad132d064e63c8b4718a50326012846500d60f2406496f517162dd2041c193010600949a78c8486ef170c70d43659ca6192c6eb41938326020c733422f8fde5e2210bc6af296206ec498868d0d0e1a4c02280430c2613da0c9c08303c62da2095c42b08b646d2068cb5b236e27a2041c083004a4d3c258851101a638dc0f18c6a810700949a780831cd215746434083904e11940dd814d29621a4c348802500d628ec9a787d70936135c4118381080a41049368b8b05fe1d9c04180d101d354244ad912081a32a94bae8da32c6e16cc04d8dd72d12394a04dd56f27ce24947688dce8107126c3458609134e2f44b448bee804b165c04d86a908ca4c9c041802529a600945b54083804a39c40128c87004a01ac04d86c10102020c40280d111aa363c63e8dc481a3026c3608081010600940b8812b16fa2f52041c02501361b0404188d50092390a041c025013620940958c06804b026c0418025104a03440c9863481a3020c012846501a206ec232814d0cae107c3e68a7929de2564234887106ca03a2068c02501360344041419383b6306462940d1904a29ca012c02517fa085c04d86c1004a20944619465029a03440bcc7b5082a531a068cbc901022dea012c09b0106085c41284650d52467c03586b9154a19846c7979101a210742f0822f02b21f041cf846515562a94035884503fa2aa4012861b02f20214287805500b24aa466986d10daa064c20887db06ee3a444a981190cd108beac28179045e277455c83e9148d107635496292f1a0a9c257822f8e4a2fa491841939cb610443a587bb21f247248e0821b11d63b7a068c217013601ac6c7882508ca1b04256850b032605343e0822f01d211a45d68e310102313420a80d0845f08fc20e822e832701ac04d8465042e209455284ad0a16363c33095851c5e05a40bc823f032603a4234944312e624845be86b31479142e3608c89010254fc6e344ad80d6363c55284650d52467cb14978d054e12b40c984af82b24c5c1cf87c103fa34ca0c9c06b1b1e198455284650e4a594c91896670db207f437394f50ee6064c1bb82f8895b12b40ac93170a56293451c89e2895b1c94918964305e307f4a7a8c6e845f1d2c46c8e3101021ed470842178136020c412856702560bc410b8b8307d22f4a10bc06b0ace4ebc23281bb05e2053410b837709ae11a45d68bef17ae08ba10bc06b0c4612bc62b838106ea028c20e821685e330145eb8b868257119404d81bb02c21f0409541938d7201ac31184af18ae0e041ba96eb139504ae33096c7054e1194a5881af073e06ec0b08aa50d224ebc035812b06ee1dc4b6984fd246213dc04292ab1a6504ae035862307020bc4422408381361b0447c806b08ca020c0c984ad0f9e142c1bb84d708d2510c4b9892114f204aa285c09b00d6020c0c981890c461b741ba44ad96e2356c5744193904a026a041c465013606ec0a693af00d6)))) (q (q (ReplayFast.packedGroup 6 0x33e20b2c7b30096144c3228165029a33e40ef81e30fbe2e9c5839001273505963d987cb0c8a1a642f486b12a3a2eb454893e7038e146c482404b9a460274693819719fe012c69281650f661a841a9814d047a1f2c5d688d9152211a4206873509ae32441bd8cdf092212342788c24847b08f46944353902a348a1a7ccef183233ea0cbc34f032e12c4691855511d10d3e0cb8c27030e348a179cc1916010aae3449530832f08f41558cfd0556065c6918165047a1aa4693809d03ba35746148969035a2434a2f81be8557065c2168d231a4e059461d84b30cd9065e69184b10aaa08f46918d2717562e7c2388457032d08f6691823d19fe061c2994295813a5092146c64b183908f64128d22842f06ac22641f18dfa209a0ecc24321f9065e693820b02cb34740b281968353490473141979a3a065c3be81a90bb62c1a0d4c6c11711065e04e9691035220940d481971a4e33fcb858b77277e2e7c1f68b9c835334a40cb8c251a4e20a49a784f119f259fc30c41658d4a05920cbd6bb03270274b4841878d52059604e9326828b01440f841438b8e55c4693413b8ece441c8a68e3082571aa404e974c820b0584a9840fd9eee3e7412e8fa281d7125c3cb40e1804a0dec1a940d1925e3c041658358814b21a438285288137554cba79746811b1d7c624406b86620cbc518405d916e2ff2012c465004a01ac02e95b3094206b44f8405d81c2026c012838500d6135ca3296d3104e1af424d849f103e207404680a501a217bc35681c32ef605740e0816525ae03ac0c296711b2e04d409d805d00c2017c2d986412496190c30186db09ee03f43b38105191617ac6294105a2ee077c2f58bd281a300941c2806b09ae209c24d80a50d7a20740468665030e127c04d846928ca5b4c33f93c72a2a4b5c06881430256190455581071baa070434b8145020a2fe47368dd90c963952082c10522ed05163e08c3d0f4e18fc8d1410583b206ac0ef951317e2247443540a5811a00941c2806b09ae209c40f849f0936026cb6994652ebe200c0ac8161014a041404986b70276513c2ef4105a5ae5b4c7f68f7f136e5a0409c9377055616cc07e81d9032605140d581048327369c6b0976119b105163f78b4708b6353c666890b1b2502960129465070a01ac26b882709364b5c0b088032ebe023440f849f013611a40a696d30d5e24c4a58919f26961adc0d492310c364d6c065805f0c86492c36d80fd014a064c6454105968e31e207ed5491aaa39b46ec845b0fa90296a9586c31246249443a873f039605c46d385011b250236012838500d6135c413881d093e126c35e94650a96023406893c72a2a03f2046c025070a01ac26b849f011a207424d86bd2da651942f7977b0149034633f93c70286034204dc09b01c301ac0129465070a5b4c4128d010d520704348869301c20514a0680a109ae059c021803d286e0bcc4db85750529038635486612696513204dc09b004a0e1403584d7104e207440f849f09361af4a32814d2da619fc08286ad03865dec0ae81c1014a05940758185032e59c46cb81350276017403085b30c82190c30280e10af222ec62240e1842e2dfc0708c4e842f55bc49389210a9a165a075c217026a04ec2ef80eb047a513a10bc6911baa1374abb82a6832f00941c2946500d6135c413849f103e026c08281c32ef65b4c35e849b103a19fc05281650d5a07040d4815d029a0614b388d97026a017402f806105261904398946d0c86065c2bc88bb154636720cbc025070a5b4c0c28d97027616cc09a80cb00d6135c24d8469032e2f3c0b581cb10f224849ce80e11ad5065e0ef956f124621d40e581710aad061626d9339054d059610b8f7f136e5a0409c9567056e177c02d8560814b057432d92c114fe4adcb38954b014a04d2082c105004a026c33f838500d6135c413881d093e126c35e946509624f1c0a180d102560f42083c1350276168c0834105804a026c33f838500d6135c413881d093e126c35e9465096217dc9e3814301a204ac28e8025070a01ac26b88270936127c04d85f728ca1af440e867f278e050c068812b25ae04142bc84a503be47aa082c5f728ca05349c081050e7e02044a8890e82570094a3293c72bd60e14b69806b296225bc33e9230820b51940a69381261e259c0ef8a2917a103f604b8cac81a33dfc4db813921c2559a04dc025070a01ac26b8827103e127c24d946502c24b5c068809b18f635446e98d95072a10548c5409b804a01ac1c284d7104e126ca32816101a214fc2a5849f004a51940b09637070a053425880fd012604ec2d9809a81fb058410b83d081a30094a32816100d60e1426b8827093e126c0a680d101fa024c09d85b327ca240207ec14d042e3dfc25281390b664f92068c02528ca05842a59637070a01ac26b8827093e126c0a684b10f661a849c089050e7e4c3c43a8951124a259c06880fd012604ec2d9956f0a8e30fa07ec2170a390346012946502c258dc0ac806b10065d7c1c284d708d25b4c06880930d6e04ec06592e5289e16cc93f85df2ade52c427b81a90ece072c3fc81710fde35aa068c161042e3dfc09c85b32ade0204487407180e241bc5b040c9877a0efc1d490388167234c5d740a3876a4522041c51116d101c66d5837680af5a7c07e83e2804b015c012934f190e01c4041802500ae) (ReplayFast.packedGroup 6 0x54c45a386810b6e11f20cbc40f009607ac1e98b9e82e705c4693808b19fe347402581e50d3a1eec6128663009607ac0f2815b02ee4efc2d893a31b0239640a6840d13f60f4c4fb41719a3a349c025808b19fe07ac0f286c102e227fc60f8ba1140250fc2b180ef032e33d20b8cd1d1a4e1eec025808b19fe07ac0f2891702e22ddc0b98ba282e3349c68e87bb0096245c0458cff03ca05c40b986af009633fc0f28d270f76119c60e906b14522e3c4b44173835a119ca58417180961b04610943f01de065c67b415b800e012c5098a11175630a42b18e591a2a245c685408b9a4e34743dd804b0d3a001c045815b19fa28a45a387ef12d216ccbc48929121a05349bc84e102e2342c3318095272d05c627080070096138caba8d152672346a0adc08b1a3a349c0ad87c10ce218c421987d702f61af43dd804b0be633e43f79789029a40040dd8c9120160f2c9cd84d304a9056e0458d271a3a1eec025869d02b605c410b8cf882e31eec2f4804b0d3a1ac46718a29168e1fbc0d5896112d22454486855126f215a40d38ce682b75dd4612408b9a3a001c025808b175634ac0ef815518522cec0b8408b8f823474693815b2aba05cc045820322d20bc20b9cd1d134a57ac7588a0c82b72e9c9a7804b03be0a32045cd1d01162e743258ce28117012c34e808b29aa05cc3e680b9174d022e02581bf285a16cc34e808b02e633043e680b9173d022e0ad867b011506fe49289270e7e24849db8358834f1abc5c74173aa22012a0b8d34f19e5050e82181c31392271c28640f983861432064c1ad29360a9c4af40078286032407c8cff02e206b4996834f02e2349c3f6804b000e114c06487cb08561ed44a24171809603240ef8c270f963074693842b2991050e02580c903d2077c07c8cff15a206b499682f315fd001e0038d1d01f233fcbbd80c90d5a20140d6932d2482292c0df8a7b2ce227ec60c89f68193349c0b880c9173e12240a1804a82e303244d189a501f233fc0038d1d00962ddc0d6932d12be2e745cd848d173e349c0a1c1531751032607c8cff000e347402586772eba03240f18c1b183a4e7c4b88977262624a40b88c21242a050c60f4171a8fe1eb4025869b270a349a064c0071a3a03e467f975d019227dc0b28afe819303e467f80071a3a5d740b995e902e2069c58081ab16024e7c4b988bf0f9e001c68e816128fe1ab43ec9771072a2d0c1f384530191069e3e780f919fe001c68e975d02c2400464881652a1627ec2088bcc82cb2ad426d816482e7001c68e8ab509b603e467f8677138e2b440b2d1ed13761434b6c84d1038503e60038d1d009612c40f581ed03ca05cc07c816482e7001c68e8173134a268c5bb8abf08ce06a20b9c0071a3a2ad40bd84db02e6271c4f68ad082e7001c68e86ad08ce04120b2cc1b173a27dc4fc8d6315fd03e60258d270d3a1fb498f8971262603e49ae8ba881f3012c34e80071a3a51fc3d6932281eb191434c9056800f012c360816502e603d4a1f80f9141628340038b091a4e39642b180ef032f23d45a34007800e33fc0f6804a81eb001c67f816501ea012c3228c27018f505c4b98921018d05ce693800719fe0594238804b08ae082c513416f99fe012c0f581ed157d059667d80f9800e33fc02586450d32415c69340f5800e33fc0f2804a818f1f2c9b94007800e05946834007818e001c02580f5086605eca5386630ce20684648814d03c62c243e584292db903d6063804b03be03d4063804b01f22e7a0a2c7ed0f72191434c897112e61cfc98989210f6e0f343fe40f98f9619143f881ab091235bc4b88973118e1cfc49087b71d260f34a4a40f5847a031e003934f1849001e00380c719c603e41b580f481f312242438c1b1496336a07ac007018e349c671883f27e5031e0b2804b0c8a1a642f486b10f9e031c2c582a7140e341c67c939f090625dc4008375184a065c72c8ba6818f012c3228699018e1b0c4919321273e33e2063c16500961a642f486b10b66341c67c8d19273e14244b880c7184a19ec5f940c78fe21f3c0d3400799f2031c3e7804b0c8a1a642f486b1273e120c4b9897512ee200449088bf11fa03d42df837515a206b4003816f01f236341a940f982ca2c0c2fb80f9157e05dc0a240f981f22c220a2c145192210444a1416f82d218840e881d30196167424c400780961a6432280c70f9e120c40080f50b7e1ac42f4939f12ee0dd456885b7160a1abc0b28b03130a26044b984b10bee16342ac86270c4a2afc0f7816902e605bca1f86631b1a22040a2975b0606001c64895bf25ae32bc1ca8209043641e21bac87d02e206ac0e5859110cd03d607a8b06834f05c40d58733034d03e693c8d2681eb4e7c4b8873f00961a6432287cf090620040b281e303d2171407a8d0318462e9468686630d5e5d6c0a690770bfd03d602586990c8a1f3c24188010b8a07a40f1939f12e624840b283750d5e0ddc2e58a07141230945d380f901ea198cb2343778d6634221bac6b31a250d663598ba8818f05940258ce513ee27e46718aff03c6306c1ac942d03d217142df8b9d19ce33a40639735287d0d66491932106b2336ca4b836b8f9633ba1acc04b03c6306c0d6949b19d216fc5a38d2686a7306455f423daa1e012a0b2c1651a49065e2788d27143e33e20b2cd2702ca3094278804b1982)) (q (ReplayFast.packedGroup 6 0x3aba11ec0252d5605c426984d1043508ce74c8dbd1cfd08a67f582d31f6d086e79682911fbe3db47e783b91ef9085e17a85ed2d150826aad914884073e947f741e9804a05c4b55902d1ec20b6416f90151ff2069e760837b1319065e0cb8ff50b7216fc71b41979c9226cc2e28e2c830b39c422e8dde82df1d7484890a6828b45f47f482bf228500760089241264a59c200bc2fb000d003e00e801714c2007400b81451352003c3608a6503be27340c2882a828b007400b800f0dd61b640b787bf27b211a4a3f8a5714ca05145338185a77e28d46608a22828b05149fa416f803a005c4e6800f00fa123a07dc69d0c9e415a00bca43155a005c0c280fb0b2e0fb4553401793b20794007c185001e005c550816f13aa03ec51f8a2b07da2a6a0b7c333153503ee3eb81ff0406129c0c1840a802f061404e8049001e00740fe820329ea065c699843b0092005c0ee816e802f012436c93bf133e079c4be96772e663c8a007c01d01f6261c52c8185009226a40ed8049013a007437581fd001e1b641018017139a1cb4a1a843b222103ee00e8a5901f6061c4e640fb803a2964007887701f6294a0cbc6eb0db21f148b483b0830b0074414416f866626fa0a1c45512f103ee0408a6080430be415e8006803b1b9c36c80250eea0074269802502e208040fe82ba803b00940b882010406065c0d386e703fa1b640c2801d028605bc85582c70eea44e200ec01104061bac37381fd0042003c00e81ff0db203ec26a8a2f046628841ed83e0837f54a40b841a788c611645244197899a061601281710dce08040fe86d90eea0af207dc201040600940b881fd03fe463c88d90ed21560c5c07d820714320dec4f3416f828600940b8845903fa111c26a8a2e828700940b88459040207f4101911b211e0eac26a912281f707f4101954081e31b44a2e409380220804a4e406baa86056a02bc2db2125008e008809d052a06ec0af9230803f0a4caf1828a80330044800809302b2057c99440118032004402b84db156a586400f8ced14b5007e02b84db156a00644bd805709b62ad400c80111a7d006600c801100ae0a9c26d8ab514fe586431796950435006602b84db054e4ce4b0c8d730022069c02b84db054e4ce4b0c8d7312f62a62008c011004a015cb0c80f1138a085a008c02502e201ac02b84db156a29fc32d801101e200644d089ad149e26bc0df892526265c5200cc0f10022015c53f862f004a05c400c89252626015c26d8ab50d82077c0cb806b054e0614b4a971513a5006602b8a7f0cb618bc15381df03d200644c5969513a10066008805714fe18bc15385c1132a0614b4a89d28023015c53f84db156a270c31782a70022008c00f801903d2266cb4a81df13bd01ae02b9619153a136c55a89c100d6298c1ab80f180ae29fc31786ad0dca1ba499f87f72ec501ae02b84db2c322a7455a8d7e80af01ac02b86d70dca050c3b9406b80ae0a9c37289ef00d65c3c2a285d101f6252473b92a1232501ae02b89ef0dae0a9c98a8a7100ae27bc53e80f100d6291422b8057013a1ba436b87bd09b62a2c114962e81e3015c36080110046007c00c8ab7150602040c389de80d72ac4114806b01e229f402b86e50dae27bc3ba8025105103c602b814300d6015c4128a5480d7159c02b809d0dd21b5c3de80110dca1dcc0788a5f004a05c486f91e51fd601ac16a821506f6460207dc6d70dca1dcc02b809d054e137c2e8921f1cee0cf41a4815a81e3159c52f86d70dca1dcc02b809d0dd21ef400f802502e2437c15991e5228a0b247f54057905e2a6402b80250dca1b5c3ba80110dda007c41380f1056605bc1c384d30411015e41380250dca1b5c3ba8ab102e2015c66e85b315522a2c522942d0fde117430b892480af009437286d70eea2ac40b884db0dd2008c37690df047a251c73b876b00ae3b1440f816f09aa134c1c5806b1f4209a413d827d01f615241d1906f234e44fc6969104847b009400f80110dca1b5c3ba8023003208f4aee816e847b179c01286e50dae1dd400884db0dbe1334269806b042a1d1c3cf83d52c2648340cb421b842e086c03e8440843757bc4ee4217953a1f0c4eb4209842a01aa0e9c1d3097a12fc8d941d3a2ca12ec8ae41bf8c9a53320d3c9891aca26aa0cbcf0512fe17944d0416f804a05c400886d7250a0aea035c0070dca007c02582cf00d60aca0adcded05fa001a0a1c2a709b6137c31b408b8392239a025c2ff1a6a001e025808b02e233fc0f68b09009605c467f81ed0116056c0038b0b02de4f642538aff02862c020b9c40f072a11543dc86b3060a1f8a0b8c15b000e012c9a7817119e633f40a18d2a82e3056c9a7804b2eea349c0b881e9173a3bcc5cf417182b64d3c693808b00962bfc5808cc11611056e045804b184a078c58341439982349a045cd270116056ca3f87ad02865d740b8816500961a744fd821713ed05c60ad808b02c2050c32e86ad2eb6271c0b241438116056c0258cff03ca119c0a1415b974e056c02581df1849056e0458d27000e012c7b2815b19fe4d3c0b88cf319fa3304695417182e24d3c0d6958b094253544fb950b13ea19ec7884171835a001c153966d1425056e04584b108ce410a045c04b1a4e1a7468e87bb011633fc0f581e502b605c40b98b77035a4efc5ce8197029a4f2c5d18467173e) (q (ReplayFast.packedGroup 6 0x9481780990d5e1e4c00c84c709a6159c0b8809d08a61d9c3af968b2a861c4417a821719d600fc3ba81bd0eaa1d640d685810b66029c7cb8145129a0c1c163818b02de19ac4b489290fca55ba0b7c23f17662e145ea85fd03c62f0ca8b8d3709024672037c025205e02640b7875f05ea0bfc037416f804a05c42698019205e02643578793258a080a053cf9704120b1a037c025205e584400c84d302e201bc0b78011004a40bcb0881710032134c037809d104e026435784c710d2003cb45871105ea085c006803f0eea4cf40de83a50eaa06b4ba38f97058e25340c58bce80df02743c04019804a1d6c3ba870f25e2159417584c709a602642b3886902e212c404e88270d7a1abc17696d524de3da41818013014e02c4a09801910de36a43158cc7102e489ca43806f0476042411f8f2d069e0b441b988a71152217442a80c1000200d47fb95af2189006601280990eb61dd4b6a85650d5e06f40588f6905da131c815809d104e4bc417584d310d205c4007951526060d2400c8f2d069e0b4450a8fff21960484719434f869e3dec7c483af1ef90d3e1a78fcf07723ee21a7c3ab078a3f021a4d6d500261af43ad823b290e205c0578f2d1d3a0b4474483ab1d0d0c1600885f085ff1aac9628610857f0afc74d41e99fde0edc44283ab075a07a2104c3c707760822163cfad12210acebce8cab06a90ab62f9903c84ab3a0c74b82d11d5107a681a82bf1ecd068e86682db1fc905561568de8813300940b881e90522134c12a801b2d56134404c81551ee637a40d18597072a0ab617e82c1059a3cc20d1c025003605547b981e902e2131c268809d20461004663934f1f4e2bcc159415583d200940b88099098e1344148809d2046134c12a801b02aa498c9a782a703be40740ce8fa703e105567cb82c1196e55642239051078e454a04cc011098e1344269825503d2006c007802502e226346f58ec118ba0264b1081a30da60ab4942800d1ea605520d1c25500360264b108025131a13446f584c71d82317426981e902e2068c0aac1552039068e00d8025056a002c942870b013205c40f4898d09a237ac2638ec118ba165c26982550ebe027480081a305fd0266012817103d2006c4c684d11bd6131c7608c5d0b2e134c12a875f013a481caf182c7056a0bfc6c595150132580a17fc0710bce3c9416c8fdd1f920f6c7de41a7804a069a12ac01103d2006c007802502e24a64a929523001600347a9825520390bee17d82fd075a1dec82242fd9f323e6a17dcf6b05820b341d68fa884ab5aac00d81e9004a4a64a929523007e0bec38a817105fa3dac12a877b1e350bf60129523007e54940b8825503160bf478d82d91dcd0bf616082cd1dd10bee0128171099e0dec760892f059a0bec775818b1edd0bee0c6818f1dc9095601295230016095217cc5250d090bce17d8de885bf14943e841e9804a006cb55817109a613440f495252a4649a400592ed056a08f66f482df075a08f20f4c4d100365aac01281e905f237ac118c23105e646241dd91ca85f3134426980252d5605c46f481e909a60094b55817105f20f1c11e42f9804a134cb5582f902e10bce11883c7075a46aa0f4c4d300365aac01281711ee60bcc0f482fb85be0ebc17cd1811fd60afc8a242dfa2a23efc15f911e83d3006c01295e3240e3dcc26384d109a61d7cb55809d24de3b0415a80b1058e0b7c1ad8d1f0b363e9c0cb8f5103d247d48fe8f25120e47ea16fc09d104e027435e8795102e178c0cb8edd1a210b1e012801b240e0ad40588ec12bc632bc26384d109a6027416f8139290e289416385de85e7006c01281b9240e21cc26884d32d5602740b884b11d9e45747668de91f9a3b042cf81212df2205c8b8808305bf3e9c77a42c78f2a209a11ecf6b209908c68399061075e419a0aac02502e2165c0aa841312220b64829408b8e3a022a114d00522a20b447df401b847a009416393dd004a08f416383a10462006cb5584d3004a0e841188f6904524a2c01283a1269e05c41038f6924de027407f83c5079e0bc4b7a81b703720b7c37187a91206058499a82b5157a02c409a891902710bc6a97964c85bf00941d0926f0be605c4b7a81b703721b8c3d48695056a5454219828dabae3a2a114c011004a003c0b88431044e52046d8858916f208a49368147007a1e5ca0287d32a2a252a114d5f324b203fc1e283cf051a0b7c7b740ff84520b7c07f428d878a0f3c8334231804a125c9ee417f9a223a8c740401b802208f401282c71ed20e84b55800f013a05c426984d1104e276c146801b02fe0e7411882ae851b1af4012926f0be605c4935921d2aaa34441e3828d206d0b1eb5582bd804a0af40b8423d804a05c4b55823d057b134c15d42b3a03a077c153c743190d05560128171203a05545474291acde370212ad2ed056908f6268802502e25aac11e84d304a908f626984c7047a009493796ab02e20a440dc9233036e3a7c11986952e9e5da43d283030162263c3b192c3100a205c3e08ab513b60a9c852909f1fe63de4850901d039215cc2158c6c854f5aac04e802502e212c415382d9203a2c347c38f8308561cda153d0c91ffa072428e8c84852300940b883b7051a55f416c8f7b075a3df2146c02502e20a2e81f82d92c99095612a828b05be40647d5428ba2a20eac8ae425585a2) (ReplayFast.packedGroup 6 0x1bea1acd51318790d5e1ca835906ae2f9c61e43599d862f521abc54d0f6a23dc4a840e585721d7caa48357072a02e407243579b3a35f43da91e11e9614948ec4355a296463c8c88f3521da46546b3830d0dc2237a1a9c43700a20ae4303845908c61ab49938c46869f46cc3ee91de86734a5c19c42e7849e56b2035d5db00d503e600782e68023004407c41a9802206a21a4c01129850c1e00884f485ff00442b142ed80223962175c01128990b9e008922a85bb00444f642c7802258c2159c01128110ac60089328851f00446ea42078022398a101c0110a9d07660089446836f004498b418d802248c20c2c0110ddd05962658ec682bf00943af82f52a86006481782ff00a104ee03f8826817306ec82f90fa8143118c0b8407f830e503409586c100fe319471180811c1d01fe050809d281a04ac555807f004a05c43bc818502c901fe03f8187281a04ac05086c1003600940b88bdd027617a40af84230f6602e42da8e3f17ca31ac3e5816b031a4d648ed415f8d8204ac0c3858e817300940b886c1014204ac0c3813b00fe006c21187b302be38fc5f287cb0171057e2a98d1709c61db4479413b9cba057c718407f8256028400d813b00fe39147278beb1c961ad43e581b718e61d24278814d02da107ca5a8518836f04ac03f8e2d116a392a03fc12b027601fc360802502e219cc0c2818d804a05c4231858e82bf020463b896d191104eea0686c11c26388c70786730102319203fc0a1013a50340958aab003604ec03f85d51c8a393c6628beb1c5a392c2718051235e057c726407f8276028404e940d02562aac00d802502e24fac317877902ca01fcb4a874909e239145f58e4d029a0a3a03fc02502e20274050812b281a2aac3bc81650d82006c902858f192a0e1c02884d708d201fc71890211c7d057e0c6878c80ff02043b68c7700fe322209dc0a1013a50340958aab0d82006c11f874b02be19cc09d920482bf39147168e4b09c61cd48ea413ba81a08fc3a580a1013a04ac55586c1004a05c43bc815f0ce6059439a858f027640c48ef41659ce238ec72d84e30eda475a09dc7790e6a163c8ef84231b0a04ea0afce451c9e38b47258e4d0d3e1db40af40b3816630020afc42f146503f673887351c4901fe350881a803f4e7c9858a848037006c21b801e803701fc00d8cd280ff01fc00f84330b2d01fe00d800f02ca01fc6678ccb00924d7c3248cd519ae46a4609407f801e059400d86c1199601fc6098a39196901fe008801b0962158c564401f802200940db815902c2057c007801f00fe48c4a58877901fa0dfc1c3900b00960ac436986e30f8a3b8207ec02501fa05c203fc01f00fe135c3fd8661002606dc0af8025104e127c157815b004a05c4b4586a680ff06dc0b087c10026007c012837f070e0abc805804b205e3b8200fc4d30022076403f8013036e003c0af8159004a05c427a8135055e017c00f8caf00320aea0ecc0990022134c0db800f262e157c0db81b902be05840128171003226642c3927f09fa112c15d8f69043506de0088813033a01fc0dd8099001e502207ec2cf02b6402c04986b6814b1b64892401b8036135407e80a5036e08fc012817120160764103911481fb076407e81b7003600940b8820309aa0acc22c82bf940a377a159c0a5033a06dc3389603185a17649198844840708fc0f7c0251bb9076611f96e100360094bce81b706fe05c40ec82b11a690766012933681fb02940db801b047e00940b884d5201607cc07e82c905b6424c78590b505ce093c84240a5836e0ecc084801b06fe06dc099812d040602940ec9095047e009443495bb042207bc10b8f7d04ab09447ba421784ba091c7c74211842209748014211a0fa094485841ef804a05c416482db03de420c7f8907521161d6c28a908083df009412896992119076626681d8814b080c01280a483b3425411f8189004a05c425880fd0422076416d90c7210a3fec1918053039202a406b81ef1106218a108c02510d256ea07ec23f1fae3e0c7e582c3048603f41738f9283b346c40ec90be8407006c0999791003604cc0db9113004a05c40db801b0266080c0d1837f1a6a317c096809522f6554c2d641a383463f52101c01b004a53b20dfc0250ef1068e0d182dd05c23e020dbc4d30037006c268823f004a06fc3a58095036e3484b2c41b7847e06fc012927d036d06fe11f8025040606fc00d823f004a0ecc4958b93026906fe11f802500d606fa00dc23f004a402c00d4209a2f2458c1708fb28113207c6d7401b803600940b88089059d07a619f82388113006c11f802510d21de4ac4808903d226f4b68823683d321a49794089804a1de4ac4801b0cf2135a00dc011001e08fc0128efd003602740b88019041226f48f686af057649bc5c98587133204d404484fd03d23da431888268413006411f80251dfa006c01281710d5e0aec93789990e9503fe07f955484075d7c10841e98da21b4c15a8013047506de167817082df10442148d76828b001c025911d059d029e16e82e11ef901be50e8b9719750066012902f01321abc3c98019266e1d6c9618d0f098e134c0b8820305ea085c63082b3014e3e5c4a68307058e062c5d7401989a60094817809902e20064357879300de22147f7820303d20eac38692f1036e1d5c3ac910f04aa0afc740406f80de))))) (q (q (q (ReplayFast.packedGroup 6 0xad615c969885670ae4b3042af85725742154c2b92aa5086615c8ec4842b0ae4a924213857221ca0e5c2b9259506ce15c927083230ae49374179857208620b8c2b924c505b615c928482d70bbc0034165857248620a4c2e9000d050e171800681f30aa400340f78572084a075c2b90429038e15c838881c30ae415740d585720e32067c379000d033615c82b481970c0400340b985ee001a059c383000d021654081b3000d020672f8e171c6235343068e4480db20a400fc01d004a05c403f801f16da2da45b5806d158e064c1aa8b5a80db2dac00e8b6900da1df45ad87cb0f0d01b600e8b6b00da4ebc5a58b690fda00940b8809d0b6617345ac8503030e2b8c3478b1301022ccc32b801d013a11742448ed30171020632b802502e2125c2cb8b3328ea107c22e816480db00745b48b530102008e0c38ae2803f0074011801f00da06845c08c0117fe13c43a48bd1029a05e2036cc8526be2ff200fc02502e201b40428e71190a39cc71d84f1003e377a042c02500da05c40c38c87054e3224635842b0d4600940b88a3318ee1df42d98a770f6a14b44a8406da75e01b47118c651c4a389c2788749029a05e46db406da75e01b404285b30b9a02cc0c38c87191231cc215802502e2032c63b896308ba3142065c06d0caa032c2cb87ed0d52009432c8815011a053453b87b509e621049398c130e621e1475f8c32819705b420f8815029a0e9c0c840b38caa0624354807f004a05c404e8e71190a39cc72584f10812140c6ef845d1cf2189a042c06d275e1aa403f802502e20274364862f01660214642920d2472377c24c84cd1d5a117479b408580fe1aa49d7806d0d9218bc059877d010a052463b4085831200940428170816706240128171190e39c4042c4f1241a102420f8499099a132c1b08f268047076c00e80230efa5e44012817117fa30040678bfe8047071400e80cb0102076c06680b317fe2ab471e8661032617347268a1509e6335421b8085004502ce0e2801d019602040ed80cd0b6601fc04e80d50b9a02cc60081931cbe1ecc7278503038a3164329802502e21f0423184f30cde409c66b85970206125c1fe40b381662052067cbef17a21a843d9845d1ade4c2c6ab40b3829a1f2c3f6865300fe00940b8809d0f6a118c29b91a90b2e03840c98beb019e13cc4058b9501660dec21895c681c307145f78e450f82033c2799027199603ac08140cd803a00940b880cd01aa175c5f08e2703260d5470b40d5803a00940b892051c7e064c2118e3106a64ea40a684631085033671e85d71c49032e7388e731bbe1fb42d9802502e206ac0ed8bfd0326396c2f486a10196388c2eb85d11c76392c05e80f68197064c72d802502e211743f68647136a1a8433084890fda4c6c2ca89711c964c4cb638a851c7502e63e586b5003a02040b58d6f16a625cc2e68de50c4900760a180f917ee007406684f118fe05ac734802502e212c473380d31c6e375c0d580b91aa60f9424288cb10fa072c06580d51c9245342e78bb127dd02e60a1801d0962399c0698e370d5e04ec07c8bf7019a165c7348025152e0dfc1b2842b0172038c07088fb011a10c4a3b40e389d20dfc3eb86bd0026002c0d880e30abe0acc6d481350fe61da4ab340e1803a134406685970fae007424d802502e200646f489db192603846c140b9804a05c4bbd80b90d4d050e07c801d019a13c4a8440f99cd203342cb801d2eba394c6eb934f18fe03e47358a2912c24c846b78e6681f339a400e80cd0b2e18c473387b507261bf401281711bae11743f7843318fe06acbae8e530f8219248c389b112c2053446281bb033a114400c84d31f4e0a5caab40cd82860074012817108a6375c1ca83571aa611fc14c8449119222fc0668bf729c2399a066c01d1cd2375c012817101f22d841ab8d53019a31fc14c8361072a0f649ec867702ee13147298fb10f760d621abce69003a375c1ec830306ae2fdc6c68eda86af00746eb80f91cd22a5c0c48a1f1ca60324a8440f987b239a400e801b17ee050c04c8dd7143e394c07c8eda8287050c1ec8e691db6375a0a1c01d096206b4a5890551c6d028601280a0803b00742cb8e691c06399c1f68dd6803b380c1b3801d277e39aa00ec01d17ee39a46eb8e0306ae050c2cb840f0c32399a1abc35716c20d6c70143579c060d9c00e8bf7100a06b40a18b2e803b380c6eb8e69152e077460c836518fe165c0d6818306ae00749f0435786ae380a1b3cc7f0666399a1adc1e118fd0d668859771222d0d5e0f38b608287375c3f893d908d2380cacb8d5306ae0d9c0a18e6686af4f642348177152e5a5417f82ed1c9238dc4078e1a840b1b4436a920302f65b6c0f841a1834208142aa882e840b05dc99f935f104d06861028c5b004a05c40d08c7f0092064c6448c77190a321c1aac7ed0c920d4c9d4814d08c626c21a9c02502e2165c231841512c506861028c5b00362b8c6438c8506a631dc1aa859702f610cc628822f168e05342e381a10cc631921aaccc118a10d4ebae8bb718a1081610284b1009220ba102c4b10aaa20b2072c279050209fc135840d057210dc02884310ebe498c2fb84cb06a60d5435693270376549482f835b05721ab4046865b0c8606eca92814d0c0e0814072835706b21ed42fd951686b747847a591672202474c8ec91e5061a) (ReplayFast.packedGroup 6 0xdec003839d25e506d6074800709aa0dec0da84d30376058410b8063070a07c4b0892031a65085e26a84d3000e0a541c2961124ae34ca108c211042e0b6c16483db04a241d210bc3b9042e09520dad09504760672074c1b501d107fe8d9825121fd06d61bd818189a607ba074c01f03020cbc26a84d3000e029c1bd837f099a007407481a103c63f6a00fc825003d0696128825d210d0606269804a81d355a407440fda3be3d2413391b280c7018c269832b229e012a048c2c9227d018e26981ff00c601640039063037652c401e818c80c70cd426680910e4e55a40314091899a0dec19a818125c6018e2698063066a3bdc195837b06fe133426a8007012203ce11d81ba81233f445ed8acf03920b14161406380c606941bd800708c603f2031c1a50e6203cc1bd84d5000e198c0488c2d2c06018c2be8378812303cc04884d52f1a07fc269800720c61abc17d41a581e606d4079832b06f6135426980070f0606940ce805704771c4402180ea836b4b8c331832b09a6001c0d2800706f613541ce8062834b425402b40639cc206946e48af30c72018a079c0f3036a007e360801e830318540eb8181047506d61bf800707c20cd4266956881e70dec1bf84d5000e20941ce83e103fe03cc0da879087c3579c45943c987923e8c170914087930b2c1648fe6814f029c8144057a176015c16483c887b742347ce82db22450f46354809d0d720f4402543d5a1a63fac16d91e487a7063c7a443d183821a341da43cda206012a1e5c5e124a2068a161cf5b1eb20b0c7af43c985863e0a1dec2e11dd1029e0538fcd05b642da1dccf9d05863df21dac2f706a64bac070405780ae3e8a1d8d0a301ee003496342e3800e0b8c0dd436787b21e621acc27903dd03f607e8cd4810300bc04040e581ca001a15ec25120b50aee15e804a82930c3c4ae40a5814a0522082c6ad0209073e1a281ce802f0aec00b42fb831a0702167c365000d08b61168a94823f047c6cc40cb859e032a163c15b05c654a2150cf4105963c7211ed2210e9e36ca0afc04f25f628da028c59708260172005d097042a1f04af986290d5a1c54a3492ed2d5e5d2c0058051081a0d9c11e835923ee10340af823c8017002c3b38051042a1c54b5782fa837b1bcc150405180a247da0b2c5250dee1c74428405186aa06f40b2821527c201420dec1bd1bd2002e177800b058d06f638a81bd0d5e4bb43bb41bd837a05960b2838519d505968fb92ed02ca13446f442e9a5da0ba2037c42700dd0e9e42a834a8187048c06143a38a3e00d437b85710b910e86ad89200846b0fbc11a439f83d600721cac1350b3503ee07d8b68860f00740ef805c85ff44a48e282cd1f9506f610a81bc85bf056418342c7a5da0332106c7ad28fe083215cc7ad28fe1e9a14cc6f31c810746907858681933dc48c082cd1f6d020637b82de80bb01740038bd917fe03245c080810982300202ecbff01922e0402e809d003a07445ec84f117a233045fe41d1a3f201760648b81030e20bc0648b8101023004258882507d601720b4c1ed0039032606491f117b103265e880c90b2e2ff4a9f8bfe8193001c5ff8bfd02d200745e8845d019210c4b538b95029a1ed4a4c88b910f503260648ac7010230040b484b100ba2f443578bfd003a193c5ff869d0fae1af44dc81d1003245343da949912d224a448686c30b6616ec49e82c717dd07465ff80c9158e05a4258805d17a21fbc00e869d05721ebc20140c983c6007406481698102209460040c983c22f62040c0c917b202048f9415383ca0072040cbd101922f640d6808103a205a40c185970f9e4e7c4b988bf242502060408be502a603245ec84710fe20bfc5f5856d175e03b414c42ff82a603245ec80ef05310bb6a9c80ef0c0102060408153830e0072040c1ad02a6165c04080c917b21fc422a93cb029a586c5ff415381922f6440283d90f9e4e7c4b988bf02a50a660f68ac682a7484c0f6816916422b1a064cbff100a007c34e800717a211740a98597273e25c49899301118e120c4dc87bb07d20e545f78b810892032414c8bae82a74d3c0a98b8085734d3c5c0800708ba52c43d781b1175e03841f28299118a44bc7cf8961095218ca0a9c80523e22f6400f81e302762b1a040c80500da20140a98a8917de05ec15c8c77269e565c6fe81ed16b60bfc17696950102396a15cce5b066637f400d83f882a7054cbae817b001e0b7415c85771c110ae60bd800f05ba51fc55a87130cba058435685ef1d6e51a43d182b90d7e06b4a1f95970b4d0ae6bae839f02f6003c16e86c10742034c07d82b8874351fc3d6943d12ce2484bae86c1242a56049c1840d290a199a1cfc45b08be36b20a9cbff02a62f6407d8bfc82a72ffc9a78b8117a212240a98bfc8573079464240d39bee034c703406b857201aa0a2c2b90289029615c8dea81370ae4052408d8572026a012c2b90119001e0128006873b0ae443443938572382a1c6c2b911c50e2e15c910c87130ae48114385857240ba1c1c2b9194d0e0615c8f6886f30ae478343778572578a1bac2b91ee50dae15c8ec086cf0ae42cf41d585720752057c2b9015d0d9615c8a6e86c30ae4756435b857232ba1acc2b90edd0d5e15c88ee86ab0ae494c435385725d3a180c2b92ce90bde15c8c5e85df0ae4a9142e985724bc2171c2b920bd)) (q (ReplayFast.packedGroup 6 0x215c42991c3111622740989593203e435496d95ab238d021604e86a9038206bc40a855502ce005604e8014804b00941e083af229500960519154804307f41008020802b5ccc35292430386003c10380130fd2009400a96e703261964967808502b6290476c828f05625b12012c6590d4a0094b0f8f2325021b4c066804a804b4bb4066804b004a02cc52040cd819a033c15b40e781ce57141eb40d183da03ea05ec32f009502ee05d8421084a103c65440bb82de32ec20a8ca0801b312c17f8de901760034775979b017a3e741658fc2817b0b341709122801b02ec0688de9189602f400682cd21ae09a407b86d111a237ec803400d9f1e09a41aa835b01ee428c7e78f6f0daa00341dd83a51f7102f605d80d1005e13643798c4b03ee1c7402786fb01d2088c1ec80bd1f3a1d4414d817102063ee205ec0bb01a2094c29280bd053103466f48c4b02760b34170912701a2448a09dcde918963f1c7ce80d105960942074c89b123e149414c40bb9bd2312c8958fcd03f20b2405591b32f36034477591bf0a4a00a426c86f701d2472c61c8215047e09a483390f7009e04ec44980bb11c205446b3413b809e1c740fc822311ba0f6414e81792312040e1cb8399107903a616491b301a246fc37b87ad01d20d6c07b90a31af608c2074c52509b207e411f826921ee1c7405e873b0f721ec46b388df252e1b3c14e88dc817b149449b893b11c2213c1b480bd21d503860ee805c8073136401c8d671062237a068d09702d502d610a81ba814f0cc497b409b82da001a048c35f167d023659b8c2b1bb501c615d806389a2006202bc057027601c202bc07100fe0e1c0488063099a1354269800700ae0234b709102811b023400382b503e5023600381d505ee1af41c3801b056a440c1a980e1011a029c05a838b296236a40688b5f01350346153901d03be0e2204dc3d50fba06946694057899a01c403f83870036024403184d3000e026c098804b20c60e742e785d90f364bcc02b8307280e1d3204dc09b099a01c403f83870122018c26a84d3000e012c831839d0f360fac003804b20c652c4003804b073a4bcc02b801b0d265d1c107821122e9026e038809109a6001c02590630136156c0a081bb29624ce4022818c80e301c4269809109aa001c1c280e91dc101c600380630122134c02582f700e203441e881f10602166a068c4d3000e0244025876100c60f32038c00700c6134c048804b05ee068c0688219072620940f88071282a065a068c09109a6018c00381a300960f440f882cf0369024626a84d3000e069c0c0827b01a2053c04882a11e75024600384d300c6069c0c0827b099a0244068814f02063c8478f82e11dcd040e0ac800704f609a41c3823f2276001c0be871d09620b2c7a683df062e110c10f8897119e124c0e281c91df2040c357855b212e0f7c22183170e3a087c44b88cf0926072477c81c7092a201444d889311c2227c73d8e7d0ace3d3c2bf84d90dee13e47aa8753088a201c40482a500061394291851710720f041d4891a82fb3c6478a82cb1e1d053e26984d5099a069c0c0809101a20564134827b047e001c102820d05960b247ca800705920b2c2b3804f029e05f418b8d6d1fc505f60be823b23cd083610284d309aa0344003820d04a346cc1668fc2841b034400384d3034e0814266818101220564134827b04fa08fc10690ff059a3e42106c18f0ace001c027823b212e001c8eb91cf059a0c5c7e9420589a6135426681a7030202442b380d102b209a4003820522464364897804f057a224c84b88e106d244c2102c00701a2069c26a820522560b847ce4205800e03440d384d3099a0604048856702b208fc10682051f4108ee2928369005e1fd2106c00701a2069c0c0826921ba0b847c54205800e1c741ef95a711260efc1e088e1212e0da482582152279056613e800702b20f248994159800e05648ef82cd1fad05661e48006829f425c00340918122034626982e281230604134827b04fa069c26684d509a6001c04880d1042a053c0ac82cb05c23e740c78ee682b305648d6818f1e8905660ac90f123623cec89183170df6425c8d74159831e44dc78f414f829e0f4c8d9414f800e053c0ac818f1ead05f68dc818f1e99056600383c1029f44ac1648fcc81235b8c0c0826904f6133426a8007042a010c04884010b12051c5799097280a059a048c007042a02440c08269034e018c26684d325ae053c4128389227240cc6ed87b51bb1053e26681a7000e018c04884d3029e3e840c387e106ce35aa0a7c0070302010c048814f02da018c2458c5704f607f426a84d32df21aa4461906b0cc20baa0a7c4cd034e001c2698fa081231b040c08387034e07f426684d3000e42240a7817d2ad24f641a482ed203a178c7f2809123b9053e3608181070e001c0ac814f0d5a267480e8d051776009432185ea82b3001c26981bb042a13340d390890d820604134827b04fa0e1c03184d5155e05640a392d702ce084c2c4820482b31b0411d8159041908ee80e83fa841b10043608167041a580c81980710bce165c54f829080ff209403f41b183620a520f8d4b1036306c407041b58b66065c910807081e711e400e40e985d2001a031c0e9000e134c1bd80f303e206d4031837f09aa418c1f5801f11662af423190bc842f422407541f181d2) (q (ReplayFast.packedGroup 6 0x18400e81bb211202ec02f91d1060a0c4c04e82df1a81017e00580b1068a350418890ff00be31040db814b23650186005800d002e004c0ad812f22ca3b5476b86c10bb6175436286c700da168403091d1062612e46a08e0701da14e2030c0b1103a0d1440c81cf0d2a19040e68061020d0036009807501be002c3be800d019501d603a940d0016005c00e80bb09ee034a05dc1e503d6068402e40758016475c009801723ba008403a84f7001600748bd80ef013a06840f28df7201e004431e4075801647743be80751c2e388c71287b30f82479203ac00b0026148428f8f4923be1d2c14180ca8027002c0aa80752182004c1978fd9026247740968f490176015c8ef80e30a4e097c633811f111902ee005815500ea4304009812d1e923f640148109218643fc1228167000e1d2c28990eb108e212494b888924021b2cad383d901f602ec8d94167adc2072a0aac01306ca02ca03ac00b00263f6409891dd025a3d2493d814321fe072c02786d302aa002c0b580290212148403a884911c21e2c8ef827d042d01ae03591de8027002c7ec91350156012c09891dd025a3d2400985130a42149c8eb91df008e1c5c4c8827d228e03ac87f91e31b424b4c8ab401380163f6489a80ab009604b47a480290262477408481670026475c2a4857113221c2c87f816b009e32f403a4013801604c40b3804b03fa011c38b906b037613fc2c28aaf0cb6004c13e92a882d7002c0c7818b236641b413c96ca82cf002c025810902ce475c889928082cf002c7ec91350156012c8ee857120ca49948ef81bb0dfe09f427591e480ff4a04557807f256d0016188929b06e2001487288aa82c712e48e8416184fe074a0aec00b02b3477c0408155a12e475a0a7c00b0a26149427d91d68207002c1f540ff8016092c13290ff2186477a072c24907be37e206fc017105d004e005820702ba004c28240dd864a214c1a540c980b256da05ac8a525b502be13f9172814307ac02e409980660e82046c765167d002605980cf000e325c004956919320794604407f8c5a18ea00cc82b002f00640058057002e018e0f780ca804b037400280de8033018c005801700ae006413f80ca803308fc03180190016015c26b809904da02bc1818345068e00940038063055e005c02b84b100163694064820900fe06ec10a808d0fba3edc1709166811b03fc1708f5d037a3e3203fc0570016001c03182af002e12c4064801b00fe04247da901721ce45fc05480532b462264432830701ad0096005805709ae00640578497068a12741818063013209b400382af047e005c2588da5019202d40dd92d70142007c046802508b2459a050c0570016001c25880c90412015c00580a101c903fe8719011037a4592072d16721c640448b287dd037902d60058007016a0262066c03f05dd032606682d905ae3f5c7c880c91ebd0336066812105aa43fc8ef8e47204903367b18f951fce032608c8e46815f001c00c836b0133002c02b80170195018e005801700ae032c031800706b6020e00581ba80c7002c072806280d71c2c10b40638032002c02b800709ae018c1b0813480c7002c02b8007002e3694035870b0132018c041805c80c7063c057806305aa3bc2057c2d707790266035800b00ae001c00b8da50e16020c02e818f0b323bb2041c213033901ae041800b00ae135c2348019052e001c14989cf00d6127c1a28497093a14bc5778afb159e2bf4576845d0356113c9cf406b80ae001c005806a81070064005805709ae0cfc00381f100ae006400584d7067e001c0d880570032002c26b80850a5e04d42588082810b0d840034071903e1e72031cf2f031e457200cc0570016056c00bc057001606fc00381bb29621abc34686870d2602bc163400d955e4ebc93f400b819223c42688057000e005c0dc8019212e002c17a804306ea0034159946b0131006600c809911e10066478800700e2064400c80c90372134402b80630b0e4ad410d406380c623c200cc0c911e2134402b800724da01c40c880190109032647884d100320264003814f11e2134402b800700e2033400383810192040c07f414fa12e053a0a5c18f00b9032692c814b27c102e6ae5834a80b705ec2f781610d5a2ad49c1865d05ba21640b18435033e016c298400d85e6055400680b9075e0b64064415186320be2052c2850721005e47880a5000e134402b806302a2005c10d8e9f019a06443838e1928d234420a8c06302a2001a052d2b911e2001c268805700c605640528191010b17cc07f81032dea1ea46888085078a0a32081c10313b60f1c145903682b323c40318057000e005c0a8c377212e02640a7c6af03a105062fc8b5a82770a1c1c84103879e0bc2066c0cd076d03ee02b8287087103a600a882e819b0334b5989db200a0b641d6964c819b0b441698fcd075608a205ccde905e63cc41608f8505f9028e1f7826b0761027602e801d060e07ac62d4085846605fa037c89910ca56ba013c6a9013a1ae40e0868d0d260024013908901090116234974708dd009e05c90470195002604286a9013a07048358187233e205492185550d72002401381c3211200f402280b3087e1d2c037874d1be61d2c5ed82bf08aa08ac703406f816601bc21f86931f9646f40519129056e0ab45af8d32814742d43818f3f0166042405580bf1306) (ReplayFast.packedGroup 6 0x430400690251fb202a40098109026603248ee90ff00fe478c03580711e1101fe005800d204a004c01280c921fe04cc8ee80430e121c8c8eb8fd900fe0c8c04491d080ff15c46a4407180160094021870923ae3f64009813323ba15c406490ff0e460034812877f064e164c6a396ff25a500960058fd900364304019804b001a4094054801302120c0c198832d23c647440378f49026647740e48593004a217c42a80c10ace15c4038406f80160034812801b0096004c19590ff00a60cb48e8833123c60c0c8608fd90152042402fc24500de56b2021c00b0036012c00992e121fe010c11f80b305120a1c7a491b300be478c39081451d72537c3a2405f801600348128e2b1fb1010e005800d204a004c97090ff00863d2409982e523ba22548f185af064e164c6a5404380160034812801325c243fc029801b21823f640548109048a22548f183272b462264427886513e6035c0e4818f03ba47448d984c9192d008602983271c01006e005801b0e16264404590fe8037002c04d809500fe3f6402f8f4900520034812804d004241b4021801b002604248ef8097011643fc13480eb0146475c05a80770a26053c77f857b2e5902d60548836814700a40548525106e5daa04bc00b0136025404b800d204a017c7a4804d00363f6405481090e2e36bc8eb85252ed6211c42e80d90392207c8e8409b8016025c7ec805f1e9200a40069025009a00848368043003602a400981090606033c1be80db01d606cc430870b23ae212c8ef852500ed025e005802120da010c009858b00fe0254067837d2145025600591e300be3d247ec800d204a042404a90ff01160c9c38b870b23ae0be48ef40958016478c00d8013001a4094134927b226a0c8464d407f801600848368043002601fc078808b21fe09a4954408b8016017c7a4801b1fb2004c00690250116050c06e91348117002c010821320d901fe005805f1e92008483680431fb2004c00690250212033c1be8331066e06cc075913521fe475c385815123bd017e005801b001a40947ec80a90026042409991dd00be43fc03591e3012a01fc2c58097226a026c067833b055e474404591de8137025400d801304f6326a04bcbf506621b4475c40958016042400690251fb202a400d80130266477402f90ff00d6478c1818319215e44d203fc00b001a409402f90ff00a6006c7ec80a90026042406d886110be20ec44f82210d9a1c748ef870b055e2fd4151913480d7014c1938e0c80bf002c009813323ba09ec7ec800d204a042493d8e5111ae44d48ef91e3016a164c0d983a323ad00e603f91d68043002cb46401b801606ec005801b1e92318400580130042001c01c913500363d2409991dd001a40948ef80b523c6235c3d081fe8043002c009801b1e9204cc8ee823f1fb2003401090248073002c009801b1e9204cc8ee823f1fb20034812814300430abc0d991df2116475a00dc00b0036477c11f8e5121fe093c8d9800b0e1643a200dc00b1fb200a4033823f001a409405480130e62094c07e90ff24f644d400d8021019e08d48cb893323ae136437b85250072139c46f889d10620e6c14f4039801624cc8eb84d90026033c006902524f644d476b80071daa4b4411a919703f23f64014804d015204242fb803920da066c87796ca807304fc4b24021801606cc1aa835b23ae479483685f9007204fc05191968037002c1908319063a478c87f834d23a1004e005801b21fe004c11f80208037004c04a80748027002c00d800d204a459402f91e3062a004c8ef8c9b04b209341328263218243fc7a491b31d0a1b4405740138016006c8b2806b21fe004c7a4809704824304385803f055e026c013882e812f002c010c021019501ae00589910195006e00580cb0016459400d90ff0042092c1268f4900c731848ef402180160034812805f23c6568c94b88a70e3e459418a8109251e0dcc010806300d605847a4406b80164594006902500be478c084871f02ba4a3a031c00d055e04d2010c00b22ca017c8f1871f02120034812928f00d6002c006902500be478c8b2831502121c7c94781b323ae05941c18f488037002c006902522ca017c8f1831502123f640ad80a9067e47440318021012a32fc82c91df012e3d24534801b097232e204bc00b005214948eb92810366159c94d4095801a460a010c00b00c6056c19f802104de025a010c00b001a017cb7f815b204a478c662859323ba17642ee8021016e0e52031c00b047e4594031905923be09941318f4923660ecc5344063801608fc0ad833f22ca03b40108f4904ca26448ef402180161774010800d007e02541018063013903b6006813881a7165c29380d2812f002c289805f23be0034812916523c60c54084809704d6089c7a491b30b2e034e0698419083e56641b940d391621cf420b893880bf002c03a805f21fe056c3958343246e3a14b7e40758016032a02fc00b00be032a038cb7923ad017e006813518c2002c0ad800b23be002c8b2800d204a3a8444c8865061e014c0848fd90152052406b858b039247441a380708027019c09a800d801604240099165001a04bc7a4815b00be367c48483510432169491b871923be474487f82650972013c186836c80bf002c02f91e280c3092c02783111121017e005800d002e004c0ad80b1019604bc7a491650042)))) (q (q (ReplayFast.packedGroup 6 0x477401f8055013e43fc78688a310b600c40ff91df0a7a475c01a8571018500c6005979920da00c409180be8077002c004823f007e5adc02a809f0cc63b5476b916502b6024c0ba803321fe0934031403386821f9a009c00b1fb2002411f800d007e5adc02a809f0cc63b5476b85430a6a477c009916502b6098c12691b321fe0fd40ca4013801608fc00680091daa3b5c02b8391028644d4055801300370cd4468822d2b7d004e005800d047e002402b8391028644d402a803f013e14ec8eb854323be144c87f81ff1e1a2efcbcc88a123ca20cc836400d80160034009823f0086032a009c00b01960034019801b0026015c01bc00901a9006e005871f0e3600f2009c00b0066004c00690c1001200dc8ef92d9140643fc8d9801b1126222401d89eb0786475c3a0906c8037002c8d9800d009602c4019801b1e92569c1ec83dd232e25040a3818f033a017201bc00b000e006c7a490c118ce2234427882f001a012c058802d001200dc87f818709dd00de0058fd90012013c08d807303122cfc0c381568067002c05e800c8037002c006801b0016015c009800d21820024bcc8285014a41b401b838f066a0cbc87f91350672558444393e923bd004e005800d00263d240198075050a002c021c04b00ae0024197838e807b477c96c90fe8067002c00680131e92006e8d9800b00aa430480983c320da00f40a380930095004e00591dd001a4304033801322ca006c02192d9006643fc8d989fd127e1c048f29013078649b48364043801647748ef86f9111d00ce005801b002645948ee800d21824b6487f82450066010c89a4033848a001c016803303125c62021c009065e280a00dc00b002645948ee800d00360d9400590c1001a4b6487f8245005a002489a8033031e46cc143804080670c6cad68899109e1d4c027807900e616f43c4401b8016004c8b290c123ba003400491df0df21c6c12f85270e7224ec42780570722006c89a887f21fe09c48d9818f185d006e02b8009065e0352009c00b06ba032a006c00b204a43047ec80cb00960034009801b1e92015c0058009006603541c79685047e43fcad183a7112500ce005804d021602a4181832d0656474402f90fe8037002c06590a90027002c02580cb218200248ef8013047e091c01990fe8027002c00991d723be43047ec804b0196002400d8f4902160134292976b2f06211c94b80572b4643fc19580d48037002c02580cb0012006c13980338656015c1c7401b8016004c8eb84d92182477c7ec80330152032c0fa800921fe014cad18893111220d49f4813d00ae02948d989eb24d6404a009c00b23be032c004801300363d2429d828520d1006e00590c10196002412f801b108e212494b88892b46319c87f82710083015c1c8401b8016430412f8fd90216013401980770a260024054801b21fe568c01088930b16222442a8c6720120f2a00dc00b2182097c7ec810b0096032c004827106562bac1948adb23a1004e00590c123660f0c836800b236627ac9369012801b002c10090251fb202a43bf800923ba04442c9800d1e92004c8ef83a323ae010400d91b304ba01ac87f8273004b08f457a401b80820024142823d16b1004e005800d1e9240947ec91dd0222164c01980a9215a43fc029806b064e090c06d91b310be215400991d70ae20302009c53d25a50036005902523ba164c7ec811101521dfc00691df0026002c8128fd923ba044400491d70b061aec2b8922116a1004e00591dd0e12004c11f8245254e43fa009c00b204a01ac97090fe801b1be438d825f0a4e1faa004c00b00123d240069025004a477c7ec801b218202a408490990016010c0048f4900de004c02b80e28087002c00680091e92010c7ec801b0096004c812810900ca43fc13891b3031e27cc426888320260fdc97491d080cb0034004813700ca002c76a8013016600247a4806f0036012c76b83b5070e1b14416406580163b5400980b300123d24037801b00963b5c084800d204a3f64054802523be01c48e883b500ca04da038c04d0646072447288dc80cb002c0048f49008600948ef800d204a3f640548109103e1b148f1832700420be4342858b23ae144c2bd85de8013002c021801b009600348128fd90152004c084813323ba002413980b321fe01ac15491e28013002c009813323ba010c00d804b001a40947ec80a90212019487f806b23c601c400480a680e3002c009801b0096042400690251fb202a4021813323ba019487f806b23c60cc4038879d0013002c009801b00960cc4021800d204a015c40f80e323a20c8c004407180161ca483585aa80cb002c009813323ba010c00d804b001a409419588d72b76478c39785930b5e3312021c00b004a477c00d804b2182004c0069025047e097412f824723663d2487f81330656235cadd95b923ba478c39783f107e6164c2d791d103ae072463940258016006c86080131daa3b5c01280430da201c47a4807f21fe09d411b823900ca022412d91b307ea1d2c32f8d788113002c0128043002601fc87f8275001a006c025838d0de23f6486090250152042404c407f801601c47a4802500861bc43698fd900364304025824500fe2224881959280ff002c009800d204a3f6400d90c1006601c47a48245009a0424424807713e6144c0c792d3236501c600580250036) (q (ReplayFast.packedGroup 6 0xe005803b1e92002c00190250002478c0028f17020209ec025400580163f6409191dc8007002c0868fd88003002c00191dd0002008400281291e910006003800d000209a4022400180160004004916500260c5418583130122409489a808523a1004e005916500122c4c005800323ba001c009800d00122be4136826b04de089c7a491b301a6477a003c00b002643fc00391650042006c7a4916102c6002c01290ff000e45940108311001200a4005815a80530d145894025801643fc003802100064774009902500d602a47ec401b801643fc0038021003645941888001001a002401f82af04fe477c8d98b13004a47440148037204900a6005834502b5009618884b501c9008600591650006433a00dc00b000e459400191dd008a04947ec4007800e01140058001001a001c0028f4904fa0562003c00b000a3d24001915a800b0004006800900690006005800323ba3f64091800b003600340048ed51dae00147a4803f000243fc003826d080e15ac8b288d10cc60cd411696ea8003002c00680051e9200fc00d8fd90006477400980090002050c13d91352d6e0ce442980c52f22159c079400180163f64009916506220dc445588a91076215485980011c6900160058fd900064774009800d00ce00a401090ff004a45940af80050a2614842b3928123ad0096005800d0286010c89a40218016006c7ec8003002600343bf8009000e45940a1826925b20cd4468913515d656fc397831f0b5247440c18021094e1e1457e40218016000c8ee91df002600343bf80091dae2bd41d187c70071001e005801b000e0034004835d02b60d04589831323a231040e98b3e8037002c7ec800323ba004c006877f0012409405485930222008487f801b1e9201346ba91350286459418a8115115a045a00dc1fd007e09b401240038016005c00d8f49000645942d98013001a00240938033007a00c45788af7097207940f591d1159e0174a1f810518822d6c87f86450d3250b40308925005600bc9d340318016004c2d980030036005c019803d1e9245940938030807b002c7a49165024e00248d981d3031e2cf402e819d1b9a05345ad93e5168100ce005801b1e92005c01991b3031e155402e40338016006c7a4800322ca049c00b8013001200cc578855500ba07740c38ace8067002c00d8f4900064594093801300630034140826b23be43fc1888a3701024a5c8eb88a7008e1c5c0b683708037005c005800302b6002c00191650026003400d8fd9006643fc38f803d00824094bab810f0152224c42a80308083002c01f827f2c464794004907b2d6e150429d819923ae41b43078121028100ce005800d1fb200fc00191650026002476a8ed704da0164203856b15be198c289853b23be475c37b95a5123e22bc7539025012605d4019403d8016006c7ec800322ca01044498855007a409408780a9006100f6005800300363f640209297114e459418891b3002600f41b791d0807b002c8b2800900790106005916506221c7c8d9801300123a3cad191d1204a00f61a281d302422c4200dc00b001a00fc0019165055e477c38d801b04fe09b48d990ff006e409401e91e50dea24d494b8e8f06c2474201ec0cd001900de005800d1d42226c48f86f505de479200dc3830019000e005800d0012006c0a180031e9200d613d80408007015c005800d003649ec87f804f0286004c004839104f209f48d991df031e00d4181832f065a0b9c81291d11132044c038884f000601ca01ac0370285006e005801b226900c600580350019006e005801b1e9200c401e80458026002457c40438016004c6d080ab1fb100f6005800d00363d24009827904fa09a48d98e2921fe063c027831b04422264427803b00ba01cc03d8dcd005e144c93f91d68077002c018c11b1fb1006e005800d04f63f640048057072200fc00981bb09d6479400d902520f65e642a1834f19a5006e00580ab001a4b6c08688a310b600d2009c00b001a002411f8013204a006c018805707223f640a180a9226a4b6c451885b007647740868035817e031401a85672b22475a01dd2db1146216c0548593022202fc0008d748063002c00d800d006200ec0a191348077002c006801b002640940188f4901723f62018c00b047e00241c8803b042e1c2c07e401b80164594006801b1e9200c48d9826300c500c6005800d00363d24057800b001a004c81291651fb2043c00d8f490062001c5df91e5007e056c11f80090da21c2c8ef953b21fe016420381e90ad606648e883090972095a018c23f0705006e0058013204a45947ec810f02b60c5411f800d009a0984132824b005246cc8ef90ff0e161c9c13b84c301ee002c83691d1047e230400990251fb202a400681fd0efe0024003801b01f2061401883ef083500c600591d10012264c8cb81fb027e20d442f80d7038a039c43687aa8037002c9e781d7008a039a009c00b047e004c7a4801b22ca03fc0ad401b801600340098f4900361c2c96c90ff049e00c48d9403b80160d62018c4c30105006e00580131e9200347ec8029047e00248ef80fd04a643fc19a927b11a2310411a91350da247448cb913903f21d4c05596cb063e2c3c1528a1b20da01a488488a08027002c11f800d00123b5476b803b0036002c7ec800d002600ec11f800900ae0e440a191350156) (ReplayFast.packedGroup 5 0x61c5b3400b801e4efc00586c10031002e0058028801f00ac007804100b9003e0158b6b00662c7c0688b27001200aa005c00516d100260018b68800b00ec5b2833315c206b49df84a316622d9c23d941708ae082c4b98b5b124223b453b805c8007008c00193bf000a011a001c023104202840018043002e193c5ad8009166e2c940b98b148013010c3e08017008a5e94004803100422d6c212800b162e1f349a188ff2efa2a1c0a6856f27fa2cb2005c64f07da1fbc1178b4700160534357802d16362c72002c1eb00ba07942128043001e008c02293bf00b6004c56b82b915a61f04a4c846d000a25ac21a88db06c62b3a011c3330045011e1998ae080871b040218018808b115422f8b36808713b404380a0808307ac0c38b1e807f00fc0c3839e807f2b8c5b4803d866600a201dc1870066023a01cc03301c1005e00b808c806f005c0744035802e0272019c0170aa900c600b97a8805f005c03e402d802e5912015c017163100a600b8b3e804f005c7044025802e316a010c0170955007e00b8e068037005c013400d803e00340128db718ca388c010859708d6006c02e804911da021c70b963702e6350a00dc025003e006c6324021801a007c9df8c64803f005c012801f0aaa0382000d06308c2000200dc1870041003600b802b004a006c016800c803700ac01285f5005629d4012802918d2020c0ec801a805b15545f181dd030e31a200fc01f004900ae00b895680530794012c0171be100860f5800c803f0794006cdb5002e00346318def06663872006c0171bde387c0068d7d07da3872006c00d277e3882006ce1d002e29b46f7801f16920094631800d0041009600b801f169237bcba48e1c803f387400b801f1bde00940f08c62804b005c6f788ed00433854b1b80c6803f005c6f781e717bd006e0f58be280031db40004013a6e22d92003c6830d26001a005c00b055500460058010801b002c0d440098016474a003c00b0381001600591b48007002cb4840018016000c00091e3103e005c41440038016037c00191d10012001400f8b3e800b12c40058009097212dc8b291b3000a03541c7823f050e0a14138827923be3d2487f90c10e3a013c01693e90df2221c6dd929708e60882002c00b09724594001800123c60c0c19e83370662409487f91350392014c056800501ae218442f883b113e24b4b9d86cd08d60892002c00b0002478c0048357204a03541989135015a0cdc87f805306060e4411f800311ce035c38e886123be20ec09d800c8007002c0019165000e002c002800322ca00048f180131e2e04747a440138016000c0ad400d843a46ca003c1192049))) (q (ReplayFast.packedGroup 3 0x5a2009c1e70049004600886c100d90046008818900690046009801d00ba00640f2801700210066012801f03c6002a008c1e503da276463b80110005005e64480f51909004e00e8507004d003e0d08034801700bc0014009835a0a5406f400583b60172001c00b00ba2da4002802900120ccc56b8003001200a45b583330cea2b52002cb69001200cc01e8ae0800700a45b48005000600a45b5833300120344574400b807e00a2004c0290012002c5b5800f03d6034402e801302062d5a009c8ed16b605dc1ec8b690832541c9a19625029a00b4006400f80162dac0078477002623b402e8f3916d1004e30e8b5a801f) (q (ReplayFast.packedGroup 2 0x2c00080330009000e000803902a6000664380010b2e005c00e8033190a01443e6801300065034095800d18d6589400a8c768003004c0018001281a003a000c00d001e004c0018c87004a0044354812b18d6000440a801b000e0534b00971718e600dc3bf865118ed005e05d802480270094009805d0066) (ReplayFast.packedGroup 0 0x12000400e8003003100060018001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36356 : (runProg 6 (evenMask 217) (s36356,get4 s36356 0) p36356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h70 h78 h90 h93 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s36356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3183,Z7083,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4336,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1407,(R (R Z5053 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2179,(R Z5777 u126 126),Z2179,Z2179⟩⟩,⟨⟨Z173,Z3471,Z7404,Z173⟩,⟨Z1030,(R Z4642 u126 126),Z1030,Z1030⟩,⟨Z1584,(R Z5304 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2315 109),(R Z6044 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z349,Z3688,Z7537,Z349⟩,⟨(R Z1147 u70 70),(R Z4802 u93 93),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1784,Z5473,Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6760,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3989,Z7683,(R u107 Z556 107)⟩,⟨Z1238,(R (R Z4933 u56 56) u120 120),Z1238,Z1238⟩,⟨(R Z1991 u70 70),(R Z5677 u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2801,(R Z6940 u70 70),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3255,Z7133,(R u65 Z31 65)⟩,⟨Z959,(R Z4470 u93 93),Z959,Z959⟩,⟨(R u26 Z1424 26),Z5214,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2223 43),Z5810,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z191,Z3521,Z7427,Z191⟩,⟨Z1064,(R Z4702 u126 126),Z1064,Z1064⟩,⟨Z1608,Z5353,Z1608,Z1608⟩,⟨(R u45 Z2335 45),Z6334,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u16 Z367 16),Z3756,Z7586,(R u16 Z367 16)⟩,⟨Z1164,(R (R Z4845 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1850,(R Z5497 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6814,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4056,Z7710,(R Z614 u80 80)⟩,⟨(R (R Z1302 u90 90) u93 93),Z4957,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2026,(R (R (R Z5702 u56 56) u120 120) u124 124),Z2026,Z2026⟩,⟨Z2916,(R Z6963 u70 70),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,Z7200,(R u65 Z65 65)⟩,⟨Z990,(R Z4536 u93 93),Z990,Z990⟩,⟨Z1467,(R (R Z5254 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u107 Z2241 107),(R (R Z5835 u124 124) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z269 u14 14),Z3578,Z7457,(R Z269 u14 14)⟩,⟨Z1099,Z4739,Z1099,Z1099⟩,⟨(R Z1647 u64 64),Z5392,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2435,Z6520,Z2435,Z2435⟩⟩,⟨⟨Z429,Z3818,Z7623,Z429⟩,⟨Z1186,(R Z4865 u124 124),Z1186,Z1186⟩,⟨Z1881,(R (R Z5547 u56 56) u120 120),Z1881,Z1881⟩,⟨Z2664,Z6844,Z2664,Z2664⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4112 u124 124),Z7752,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u26 Z1320 26),(R Z4999 u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2060,(R (R (R Z5728 u56 56) u93 93) u120 120),Z2060,Z2060⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z6990 u70 70),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3385,Z7244,(R u65 Z127 65)⟩,⟨Z1006,(R Z4578 u124 124),Z1006,Z1006⟩,⟨Z1534,Z5279,Z1534,Z1534⟩,⟨(R u107 Z2275 107),(R (R Z5860 u124 124) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z328,Z3633,Z7502,Z328⟩,⟨Z1115,Z4779,Z1115,Z1115⟩,⟨Z1731,Z5430,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6694,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3873,Z7652,(R u78 Z498 78)⟩,⟨Z1204,(R (R Z4894 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u109 Z1930 109),(R (R Z5584 u124 124) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z6895 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4248 u126 126),Z7789,(R u16 Z785 16)⟩,⟨Z1371,(R (R Z5025 u56 56) u120 120),Z1371,Z1371⟩,⟨(R Z2098 u120 120),(R (R (R (R Z5748 u56 56) u93 93) u120 120) u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3074 u64 64),(R Z7014 u70 70),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3229,Z7098,(R u65 Z19 65)⟩,⟨(R u26 Z897 26),(R (R Z4356 u56 56) u120 120),(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1411,Z5194,Z1411,Z1411⟩,⟨Z2202,(R (R (R Z5784 u56 56) u120 120) u126 126),Z2202,Z2202⟩⟩,⟨⟨Z178,Z3489,Z7411,Z178⟩,⟨Z1034,(R (R Z4678 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1588,(R (R Z5309 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z6062 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z353,Z3710,Z7562,Z353⟩,⟨Z1151,(R Z4810 u124 124),Z1151,Z1151⟩,⟨(R u107 Z1815 107),(R Z5478 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6784,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z565,Z4012,Z7693,Z565⟩,⟨(R Z1249 u120 120),Z4938,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1995 u70 70),(R (R Z5683 u56 56) u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2810 u56 56),(R Z6944 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),Z7149,(R u1 Z36 1)⟩,⟨Z968,Z4492,Z968,Z968⟩,⟨(R u26 Z1428 26),Z5221,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2227 107),(R (R Z5814 u124 124) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3546,Z7434,(R u1 Z195 1)⟩,⟨Z1072,(R (R (R Z4712 u56 56) u120 120) u124 124),Z1072,Z1072⟩,⟨Z1618,(R Z5360 u124 124),Z1618,Z1618⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6404,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u16 Z371 16),Z3762,Z7592,(R u16 Z371 16)⟩,⟨Z1168,(R Z4849 u93 93),Z1168,Z1168⟩,⟨Z1858,(R (R Z5505 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z6820,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z618,Z4082,Z7725,Z618⟩,⟨(R u26 Z1308 26),(R Z4963 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2043,(R Z5707 u126 126),Z2043,Z2043⟩,⟨(R u113 Z2937 113),(R Z6971 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3352,Z7217,(R Z87 u70 70)⟩,⟨Z994,(R (R Z4546 u93 93) u126 126),Z994,Z994⟩,⟨Z1487,(R Z5258 u93 93),Z1487,Z1487⟩,⟨(R u43 Z2245 43),(R (R Z5843 u56 56) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R Z273 u14 14),Z3593,Z7464,(R Z273 u14 14)⟩,⟨Z1103,(R Z4748 u124 124),Z1103,Z1103⟩,⟨Z1656,Z5403,Z1656,Z1656⟩,⟨(R Z2483 u80 80),Z6537,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3833,Z7633,(R u65 Z446 65)⟩,⟨Z1190,Z4871,Z1190,Z1190⟩,⟨Z1886,(R (R Z5562 u56 56) u120 120),Z1886,Z1886⟩,⟨(R Z2677 u120 120),Z6852,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4196,Z7761,(R u16 Z732 16)⟩,⟨(R u26 Z1324 26),(R Z5004 u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2072 u56 56),(R Z5732 u93 93),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2999,(R Z6995 u70 70),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z147,Z3412,Z7255,Z147⟩,⟨Z1016,Z4592,Z1016,Z1016⟩,⟨Z1572,Z5284,Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z332,Z3653,Z7510,Z332⟩,⟨Z1126,Z4783,Z1126,Z1126⟩,⟨Z1768,Z5447,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z6719 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z512,Z3878,Z7660,Z512⟩,⟨Z1215,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1215,Z1215⟩,⟨Z1944,(R Z5657 u93 93),Z1944,Z1944⟩,⟨Z2742,(R Z6904 u70 70),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z795 16),(R Z4272 u93 93),Z7801,(R u16 Z795 16)⟩,⟨Z1384,Z5035,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5752 u93 93) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3078 u64 64),(R Z7029 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3236 u64 64),Z7109,(R u65 Z23 65)⟩,⟨(R Z930 u90 90),Z4366,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1415 26),Z5203,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2206,Z5795,Z2206,Z2206⟩⟩,⟨⟨Z182,Z3498,Z7415,Z182⟩,⟨Z1039,(R Z4688 u126 126),Z1039,Z1039⟩,⟨Z1592,(R (R Z5323 u56 56) u120 120),Z1592,Z1592⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z357,Z3716,Z7570,Z357⟩,⟨Z1155,Z4816,Z1155,Z1155⟩,⟨Z1833,(R (R Z5484 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6794,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z589,(R (R Z4034 u56 56) u120 120),Z7698,Z589⟩,⟨(R Z1253 u120 120),Z4945,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2003,(R (R Z5694 u56 56) u120 120),Z2003,Z2003⟩,⟨Z2830,(R Z6950 u70 70),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,Z7168,(R u1 Z40 1)⟩,⟨Z980,(R (R Z4500 u56 56) u120 120),Z980,Z980⟩,⟨Z1444,Z5230,Z1444,Z1444⟩,⟨(R u107 Z2232 107),(R (R Z5824 u56 56) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3563,Z7444,(R u65 Z232 65)⟩,⟨(R Z1090 u93 93),(R (R (R Z4716 u56 56) u120 120) u126 126),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1625,(R Z5367 u93 93),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6454,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z389,Z3773,Z7598,Z389⟩,⟨Z1178,(R Z4854 u93 93),Z1178,Z1178⟩,⟨Z1867,Z5527,Z1867,Z1867⟩,⟨Z2628,Z6827,Z2628,Z2628⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4098,Z7736,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1312 26),(R Z4976 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2048,(R Z5718 u93 93),Z2048,Z2048⟩,⟨(R u26 Z2950 26),(R Z6975 u70 70),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7227,(R u1 Z92 1)⟩,⟨Z998,Z4556,Z998,Z998⟩,⟨Z1491,(R (R (R Z5264 u56 56) u93 93) u120 120),Z1491,Z1491⟩,⟨(R u43 Z2249 43),(R (R Z5850 u124 124) u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z310,Z3613,Z7481,Z310⟩,⟨Z1107,Z4769,Z1107,Z1107⟩,⟨(R u128 Z1664 128),(R Z5410 u126 126),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3859,Z7639,(R u26 Z469 26)⟩,⟨Z1194,Z4876,Z1194,Z1194⟩,⟨Z1890,(R Z5575 u126 126),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6870,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z772 u80 80),Z4220,Z7772,(R Z772 u80 80)⟩,⟨(R u26 Z1329 26),(R (R (R Z5008 u56 56) u93 93) u120 120),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2080,(R (R Z5740 u93 93) u124 124),Z2080,Z2080⟩,⟨(R u107 Z3037 107),(R Z7001 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z161,Z3437,Z7270,Z161⟩,⟨Z1020,(R (R Z4608 u56 56) u120 120),Z1020,Z1020⟩,⟨Z1576,Z5291,Z1576,Z1576⟩,⟨(R u45 Z2307 45),(R (R (R (R Z5869 u56 56) u120 120) u124 124) u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z336,Z3672,Z7522,Z336⟩,⟨Z1134,Z4789,Z1134,Z1134⟩,⟨Z1774,(R Z5452 u126 126),Z1774,Z1774⟩,⟨Z2522,(R Z6727 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u43 Z531 43),Z3882,Z7668,(R u43 Z531 43)⟩,⟨(R Z1224 u56 56),(R Z4902 u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1956,(R Z5662 u93 93),Z1956,Z1956⟩,⟨Z2779,(R Z6913 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z4304 u124 124),Z7813,(R u16 (R Z799 u14 14) 16)⟩,⟨Z1391,(R Z5044 u124 124),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5757 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3121 45),Z7068,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3241 128),Z7115,(R u65 Z27 65)⟩,⟨(R Z934 u90 90),(R Z4378 u93 93),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1420,Z5207,Z1420,Z1420⟩,⟨(R u43 Z2214 43),(R Z5804 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z187,Z3505,Z7423,Z187⟩,⟨Z1044,(R (R Z4696 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1604,Z5335,Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6302,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3733,Z7578,(R u16 Z361 16)⟩,⟨Z1160,Z4839,Z1160,Z1160⟩,⟨Z1841,(R (R Z5490 u56 56) u120 120),Z1841,Z1841⟩,⟨Z2575,Z6802,Z2575,Z2575⟩⟩,⟨⟨Z605,(R Z4040 u124 124),Z7702,Z605⟩,⟨(R u26 Z1258 26),(R Z4950 u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2018,(R (R Z5698 u56 56) u120 120),Z2018,Z2018⟩,⟨(R Z2835 u120 120),(R Z6959 u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z7191,(R u1 Z44 1)⟩,⟨Z985,(R Z4520 u93 93),Z985,Z985⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5247 u93 93),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2237 107),(R Z5830 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z244 u70 70),Z3570,Z7451,(R Z244 u70 70)⟩,⟨Z1095,(R Z4728 u124 124),Z1095,Z1095⟩,⟨(R u16 Z1633 16),(R (R Z5378 u56 56) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6468,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3795,Z7608,(R (R Z403 u70 70) u80 80)⟩,⟨Z1182,(R Z4858 u93 93),Z1182,Z1182⟩,⟨Z1875,(R Z5536 u93 93),Z1875,Z1875⟩,⟨(R Z2651 u56 56),Z6837,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4106 u56 56) u120 120),Z7744,(R u78 Z716 78)⟩,⟨(R u26 Z1316 26),Z4993,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2053,(R (R Z5722 u93 93) u124 124),Z2053,Z2053⟩,⟨(R u26 Z2962 26),(R Z6982 u70 70),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3376,Z7236,(R u65 Z117 65)⟩,⟨Z1002,Z4570,Z1002,Z1002⟩,⟨(R u26 Z1524 26),Z5271,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2269 107),Z5856,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z322,Z3618,Z7492,Z322⟩,⟨Z1111,Z4774,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5415 u124 124) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z6622,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3863,Z7646,(R u78 Z486 78)⟩,⟨Z1198,(R (R Z4885 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u45 Z1905 45),Z5580,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2713 113),(R Z6886 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z776,(R (R Z4238 u56 56) u120 120),Z7780,Z776⟩,⟨Z1360,(R (R Z5017 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2088,(R (R Z5744 u93 93) u124 124),Z2088,Z2088⟩,⟨(R u107 Z3045 107),(R Z7005 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z165,Z3463,Z7400,Z165⟩,⟨Z1026,Z4628,Z1026,Z1026⟩,⟨Z1580,(R Z5300 u124 124),Z1580,Z1580⟩,⟨(R u45 Z2311 45),Z5993,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z344,Z3682,Z7529,Z344⟩,⟨Z1143,(R (R Z4795 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1779,(R (R (R Z5460 u56 56) u93 93) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z6744,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3886,Z7678,(R u107 Z547 107)⟩,⟨Z1230,Z4925,Z1230,Z1230⟩,⟨Z1972,(R Z5670 u126 126),Z1972,Z1972⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6934 u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4324,Z7828,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1398,(R Z5048 u124 124),Z1398,Z1398⟩,⟨Z2175,(R (R Z5770 u56 56) u120 120),Z2175,Z2175⟩,⟨(R Z3179 u64 64),Z7076,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3184 u64 64),Z7085,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4348,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1408,(R (R Z5054 u124 124) u126 126),Z1408,Z1408⟩,⟨Z2196,(R (R Z5779 u56 56) u120 120),Z2196,Z2196⟩⟩,⟨⟨Z174,Z3472,Z7405,Z174⟩,⟨Z1031,(R Z4644 u126 126),Z1031,Z1031⟩,⟨Z1585,(R Z5305 u126 126),Z1585,Z1585⟩,⟨(R u109 Z2316 109),(R Z6052 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z350,Z3690,Z7544,Z350⟩,⟨Z1148,Z4804,Z1148,Z1148⟩,⟨(R u43 Z1789 43),Z5474,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6762,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3990,Z7685,(R u107 Z557 107)⟩,⟨Z1239,(R Z4934 u124 124),Z1239,Z1239⟩,⟨(R Z1992 u70 70),(R Z5678 u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2804,(R Z6941 u70 70),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,Z7135,(R u65 Z32 65)⟩,⟨Z960,Z4474,Z960,Z960⟩,⟨(R u26 Z1425 26),Z5215,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2224 43),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z192,Z3524,Z7429,Z192⟩,⟨Z1065,(R Z4703 u126 126),Z1065,Z1065⟩,⟨Z1615,Z5355,Z1615,Z1615⟩,⟨(R u45 Z2337 45),Z6336,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u16 Z368 16),Z3758,Z7588,(R u16 Z368 16)⟩,⟨Z1165,(R Z4846 u124 124),Z1165,Z1165⟩,⟨Z1851,(R (R Z5499 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2603 113),Z6816,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z615,Z4062,Z7716,Z615⟩,⟨(R Z1304 u90 90),Z4958,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2029,(R (R (R Z5703 u56 56) u120 120) u126 126),Z2029,Z2029⟩,⟨(R u113 Z2921 113),(R Z6966 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,Z7213,(R u65 Z69 65)⟩,⟨Z991,(R (R (R Z4538 u56 56) u93 93) u120 120),Z991,Z991⟩,⟨Z1468,(R Z5255 u124 124),Z1468,Z1468⟩,⟨Z2242,(R Z5837 u126 126),Z2242,Z2242⟩⟩,⟨⟨Z270,Z3579,Z7459,Z270⟩,⟨Z1100,(R Z4740 u93 93),Z1100,Z1100⟩,⟨Z1652,(R (R Z5393 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2456 u64 64),Z6526,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,Z7625,(R u65 Z434 65)⟩,⟨Z1187,(R Z4866 u126 126),Z1187,Z1187⟩,⟨Z1882,(R (R Z5555 u56 56) u120 120),Z1882,Z1882⟩,⟨Z2670,Z6846,Z2670,Z2670⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4116 u126 126),Z7754,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u26 Z1321 26),(R Z5000 u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2062,(R (R Z5729 u93 93) u124 124),Z2062,Z2062⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z6992 u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3386,Z7246,(R u65 Z128 65)⟩,⟨Z1007,(R Z4580 u124 124),Z1007,Z1007⟩,⟨(R u26 Z1537 26),Z5280,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u107 Z2277 107),(R Z5861 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z329,Z3635,Z7503,Z329⟩,⟨Z1122,(R (R Z4780 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1742,(R Z5443 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R Z6713 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z500,Z3874,Z7655,Z500⟩,⟨Z1206,(R Z4895 u124 124),Z1206,Z1206⟩,⟨(R u109 Z1931 109),(R Z5653 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z6897 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z786 16),Z4250,Z7791,(R u16 Z786 16)⟩,⟨Z1381,Z5028,Z1381,Z1381⟩,⟨(R Z2099 u120 120),(R (R (R Z5749 u56 56) u93 93) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z3075 u64 64),(R Z7018 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),Z7105,(R u65 Z20 65)⟩,⟨Z906,(R Z4358 u124 124),Z906,Z906⟩,⟨Z1412,Z5196,Z1412,Z1412⟩,⟨Z2203,(R (R Z5785 u56 56) u120 120),Z2203,Z2203⟩⟩,⟨⟨Z179,Z3491,Z7412,Z179⟩,⟨Z1036,(R (R Z4680 u56 56) u120 120),Z1036,Z1036⟩,⟨Z1589,(R (R Z5310 u124 124) u126 126),Z1589,Z1589⟩,⟨(R u109 Z2323 109),(R Z6064 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z354,Z3712,Z7567,Z354⟩,⟨Z1152,Z4812,Z1152,Z1152⟩,⟨(R u107 Z1818 107),Z5480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6788,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4016,Z7694,(R u16 Z576 16)⟩,⟨(R Z1250 u120 120),Z4940,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1996,(R Z5685 u126 126),Z1996,Z1996⟩,⟨Z2813,(R Z6946 u70 70),Z2813,Z2813⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R (R Z3313 u124 124) u126 126) 128),Z7150,(R u1 Z37 1)⟩,⟨Z970,Z4494,Z970,Z970⟩,⟨(R u26 Z1429 26),Z5223,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2228 107),(R Z5816 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3547,Z7435,(R u1 Z200 1)⟩,⟨Z1078,(R (R (R Z4713 u56 56) u120 120) u126 126),Z1078,Z1078⟩,⟨(R Z1619 u93 93),Z5362,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 Z2360 109),Z6442,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u16 Z373 16),Z3763,Z7593,(R u16 Z373 16)⟩,⟨Z1175,(R Z4850 u93 93),Z1175,Z1175⟩,⟨Z1862,(R Z5507 u124 124),Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6821,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4084,Z7728,(R u45 Z634 45)⟩,⟨(R u26 Z1309 26),Z4965,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2044,(R Z5711 u93 93),Z2044,Z2044⟩,⟨Z2942,(R Z6972 u70 70),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z7220,Z88⟩,⟨Z995,(R (R Z4548 u93 93) u126 126),Z995,Z995⟩,⟨Z1488,(R Z5260 u93 93),Z1488,Z1488⟩,⟨(R u43 Z2246 43),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z300,Z3595,Z7466,Z300⟩,⟨Z1104,(R Z4749 u126 126),Z1104,Z1104⟩,⟨(R u128 Z1658 128),(R (R Z5404 u56 56) u120 120),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2490 49),Z6553,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3835,Z7634,(R u65 Z449 65)⟩,⟨Z1191,(R (R Z4872 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1887,(R (R Z5568 u56 56) u120 120),Z1887,Z1887⟩,⟨(R (R Z2679 u120 120) u124 124),Z6854,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z750,(R Z4212 u93 93),Z7764,Z750⟩,⟨(R u26 Z1325 26),(R Z5005 u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2076,(R (R (R Z5734 u56 56) u93 93) u120 120),Z2076,Z2076⟩,⟨(R u43 Z3005 43),(R Z6996 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z158,Z3432,Z7257,Z158⟩,⟨Z1017,Z4596,Z1017,Z1017⟩,⟨Z1573,(R (R Z5288 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2300 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z333,Z3654,Z7512,Z333⟩,⟨Z1128,Z4785,Z1128,Z1128⟩,⟨Z1769,Z5449,Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R Z6721 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3879,Z7662,(R u43 Z519 43)⟩,⟨Z1218,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1218,Z1218⟩,⟨Z1949,(R Z5658 u93 93),Z1949,Z1949⟩,⟨Z2751,(R Z6905 u70 70),Z2751,Z2751⟩⟩,⟨⟨(R u16 Z796 16),Z4284,Z7803,(R u16 Z796 16)⟩,⟨Z1385,(R (R Z5038 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5754,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3105,(R Z7032 u70 70),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z7110,(R u65 Z24 65)⟩,⟨(R Z931 u90 90),Z4368,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u26 Z1416 26),(R (R Z5204 u56 56) u120 120),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2211 43),(R (R Z5798 u56 56) u120 120),(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z184,Z3500,Z7418,Z184⟩,⟨Z1040,Z4690,Z1040,Z1040⟩,⟨Z1593,Z5328,Z1593,Z1593⟩,⟨(R u109 Z2327 109),Z6132,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3718,Z7573,(R u16 Z358 16)⟩,⟨Z1157,(R (R Z4822 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1837,(R Z5485 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6796,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z593,(R (R Z4035 u56 56) u120 120),Z7699,Z593⟩,⟨Z1254,Z4947,Z1254,Z1254⟩,⟨Z2006,(R Z5695 u124 124),Z2006,Z2006⟩,⟨Z2831,(R Z6954 u70 70),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,Z7170,(R u1 Z41 1)⟩,⟨Z982,(R Z4502 u124 124),Z982,Z982⟩,⟨Z1445,(R (R Z5231 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u107 Z2233 107),(R Z5825 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3564,Z7445,(R u65 Z233 65)⟩,⟨Z1091,(R (R Z4718 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u16 Z1628 16),(R Z5368 u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6456,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z398,Z3774,Z7600,Z398⟩,⟨Z1179,(R (R (R Z4855 u56 56) u93 93) u120 120),Z1179,Z1179⟩,⟨Z1869,(R (R Z5528 u56 56) u120 120),Z1869,Z1869⟩,⟨Z2636,Z6829,Z2636,Z2636⟩⟩,⟨⟨(R u109 Z657 109),Z4100,Z7737,(R u109 Z657 109)⟩,⟨(R u26 Z1313 26),(R Z4977 u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2049,(R Z5719 u93 93),Z2049,Z2049⟩,⟨Z2958,(R Z6977 u70 70),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7228,(R u1 Z100 1)⟩,⟨Z999,Z4558,Z999,Z999⟩,⟨Z1519,(R (R Z5265 u93 93) u124 124),Z1519,Z1519⟩,⟨(R u43 Z2250 43),(R (R Z5853 u56 56) u120 120),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z314,Z3614,Z7484,Z314⟩,⟨Z1108,Z4770,Z1108,Z1108⟩,⟨(R u128 Z1666 128),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2507 113),Z6569,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z474,Z3860,Z7641,Z474⟩,⟨Z1195,(R (R Z4879 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u45 Z1892 45),(R (R Z5577 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6876,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z773 u80 80),Z4224,Z7774,(R Z773 u80 80)⟩,⟨(R u26 Z1330 26),(R (R Z5009 u93 93) u124 124),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2082,(R (R Z5741 u93 93) u126 126),Z2082,Z2082⟩,⟨(R u107 Z3041 107),(R Z7002 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z162,Z3439,Z7288,Z162⟩,⟨Z1021,(R Z4612 u124 124),Z1021,Z1021⟩,⟨Z1577,(R (R Z5294 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u45 Z2308 45),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z340,Z3675,Z7523,Z340⟩,⟨Z1136,Z4791,Z1136,Z1136⟩,⟨Z1775,Z5453,Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R Z6729 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3883,Z7669,(R u43 Z532 43)⟩,⟨(R Z1226 u56 56),(R Z4903 u126 126),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1962,Z5666,Z1962,Z1962⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6915 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R Z4308 u126 126),Z7815,(R u16 (R Z801 u14 14) 16)⟩,⟨Z1394,(R Z5045 u126 126),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5758 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3143 109),Z7070,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3242 128),Z7116,(R u65 Z28 65)⟩,⟨Z941,(R Z4379 u93 93),Z941,Z941⟩,⟨Z1421,Z5210,Z1421,Z1421⟩,⟨(R u43 Z2216 43),(R (R Z5807 u56 56) u120 120),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z188,Z3506,Z7424,Z188⟩,⟨Z1045,(R Z4698 u124 124),Z1045,Z1045⟩,⟨Z1605,(R (R Z5336 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u45 Z2331 45),Z6304,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u16 Z364 16),Z3735,Z7579,(R u16 Z364 16)⟩,⟨Z1161,Z4840,Z1161,Z1161⟩,⟨Z1843,Z5493,Z1843,Z1843⟩,⟨(R u49 Z2576 49),Z6806,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z607,(R Z4044 u126 126),Z7703,Z607⟩,⟨(R u26 Z1260 26),Z4952,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2021,(R Z5699 u124 124),Z2021,Z2021⟩,⟨(R Z2836 u120 120),(R Z6960 u70 70),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,Z7192,(R u1 Z45 1)⟩,⟨Z986,(R Z4524 u93 93),Z986,Z986⟩,⟨(R (R Z1462 u90 90) u124 124),Z5248,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z251,Z3572,Z7453,Z251⟩,⟨Z1096,Z4734,Z1096,Z1096⟩,⟨(R u16 Z1637 16),(R Z5379 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6474,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3799,Z7610,(R (R Z405 u70 70) u80 80)⟩,⟨Z1183,Z4860,Z1183,Z1183⟩,⟨Z1876,(R Z5537 u93 93),Z1876,Z1876⟩,⟨Z2652,Z6839,Z2652,Z2652⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4107 u56 56) u120 120),Z7746,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1317 26),Z4996,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,(R (R Z5723 u93 93) u126 126),Z2054,Z2054⟩,⟨(R u26 Z2965 26),(R Z6983 u70 70),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3378,Z7238,(R u65 Z118 65)⟩,⟨Z1003,Z4572,Z1003,Z1003⟩,⟨(R u26 Z1526 26),(R (R Z5273 u56 56) u120 120),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2270 107),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z323,Z3619,Z7493,Z323⟩,⟨Z1112,Z4775,Z1112,Z1112⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5419,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6646,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z489,Z3864,Z7647,Z489⟩,⟨Z1199,(R (R Z4890 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u109 Z1918 109),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z6888 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4240 u56 56) u120 120),Z7782,(R u16 Z782 16)⟩,⟨Z1361,(R Z5018 u124 124),Z1361,Z1361⟩,⟨Z2090,(R (R Z5745 u93 93) u126 126),Z2090,Z2090⟩,⟨(R Z3047 u124 124),(R Z7007 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z166,Z3464,Z7401,Z166⟩,⟨Z1027,Z4632,Z1027,Z1027⟩,⟨Z1581,(R Z5301 u126 126),Z1581,Z1581⟩,⟨(R u45 Z2312 45),Z6013,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z346,Z3683,Z7531,Z346⟩,⟨(R Z1144 u70 70),(R Z4797 u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1780,(R (R Z5461 u93 93) u124 124),Z1780,Z1780⟩,⟨(R u49 Z2528 49),Z6746,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3976,Z7679,(R u107 Z548 107)⟩,⟨Z1232,(R Z4926 u93 93),Z1232,Z1232⟩,⟨Z1980,Z5672,Z1980,Z1980⟩,⟨(R Z2785 u126 126),(R Z6935 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4326 u93 93),Z7833,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1399,(R Z5049 u126 126),Z1399,Z1399⟩,⟨Z2176,(R Z5771 u124 124),Z2176,Z2176⟩,⟨(R Z3180 u64 64),Z7077,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3211,Z7095,(R u1 Z8 1)⟩,⟨Z883,Z4350,Z883,Z883⟩,⟨Z1409,(R Z5055 u124 124),Z1409,Z1409⟩,⟨Z2197,(R Z5780 u124 124),Z2197,Z2197⟩⟩,⟨⟨Z175,Z3473,Z7406,Z175⟩,⟨Z1032,(R (R Z4658 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1586,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1586,Z1586⟩,⟨(R u109 Z2317 109),(R Z6054 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z351,Z3707,Z7553,Z351⟩,⟨Z1149,Z4805,Z1149,Z1149⟩,⟨(R u43 Z1792 43),Z5476,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),Z6779,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3991,Z7688,(R u107 Z558 107)⟩,⟨Z1241,(R Z4935 u126 126),Z1241,Z1241⟩,⟨(R Z1993 u70 70),Z5681,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2807,(R Z6942 u70 70),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3300 128),Z7141,(R u65 Z34 65)⟩,⟨Z962,Z4476,Z962,Z962⟩,⟨(R u26 Z1426 26),(R (R Z5218 u56 56) u120 120),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2225 43),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z193,Z3525,Z7430,Z193⟩,⟨Z1068,(R Z4704 u126 126),Z1068,Z1068⟩,⟨Z1616,Z5356,Z1616,Z1616⟩,⟨(R u109 Z2356 109),Z6342,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z369,Z3759,Z7589,Z369⟩,⟨Z1166,(R Z4847 u126 126),Z1166,Z1166⟩,⟨Z1853,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6818,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4064,Z7718,(R Z616 u80 80)⟩,⟨(R (R Z1305 u90 90) u93 93),Z4959,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2032,(R (R Z5704 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u113 Z2924 113),(R Z6967 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,Z7215,(R u65 Z70 65)⟩,⟨Z992,(R (R (R Z4540 u56 56) u93 93) u120 120),Z992,Z992⟩,⟨Z1471,(R Z5256 u126 126),Z1471,Z1471⟩,⟨(R u43 Z2243 43),(R (R Z5839 u56 56) u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R Z271 u14 14),Z3589,Z7461,(R Z271 u14 14)⟩,⟨Z1101,Z4741,Z1101,Z1101⟩,⟨Z1653,(R (R Z5399 u56 56) u120 120),Z1653,Z1653⟩,⟨(R u128 Z2475 128),Z6527,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z437 65),Z3825,Z7628,(R u65 Z437 65)⟩,⟨Z1188,Z4867,Z1188,Z1188⟩,⟨Z1884,(R Z5556 u124 124),Z1884,Z1884⟩,⟨(R (R Z2675 u120 120) u124 124),Z6848,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z724,Z4192,Z7759,Z724⟩,⟨(R u26 Z1322 26),Z5001,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2064,(R (R Z5730 u93 93) u126 126),Z2064,Z2064⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6993 u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,Z7248,(R u65 Z130 65)⟩,⟨Z1008,(R Z4582 u126 126),Z1008,Z1008⟩,⟨(R u78 Z1559 78),(R (R Z5281 u56 56) u120 120),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R Z2294 u124 124),(R Z5862 u126 126),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z330,Z3641,Z7507,Z330⟩,⟨Z1123,(R Z4781 u124 124),Z1123,Z1123⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z6714 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3875,Z7656,(R u78 Z503 78)⟩,⟨Z1207,(R Z4896 u126 126),Z1207,Z1207⟩,⟨Z1939,(R Z5654 u93 93),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z6899 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z787 16),Z4268,Z7792,(R u16 Z787 16)⟩,⟨Z1382,(R (R Z5032 u56 56) u120 120),Z1382,Z1382⟩,⟨(R Z2100 u120 120),(R (R (R Z5750 u93 93) u124 124) u126 126),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3076,(R Z7023 u70 70),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3234 u64 64),Z7107,(R u65 Z21 65)⟩,⟨Z921,(R Z4360 u124 124),Z921,Z921⟩,⟨Z1413,(R Z5197 u93 93),Z1413,Z1413⟩,⟨Z2204,(R (R Z5786 u124 124) u126 126),Z2204,Z2204⟩⟩,⟨⟨Z180,Z3495,Z7413,Z180⟩,⟨Z1037,(R Z4682 u124 124),Z1037,Z1037⟩,⟨Z1590,(R Z5311 u124 124),Z1590,Z1590⟩,⟨(R u109 Z2324 109),(R Z6094 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3713,Z7568,(R u16 Z355 16)⟩,⟨Z1153,Z4814,Z1153,Z1153⟩,⟨(R u107 Z1819 107),Z5481,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z6791,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4020,Z7695,(R u16 Z577 16)⟩,⟨(R Z1251 u120 120),(R Z4941 u93 93),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1997,(R (R Z5689 u56 56) u120 120),Z1997,Z1997⟩,⟨Z2827,(R Z6947 u70 70),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R (R Z3314 u120 120) u126 126) 128),Z7159,(R u1 Z38 1)⟩,⟨Z971,Z4496,Z971,Z971⟩,⟨Z1432,(R Z5224 u93 93),Z1432,Z1432⟩,⟨(R u107 Z2229 107),(R (R Z5819 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3550,Z7440,(R u1 Z206 1)⟩,⟨Z1084,(R (R (R Z4714 u56 56) u120 120) u126 126),Z1084,Z1084⟩,⟨(R Z1620 u93 93),(R Z5364 u93 93),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6450,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z385,Z3765,Z7595,Z385⟩,⟨Z1176,(R Z4851 u93 93),Z1176,Z1176⟩,⟨Z1863,(R Z5521 u93 93),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6824,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4088,Z7733,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1310 26),Z4970,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2046,(R (R (R Z5713 u56 56) u93 93) u120 120),Z2046,Z2046⟩,⟨Z2946,(R Z6973 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3355,Z7223,(R u1 Z89 1)⟩,⟨Z996,(R Z4550 u93 93),Z996,Z996⟩,⟨Z1489,(R Z5262 u93 93),Z1489,Z1489⟩,⟨(R u43 Z2247 43),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z308,Z3596,Z7475,Z308⟩,⟨Z1105,Z4750,Z1105,Z1105⟩,⟨(R u128 Z1660 128),(R Z5405 u124 124),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2495 49),Z6554,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z459,Z3854,Z7635,Z459⟩,⟨Z1192,(R Z4873 u124 124),Z1192,Z1192⟩,⟨Z1888,(R (R Z5573 u56 56) u120 120),Z1888,Z1888⟩,⟨(R (R Z2680 u120 120) u124 124),Z6859,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z764,Z4214,Z7766,Z764⟩,⟨(R u26 Z1326 26),(R Z5006 u93 93),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2077,(R Z5738 u93 93),Z2077,Z2077⟩,⟨(R u43 Z3009 43),(R Z6997 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z159,Z3433,Z7261,Z159⟩,⟨Z1018,Z4602,Z1018,Z1018⟩,⟨Z1574,(R Z5289 u124 124),Z1574,Z1574⟩,⟨(R u45 Z2301 45),(R (R Z5866 u124 124) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z334,Z3656,Z7513,Z334⟩,⟨Z1130,Z4787,Z1130,Z1130⟩,⟨Z1771,(R (R Z5450 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2520 113),(R Z6722 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3880,Z7663,(R u43 Z522 43)⟩,⟨Z1222,(R (R Z4900 u56 56) u120 120),Z1222,Z1222⟩,⟨Z1950,(R (R (R Z5659 u56 56) u93 93) u120 120),Z1950,Z1950⟩,⟨Z2754,(R Z6906 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4298 u56 56) u120 120),Z7806,(R u16 Z797 16)⟩,⟨Z1387,Z5042,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5755,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7034 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3238 128),Z7112,(R u65 Z25 65)⟩,⟨Z932,Z4374,Z932,Z932⟩,⟨(R u26 Z1417 26),(R Z5205 u124 124),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2212 43),Z5802,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z185,Z3501,Z7419,Z185⟩,⟨Z1041,Z4692,Z1041,Z1041⟩,⟨Z1594,(R Z5329 u93 93),Z1594,Z1594⟩,⟨(R u109 Z2328 109),Z6162,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z359,Z3719,Z7574,Z359⟩,⟨Z1158,(R Z4824 u126 126),Z1158,Z1158⟩,⟨Z1838,Z5487,Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z594,(R (R Z4036 u56 56) u120 120),Z7700,Z594⟩,⟨(R u26 Z1255 26),(R (R Z4948 u56 56) u120 120),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2012,(R Z5696 u126 126),Z2012,Z2012⟩,⟨Z2833,(R Z6955 u70 70),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,Z7189,(R u1 Z42 1)⟩,⟨Z983,(R Z4514 u93 93),Z983,Z983⟩,⟨Z1447,(R Z5232 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2234 107),(R Z5826 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3566,Z7448,(R u65 Z237 65)⟩,⟨(R Z1093 u93 93),(R (R Z4720 u56 56) u120 120),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1630,(R (R (R Z5369 u56 56) u93 93) u120 120),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6458,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3793,Z7601,(R (R Z400 u70 70) u80 80)⟩,⟨Z1180,(R (R Z4856 u93 93) u124 124),Z1180,Z1180⟩,⟨Z1870,(R Z5529 u124 124),Z1870,Z1870⟩,⟨Z2648,Z6830,Z2648,Z2648⟩⟩,⟨⟨(R u109 Z659 109),Z4104,Z7739,(R u109 Z659 109)⟩,⟨(R u26 Z1314 26),(R Z4991 u93 93),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2050,(R Z5720 u93 93),Z2050,Z2050⟩,⟨(R u26 Z2959 26),(R Z6978 u70 70),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,Z7233,(R u65 Z115 65)⟩,⟨Z1000,Z4560,Z1000,Z1000⟩,⟨(R u26 Z1520 26),(R (R Z5266 u93 93) u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2251 43),(R Z5854 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z320,Z3615,Z7490,Z320⟩,⟨Z1109,Z4772,Z1109,Z1109⟩,⟨(R u128 Z1669 128),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2508 113),Z6586,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3861,Z7643,(R u26 Z475 26)⟩,⟨Z1196,(R Z4880 u124 124),Z1196,Z1196⟩,⟨(R u45 Z1898 45),(R Z5578 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2708 113),Z6878,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4234,Z7777,(R Z774 u80 80)⟩,⟨(R u26 Z1331 26),(R (R Z5010 u93 93) u126 126),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2084,(R Z5742 u93 93),Z2084,Z2084⟩,⟨(R u107 Z3042 107),(R Z7003 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z163,Z3460,Z7398,Z163⟩,⟨Z1022,Z4618,Z1022,Z1022⟩,⟨Z1578,Z5298,Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z341,Z3677,Z7526,Z341⟩,⟨Z1139,Z4792,Z1139,Z1139⟩,⟨Z1777,(R Z5455 u93 93),Z1777,Z1777⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3884,Z7671,(R u107 Z542 107)⟩,⟨Z1228,Z4921,Z1228,Z1228⟩,⟨Z1964,(R (R Z5668 u56 56) u120 120),Z1964,Z1964⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6932 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,Z7819,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1395,Z5046,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5762,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3145 109),Z7073,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z3244 128),Z7119,(R u65 Z29 65)⟩,⟨Z957,(R (R Z4406 u56 56) u120 120),Z957,Z957⟩,⟨Z1422,(R Z5211 u93 93),Z1422,Z1422⟩,⟨(R u43 Z2217 43),(R Z5808 u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z189,Z3517,Z7425,Z189⟩,⟨Z1046,(R Z4700 u124 124),Z1046,Z1046⟩,⟨Z1606,Z5339,Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6306,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z365,Z3737,Z7580,Z365⟩,⟨Z1162,Z4841,Z1162,Z1162⟩,⟨Z1847,(R (R Z5495 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6808,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z612 u80 80),Z4048,Z7705,(R Z612 u80 80)⟩,⟨Z1296,Z4954,Z1296,Z1296⟩,⟨Z2022,(R Z5700 u126 126),Z2022,Z2022⟩,⟨(R Z2837 u120 120),(R Z6961 u70 70),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,Z7193,(R u65 Z63 65)⟩,⟨Z988,(R Z4532 u93 93),Z988,Z988⟩,⟨(R (R Z1463 u90 90) u124 124),Z5252,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2239 107),(R (R (R Z5833 u56 56) u120 120) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z263,Z3574,Z7455,Z263⟩,⟨Z1097,Z4735,Z1097,Z1097⟩,⟨(R u16 Z1639 16),Z5382,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6478,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z406,Z3800,Z7616,Z406⟩,⟨Z1184,Z4863,Z1184,Z1184⟩,⟨Z1879,(R (R (R Z5538 u56 56) u93 93) u120 120),Z1879,Z1879⟩,⟨(R Z2653 u56 56),Z6840,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4108 u56 56) u120 120),Z7749,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1318 26),Z4997,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2056,(R Z5726 u93 93),Z2056,Z2056⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6986 u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,Z7239,(R u65 Z125 65)⟩,⟨Z1004,(R (R Z4574 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1528,(R Z5274 u124 124),Z1528,Z1528⟩,⟨(R u107 Z2272 107),(R (R (R Z5858 u56 56) u120 120) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z324,Z3620,Z7497,Z324⟩,⟨Z1113,Z4776,Z1113,Z1113⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5420 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3866,Z7648,(R u78 Z492 78)⟩,⟨Z1201,(R Z4891 u124 124),Z1201,Z1201⟩,⟨(R u109 Z1924 109),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R Z6889 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4244 u124 124),Z7783,(R u16 Z783 16)⟩,⟨Z1362,Z5023,Z1362,Z1362⟩,⟨Z2093,(R Z5746 u93 93),Z2093,Z2093⟩,⟨Z3067,(R Z7010 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z167,Z3465,Z7402,Z167⟩,⟨Z1028,(R (R Z4636 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1582,Z5302,Z1582,Z1582⟩,⟨(R u109 Z2313 109),Z6015,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z347,Z3684,Z7534,Z347⟩,⟨(R Z1145 u70 70),Z4798,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1781,(R Z5463 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2529 49),Z6751,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3982,Z7680,(R u107 Z551 107)⟩,⟨Z1233,Z4931,Z1233,Z1233⟩,⟨Z1981,Z5675,Z1981,Z1981⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6936 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4328 u93 93),Z7837,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1403,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1403,Z1403⟩,⟨Z2177,(R (R Z5775 u56 56) u120 120),Z2177,Z2177⟩,⟨(R Z3181 u64 64),Z7078,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3226,Z7097,(R u1 Z18 1)⟩,⟨(R u26 Z894 26),(R (R Z4354 u56 56) u120 120),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1410,(R Z5056 u126 126),Z1410,Z1410⟩,⟨Z2201,(R (R (R Z5783 u56 56) u120 120) u124 124),Z2201,Z2201⟩⟩,⟨⟨Z176,Z3488,Z7407,Z176⟩,⟨Z1033,(R (R Z4660 u56 56) u120 120),Z1033,Z1033⟩,⟨Z1587,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1587,Z1587⟩,⟨(R u109 Z2321 109),(R Z6058 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z352,Z3708,Z7559,Z352⟩,⟨Z1150,(R (R Z4809 u56 56) u120 120),Z1150,Z1150⟩,⟨(R u43 Z1793 43),(R (R Z5477 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z559,Z4010,Z7689,Z559⟩,⟨Z1244,Z4936,Z1244,Z1244⟩,⟨(R Z1994 u70 70),Z5682,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2809 u56 56),(R Z6943 u70 70),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z7143,Z35⟩,⟨Z967,Z4482,Z967,Z967⟩,⟨(R u26 Z1427 26),(R Z5219 u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2226 107),(R (R Z5813 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z194,Z3545,Z7432,Z194⟩,⟨Z1071,(R (R (R Z4710 u56 56) u120 120) u124 124),Z1071,Z1071⟩,⟨Z1617,Z5358,Z1617,Z1617⟩,⟨(R u109 Z2357 109),Z6354,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u16 Z370 16),Z3760,Z7590,(R u16 Z370 16)⟩,⟨Z1167,Z4848,Z1167,Z1167⟩,⟨Z1856,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6819,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4076,Z7719,(R Z617 u80 80)⟩,⟨(R Z1306 u93 93),(R (R Z4962 u56 56) u120 120),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2035,(R (R Z5705 u124 124) u126 126),Z2035,Z2035⟩,⟨(R u113 Z2928 113),(R Z6969 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,Z7216,(R u65 Z71 65)⟩,⟨Z993,(R (R Z4544 u93 93) u124 124),Z993,Z993⟩,⟨Z1477,Z5257,Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R Z5840 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z272 u14 14),Z3591,Z7463,(R Z272 u14 14)⟩,⟨Z1102,(R (R Z4747 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u128 Z1655 128),Z5402,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u128 Z2478 128),Z6533,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,Z7630,(R u65 Z440 65)⟩,⟨Z1189,Z4868,Z1189,Z1189⟩,⟨Z1885,Z5559,Z1885,Z1885⟩,⟨(R (R Z2676 u120 120) u124 124),Z6851,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z730 16),Z4194,Z7760,(R u16 Z730 16)⟩,⟨(R u26 Z1323 26),(R Z5003 u93 93),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2067,(R Z5731 u93 93),Z2067,Z2067⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z6994 u70 70),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3403,Z7253,Z141⟩,⟨Z1009,Z4586,Z1009,Z1009⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5282 u124 124),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u45 Z2297 45),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z331,Z3652,Z7508,Z331⟩,⟨Z1125,(R Z4782 u126 126),Z1125,Z1125⟩,⟨Z1755,Z5446,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6718 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3876,Z7658,(R Z509 u90 90)⟩,⟨Z1209,Z4897,Z1209,Z1209⟩,⟨Z1943,(R Z5655 u93 93),Z1943,Z1943⟩,⟨Z2734,(R Z6902 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z794 16),(R Z4270 u93 93),Z7799,(R u16 Z794 16)⟩,⟨Z1383,(R Z5034 u126 126),Z1383,Z1383⟩,⟨(R Z2101 u120 120),(R (R Z5751 u93 93) u124 124),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z3077 u64 64),(R Z7027 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3235 u64 64),Z7108,(R u65 Z22 65)⟩,⟨Z922,(R Z4364 u126 126),Z922,Z922⟩,⟨(R u26 Z1414 26),Z5202,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2205,(R (R Z5792 u56 56) u120 120),Z2205,Z2205⟩⟩,⟨⟨Z181,Z3496,Z7414,Z181⟩,⟨Z1038,(R Z4684 u124 124),Z1038,Z1038⟩,⟨Z1591,(R Z5312 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z6122,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z356,Z3715,Z7569,Z356⟩,⟨Z1154,(R Z4815 u93 93),Z1154,Z1154⟩,⟨(R u107 Z1828 107),Z5483,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6793,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4032,Z7697,(R u16 Z582 16)⟩,⟨(R Z1252 u120 120),Z4942,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2000,Z5693,Z2000,Z2000⟩,⟨Z2828,(R Z6949 u70 70),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),Z7165,(R u1 Z39 1)⟩,⟨Z979,(R (R Z4498 u56 56) u120 120),Z979,Z979⟩,⟨Z1433,Z5225,Z1433,Z1433⟩,⟨(R u107 Z2230 107),Z5823,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3551,Z7442,(R u65 Z231 65)⟩,⟨(R Z1089 u93 93),(R (R (R Z4715 u56 56) u120 120) u126 126),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R Z1624 u93 93),(R Z5365 u93 93),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6452,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z386,Z3769,Z7597,Z386⟩,⟨Z1177,(R Z4853 u93 93),Z1177,Z1177⟩,⟨Z1864,Z5522,Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6825,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4092,Z7734,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1311 26),(R (R Z4975 u56 56) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2047,(R Z5717 u93 93),Z2047,Z2047⟩,⟨Z2949,(R Z6974 u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,Z7225,(R u1 Z91 1)⟩,⟨Z997,(R Z4552 u93 93),Z997,Z997⟩,⟨Z1490,(R Z5263 u93 93),Z1490,Z1490⟩,⟨(R u43 Z2248 43),(R (R Z5849 u56 56) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z309,Z3610,Z7479,Z309⟩,⟨Z1106,Z4768,Z1106,Z1106⟩,⟨Z1662,(R (R Z5408 u56 56) u120 120),Z1662,Z1662⟩,⟨(R u49 Z2505 49),Z6556,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z463,Z3858,Z7637,Z463⟩,⟨Z1193,Z4875,Z1193,Z1193⟩,⟨Z1889,(R Z5574 u124 124),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z6865,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z767,Z4216,Z7769,Z767⟩,⟨(R u26 Z1327 26),(R Z5007 u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2079,(R (R (R Z5739 u56 56) u93 93) u120 120),Z2079,Z2079⟩,⟨(R u43 Z3018 43),(R Z6999 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z160,Z3436,Z7263,Z160⟩,⟨Z1019,(R (R Z4606 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1575,(R Z5290 u126 126),Z1575,Z1575⟩,⟨(R u45 Z2306 45),(R Z5868 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z335,Z3671,Z7514,Z335⟩,⟨Z1132,(R Z4788 u93 93),Z1132,Z1132⟩,⟨Z1772,(R Z5451 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R Z6723 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3881,Z7665,(R u43 Z528 43)⟩,⟨(R Z1223 u56 56),(R (R Z4901 u124 124) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1955,(R (R Z5661 u93 93) u126 126),Z1955,Z1955⟩,⟨(R Z2757 u56 56),(R Z6907 u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4300 u56 56) u120 120),Z7810,(R u16 (R Z798 u14 14) 16)⟩,⟨Z1388,(R (R Z5043 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5756,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3115 45),Z7041,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3239 128),Z7114,(R u65 Z26 65)⟩,⟨(R Z933 u90 90),Z4376,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1419,(R Z5206 u126 126),Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R (R Z5803 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z186,Z3503,Z7421,Z186⟩,⟨Z1042,(R (R Z4694 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1603,Z5330,Z1603,Z1603⟩,⟨Z2329,Z6300,Z2329,Z2329⟩⟩,⟨⟨Z360,Z3722,Z7576,Z360⟩,⟨Z1159,(R Z4838 u93 93),Z1159,Z1159⟩,⟨Z1840,Z5489,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z599,(R Z4038 u124 124),Z7701,Z599⟩,⟨(R u26 Z1257 26),(R Z4949 u124 124),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2017,Z5697,Z2017,Z2017⟩,⟨(R Z2834 u120 120),(R Z6957 u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,Z7190,(R u1 Z43 1)⟩,⟨Z984,(R Z4518 u93 93),Z984,Z984⟩,⟨Z1456,(R Z5233 u126 126),Z1456,Z1456⟩,⟨(R u107 Z2235 107),(R (R Z5828 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3569,Z7449,(R u65 Z239 65)⟩,⟨(R Z1094 u93 93),(R (R Z4724 u124 124) u126 126),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R u16 Z1631 16),(R Z5372 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6466,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3794,Z7603,(R (R Z401 u70 70) u80 80)⟩,⟨Z1181,(R (R Z4857 u93 93) u126 126),Z1181,Z1181⟩,⟨Z1873,(R Z5532 u93 93),Z1873,Z1873⟩,⟨(R Z2650 u56 56),Z6831,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4105 u56 56) u120 120),Z7743,(R u78 Z703 78)⟩,⟨(R u26 Z1315 26),Z4992,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2051,(R (R (R Z5721 u56 56) u93 93) u120 120),Z2051,Z2051⟩,⟨Z2960,(R Z6980 u70 70),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,Z7234,(R u65 Z116 65)⟩,⟨Z1001,Z4566,Z1001,Z1001⟩,⟨Z1523,(R Z5267 u93 93),Z1523,Z1523⟩,⟨(R u43 Z2252 43),(R Z5855 u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z321,Z3616,Z7491,Z321⟩,⟨Z1110,(R Z4773 u93 93),Z1110,Z1110⟩,⟨(R Z1672 u80 80),(R (R Z5414 u56 56) u120 120),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3862,Z7644,(R Z481 u14 14)⟩,⟨Z1197,Z4882,Z1197,Z1197⟩,⟨(R u45 Z1899 45),(R Z5579 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),Z6879,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z775 u80 80),Z4236,Z7778,(R Z775 u80 80)⟩,⟨(R u26 Z1333 26),(R Z5011 u93 93),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2086,(R (R (R Z5743 u56 56) u93 93) u120 120),Z2086,Z2086⟩,⟨(R u107 Z3044 107),(R Z7004 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z164,Z3462,Z7399,Z164⟩,⟨Z1024,Z4624,Z1024,Z1024⟩,⟨Z1579,(R (R Z5299 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u45 Z2310 45),Z5982,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z343,Z3680,Z7527,Z343⟩,⟨(R Z1142 u70 70),Z4794,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1778,(R Z5456 u93 93),Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z6739,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3885,Z7676,(R u107 Z545 107)⟩,⟨Z1229,Z4922,Z1229,Z1229⟩,⟨Z1967,(R Z5669 u124 124),Z1967,Z1967⟩,⟨(R Z2783 u120 120),(R Z6933 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4322,Z7825,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1397,(R (R Z5047 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2155,(R (R Z5764 u56 56) u120 120),Z2155,Z2155⟩,⟨(R (R Z3153 u93 93) u126 126),Z7075,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 Z3246 128),Z7132,(R u65 Z30 65)⟩,⟨Z958,(R (R Z4408 u56 56) u120 120),Z958,Z958⟩,⟨Z1423,Z5213,Z1423,Z1423⟩,⟨(R u43 Z2222 43),(R Z5809 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z190,Z3519,Z7426,Z190⟩,⟨Z1063,(R Z4701 u126 126),Z1063,Z1063⟩,⟨Z1607,(R Z5352 u93 93),Z1607,Z1607⟩,⟨(R u45 Z2334 45),Z6310,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z366,Z3739,Z7584,Z366⟩,⟨Z1163,Z4844,Z1163,Z1163⟩,⟨Z1849,(R Z5496 u124 124),Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z613 u80 80),Z4054,Z7708,(R Z613 u80 80)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4955 u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2025,Z5701,Z2025,Z2025⟩,⟨(R Z2838 u120 120),(R Z6962 u70 70),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,Z7198,(R u65 Z64 65)⟩,⟨Z989,(R Z4534 u93 93),Z989,Z989⟩,⟨(R (R Z1465 u90 90) u124 124),Z5253,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),(R (R Z5834 u56 56) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3575,Z7456,(R Z268 u14 14)⟩,⟨Z1098,Z4736,Z1098,Z1098⟩,⟨(R u16 Z1642 16),(R (R Z5386 u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6486,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,Z7619,(R u1 Z414 1)⟩,⟨Z1185,(R (R Z4864 u56 56) u120 120),Z1185,Z1185⟩,⟨Z1880,(R (R Z5539 u93 93) u124 124),Z1880,Z1880⟩,⟨(R Z2654 u56 56),Z6843,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4110 u124 124),Z7750,(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1319 26),(R (R Z4998 u56 56) u120 120),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2058,(R Z5727 u93 93),Z2058,Z2058⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z6988 u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3384,Z7240,(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4576 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u26 Z1532 26),(R Z5275 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2273 107),(R (R Z5859 u56 56) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z325,Z3632,Z7501,Z325⟩,⟨Z1114,Z4778,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5427 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6681,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3868,Z7650,(R u78 Z496 78)⟩,⟨Z1203,(R Z4892 u126 126),Z1203,Z1203⟩,⟨(R u109 Z1925 109),(R (R Z5583 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R Z6892 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4246 u126 126),Z7787,(R u16 Z784 16)⟩,⟨Z1365,Z5024,Z1365,Z1365⟩,⟨(R Z2096 u120 120),(R (R (R (R Z5747 u56 56) u93 93) u120 120) u124 124),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z3073 u64 64),(R Z7012 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z172,Z3470,Z7403,Z172⟩,⟨Z1029,(R Z4640 u124 124),Z1029,Z1029⟩,⟨Z1583,(R (R Z5303 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u109 Z2314 109),(R Z6042 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z348,Z3686,Z7535,Z348⟩,⟨(R Z1146 u70 70),Z4801,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1782,(R (R Z5469 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6755,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3984,Z7682,(R u107 Z554 107)⟩,⟨Z1235,Z4932,Z1235,Z1235⟩,⟨Z1990,(R (R Z5676 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2787,(R Z6937 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4334,Z7844,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1404,(R (R (R Z5052 u56 56) u120 120) u126 126),Z1404,Z1404⟩,⟨Z2178,(R Z5776 u124 124),Z2178,Z2178⟩,⟨(R Z3182 u64 64),Z7080,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36356 ok36356)
