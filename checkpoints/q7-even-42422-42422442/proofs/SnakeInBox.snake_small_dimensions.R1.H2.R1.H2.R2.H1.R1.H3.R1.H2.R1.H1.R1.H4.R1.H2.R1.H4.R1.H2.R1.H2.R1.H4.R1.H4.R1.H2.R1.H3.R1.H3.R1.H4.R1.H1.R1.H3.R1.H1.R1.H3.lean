import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s16520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113260302106702) (lf 57349) (lf 57349)) (node (lf 12282388647) (lf 1144013269855240244) (lf 12282388647) (lf 12282388647)) (lf 16980353237) (lf 3522871)) (node (node (lf 87420906365067) (lf 113259899125838) (lf 87420906365067) (lf 87420906365067)) (node (lf 140200551866551) (lf 9372081009808703979598) (lf 140200551866551) (lf 140200551866551)) (lf 15638241481) (lf 3359103)) (node (node (lf 999903581552459926) (lf 1144030864188883028) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1679437) (lf 950362887279837232) (lf 1679437) (lf 1679437)) (lf 64328208916533) (lf 918841538581725238)) (node (node (lf 130304007577765) (lf 9298077842039919706156) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135043605) (lf 7674728330355460833316) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106334) (lf 139648581107838))) (node (node (node (lf 872488965) (lf 927836091439497260) (lf 872488965) (lf 872488965)) (node (lf 94905178124558541550600218) (lf 927841586313281590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892581) (lf 3408201)) (node (node (lf 114361021636744) (lf 116558836432936) (lf 114361021636744) (lf 114361021636744)) (node (lf 1613893) (lf 950367282642059272) (lf 1613893) (lf 1613893)) (lf 68727060930605) (lf 107214867136570)) (node (node (lf 88255274414894044026257412) (lf 1135001672419213352) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1062963875027697860) (lf 6493992579054663139336) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023607) (lf 123158993854540)) (node (node (lf 1450033) (lf 123157785034798) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 8560136018197622521894) (lf 974871) (lf 974871)) (lf 3350935) (lf 100065222246446))) (node (node (node (lf 2617368583) (lf 123157383151668) (lf 2617368583) (lf 2617368583)) (node (lf 8389107771) (lf 9298086856935755857978) (lf 8389107771) (lf 8389107771)) (lf 7047258149) (lf 3424597)) (node (node (lf 954846693886673028) (lf 98966650617908) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6912811079) (lf 130856044576780) (lf 6912811079) (lf 6912811079)) (lf 62129856700463) (lf 13087473776)) (node (node (lf 1035927981061849222) (lf 1144026463994478632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717199) (lf 1071947978161569804) (lf 131405532717199) (lf 131405532717199)) (lf 8255332411) (lf 138553499082876)) (node (node (lf 6863008549520194945170) (lf 138553498501166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843417) (lf 8781713122063677227050) (lf 1843417) (lf 1843417)) (lf 3375389) (lf 123157517303862))) (node (node (node (lf 84122371432581) (lf 1144016570135068730) (lf 84122371432581) (lf 84122371432581)) (node (lf 1135011022429913260) (lf 9371873843126332932172) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 7449944167) (lf 3408241)) (node (node (lf 10268876937) (lf 123158725378120) (lf 10268876937) (lf 10268876937)) (node (lf 128107132035269) (lf 950352991003951142) (lf 128107132035269) (lf 128107132035269)) (lf 70926084186217) (lf 94568939094056)) (node (node (lf 58827831894059) (lf 123156845412396) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573321) (lf 8707610881700160389140) (lf 123709085573321) (lf 123709085573321)) (lf 9445872513900345131228) (lf 113259899387982)) (node (node (lf 12148170917) (lf 1008916279773954100) (lf 12148170917) (lf 12148170917)) (node (lf 2056403) (lf 9445804925813288452156) (lf 2056403) (lf 2056403)) (lf 3457325) (lf 116557897138260)))) (node (node (node (node (lf 1204357) (lf 138549069545596) (lf 1204357) (lf 1204357)) (node (lf 16577388711) (lf 1008908583326662710) (lf 16577388711) (lf 16577388711)) (lf 1040479) (lf 3506491)) (node (node (lf 113810124972175) (lf 116558434009172) (lf 113810124972175) (lf 113810124972175)) (node (lf 139650796044470) (lf 1135023662652325972) (lf 139650796044470) (lf 139650796044470)) (lf 16040960235) (lf 3473791)) (node (node (lf 303139) (lf 138549069316208) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 1153037515701092412) (lf 59928820162573) (lf 59928820162573)) (lf 16980549845) (lf 100066497790006)) (node (node (lf 1062952877965025450) (lf 1135030262943416364) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 102762974726246480931749908) (lf 9445498668943998795814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 70927023841393) (lf 9664593960))) (node (node (node (lf 2483134469) (lf 1144008873553674284) (lf 2483134469) (lf 2483134469)) (node (lf 138001528627387) (lf 954863184077553718) (lf 138001528627387) (lf 138001528627387)) (lf 1876131) (lf 3440973)) (node (node (lf 12013756563) (lf 94568603566124) (lf 12013756563) (lf 12013756563)) (node (lf 117111747322053) (lf 1071972718918615048) (lf 117111747322053) (lf 117111747322053)) (lf 139104127639757) (lf 13087522968)) (node (node (lf 1026915284114751620) (lf 123157382332456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 8560036922513145774088) (lf 1695823) (lf 1695823)) (lf 17249001717) (lf 1144026468625399884)) (node (node (lf 62125695688745) (lf 123158724673582) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777815) (lf 9002866883166711824422) (lf 1777815) (lf 1777815)) (lf 3211529) (lf 15033565230))) (node (node (node (lf 13355835527) (lf 927841588997636150) (lf 13355835527) (lf 13355835527)) (node (lf 68723570860077) (lf 123157785477178) (lf 68723570860077) (lf 68723570860077)) (lf 6778560549) (lf 3359067)) (node (node (lf 954862087250813060) (lf 900819991636017206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 13490512007) (lf 950350790772703252) (lf 13490512007) (lf 13490512007)) (lf 1144045712696983758) (lf 107214598815798)) (node (node (lf 26940786663433) (lf 123159530078248) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297806) (lf 1062952873400696844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114816755) (lf 138551552344176)) (node (node (lf 1482805) (lf 1144052852273938478) (lf 1482805) (lf 1482805)) (node (lf 1777817) (lf 9445615768031868780592) (lf 1777817) (lf 1777817)) (lf 3195173) (lf 954865385248292922))) (node (node (node (lf 2885787659) (lf 123158725328968) (lf 2885787659) (lf 2885787659)) (node (lf 1564735) (lf 9371900864724097204300) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3228021)) (node (node (lf 10671579275) (lf 123158993813580) (lf 10671579275) (lf 10671579275)) (node (lf 7969930299079227113608) (lf 1062965521677123622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 111225898279995991999184976) (lf 13087146024)) (node (node (lf 1053944578930204834) (lf 1008905284120641580) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724066449) (lf 7231970434992514236436) (lf 114912724066449) (lf 114912724066449)) (lf 9445872510601273245884) (lf 138548666826876)) (node (node (lf 12685058197) (lf 918833287546896436) (lf 12685058197) (lf 12685058197)) (node (lf 9224371956932425629850) (lf 9445795923012080205892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440943) (lf 138553498665084)))) (node (node (node (node (lf 1204359) (lf 112160387203112) (lf 1204359) (lf 1204359)) (node (lf 1499289) (lf 1008916279908171830) (lf 1499289) (lf 1499289)) (lf 1826975) (lf 3408193)) (node (node (lf 927828394321764490) (lf 138553498730620) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8657559601) (lf 139653010145392) (lf 8657559601) (lf 8657559601)) (lf 16846282987) (lf 3244417)) (node (node (lf 1368227) (lf 810742494416699432) (lf 1368227) (lf 1368227)) (node (lf 100344827885064449117683724) (lf 1153037516237963332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104664461525) (lf 918841538850160698)) (node (node (lf 61026184060943) (lf 9372080991117006307372) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002018649834406036) (lf 8560081975002093977638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1729453183866994800) (lf 900814493138354220))) (node (node (node (lf 10000343173) (lf 113259898847278) (lf 10000343173) (lf 10000343173)) (node (lf 9224227824150620029098) (lf 1144037462869262390) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990891) (lf 3408207)) (node (node (lf 5704425477) (lf 94568604106796) (lf 5704425477) (lf 5704425477)) (node (lf 117111747289221) (lf 116009482878988) (lf 117111747289221) (lf 117111747289221)) (lf 139104127393965) (lf 112160387203139)) (node (node (lf 30239321546759) (lf 123157785034792) (lf 30239321546759) (lf 30239321546759)) (node (lf 100948774286038799349235726) (lf 8560081958509419560968) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2007273) (lf 1144027568137027662)) (node (node (lf 1450156) (lf 1144026463994478638) (lf 1450156) (lf 1450156)) (node (lf 1630359) (lf 8781587019075087368230) (lf 1630359) (lf 1630359)) (lf 3178765) (lf 837768496401563700))) (node (node (node (lf 1188972292462395396) (lf 1144014371111813174) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1024061) (lf 1144016568390123578) (lf 1024061) (lf 1024061)) (lf 15638241445) (lf 3514795)) (node (node (lf 10268893331) (lf 123157517418550) (lf 10268893331) (lf 10268893331)) (node (lf 57729796874309) (lf 1044951121959649300) (lf 57729796874309) (lf 57729796874309)) (lf 139654017630414) (lf 116561320067156)) (node (node (lf 57727649128485) (lf 139653010145320) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523156041) (lf 6494001589552452780046) (lf 44535523156041) (lf 44535523156041)) (lf 68727329366077) (lf 10201727016)) (node (node (lf 64324987412517) (lf 1008906384169156660) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007643) (lf 7674728338052042227762) (lf 1007643) (lf 1007643)) (lf 3162407) (lf 1144016569598197818))) (node (node (node (lf 13624500363) (lf 927853683625541708) (lf 13624500363) (lf 13624500363)) (node (lf 4228309039) (lf 1144026463994773580) (lf 4228309039) (lf 4228309039)) (lf 1908841) (lf 3219847)) (node (node (lf 172045) (lf 954876381304094798) (lf 172045) (lf 172045)) (node (lf 8560262142083443753096) (lf 950363986388828202) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 111225898279995991730552880) (lf 15032934446)) (node (node (lf 24741897609229) (lf 1008908582655574060) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 8560226080294565445652) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 115457138711704186097745982) (lf 10604380206)) (node (node (lf 134702859460773) (lf 9298086853637220974644) (lf 134702859460773) (lf 134702859460773)) (lf 761941) (lf 3211569) (lf 1144052853481914492)))) (node (node (node (node (lf 1335443) (lf 94568200912940) (lf 1335443) (lf 1335443)) (node (lf 67623924949035) (lf 9298077847537477845046) (lf 67623924949035) (lf 67623924949035)) (lf 1153045214564942040) (lf 3547567)) (node (node (lf 114908697059465) (lf 1144052854018785404) (lf 114908697059465) (lf 114908697059465)) (node (lf 565315) (lf 950340894362599432) (lf 565315) (lf 565315)) (lf 1941613) (lf 107213927612460)) (node (node (lf 29140078370853) (lf 918828887084204072) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871749) (lf 1062977069569114216) (lf 130305886871749) (lf 130305886871749)) (lf 7986798647) (lf 1144016568389681187)) (node (node (lf 61026049777679) (lf 123157516566574) (lf 61026049777679) (lf 61026049777679)) (node (lf 729111) (lf 6936777503711955402790) (lf 729111) (lf 729111)) (lf 17249050849) (lf 94567664582700))) (node (node (node (lf 13221666949) (lf 139648178307118) (lf 13221666949) (lf 13221666949)) (node (lf 9224227823600260169882) (lf 1008916280176607290) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1597603) (lf 3539279)) (node (node (lf 117108257235077) (lf 10604118062) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412670170696942895236) (lf 116011630624780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1135037413527748780) (lf 15033630755)) (node (node (lf 100066766635142) (lf 1144024264971190312) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912858300615) (lf 8781695088973470040072) (lf 114912858300615) (lf 114912858300615)) (lf 2056315) (lf 15033303075)) (node (node (lf 63225610018867) (lf 123159530078254) (lf 63225610018867) (lf 63225610018867)) (node (lf 14564368585) (lf 9445804913718660546598) (lf 14564368585) (lf 14564368585)) (lf 3326221) (lf 1135006071808557108))) (node (node (node (lf 1188989886728839174) (lf 954865385785163834) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 139100906021045) (lf 123158725001288) (lf 139100906021045) (lf 139100906021045)) (lf 16443547845) (lf 3342697)) (node (node (lf 10671546515) (lf 123157785854010) (lf 10671546515) (lf 10671546515)) (node (lf 99135754527527676485877828) (lf 950352990869733412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856946225) (lf 13087522928)) (node (node (lf 10920940892388331929608) (lf 810742494416715820) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12396716465226540220488) (lf 6125057704176870785044) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 114852675792889672121417788) (lf 100065759854646)) (node (node (lf 11363464594523139899412) (lf 1008908583192444980) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810635) (lf 9445588753031174275132) (lf 1810635) (lf 1810635)) (lf 3162411) (lf 1144026465202847820))) (node (node (node (lf 1171471) (lf 1135019266484961356) (lf 1171471) (lf 1171471)) (node (lf 69823216705591) (lf 123159127654478) (lf 69823216705591) (lf 69823216705591)) (lf 13282160193960349040680) (lf 3441021)) (node (node (lf 10478164998019837231116) (lf 1144027565653999694) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 13893214411) (lf 1062965521945559082) (lf 13893214411) (lf 13893214411)) (lf 2007157) (lf 139651063988270)) (node (node (lf 90673421238059478307651596) (lf 900814490990870572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 8560036937906308562980) (lf 1728707) (lf 1728707)) (lf 141304358985919) (lf 116558836924500)) (node (node (lf 11437512784544503578662) (lf 123157382823988) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305045) (lf 3359031) (lf 100066162573366))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116558836990036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388631) (lf 9372080995515052818484) (lf 12282388631) (lf 12282388631)) (lf 16980353229) (lf 3359035)) (node (node (lf 113809185431691) (lf 1135020365996589134) (lf 113809185431691) (lf 113809185431691)) (node (lf 140200551866527) (lf 123159530307668) (lf 140200551866527) (lf 140200551866527)) (lf 128108541542600) (lf 3383707)) (node (node (lf 999903581552459918) (lf 15033679984) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535388921869) (lf 950373883201585212) (lf 44535388921869) (lf 44535388921869)) (lf 13724936101522781798452) (lf 927848737836482614)) (node (node (lf 130304812916909) (lf 1008919577772015660) (lf 130304812916909) (lf 130304812916909)) (node (lf 102762974726248130400632900) (lf 8707800041680603316260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445881521099733975230) (lf 94567664025640))) (node (node (node (lf 2483101701) (lf 123156846280748) (lf 2483101701) (lf 2483101701)) (node (lf 105016045559987) (lf 9298086854736732602422) (lf 105016045559987) (lf 105016045559987)) (lf 1925349) (lf 3424585)) (node (node (lf 82814444134824463330082835) (lf 15033679912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 46734412161093) (lf 950373879711924232) (lf 46734412161093) (lf 46734412161093)) (lf 62129722466349) (lf 13087408240)) (node (node (lf 99517413499013) (lf 1144008871808172072) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472298815690) (lf 8560027915313891016712) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 17114783987) (lf 123158994116684)) (node (node (lf 26941189365801) (lf 102262098051118) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038938879508502) (lf 8707709970787567370278) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3514795) (lf 102264245534766))) (node (node (node (lf 79187223900077411688054791) (lf 1135006072345428020) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 4094124085) (lf 1008922877246472250) (lf 4094124085) (lf 4094124085)) (lf 7315693637) (lf 3473749)) (node (node (lf 954862087250813074) (lf 1135006072748081204) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 5302181895) (lf 134154579509260) (lf 5302181895) (lf 5302181895)) (lf 69826438094895) (lf 138551552573564)) (node (node (lf 26940786663461) (lf 123159127375912) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532684431) (lf 1153012772662198284) (lf 131405532684431) (lf 131405532684431)) (lf 8255266875) (lf 139653010145315)) (node (node (lf 8929061901273753084066) (lf 139653010145326) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101272217) (lf 7674647272159237783600) (lf 15101272217) (lf 15101272217)) (lf 3391773) (lf 100065222721590))) (node (node (node (lf 110511187435657) (lf 918844285347528776) (lf 110511187435657) (lf 110511187435657)) (node (lf 138551150198964) (lf 1008922878454431820) (lf 138551150198964) (lf 138551150198964)) (lf 7449927719) (lf 3457393)) (node (node (lf 972861642219094152) (lf 109961766895688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 114912455598217) (lf 950356289538883622) (lf 114912455598217) (lf 114912455598217)) (lf 62129722695761) (lf 107213926793256)) (node (node (lf 90068884478223274941366282) (lf 94565516558380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858284177) (lf 9445480644649884631060) (lf 114912858284177) (lf 114912858284177)) (lf 9445872513900345131196) (lf 116558434271316)) (node (node (lf 12148170901) (lf 7600977391653600460852) (lf 12148170901) (lf 12148170901)) (node (lf 1728667) (lf 8781713133058793504830) (lf 1728667) (lf 1728667)) (lf 3506477) (lf 1135023663994601556)))) (node (node (node (node (lf 1335429) (lf 139648581173374) (lf 1335429) (lf 1335429)) (node (lf 9076653868811560468630) (lf 837769593765707830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843423) (lf 3522875)) (node (node (lf 113810124955787) (lf 1135023664531472468) (lf 113810124955787) (lf 113810124955787)) (node (lf 1144019321196298398) (lf 1144030862041284692) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16846266603) (lf 3506559)) (node (node (lf 319523) (lf 139648580960368) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 950373883738456132) (lf 59928551661581) (lf 59928551661581)) (lf 16980549813) (lf 107214598438966)) (node (node (lf 1062952877763674276) (lf 1144037462198173740) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704470204565) (lf 6567833615037838524454) (lf 134704470204565) (lf 134704470204565)) (lf 8658083965) (lf 94567664042028))) (node (node (node (lf 4630618117) (lf 100065759117358) (lf 4630618117) (lf 4630618117)) (node (lf 105015911211163) (lf 9298113876334496874550) (lf 105015911211163) (lf 105015911211163)) (lf 1925351) (lf 3457357)) (node (node (lf 7748434236364146507923) (lf 900814494077878316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 1098994316682887176) (lf 125907840344261) (lf 125907840344261)) (lf 130307900154029) (lf 107214598766646)) (node (node (lf 1026919682161262724) (lf 98963563118632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523139599) (lf 8781397851398063046664) (lf 44535523139599) (lf 44535523139599)) (lf 2105591) (lf 954876383787122766)) (node (node (lf 7583703087) (lf 954875276826345518) (lf 7583703087) (lf 7583703087)) (node (lf 1728711) (lf 7674728331454972461094) (lf 1728711) (lf 1728711)) (lf 3227913) (lf 9664593966))) (node (node (node (lf 11208417415) (lf 123157517369398) (lf 11208417415) (lf 11208417415)) (node (lf 8389107771) (lf 1135030263882940474) (lf 8389107771) (lf 8389107771)) (lf 15906709733) (lf 3391835)) (node (node (lf 1237015) (lf 918834390145531958) (lf 1237015) (lf 1237015)) (node (lf 13893165191) (lf 950352989795991572) (lf 13893165191) (lf 13893165191)) (lf 139654017663206) (lf 107214867251258)) (node (node (lf 57727649128487) (lf 116555749425192) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125265038) (lf 1153024867290284044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114816747) (lf 139651063988336)) (node (node (lf 33538661834773) (lf 6863008549512073887796) (lf 33538661834773) (lf 33538661834773)) (node (lf 761931) (lf 7010609522600271380530) (lf 761931) (lf 761931)) (lf 3227941) (lf 123157785739322))) (node (node (node (lf 5033517067) (lf 109961364242504) (lf 5033517067) (lf 5033517067)) (node (lf 4228341815) (lf 123158993436748) (lf 4228341815) (lf 4228341815)) (lf 16040911047) (lf 3252619)) (node (node (lf 12550660251) (lf 112160790151244) (lf 12550660251) (lf 12550660251)) (node (lf 8560226109437932765320) (lf 950356289807319082) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 111225898279995991999184944) (lf 139651063988264)) (node (node (lf 1053936882281627786) (lf 9297969755648862617644) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085556881) (lf 9445579723841686962196) (lf 123709085556881) (lf 123709085556881)) (lf 2089087) (lf 139648178454654)) (node (node (lf 16443220149) (lf 9298077846437966217268) (lf 16443220149) (lf 16443220149)) (node (lf 1810525) (lf 8781713142954398154832) (lf 1810525) (lf 1810525)) (lf 3457327) (lf 139653010292862)))) (node (node (node (node (lf 1597575) (lf 15033630760) (lf 1597575) (lf 1597575)) (node (lf 1482905) (lf 900819988549009462) (lf 1482905) (lf 1482905)) (lf 141302345474257) (lf 3473729)) (node (node (lf 927828394321764486) (lf 139653010358398) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 499761) (lf 1144052858850623612) (lf 499761) (lf 499761)) (lf 16040943819) (lf 13087473808)) (node (node (lf 1400995) (lf 819749693805658152) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947084) (lf 1044951125986181200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298262528114529304756) (lf 123157785034787)) (node (node (lf 25841409253391) (lf 123157382332462) (lf 25841409253391) (lf 25841409253391)) (node (lf 9002984002601856041108) (lf 8707655927592038826022) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249067261) (lf 918828891647868972))) (node (node (node (lf 11074084997) (lf 15033630766) (lf 11074084997) (lf 11074084997)) (node (lf 9224227824150620029082) (lf 1135007169977909302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925315) (lf 3440975)) (node (node (lf 5704687637) (lf 1135001674701570092) (lf 5704687637) (lf 5704687637)) (node (lf 8412670172896167502018) (lf 116009617113100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1135037413930598604) (lf 112163273506892)) (node (node (lf 56628540153895) (lf 1135009369000722472) (lf 56628540153895) (lf 56628540153895)) (node (lf 100949364644900102929465358) (lf 9445525674049088651272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105577) (lf 123159530725460)) (node (node (lf 1450128) (lf 954876376337989678) (lf 1450128) (lf 1450128)) (node (lf 9076798002143725928598) (lf 8781695105466144456742) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3195149) (lf 954862086713409588))) (node (node (node (lf 1188989884648439812) (lf 900822190256619578) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8389107765) (lf 7822338331533634011208) (lf 8389107765) (lf 8389107765)) (lf 16443613413) (lf 3162467)) (node (node (lf 10671562903) (lf 100066162245686) (lf 10671562903) (lf 10671562903)) (node (lf 44535120437257) (lf 1062965520469164052) (lf 44535120437257) (lf 44535120437257)) (lf 1144045712696983758) (lf 15033679907)) (node (node (lf 57727112224777) (lf 138546787516456) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 6936777490517815869454) (lf 62127843434573) (lf 62127843434573)) (lf 114852675792889672658419804) (lf 94568201715756)) (node (node (lf 64324987412501) (lf 819754095744565300) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608356753915930) (lf 8707800049377184710706) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211559) (lf 954873081829687368))) (node (node (node (lf 909820593553129611) (lf 954875281389813836) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8523341879) (lf 9372081008709192351820) (lf 8523341879) (lf 8523341879)) (lf 62129454243913) (lf 3375485)) (node (node (lf 499733) (lf 123159128031310) (lf 499733) (lf 499733)) (node (lf 5302231115) (lf 950367284923760682) (lf 5302231115) (lf 5302231115)) (lf 7852679219) (lf 15033983022)) (node (node (lf 59926403964965) (lf 9297996777246626889772) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 8781587009179482718228) (lf 696403) (lf 696403)) (lf 115457138711701987074490430) (lf 98966650880052)) (node (node (lf 134702322458773) (lf 9371873829932193398836) (lf 134702322458773) (lf 134702322458773)) (lf 8389369933) (lf 3375413) (lf 94568604434476)))) (node (node (node (node (lf 1597587) (lf 819749700382408748) (lf 1597587) (lf 1597587)) (node (lf 94902964506261946789871642) (lf 9371864823832450269238) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1153045214564909264) (lf 3227973)) (node (node (lf 114910844559503) (lf 94568603549736) (lf 114910844559503) (lf 114910844559503)) (node (lf 1614019) (lf 950349690455752712) (lf 1614019) (lf 1614019)) (lf 68727060930667) (lf 13087408174)) (node (node (lf 88253503491431971867082756) (lf 954857684640038952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323589) (lf 1153051255569743955) (lf 130306155323589) (lf 130306155323589)) (lf 2023667) (lf 1144021520219095098)) (node (node (lf 91277957943850287122169894) (lf 1135007169977434158) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 680007) (lf 7010564480006927826982) (lf 680007) (lf 680007)) (lf 141304291885280) (lf 1135001673762045996))) (node (node (node (lf 13221798021) (lf 837768496938434612) (lf 13221798021) (lf 13221798021)) (node (lf 1548349) (lf 7822338323837052616762) (lf 1548349) (lf 1548349)) (lf 8929278100447367282850) (lf 3244369)) (node (node (lf 117110136316053) (lf 138549069316142) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412670172895966150788) (lf 116012436029452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999) (lf 15033720984)) (node (node (lf 126456052375714) (lf 954875276826345512) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912858300559) (lf 747687700647411724) (lf 114912858300559) (lf 114912858300559)) (lf 8523849851) (lf 15033720944)) (node (node (lf 32439284424723) (lf 116555749425198) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777877) (lf 9445525692740786323498) (lf 1777877) (lf 1777877)) (lf 3162383) (lf 1144013271063314484))) (node (node (node (lf 1188989886728839172) (lf 123157785804858) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 139100906021037) (lf 1144024264971518024) (lf 139100906021037) (lf 139100906021037)) (lf 16443547813) (lf 3244397)) (node (node (lf 10671546503) (lf 1135009371282964538) (lf 10671546503) (lf 10671546503)) (node (lf 128106595147973) (lf 950373881590972452) (lf 128106595147973) (lf 128106595147973)) (lf 62129856913489) (lf 138549405139068)) (node (node (lf 1400875) (lf 819749693805674540) (lf 1400875) (lf 1400875)) (node (lf 114912858317001) (lf 6494001592850987663380) (lf 114912858317001) (lf 114912858317001)) (lf 114852675792886373586534460) (lf 102264783110202)) (node (node (lf 11363716799950764785684) (lf 837768494254080052) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2056413) (lf 9445615774628938547260) (lf 2056413) (lf 2056413)) (lf 3195179) (lf 954876380364570702))) (node (node (node (lf 43433863536647) (lf 1144026465739718732) (lf 43433863536647) (lf 43433863536647)) (node (lf 69823216705583) (lf 1144037464479875150) (lf 69823216705583) (lf 69823216705583)) (lf 108807456308923179341512744) (lf 3473789)) (node (node (lf 105014032031887) (lf 123159530684500) (lf 105014032031887) (lf 105014032031887)) (node (lf 15772262603) (lf 1071972721200316458) (lf 15772262603) (lf 15772262603)) (lf 64329148440629) (lf 927848737702264884)) (node (node (lf 103915728511147) (lf 9298059827641410191404) (lf 103915728511147) (lf 103915728511147)) (node (lf 1990867) (lf 8781397866791225835556) (lf 1990867) (lf 1990867)) (lf 141304358887615) (lf 15033680016)) (node (node (lf 11437512784544503578646) (lf 1135030263480287284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305037) (lf 3408183) (lf 102265185828922))))) (node (node (node (node (node (lf 1106053) (lf 15033680024) (lf 1106053) (lf 1106053)) (node (lf 12819292327) (lf 7527109351664846848054) (lf 12819292327) (lf 12819292327)) (lf 1135030266232471756) (lf 3391803)) (node (node (lf 87420906365063) (lf 1144027565251346510) (lf 87420906365063) (lf 87420906365063)) (node (lf 140200551833759) (lf 1135030265627770964) (lf 140200551833759) (lf 140200551833759)) (lf 7315742763) (lf 3408255)) (node (node (lf 999903581552427150) (lf 138553498779772) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 59928820162629) (lf 1062952873400885308) (lf 59928820162629) (lf 59928820162629)) (lf 16980549875) (lf 123157517459510)) (node (node (lf 130304812884133) (lf 9298086849239174463532) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762089264516544363790356) (lf 8781695104366632828964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9408965512754617893054) (lf 98965710602280))) (node (node (node (lf 4630585349) (lf 94568201453612) (lf 4630585349) (lf 4630585349)) (node (lf 105016045559979) (lf 9371873831031705026614) (lf 105016045559979) (lf 105016045559979)) (lf 1990885) (lf 3375437)) (node (node (lf 12013707411) (lf 138549069316136) (lf 12013707411) (lf 12013707411)) (node (lf 55531042054213) (lf 1044951121154342920) (lf 55531042054213) (lf 55531042054213)) (lf 68726792233005) (lf 139647641436195)) (node (node (lf 810742502000967812) (lf 15032762408) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1062970472097464516) (lf 8781388844198808289288) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114783975) (lf 112163273179212)) (node (node (lf 62125695688749) (lf 1135009369000722478) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777875) (lf 8781496947082539794470) (lf 1777875) (lf 1777875)) (lf 3358983) (lf 112159850332206))) (node (node (node (lf 11208302727) (lf 837769596450062390) (lf 11208302727) (lf 11208302727)) (node (lf 68723570860085) (lf 9298113878533520130106) (lf 68723570860085) (lf 68723570860085)) (lf 7315693605) (lf 3490133)) (node (node (lf 7822230218758660702340) (lf 1144013272002838580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 13893181639) (lf 950352989393338382) (lf 13893181639) (lf 13893181639)) (lf 140203773485263) (lf 107214464598068)) (node (node (lf 22542605918217) (lf 1135020364117164072) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 855780690384781324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114833147) (lf 139653010448510)) (node (node (lf 8929043885775664726162) (lf 138546787516462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777865) (lf 8781496952580097933360) (lf 1777865) (lf 1777865)) (lf 3473693) (lf 1135007171320184886))) (node (node (node (lf 900803497552822404) (lf 927851484602286152) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 138551150198956) (lf 954875278705459276) (lf 138551150198956) (lf 138551150198956)) (lf 108203214782563847118569510) (lf 3482023)) (node (node (lf 483355) (lf 1135017067864358984) (lf 483355) (lf 483355)) (node (lf 128107668906181) (lf 950362886608748582) (lf 128107668906181) (lf 128107668906181)) (lf 70926084186193) (lf 112163272884264)) (node (node (lf 90068884532266470469812234) (lf 1135001672419229740) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123709085573265) (lf 6494019607249497178132) (lf 123709085573265) (lf 123709085573265)) (lf 9445872513900345000124) (lf 15033630864)) (node (node (lf 16443154611) (lf 7822338320538517733428) (lf 16443154611) (lf 16443154611)) (node (lf 1663131) (lf 9002947964452679057476) (lf 1663131) (lf 1663131)) (lf 3359023) (lf 1144030863249358932)))) (node (node (node (node (lf 1597573) (lf 94568200896552) (lf 1597573) (lf 1597573)) (node (lf 12282405017) (lf 9297996782744185028662) (lf 12282405017) (lf 12282405017)) (lf 1827023) (lf 3350935)) (node (node (lf 113810124955783) (lf 1144030863786229844) (lf 113810124955783) (lf 113810124955783)) (node (lf 139650796011678) (lf 9372081013107238862932) (lf 139650796011678) (lf 139650796011678)) (lf 15906726091) (lf 3539327)) (node (node (lf 352291) (lf 1144052854421438588) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947140) (lf 1044951125180874820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443547861) (lf 1135014320695902262)) (node (node (lf 61026184060967) (lf 1135001672419770412) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406084) (lf 6936768496512700645414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8658083953) (lf 819749699845537836))) (node (node (node (lf 2483200005) (lf 102264782405678) (lf 2483200005) (lf 2483200005)) (node (lf 138001528610987) (lf 123157517041718) (lf 138001528610987) (lf 138001528610987)) (lf 1990887) (lf 3490125)) (node (node (lf 1220629) (lf 918828892587393068) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 1153037512211431432) (lf 112713432342661) (lf 112713432342661)) (lf 139104127590605) (lf 107214867202106)) (node (node (lf 8412526040113556504708) (lf 123157516566568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 61028331806735) (lf 9445480638052814864392) (lf 61028331806735) (lf 61028331806735)) (lf 2023657) (lf 123159128334414)) (node (node (lf 7583703081) (lf 123158993141806) (lf 7583703081) (lf 7583703081)) (node (lf 2023635) (lf 8560226090190170095654) (lf 2023635) (lf 2023635)) (lf 3293449) (lf 138548129792046))) (node (node (node (lf 13356032135) (lf 100065759592502) (lf 13356032135) (lf 13356032135)) (node (lf 499765) (lf 1144037463137697850) (lf 499765) (lf 499765)) (lf 16443580645) (lf 3490139)) (node (node (lf 3691175955) (lf 927841589400289334) (lf 3691175955) (lf 3691175955)) (node (lf 8486430125394151096454) (lf 950362885400789012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407344877774) (lf 112163273556044)) (node (node (lf 57727112241161) (lf 15033303080) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 1098986069003108364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114816699) (lf 1144052856904466556)) (node (node (lf 64325524299827) (lf 7527091336166825705524) (lf 64325524299827) (lf 64325524299827)) (node (lf 1007709) (lf 8781496953679609561138) (lf 1007709) (lf 1007709)) (lf 3309861) (lf 102264245977146))) (node (node (node (lf 11476787339) (lf 1135017067461705800) (lf 11476787339) (lf 11476787339)) (node (lf 4228341807) (lf 1144037464345657420) (lf 4228341807) (lf 4228341807)) (lf 16040911015) (lf 3449251)) (node (node (lf 12550627475) (lf 1135019266887614540) (lf 12550627475) (lf 12550627475)) (node (lf 8560262138234951729288) (lf 950357389318963242) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 111225344864161882050265136) (lf 15032762403)) (node (node (lf 1053944578863022218) (lf 1008906383632285740) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085524113) (lf 9002866873271107174420) (lf 123709085524113) (lf 123709085524113)) (lf 115457138711704186634747998) (lf 10604380200)) (node (node (lf 12148056213) (lf 1008919578308886580) (lf 12148056213) (lf 12148056213)) (node (lf 6241820749) (lf 9445804952201567518828) (lf 6241820749) (lf 6241820749)) (lf 3506479) (lf 138548129792112)))) (node (node (node (node (lf 1204363) (lf 10201464872) (lf 1204363) (lf 1204363)) (node (lf 12215287960) (lf 1008918478931460150) (lf 12215287960) (lf 12215287960)) (lf 9445746397716005191888) (lf 3506497)) (node (node (lf 927828394254614662) (lf 138548666663024) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1056829) (lf 1144052852273938544) (lf 1056829) (lf 1056829)) (lf 16040943787) (lf 13087522960)) (node (node (lf 1466531) (lf 837764092583575592) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114897932) (lf 1062965524495695952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023543) (lf 123157785894970)) (node (node (lf 61026049810471) (lf 98963563118638) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 8781442903887011250214) (lf 729159) (lf 729159)) (lf 141304359002337) (lf 927836090902626348))) (node (node (node (lf 13221568645) (lf 10201464878) (lf 13221568645) (lf 13221568645)) (node (lf 9224227824150619963546) (lf 1144014369366868022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925283) (lf 3457359)) (node (node (lf 117108257235091) (lf 100066161770542) (lf 117108257235091) (lf 117108257235091)) (node (lf 7822338331541218279556) (lf 116009885581324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1067481769849749676) (lf 113262785134670)) (node (node (lf 56628540203047) (lf 1144016568389681192) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929432590) (lf 7674728314962298044424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105561) (lf 123159530987604)) (node (node (lf 1466419) (lf 123159127375918) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 8781713119864653971494) (lf 5973385289) (lf 5973385289)) (lf 3244301) (lf 123157383086132))) (node (node (node (lf 9740205152082650513412) (lf 918836588766134330) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8389107757) (lf 1008918480139419720) (lf 8389107757) (lf 8389107757)) (lf 15906676933) (lf 3309923)) (node (node (lf 10268893319) (lf 1135007172259708982) (lf 10268893319) (lf 10268893319)) (node (lf 57729259970569) (lf 1071972719723921428) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 15033720990)) (node (node (lf 57727649128457) (lf 139646433361960) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434569) (lf 8781496933888400261134) (lf 62127843434569) (lf 62127843434569)) (lf 114852675792889672658419772) (lf 10201727022)) (node (node (lf 33538661720085) (lf 9297978767246163886132) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827037) (lf 8707718990081450033212) (lf 1827037) (lf 1827037)) (lf 3424553) (lf 1144024266179592264))) (node (node (node (lf 5167751181) (lf 123158993764428) (lf 5167751181) (lf 5167751181)) (node (lf 8523341871) (lf 954876378217087054) (lf 8523341871) (lf 8523341871)) (lf 62129454243881) (lf 3391869)) (node (node (lf 499725) (lf 113260301779022) (lf 499725) (lf 499725)) (node (lf 7181295691) (lf 950373881993625642) (lf 7181295691) (lf 7181295691)) (lf 16443662515) (lf 13087146030)) (node (node (lf 26941055082509) (lf 7527172396562072010796) (lf 26941055082509) (lf 26941055082509)) (node (lf 679955) (lf 6494001601647080685604) (lf 679955) (lf 679955)) (lf 115457101795695841518534718) (lf 100066162507830)) (node (node (lf 1499191) (lf 1008922876843819060) (lf 1499191) (lf 1499191)) (lf 761933) (lf 3391797) (lf 10604445742)))) (node (node (node (node (lf 7158066364012550996100) (lf 900814493675225132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 94905178124558541550665770) (lf 7822347328837284118582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 843877) (lf 3293509)) (node (node (lf 96766755192968) (lf 10603577384) (lf 96766755192968) (lf 96766755192968)) (node (lf 1630403) (lf 950352988990685192) (lf 1630403) (lf 1630403)) (lf 68727060930661) (lf 107214464483380)) (node (node (lf 88255274378863047984037892) (lf 123156845396008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306960629957) (lf 936823494652559368) (lf 130306960629957) (lf 130306960629957)) (lf 2089207) (lf 954875282128011340)) (node (node (lf 91277957943850287122169870) (lf 1144014369366392878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 974919) (lf 9445534697741017825318) (lf 974919) (lf 974919)) (lf 3227907) (lf 1144008873016803372))) (node (node (node (lf 1006706695) (lf 918833290231250996) (lf 1006706695) (lf 1006706695)) (node (lf 4094124085) (lf 1008918479199895610) (lf 4094124085) (lf 4094124085)) (lf 1876069) (lf 3375445)) (node (node (lf 117110136283269) (lf 139648580960302) (lf 117110136283269) (lf 117110136283269)) (node (lf 1630279) (lf 127557509644300) (lf 1630279) (lf 1630279)) (lf 69826572574799) (lf 15033630787)) (node (node (lf 126455045701766) (lf 123158993141800) (lf 126455045701766) (lf 126455045701766)) (node (lf 131405666967751) (lf 936838887815544844) (lf 131405666967751) (lf 131405666967751)) (lf 8389615675) (lf 15033303107)) (node (node (lf 63225878470707) (lf 1144030862041055278) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564368537) (lf 6936777505910978658346) (lf 14564368537) (lf 14564368537)) (lf 3293455) (lf 918834389206007862))) (node (node (node (lf 84122371432583) (lf 102264782848058) (lf 84122371432583) (lf 84122371432583)) (node (lf 139100905971885) (lf 7822347340931912024140) (lf 139100905971885) (lf 139100905971885)) (lf 15369543845) (lf 3342701)) (node (node (lf 12282224791) (lf 1144016570537721914) (lf 12282224791) (lf 12282224791)) (node (lf 128107132035271) (lf 1044951123033391140) (lf 128107132035271) (lf 128107132035271)) (lf 62129856913457) (lf 138551552622716)) (node (node (lf 32438747504683) (lf 837764092583591980) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573325) (lf 6936723450620822208532) (lf 123709085573325) (lf 123709085573325)) (lf 139104664527037) (lf 109961364504648)) (node (node (lf 11363716799950764670996) (lf 9297996781644673400884) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810587) (lf 8707800054874742849596) (lf 1810587) (lf 1810587)) (lf 3309867) (lf 1144027564714475598))) (node (node (node (lf 1215997189164187654) (lf 954876380901441614) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 69823216672815) (lf 1135020364117442638) (lf 69823216672815) (lf 69823216672815)) (lf 13282160193960348811304) (lf 3506557)) (node (node (lf 105014031999119) (lf 116558836662356) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893197963) (lf 1098994318964588586) (lf 13893197963) (lf 13893197963)) (lf 68727329300565) (lf 123157383241780)) (node (node (lf 130304007577771) (lf 9371846803936382615596) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728659) (lf 9445480653445977653284) (lf 1728659) (lf 1728659)) (lf 140204578824383) (lf 10604380272)) (node (node (lf 11437512784544503480342) (lf 1144037462735044660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16980386013) (lf 3424567) (lf 109961767223368))))) (node (node (node (node (node (lf 1138821) (lf 10604445808) (lf 1138821) (lf 1138821)) (node (lf 12282290327) (lf 7600896327959819272246) (lf 12282290327) (lf 12282290327)) (lf 778319) (lf 3440955)) (node (node (lf 113809185431687) (lf 123159530635348) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015844192414) (lf 1144037464882528340) (lf 105015844192414) (lf 105015844192414)) (lf 7449960491) (lf 3441023)) (node (node (lf 8191210140077751713934) (lf 139653010407550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535388872717) (lf 1062952873400983612) (lf 44535388872717) (lf 44535388872717)) (lf 16980549861) (lf 123158390030390)) (node (node (lf 1062946280693907620) (lf 123156845953068) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726248130400632852) (lf 6494019617145101828134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2105473) (lf 15033565224))) (node (node (node (lf 1409392645) (lf 1135001674298916908) (lf 1409392645) (lf 1409392645)) (node (lf 105016045559963) (lf 1008922876978036790) (lf 105016045559963) (lf 105016045559963)) (lf 1876163) (lf 3391821)) (node (node (lf 12013723795) (lf 139648580960296) (lf 12013723795) (lf 12013723795)) (node (lf 97926681079912863791333380) (lf 1062965519663857672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 110016824868412175078228012) (lf 139651064135806)) (node (node (lf 1026919682631049378) (lf 918833285130780712) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1062970472298815684) (lf 6494001586253917896712) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 17114783927) (lf 1135019269370642508)) (node (node (lf 3288719401) (lf 1144016568389681198) (lf 3288719401) (lf 3288719401)) (node (lf 1777863) (lf 9445579733737291612198) (lf 1777863) (lf 1777863)) (lf 3178761) (lf 116557896908846))) (node (node (node (lf 11208351879) (lf 918834389742878774) (lf 11208351879) (lf 11208351879)) (node (lf 4094124077) (lf 9371900854828492554298) (lf 4094124077) (lf 4094124077)) (lf 7852564517) (lf 3490135)) (node (node (lf 954862087049461892) (lf 837769596852715574) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15503794375) (lf 950349691261059092) (lf 15503794375) (lf 15503794375)) (lf 140203773452495) (lf 100066498166838)) (node (node (lf 57727112241189) (lf 1144027563506122792) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 882808885621522444) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980598971) (lf 139653010710654)) (node (node (lf 8929061900174174208146) (lf 139646433361966) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564270233) (lf 9445579739234849751088) (lf 14564270233) (lf 14564270233)) (lf 3178789) (lf 1144014370574942262))) (node (node (node (lf 1006739467) (lf 954873082366558280) (lf 1006739467) (lf 1006739467)) (node (lf 138551150149804) (lf 9298113888429124780108) (lf 138551150149804) (lf 138551150149804)) (lf 16040927463) (lf 3506545)) (node (node (lf 10671579283) (lf 954875281792467020) (lf 10671579283) (lf 10671579283)) (node (lf 128107668971721) (lf 950373881725190182) (lf 128107668971721) (lf 128107668971721)) (lf 62129454063665) (lf 15033983016)) (node (node (lf 837764100167843978) (lf 1144008871808188460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556937) (lf 7010609506107596963860) (lf 123709085556937) (lf 123709085556937)) (lf 9335178535360133824700) (lf 10201727088)) (node (node (lf 12685058213) (lf 1008918478797242420) (lf 12685058213) (lf 12685058213)) (node (lf 2056347) (lf 9003074065242245660740) (lf 2056347) (lf 2056347)) (lf 3408175) (lf 15033565296)))) (node (node (node (node (lf 1138823) (lf 109961363914792) (lf 1138823) (lf 1138823)) (node (lf 1499317) (lf 9371783759039157452854) (lf 1499317) (lf 1499317)) (lf 2089183) (lf 3375425)) (node (node (lf 927820697673220230) (lf 15033630832) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 516145) (lf 138553498501232) (lf 516145) (lf 516145)) (lf 15906726059) (lf 3178881)) (node (node (lf 1351843) (lf 94561087356968) (lf 1351843) (lf 1351843)) (node (lf 100344237589254090412032012) (lf 1062965523690389572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443416757) (lf 1144021519950659638)) (node (node (lf 61027123601455) (lf 1144008871808729132) (lf 61027123601455) (lf 61027123601455)) (node (lf 8117540287063797563540) (lf 7010555472807673069606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8658067569) (lf 837764098355052588))) (node (node (node (lf 4630814725) (lf 112160387203118) (lf 4630814725) (lf 4630814725)) (node (lf 7010609527555859234970) (lf 1135030263614505014) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892547) (lf 3359055)) (node (node (lf 5704425491) (lf 123156846329900) (lf 5704425491) (lf 5704425491)) (node (lf 125908377247941) (lf 116008409006092) (lf 125908377247941) (lf 125908377247941)) (lf 139104127590573) (lf 112160387203107)) (node (node (lf 30239724216359) (lf 1135007169977434152) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465414) (lf 8707628889501600137224) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2105589) (lf 1135020368882270286)) (node (node (lf 11216124826914795126824) (lf 1135019264605519918) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1728663) (lf 8707800042780114944038) (lf 1728663) (lf 1728663)) (lf 3326217) (lf 139647641436206))) (node (node (node (lf 40134925950983) (lf 1135007171857055798) (lf 40134925950983) (lf 40134925950983)) (node (lf 8389107765) (lf 1135009369001164858) (lf 8389107765) (lf 8389107765)) (lf 15638241477) (lf 3318163)) (node (node (lf 3691175943) (lf 954863187164561462) (lf 3691175943) (lf 3691175943)) (node (lf 1646665) (lf 950373880517230612) (lf 1646665) (lf 1646665)) (lf 139654017663182) (lf 113262785183822)) (node (node (lf 26940786647049) (lf 138553498501160) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 1071971067906097164) (lf 1712209) (lf 1712209)) (lf 2072701) (lf 10604445840)) (node (node (lf 29140480991253) (lf 7600878312461798129716) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007691) (lf 9445579740334361378866) (lf 1007691) (lf 1007691)) (lf 3326245) (lf 1135009370343440442))) (node (node (node (lf 13624270987) (lf 1144024266716463176) (lf 13624270987) (lf 13624270987)) (node (lf 8523341883) (lf 1135019264605814860) (lf 8523341883) (lf 8523341883)) (lf 15503777959) (lf 3187075)) (node (node (lf 1812111373) (lf 1144026466142371916) (lf 1812111373) (lf 1812111373)) (node (lf 8560262142083443769480) (lf 950362886877184042) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 111225898279995991998988336) (lf 15033720878)) (node (node (lf 1417261) (lf 9297978762848117375020) (lf 1417261) (lf 1417261)) (node (lf 1008921229322191048) (lf 9445615752638705991700) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 115457138711704186634616894) (lf 94568604368940)) (node (node (lf 16443154597) (lf 927840486801653812) (lf 16443154597) (lf 16443154597)) (lf 8389369941) (lf 3522863) (lf 139647641436272)))) (node (node (node (node (lf 1597579) (lf 138548666662952) (lf 1597579) (lf 1597579)) (node (lf 1531963) (lf 918834387058524214) (lf 1531963) (lf 1531963)) (lf 1013431976714764496) (lf 3522881)) (node (node (lf 97316511015049) (lf 139648178307184) (lf 97316511015049) (lf 97316511015049)) (node (lf 1441222253663977520) (lf 116007603634184) (lf 1441222253663977520) (lf 1441222253663977520)) (lf 9224444023324234301610) (lf 94568939913260)) (node (node (lf 1351717) (lf 900814488306286632) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 1071972723750453328) (lf 114912724082885) (lf 114912724082885)) (lf 8523800631) (lf 123158390063162)) (node (node (lf 61026049810447) (lf 1144013269854748718) (lf 61026049810447) (lf 61026049810447)) (node (lf 974937) (lf 9445525690541763067942) (lf 974937) (lf 974937)) (lf 17249067233) (lf 123156846215212))) (node (node (node (lf 11074183301) (lf 138548666662958) (lf 11074183301) (lf 11074183301)) (node (lf 9224218816401005428890) (lf 9372080996614564446262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1990851) (lf 3490127)) (node (node (lf 117110136283283) (lf 15033679918) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412634141899923931268) (lf 116011093688332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1135037413930401964) (lf 116561320018004)) (node (node (lf 88859811084653856798556166) (lf 954873077803057192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644899552838074382) (lf 8707800026287440527368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1153056760913527000) (lf 116561319690324)) (node (node (lf 32439284441139) (lf 1135020364117164078) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101272277) (lf 9445795906519405789222) (lf 15101272277) (lf 15101272277)) (lf 3293453) (lf 98965711093812))) (node (node (node (lf 9740205152082650513412) (lf 927843788020891706) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916399665325) (lf 1008919579651063880) (lf 103916399665325) (lf 103916399665325)) (lf 15906676901) (lf 3539303)) (node (node (lf 12282175639) (lf 1144014371514466358) (lf 12282175639) (lf 12282175639)) (node (lf 57729796874249) (lf 950350791846445092) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946257) (lf 15033983134)) (node (node (lf 10920940892388331929636) (lf 1144052852273938472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 62127843418185) (lf 9445579720543152078862) (lf 62127843418185) (lf 62127843418185)) (lf 114852675792889672658288700) (lf 98966248226868)) (node (node (lf 64324987297813) (lf 7527109350565335220276) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 8781505966376422457404) (lf 1810643) (lf 1810643)) (lf 3457321) (lf 954875280852942924))) (node (node (node (lf 9887797121270128132100) (lf 112160387498060) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638576148527) (lf 9371900865823608832078) (lf 34638576148527) (lf 34638576148527)) (lf 62129453998121) (lf 3416479)) (node (node (lf 4093812749) (lf 1135020366399242318) (lf 4093812749) (lf 4093812749)) (node (lf 5302214667) (lf 1044951123436044330) (lf 5302214667) (lf 5302214667)) (lf 9224480056519836713138) (lf 138551552344110)) (node (node (lf 59926672416781) (lf 7600959372857044434988) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 7010510435711887654948) (lf 1745107) (lf 1745107)) (lf 141304358985967) (lf 112160790413388)) (node (node (lf 11437260579116744491030) (lf 9298113875234985246772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1024093) (lf 3506485) (lf 98966650945588)))) (node (node (node (node (lf 1089541) (lf 918828892184739884) (lf 1089541) (lf 1089541)) (node (lf 94905178124558541550665754) (lf 1008919578443104310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106994141370981130044981282) (lf 3342661)) (node (node (lf 114358941237384) (lf 112160789856296) (lf 114358941237384) (lf 114358941237384)) (node (lf 1663171) (lf 950362884595482632) (lf 1663171) (lf 1663171)) (lf 68727060930637) (lf 107214598701110)) (node (node (lf 88255274414891845003001860) (lf 94565516541992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 990906280989769924) (lf 6125057697579801018376) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023655) (lf 954875284275494988)) (node (node (lf 91277957943850287122137102) (lf 954865381221548078) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 581655) (lf 7010609516003201613862) (lf 581655) (lf 581655)) (lf 3293443) (lf 98965710602286))) (node (node (node (lf 2617319431) (lf 927840489486008372) (lf 2617319431) (lf 2617319431)) (node (lf 499771) (lf 1008919578711539770) (lf 499771) (lf 499771)) (lf 7047258181) (lf 3391829)) (node (node (lf 810731505810817156) (lf 123157383200820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5302198343) (lf 129756532932620) (lf 5302198343) (lf 5302198343)) (lf 69826572574767) (lf 15033983128)) (node (node (lf 1035927981061849222) (lf 1135019264605519912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967695) (lf 936839987327189004) (lf 131405666967695) (lf 131405666967695)) (lf 8523833403) (lf 15033983088)) (node (node (lf 102816619602099) (lf 15033303086) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101272265) (lf 9445579735936314867754) (lf 15101272265) (lf 15101272265)) (lf 3358995) (lf 954863186225037366))) (node (node (node (lf 110511187370119) (lf 1135009370880311354) (lf 110511187370119) (lf 110511187370119)) (node (lf 103916332548268) (lf 1008919579919499340) (lf 103916332548268) (lf 103916332548268)) (lf 1892455) (lf 3375473)) (node (node (lf 10268893333) (lf 954873082769211464) (lf 10268893333) (lf 10268893333)) (node (lf 114912455614601) (lf 1071972720797663268) (lf 114912455614601) (lf 114912455614601)) (lf 62129856716849) (lf 139651064250494)) (node (node (lf 32438747488267) (lf 918828887084220460) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858316945) (lf 8560036929110215540756) (lf 114912858316945) (lf 114912858316945)) (lf 139104664395965) (lf 112160387760204)) (node (node (lf 12685058227) (lf 9371783757939645825076) (lf 12685058227) (lf 12685058227)) (node (lf 1728715) (lf 9445795918614033694780) (lf 1728715) (lf 1728715)) (lf 3375405) (lf 123159530569812))) (node (node (node (lf 1216014781350232070) (lf 123159127982158) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 105015911309471) (lf 1144027563506401358) (lf 105015911309471) (lf 105015911309471)) (lf 13282160193960214593576) (lf 3539325)) (node (node (lf 999886538786652302) (lf 1135023664934125652) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8634004080183119200394) (lf 1153037514493132842) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727329169461) (lf 1135014320561684532)) (node (node (lf 103915728511141) (lf 1008918478260371500) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 8560081973902582349860) (lf 1744981) (lf 1744981)) (lf 140204310388927) (lf 138549069480060)) (node (node (lf 12819292339) (lf 1135006070466281524) (lf 12819292339) (lf 12819292339)) (lf 14832804045) (lf 3473719) (lf 112160790478924))))))
set_option maxRecDepth 524288 in
private def p16520 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x226e087889a8bdf1a042c9840f036217bc61c81e512e208fc61f81ad160224442ca821101a625b40268c0f12c130fe2078595130d303e0978b8c92e3103c2ca89708d031a0461d8681181e208a340c3c90bde30fc0f28c0f131609bc11f8987035a163414b860f0d061a0413c821112d930fe4b88c0f8816303a61ec913052d30ee1e088228c4719b43114c398426097a488c911115d30de069806301c50fae34081a707d530660f4825e9223102c48842798a7e102413c85170add181660c8604981b14fc13c823097d308441444ba988220b141b18be884131044142820896570dcc1c24419881610621c8c3bb0721167e001864f0b3d0a0620782808143018c0504b258762038a2f7c6790bdd260e32886448f2f102c1e184188c6f2ce45928147165518be341862e837f151c12c81be8bfb09f460645ef915e208c20885d101a6079413f896d12c204bc0d382831316145c204826901d6104407f879700f202244c184c3033e17b42f485ef0ca219b430c86370bfa1a345d48575073e0f3c19b439186ee0e4261ac399072e07f2154c37705512ea613481fd025e2582155c2ab0641198e332866296ef2e6c5d481d116ed2d465c38b51032e2e52619c4030ac130c62a38283185f103c2c9851d0b0530b6141840f0ba10e462848390985710442e84bf388222fca611c12f171d305630c85ee981b04bc0fe4c05833e1a242f5c6650bd5248e33a8610817b02f405b801c88df09142ab43d58822308a140c28108dd090e1ee83d504850176030805d0039248610f85fb123f19dc30245f98d0617e230bc6190c2d247634486358cca18d2118c1b70461246e208828317e516562ca891187fa1062487c4690905226e2288126872310041c8480d86ee30123c1c3fb06d6105a28fc66d0bf9146e28f851b087507960f2889a87d71a0c48841e58f0607944918411123a3054490853b07d6247c2c38251121e2032489cc0d0d01243e0f289230422244c13986e10d02243c34181ab1223183c14b43eb901a10440f28923042608444888913049a247460a841912420fac1fc8c1709fe246a614c37b0a9213da613c40f0a9a0a0c2c24be981120d1a48cc37707fe0e421c6c377072107960f2859712390aa6154838c922f0ddc1c640a5814a07020f2c1e50f070f2440641e5923a14740f285370f06103c60a841908360db41b5892107b60fe448b89190126160448d891f093e0a8c233858f0906113c5f44c2581b60b241d946e388ce1236225848283cb24740f28923081e0f042cb84190a3a0f6c2c083dd07ae106c371889b101a1e0c069836d06ca03fc1d980850919308629e82410aad24560db8bca837f06fc119424381ba04020f2c80d03ca245427c83c904262444121826f1842246c1b983f10166226c48e8411181e24846058c1d0cfa0e5c3288645070d30860f28915048613e4284892107ee305c1088912983f03a404080fe83cb079444d46018c321802609c6830d01302e1288c0a8dc3102428b82730add07962088c1f0822079448e83c10a5e10620f2c3db0822309448d81e504d209fc489825118410796075841118261b845f9823309ea0792612c91d0a122484287891109f2102c1fb8253182e244c611889a9827304c48d85090a1e099a60bc51704e6307233cc40b182919d633b86748c7f19e460b83868c4318fc33b8620982f19b43204c139136104460989230476305c48982731841305e44d8c17184709fc06e8bf2982f305c1324c2187e213e428b8c1d183f248460a891c983b102429d858b181615bc60dc675183319dc3424c13881e1474609854d123a165c2c182831135304e6098921182f142c12f4c158782303a609c54f04c9304623385808b8719dc2e14c0f87fa166420c4c0d8d06183a605c58b181314ec2ab45d181a62fca25bc40b096d0476017811c8b4f174433785a688df1534104c5270b0504fe088846f027d01360888c0904120ecc237804c9813044409d865b8a3e196a054c431086a02a40e342038392080a603c46917f530161fc8390809b013409e4c0380da05aa30ec64f0c3930065fc85c6894f121425342038a9e098a0f2c1e50406029c0e24bfd87720eca334c0390716031a09fc04d027d196e23783b2892300e424845b38ce216ca2b4c46717f90c76334866b0cb50c6618e831907d1158e2b183db0ad10aee14d82ba97ff01341d94bfd8af6132a5fdc0470279197622d810f03de049a2d0c5a10cb92fe633785d08bb7043c01d845d0255012614e80490686123623582cc8917122c24683e88ba7174c33885da8bb30a6c01d845d05710c9e33785d886430c9c1ec83208b6f193c2db461b8cd6186a2e5c10f0076117409444b98cd6172a25bc3f9076e105a049c4b7084612e2048c4550ac1003e048800f01252fde20583bf06da105a5fac40b06ee0edc1d94b238296050c591434b881a0d2a172c2e505b60eca2bfc57f08550bc6074801c85d70bc41d382ea89230a6c1c58459057511fe249849107d111f633b863e883b11fc20e847c869b0bcc18742fd85fa0d322d1c5a30c6d134613f899886b7103416282f906b60d1a1a5c2c50695133e2a38566895b12540b6442b89a210ac267423181ca090c10f422f84620f9c11744a9895212b421d4bf381d604020fdc26b036e07ea5f8c1b7047a076a5f7c1090239) (q (ReplayFast.packedGroup 6 0xecc06986d687a30fe41c7438b87160ae210ec58b0dc1086e10e83d1043515562aa83cd0ab516561e18594991304540898236990f244c2b94c85840a320e234813a825300cc0944c818b9a31fe2d6805098fb015463dc5ad0b9931e6185897498cf11a40a0404588d201140a04c01890a04325b6c4bd136d11b6236813a808f011c09c450388d22db2020cc01008113ce22384f30a0509ee139827a96db04f4009843a821700fc08544ad8b1a163c549446389ba118423d404180820664085c46302150e86236840c83f302cc5b641f783f20e840fb448f80462fba0bec48f02fa12b22dfc4610882319c2df4c77891211b419f84cc8b7f00a45f745af8b7e16ba63ac3c30f0531ce261857098e30d4c1aa8a5498df12242594c518776100428489168c870ed43214c298896114c29b4b278a7e3142590c0470b092c7e25e864b0a2e30a2030c3bd00c202e40714147828e05440a58155163d051e5908153028e2c9a590cc6f16412e4e09781e496eb0d7420a451188b6049a048c4010a22024448b4495972605cc5ba4169892a05a2637c14d16e931b61fa807501f131ae1fc83b7083131a62178433099919c621184cc8b0b0504292846d0b090bc626182bf05e619c42ba4081981a0204081cc0d020a040c06d82f098cf11ec30685ce810f0b2c0438346981b039c06c81008c0b3034302827886670bcc199464b86ae0bcc15f864a870b0d5c1c24c6594ee13044de4c63877e0db420d4c618a7a127c2ac4b6d89fe2db2321c3ed0546190a62fc3d30cf9030e1c380c303b519be25c85b484f722d413d88c68c4300e415d42e787da0bcc31084e10cdd0b7617382dd076531761da886898b3113462c45f7836e1f02064c2a31655030e4c185f68013032400480c298b712fc2b94c598896158a1b8c33f06e1315e29d825298ab0a7c1f44c5389fe11ba628c27b181506fe07581be8c3b122421d446f8a7a11ba2d2c5a50c3a0a9a119c54d0465313e26384c5087503a622a82b6811703a404580fe986f12f429d8c13186e15c403c826902090b3616683b28c870e0c3218314869b0fb41a686430705313622c82b29897087c305c60b0cfd31261e78312988f0afc3284c45810e0072621c2b908aa0c8a620c54704b2159a61fc5930a8a30ee28e85809873145c2b7445d88ba0aea61bcc130c5e14ec25e856d073a0cd225ac489096930be1428100985318d434485728a4f149c1428584984b0a0c60fc54d0b05302e25f857082d712540b543418cc213ba17fc47f06820bfa591c2bf06611a0e1e087828cef0f042cc84148ce32474197466f85462cac18686438c4e190a310c3ed0546188459544e9865e13a4333c5a30ccd15be29d856e8cdb03fc07582888cd701cc00e466588b20ada32cc2bf0669195e26083348b3f167c2d246558076117408746538a8a1602328c2f3065d193e01c82b68c9b12fc13e85728c9712f41974649806200d41c742af855e245a323c353093e18ae186832f0c5e18922fec5170bf90476224811c8c330fdc60541638822309209bc1491645042e0858136821b04340b14165821a0592153c299054d048608481208663101c198438786e60e1a1c1c37307050e261b983888adf10242b74571881215c22b6c4090ad915d62048574866f101c19b4335880e0cd2197c407065d0cce2038332823f042408f411b8212046a305c6190c150f4e32883d2874719441d140038cd6000a2d5c66b0b55172633885c88c4f199431545e18cca17822ebc6650bad175633685d4877319dc1dc461f8cee189a2fac6770be91676341859c81471a0c05140438d06010a301c6830c05179634185e48c1b183432c45bf8c1a187a2dec64f0b7916b632785ac883f19bc20f45bb8cde16ea232c65708c9107e329841e8b4b195420f43d38c9a0f4a2cec64907a50ee632583d28747191c1d140a38b7e028a021c5a50085000e2ce800285530ee41ff82a89807034c0804573881215ca320c40f0c811e0e205878297f70f1c61b40a5822a02922cac40f0b2912b60898c02881b04445fd42fd881a0bf2096c1130959043e087812c8257043c09542b385360aca15cc29b057113de1bd84f681570df40554127821e049a094c10f025104960878124828304440a041678226059a20bc40b082d10562058414827b044409e413b822204ea09cc11102710e3e1bb838e87270ddc1c942ff853e0bfa15ac29b05690ade14d82b6868f10341a3441b8816106a166c29d059905b6089816c82d3044c0b4416b822605aa1a4c40d06910d1620683448b0b103c2c24581881e16020e3c115038d071608a81c4838304540e041c3822a070a082c411020903fe20880fe820310440804583881e160a1b3c3bf06cd30462a28c2e8a47148c6144c078222301a580c0d101c5019601a8064820f10440834645858a0d8c17741038822040a121c285048519062928c108c7f103416283b28c53104460f425389fe094a1b3c40b06cd0e161da837307ee127c151863f070a191432086510cda19f4314855901ea0c5231fc3f701e603c42ac83150cfa18b6328862c84a70dcc1fb82530c7d25c64c1867c8d031144241463f8aae02cc31f46218c420b62040c081010a00721b3c3fb06ce105a2e8c40b0ba117be2f78c3b0d0124460f482148d031a042f7840f0b2a208a2f7c3c90bdd) (ReplayFast.packedGroup 6 0xf745148a1301fe016c15f80790c620cc23f2c44f0a6d1f8e21084670a2614da22dc3e507ba0da4156831e867f0cfc21541f388b607ca3f0c51d19561b823efc3c108351f6e5f08bbf032a2e9a0d4c1a90982067a3ebc26b08b91f4e27f82448f17185414b40d781ae034c143433b81f60cea130c96110321e2c63a867912ca258c5ef826112bd1f2623384890ab5081e1e4851d01a610442cb879707ae0f6c1ee83b31876012407f404d8096081c02647bf81a62dfa328c62f182619441ce856c89430fec64b425587ee095425047b38062031a3d3cc1b0c991de607282471601092629e824916011d8e29e824b01ca087a2d2c53b1815155e10483e7037d0d0e1a187de86bb0e7419b43438ef20d0c3e4835d07aa1efa1aec7e10cf21f8c12885570fca09cc33c87e30b1630e434486350d0a19d41a187c907820fdc652849f0fae0fec3b180d3082e0d745bf4343868619e43f1435d86ce01e41a7835d0f4e1f4c3ed84bf0cb10d0e2ab87e50b160d0c10887628aaf165c28e86790dc21f8c1ed82430b060a0c3e483430b1e1f821a1c7630f7e09ac1a187e518721a1448f87bf04d614f411882130f650d0e3ef83c1081614742cb85570c621de4370841b0ec60f5c1ed83dd069e034c1d98c3b01fe0af41a184bb00f20cd43ed45578f7e09ac29e891f04621ecc109876288bb14f46258556848b14f40db824508b9135e09782970c1e17e40fb4485922609e214cc2990b490d662bd842a8573113c15c42a7860a0b4c153432d8786106a0b2c4d7065a0d62093c17f03ce049a08fc48502c90106020811e996708fc1288972805b111c0eb802d023d2ce60128b3900a932962c58ca498f70afc3234c5b893e06ac45840998132039c07f43a986ca0ea2364c0d5010a03fa253c3530d9105ce0b984a68bef1f2c2fb87b497d3004400a808e80bf001400880c700bd2ece0db812f1731029e0e080a5014e038a59ccc7b021116be036816c887f10fc16a80010b5e0a9a590c0330c93114409544f5825e24a21dec3bd017219221e5c4f5038507ce0f983ca8b0b008402a4107800e023a06dc5851642036c083465b825e067a0f7c1ef17650b3632d82cc92cf097459c495d880215142b0495b86ee0dec289495984ea316a336c0d30cda25621d4c08907520f641ee8347076203fa4acc0d3020922a62a6858084c3259c33c89651032098410989588dc30f042cb841884c322a42c5824f0a760fcc13083d512b61b8434286750ab2127c4b142619152034c4ae856b049e07242a7826117d20c042a789630126127c5ea495d84d209bc5f9895c99630e5c60e4bdf8a9e0f042cb841907f6257c049849f0b1e09445ef8265115230b440c42af8a1a0eec157433386a60cca61bc58f16f103261da80c880bf0f1c02f42e786aa0b9a2c4c589186d0bc61a882f096f30fcc5bc4ca58a761562239c4730b3d0aae1b482aa894312842ac49198776246262ac37918a90d261af82f906910e3e29e84a119490ac6158838e995f002c00c80be88ab115415d438b80720e2a08ac1150222082a656c149021532ae1ed8582995311542298916994f176c1924657857e195a652c2490ab1310e621831e99471eb40d587ec99430dac25b460987a6182264fc4410241154e1868c490aa5311e1a88c46993b1d540d5876699370d542784c2187de308264cc1ab0f6d325e1ae8416992b0db425b466789e2199c19a4c938eba0d543b04c9187e615641e7830c991f198c33d46158b461852646c455056531864918296901b127c251879a877f108426643b7876e2032162c3bf058a0d8417445b38b6616a2624c2a109f218da622c365096d30be179805a88df11bc4df81ad124911be0d381ab12990d8e1a9865086970d8c1a5439b85e618bc2ce839b0ca11176625846e807700ec22e466583da0f2e01b812a821f00dc087404b827204ec025865a862b0edc406866507a10c4618883cb06290cee19d83e897fb115c095410f88ae043a041c08318892ece22d812a972304bc4094b2588aa1882580c15d0441192632480e291bb06ac13684c1052e13c4331861284f709ec5c888dc923b0a5c491855491631304199866709dd0cce2608332879b0f34624429d853a0de41d940d1877a02d458040ab81a202aa1d3c3a716490fb617782e9089e0aea02dc37307da0ee202cc3330cce13c2000c0590002016a364c4bd0ae6247419946c78d8e1b2400e46db8db61b7400e405f81aa017c07144a5893e129445843a986ca105c1d383a9068e0f9407f40c987da03225c8c26b04de235a5bdc2a10c6d140e08885028c9b0fcc63043758a2e1932051c375014511662078b7a871711641c5421d8a7608725bac3fb16e909fe0198124837f0374617411d84fe06fa084c10902390f461db83d08cef0ff433b42ff86ee2ff2037c3e900de0bfa315c2f30c55191e17983f30c8d2e1607584110a8e100c1f44b7f81d603fa5bdc379053a0f2428e83b296f309046304b398a16158a31bc3b707f2245a265c29f08660a742178365099505360958147828e18dc0a6815316f5132e26583449663130c37a4b29898212f437c414796722ecc0a28b84826f051c598813716f2053c594422b84560fa2598c14716622dfc0a28b9099170f241bc829d0a42035c1d9455b887616343a3851d081e0de414e86bf0792))) (q (q (ReplayFast.packedGroup 6 0x1dbc0a082730a2e19e42b5866d01a601e43c7814d0dd21a74253414d834e04bc5ca852b01361f7a006c515003607d42b58411001a10cc217842700261c5c1ea87070de6134c0a084c30d7e0f2406987bf053a1b9c0d3812f172a084c296809702990a7e14f837907a21c5c39183d5170a1c1c379874104e6130c10e86890d7e17ac3df86e700f2069c32d43d18ad60f0433c87830ede1c9439387010d3a1864139868d0c2e0944359824107a107d60fa84130e8e1a0c39444138036165438b898b0e2107d600d81f50f26165435641f58602006c28a8433085e109c00987470e3615bc0fa874b099219e40a083530d3a1d3425986f91652127c0d5827117da2fac4588bb517c6104c0c98791045a2f0234fc6cd093e1b7230cc729043a1c022b6c4bd0a2e15b22cac51d18d2309a2adc251194910e6609821c886f0a6c14f836b07f60c7a047c0170026023c3df41a3825e068c5c342658b1a18620bdc53d080e0bcc13240bf9836329205dc76f0e0d006e00d8515017e02ec360817b0e7d091627f8c1682f71e4c33c817b0822322c203823f01ca1d2c12282f307ea0a6c3a48595182e087427c86850c6e016c39b42458d4631d4392417b8a7e14f43a640bf84de09ac2b7851d0f261afc0bd86aa8177145420380bb0d7e0f0405f86b701ca0dcc1f886930f0619e435986c305e614f412240bb882214542198437087210bc2138793191602ec2ad87470e0e09e43468617047e1b9c120c1ad052d02ee3c986790d3a104464580bb0e1e1c3412083f705161c0463a869e8d3b16342c7874c817719e405d869d0c0a084c37f469d817609e43428675186e090434686170c0a0a5c0d683d104261a721e8cc750dc902ee33c87930e9a09043538c750e521bac61b81ad18c1006e36b86790a2a1b5c35486d90036003400980170816322c363826b080e1b6c2c7853d01761b441b983ef01ca1a5463a86cd05e6091662f8c3681770a6c1e88637017613e407283f7048a1b1230cc26f0a7e12f42b8456f8e8e1c3c06e856e817f0a6c006801b07a218dc28780be8a2b145435a456f8a421e3a0bdc3c102f514a62a387908a2b1b3c396840b0786034c14e85150a421c0a28ac72d08160f0c069829d0536145439586370a5231aa28ac7990e6209cc39683c301a6102c33c872f0b160a7428a856f0d0a19d430c84ff04261bea30cc7990c321cc23ccc6cf0f27034c22c4791882203ac62a478f88160f0414e476f8a4205ee20880dd0539059e0bd81668ea70fec20a464b8782165c29b4589857e0a8c3234107818e001408343d380962e6219ecc3d164d0c0e3448635188d0bc619e842a814326243cd83c10f0626044c68093059e0cc445988270752081c4c28991097a192c0508635163e1a244b785710a7e0f544b940a1814209bc4b940a184d220644c8827311660f544b740938b120bc40498303185a17443df83d504d201e413083d3014206ac198879d0f1a145c25f89590d1217ac5c9819e87a702843cc43038ede02861b681b101410a2e1a9849f0a76329425e86510ce5099662f864c81271624178875305160d9c3c9878f07ea039411f86790f1e1e4c19882650f36024c406864d0a7a2c1c5828b490cfa0f4c17983030f2a0d845ee475385e216243cc828b97ee0ff413283dd06ce318c659859704220a2c06984a585120402145c093116622b4252827b05162f522c4c67912f609441fb82f111561e44069820718ea0ea44be897512f225dc24f8353194a162433942f1903a209417883fd17ee1d4a178c367103e0fd44138251093e1d4c1788829194a19cc609821d10361fcc1d480dd10420d4c2c442f18b2e318a13ec53b0a2e09f417844b586ca0cb21dfc489077e12d24c5c3fb0dc10b365ff82cc8a230fbc4c541f183e214424c7c5f903f5262e1da838692d70da4191492187b61b82198c5ef0662084c490882692c706c45c649218662084c2c788248663161c49089630782262c23682610bde07940d3826703620cc44b7896b025e09345c643318b0e24842f78963131606c410a826703ca09840d383c108da163c1288c0f0661262e4b189210b0e08443f982850fc111b6207846d00960f8461d49638bde258a4b2c12f12c9261e102846c92c300e415a49219242162c2c685ef1319248649086791322163c4c749218bde2582248c0e109220bb2329c0a51715149649081f6827704ec23685250ca5259613b8b9a922b09ac48a49639312163c4c349619312162c4c542e185c2120a4a0ca6d0cf229cc2c78941042221ea4a0c67914e609441d48a1b12c625045308a710cf226c4144842b09822f5c4b082629283258c53683a914c229c44d881ab09820a5c30785e510f61efc03c819f025e25024b1c27113612586109887a909b2134064495f837e0f9c293491b8c6218cc23e851f11a730d41c3435d879e0d72426c63d0c5e311a40cc5970a3a307a3e1c59510991c2628e8597184902f605e838c8b2b28b440c8a2907f21654384870b096e234c3e180d3013218a41de80d1003a021433648198b2a28d440c8a330a76162c1fb821313a6093412984ff072e3074469826904de174450548198cf228b22cac33114590266069862901320172198c7c311a6034c48d8a0b01ca1654519853d0b2e0cb41a78c75142e0ea451082f3080e034c3cb8c6b18c6) (ReplayFast.packedGroup 6 0x195457982d5006e2bac0aa8377070224da022c03715d60a4c577403780022b6401b817f07c60f841bd837d008a07840e381c503fe08d2022c00115b200dc0bf8aef156a01140f680f7159501160008ad9006e05fc5778aed008a0f841f1823703022be455a83df07ae176c5798325061608fc4eb404580022b640e581cd159607cc57e403780022b6432e8afd008a000401b8ad8808b000456c8acb008a2bdc228812700bd0116565800115b2172c5798381008a0ebc1d280e307560e94022847105da2a7457982d506ee219a022c00115b200cc1f183e106ee0f5c0f78afd008a2b2c033812904fe172c22b81e703c22bcc57c856715de08dc1c08551148a091c050406780022b640228acb02fe017e55a80f715dd0116019837706fa07b407080c480830ddc1be80c080030004229837706fa038401880c080032a7402f8ac5007a008c02082cf000231f4102400182220e941d5800100820ba4227804507be017c1a38a9d07c20dec1bb83ad028a07ac5708469190a140c09e8583000a10ac15d84ab092d0106022800115ea2a7402f8ac5007a0eac1ef83470222008c0b783e1075a14cc0208af305a62ce40a28ae1190a243c2c1844b08562be40b28afa808304442988afd088e017c5628a9d00460ddc22782b9121e120c01c8ae108ce2b2c0a28afb03ae010202fc111153a008c6038ae1028a00fc08b400182122bac2478a9d158a00f40888001004601140b783e3075e2ad407f8143028a2b842348c83027a0804576805f00ce048421e844905c22bca033c1d10a622bf202fc06706ee171c2e685bb0b6e01fc03b8329060220141b7820d00bd050e54e8023022f3204102411195ee2a740118153040a173c30685cd0b5a16dc220810915d60004022816f02222bd408b8afb083a0b3c55a8143060201dc0338ac501360dc20a1ca9d05aa2bcc167837712c2114a08bca9d00460424575844102a608142e685ad0b9e18340888af508c2045c1478af909aa11e208bc11115ea015401e848f1589044616b8055007a00fc5628ae1081a0e8422f8afb09b611ea084ca9d004601140b7814f040a171c2e785c917f218342f8810915ea044457d84df031a06bc570818f15e2321457b844105ae118a088ca9d02122bd4011814f040a173c306811106362bda088ca9d02122bd4011814f040a17342d6837708ce045c1bc811100162b8401f8055059e0b4c15c8af2822f068420a4109953a068408b848d15ee042423382cf0831042654e81a1022e12340844117953a008c0a782050b9a16b40d08045022e10fc562818700aa00fc57084cb18ee042657b8a9d15f60a442644001953a0424575814303222bdc246800089972bac022816f022e2ad40c38c7715f613742df448d808a045c147818680032a740848aeb0046053c10285cd0b5a00020c8caeb0046053c10285cd0b5a171c5fc8191087e2b142468afb031a301c570448d829e008c10285cd0b5a107621f8ac507422b8401f805483230b3c0c842918046053c10285c717f206341488ae1190a2bc20c8caeb03222bec2338419891a10560228117030d0646011814f040a17242f885c717f201140b7818d15c211a42468af909b206bc0c8840d158906360c68cac8287008c0a782050b9e18341eb83a515ea10540a1831b829e139c16b841c851f0ddc16782d515e60c6c6464109821206ca102c04502de2fbc223844115fa14c457b41e588ce0de2084c3d7074a106454e820501360db41b58ac5007a0794011804502de0ddc63f85cd17de042421e82b315e508161eb83a5082d07ae54e81e582a6050a0bac37706fa07a43d94045836201120a8c1eb06090116575804502ea2ad2022caeb008a07920a1c53315ed01160a88143029e2bdc5708a9d008a08141478af0899314cc57f437986f60de4225861c89671224266448f813606ca229cab501e22b2a21fc03d00a90c162ae843e856b0f7c1bb83d718860ad20b2c30502c9110e1858b0a887f114c4ad443786122c3a219cbe717ca0c245a6442f804631f408d42a787f60ff4637422d890e065408585d3021908ae116822a82cb0a9c169861b0c760592213c7a903561f9a119c0eb0465104e1598c4d0fc90ffe6278c3e87df0fbc379800d0b2e1f7c1b2869a87df1bcc157869a804b009421f4141857e05021e8c3f70ab50a9e22182a6873707442794173888a05ca187c58d12b10b9e28e864a8563165c3f042af8996003214fc03303dd0a761ff82ae848b101c1cd41f586a622c202cc35300b105061da82e6824b324c3b3411387de314a081c0d300c2020201bc03703da0492036c3ff0561005e0898007002e01b408140ef888a123a02dc58f04ea169200dc4010a51004e62386310c3e0fd417984070546213402d80ef061d0036006801b0d96004c28a8433085e050426486df0d2a1b642c684bd03ea166436e825107ee0a2c21b86cc83eb1b6421984270d5219e463a84b30d3e2fb20a0c013086610bc0a0414d897a16342b9408f87de023a0a0c51d0b2e1334454408f849e0912009c6d7001b003400d86a1011e1a4a006c01b0a2a10cc21781f50ad60a7c00684c907821dbc33c856b029a004c38581410e19053625e8b30802719e42b580130dea1bdc0a0c69d07e60502009c67900260fd42b586c10d861a740a0c2510515004e009842f0782)) (q (ReplayFast.packedGroup 6 0x12e42d0811e8043025c1bb803b0002026c09e810d00d2008403b85b50b7212e42d585a102420254603844f15ae0acc01f82cf00a5025656d83d7082e0bbc04a8adc82430f5c04d8417012e0ddc08f8b1502422ba460382ef1632025616b8094824300fc0a2805517de0b3c21e82b2823f047c2228173042e080c090413d80020ddc01d83d7082e04340c5897e821b01a41bb803b08aa323459280330016007c1678c0703ca01dc2da85b10b560c9c02c810d15522b7c01f814500a904362438195021901660788ac8804b025c04d83b3027a2a8c58583df07ae0c7c1748417004a295416a8b1314d6025c04d83df07ae0c7c174841700b103f6034814502e208b202cc09b180e2b9c04b8aa300b2119c3408adb028a24f202cc3df068a2c5c52f84c11359009604b809b076604f45518b0b01fa0f7c1eb831f05d2105c03c8377004a0c2c0a18149029601644d481a114ae0efc0fa8183052a2c0a0a5c3df068a2c5c52b84c1135105260be800106ee0b541518b130e66301c0f28ae7162e06544dc414394b20a8c541413d876603f404d83df07ae0c7c04b82e9082e025409e8aa105ae2c340a1802506a20d5c53c873b03ca0d120a1c09715420b5c586809b07be0f5c18f8a6b18e21c8452f834503ca2c3c2728533162104f604d809707be0f5c18f830705a60b445528a6b01360f7c1eb831f012e31c43908a5f068a079455384e50a662ab207ec09b07be0f5c18f809705d2105c55d8a9715720b4c04aca5918e2295c02cc08911c1004628284f6801f123c007844f08ce120c16d83c50366025c008842b0afe0d6426684b3081e1f7c24988b701fa0b9417f83d7064618840718832802306cc04488b70a661f7a007c00f0366022400887df116d004600781b30112025c2338569084622dc1628482801f119c23884bb00f206841ac84b30fbe003c4df89b500b20c844d6400f88ce0d6426684230fbe10c4259842b07de0c844df89b5135a163c1a989c10362003c1428283106605bc60384830366259c1678bfb012e070c2988665002204e41858baf166e02545c14139967e2c7459e8095807e051459c401182de2e0459a8bab17a210cc01f814503a210ba007c467099a10c421a8423096610ac0078011012e120c1e282e9059202540038c5112ce201406383a6825306dc4a6812784ee04bc29241178cde01da084c2f30c1208c200ac3bb002a143429b40c5837e201200ac44f089a245a008c0150022313c04a405f8a8a017c062892113f503161f38127021203142bc8c02818b017c06283db024e1e5c4c941099242017c45f40c5824e04242a6805f04a215141318129124222fc1f38c0301a6153408b80c50a960f9c2bc80ff0f6a16bc36481390fb504a609383db0b0e1e5c2c7805f13f1049e02f89211081045e13682711395043e41e817b107d04261ed86e107ce06fc108880481ef32643cf407f925a06dc498406784220a1a02fc0670a8a153413180f700be01fa07bc54d07b61b8402f88d880ff0f9c0df83db0dc2093c2a5854d07c2103c42d87cb18060f2406985790afa18a402589a102da1f6c2c78a4880bf0f6c370807f00ce093c2a2854d04c615241f380f7037e070c02f89151806212a02fc3db0dc215342a483e7037e070c127854b07c2103c2bc857d02121d8c5e68bcf0c0e163c28f810f03ee017c4df410f909626641e4805f07a504262be85790a9a0f9c0df83db0dc2093c2a583e1081e06dc2fb884b13320f24069804b0c5205b408887da81ef0f6c37080670a8a153413188050422093c2a4854d03862344143891480ff0f9c1ed80f7021206fc03f4109842203de13480f704da042408741118b1e1f0a087c5450a9a098c033824f0a92070c48a882a821315142a6826300ce093c2a481c304d203dc48a83e707b61b8460188d081ef153407b892111b103de07b826907ce040406982710a9a20b207bc2690a9a231c42283e71805019e033854507b61b8448240c58afa15dc5ec40a18326065c5d2407f8dc22012033c54d0a8a0f9c033807f0202034c42f407f8a8a15341ed857914961e5c42f40678a9a15241f381bf03861514126826307b6019c0db807e80cf0f9c0df854507b6019c03fca2f109e034c3cb85790201019e2a585450a9a14e41ed826b04622f2c30385790afa147c5e681f700be27043cb883680bf06640ca8b530b5e2ef2022c6030c1d00de5638145159100960128443162900d61388273138d009e0148027158d00ce1bb83ab074a1154646803505dd00961838436800b03c4563400180022b640228005004a079c590402580022b640028033008a00dc57583df06f60ddc1be83d715ee00945798ab5053e2bf40ba81e715962ff41c08af9064a0c2c49d89e50296074c5708aed04020712012c37700022b642ec800505c600ec02283df07ae0c8c0c281e70ca90016022803715d6000456c8a9d03ce001457b805f02aa061455a8af9004a176c579402586160092002c00115b201140f38a9d006e2bac1ef837707ae1144298864915fa226c2ed8665000a2ad40c28af3064a2b2c57c830b070224ec4f2814903a62b84576820118cd017e57b800115b201140f38a9d07560e9432a8af305da0b540338151021e2bf402f8aca80cf2bcc55a803715d60f7c1eb8af9064a05dc63c405f953a000456c804503ce) (ReplayFast.packedGroup 6 0x21e0bc85df0bca01de5c8819a80cb1474612885b1066057461f81690a1603942a28c6d10ea100c2b28c1903622d92027c4310999010e2588c3280070554062888f01b6216c11f80031122164c61f88330356010c059884101e2013c12e8b4a809f208c0b4815d03622eea021c83310b608fc4258813027604bc5d3891116c5000e425885b04d608fc07286bd0d720fc41b9853d1066010c43a8003015e02c4409812f024e09040de860f0c2219d4610855909fa1264027887f01120d7c17c835b013e0c840438064809f180c110815f02c2179420381a90b3a01ec195859f08ea2372021c26b047e30dc33f802b8c2e090440940039096216c1358833029214f411f80e50d7a1ae41f88875102604bc09382410376183c30885f90c06170c23e8675186a088407c8b2b0ab2057c150802b093201dc19085b506be0da4001887f10d2033c161807b009e010a06dc155018a212c4198271111e06ac141854d01d6036c618889104a2048c05980f110822d1408a81b082470a0c07580c5109620cc138888f0356153406d8c311122094428e8c25032a061c091419586fe0024420852f03f1061e1418257000a078c5b341239066204c0d88c22822b095c5c88b9e818b065442d82851822224429e86bf111e147406e819910ea045420780c5048618a44af810501020f8c1f3812d1066022422d820904da052462e81911046094c2668841032e1224091809b030d06660ca8285182203741f883731122223c42d825101ca05ec43f80890209065e2a582fb0a4e12241914195850a03745f9419188d614d41d9406f880a01ba0c7c6bf10ea12a4619415582aa20141e08597030a1ffa0c6c23f04a2217a0c2c36b0ea506061268251118505f64c984ff138105b6126825113f505560aa817d187e12ec402867706da0d943fe816d1002213405987f682fb20242c7880682ef223c2c7889082eb24142c7890282e31f0c2c78a2e82ab055433c880482db0ff461f85930a8a142c17386e30ac105560aa87f5101214741288807100a06ac2cb8819115209a425d82970217127c30886130cea198c003810b09d505561f883730ff62024403880501ca08fc0bd859702aa2002063c24d018d023633a861f093e001c1c08c908117022c046801c82cf09b413a8a4682cb145c253414f848a19ca090c1ab03e901d603a8247094605740d281790bbe178c301862d079a04820a5c14f029629d425f89b282ab0d943ef414f98ca2a2a0a5c4c3097a26ea0a4c0e507ee04f2022c26b047a06dc14b8045043d050e0318482827b0e3c3058248824309dc3bc411f92260dd208dc575073e0f3c19b4117849a09444fb410194c6045c2cb867914ce0404534411790e6239c3cb83dd01a603fc03c832d069e0f0c532867914ce1c7c38e858f06860ea463180990136297452980e313560afc26089610356199c5e482d516650436489814c821713e423882e6820f06b461e4101935621cc53281ab097e239c128858b0a76040461e8570820309a41378c2b147503f625e853b07e6127c17986510c4a19cc2a940f381e62a0426089c881e712fc5b6402d878600b2077c251047e2772063c251108500c6018809e812b151c11b407387b20f740394019880e30ba005c00b0032031a02cc35705460c4202bc63f096501561f283dd194d014628e805f0b0501061b484b1064100fe13c824b0f4d00ee15b8392806f0f1c322403397d2041a016c0d301c5009e03f89288043069c14b401f8c6e193c1db4007893e163c2aa4005850608ca000c3b307be0ddc1eb809b004a00140008ab10076007c1914001800e008404b8a970136002c0138001157e00cc603802d028a2aca019ca9715760bbc55e84e305ae21aa016c02306ee301c2278ab3056600fc16780570b521724077881509462042000c0010065009e04b8a9707ae002c04d8abb07be0c8c1568001157a0b5c0a9880e800305f40008023180e07945598ac1007e05140ca80510b4e042a010c097152e008c04d83df07ae0ad404a82cf05de0c8c6038ab3007e051402a85a90b920104557802d158605440798ab6800f025c54b80230136038c01c82b5059e0bbc6038ab3007e051402b85a90b9206c41bb837d02de046c0e480c6800b00941d9837706fa001c00280390082084c06340058136025c1ef83d70646007c0718004803f06042e5400587ae026c1ef832302fa00040348301012e009c0028c07003e03c45638ad102e2045c220815317dd007e013806915362a64552817100ee16d425c8c9f039207540eb8a9f060a2aaa002c09700420f5c04d83df064605f40008417012e001400f82b505de119c25980891009007e0be80010602002c0f28059007e03c40138069159e2b1c01b8ad102e20b5c03b85b30b09001e01283b30136025c04a800b0072001c1bb803b012e026c0808001003e00cc60381e5000b00140788a9915aa03f4564401f8136007a080c09b02fa007e0788ad306122b3a003c3b307ae009404d8097012a00e4071800706ee00ec20b801f000a04040b88000803f0f5c04d8097012a00e40718007082e007c080c3e3100a03c407a8101159a08940b3402181e22a6200fc09b012e025400f800100d201dc2d88327004102561bb83ed0569008604d80970002043409e806906ee00ec0108a9b154e00a403b85b50b72)))) (q (q (ReplayFast.packedGroup 6 0x964f6899300de133423583b306fa0f8c5718ac90cd2009407f406f93b212ec244849300d2157c037807f96be13845b0406f89f2246c203837300de18f42f285f9033e066c0fb8079043203fc2ce80e705e619a419289e680df0e241c382a1072a0c941b189e680d32e842708ba280cb155c4c980af0dfa0f2423684591876147420785370c8201042418143059e2fec0328665091213142b08c3313da0f5c4f3862105ba0d4c5d58baf0616128c09c4041884630a4266856101120f7407f40298006015403b805100ae019c024854f0006015403b805100ae035c22c805f187612ec13483c90a3a0fc42ab862908de11b4096806f016600a40348a090e0a24b407280210c1e1844309862f0b8617d423e866301f201fc27c85050a0e07741c3838907fe04641ca83b50542287c2f78a1100820d8c50a407f8a6e11c427584f109320c246198a1480d30a5c30786110c2617942fc85f508fa198c03484f903b60e1c03f812f186901a629b847109d613c424c856118660f7407f80790112067c097893d06a6250a014c0b307e21bb437889a1124a26640728241036e011430786110a82150c2fc86030b8617d40fb821b01f22fc40ec8131026601a428080290b3e0334051406f87e2264c4e88929015e09045d38b971712183c308825f0bf211f40c1817f168607dc61a8bb716fa03c41c38b2b061605cc18e839a8093000c02a807700ae05b413180490b1e27ec05989fb149627041e4821108da253c0b881b7025e2e640528b5c8093000c02a807700ae0144033805f1876147402880d70792103c131816d16120ecc235837f042218a4237846d016204b45e38ba7177e06c4057819301662d5c5b5808901f6012403784b3055619940c54057985a04546168281010e05d445b81ab00a2017c61d83c90a3a103c45f86d50dae23440598987114604bc02b85370a0a141c1ff810f044a096c0f8855d0245043e5d08b5d15ca138423b80df174623841d982c70965015e097805100be30ec4c381ab079214742988641026a120c02b8223044a096c00888af113606c43e4810e80af2d74572856301be015a09ac12f18b230a4228822504b6048e45781b1021f12540d14087985a22dc0d58087021e045612688be821f22dc028805f050230ec4688987114604bc5d38b9701b7096c0d840558006161c2c9846f00ee021c108859302da161c0588055149627ec517826d036e135c4a740558b0e164c058816d07e2015445f86d311a20316059802e80ab161c2c980b104c605b4069805514122744496826d0226248c01040558b0e0fc413882970c1e1844301867500aa02cc0898713005d01562c389d901ca04f429e8b7912d208842ac89e702b612640c581890bb60154190848f01fd02c60b683f1138226644d0817d132606dc07287d6815f13d44e8408782da0fc46168905117e22dc36980b3005e01ee10888d0805f13fc1388297123a183c308849f093a126c2fc85f508fa076c0ee83870a220e240dc802f186a04d414c40778426000a009c23f049a004a032c3c900c6120405380110875004e10989d88007000c00987670e9e19e40324075847e093441d406580ca163c3b440658cf2327438485970dc21f7c3b4875b07b60fec1a78c3b0ebe12ec24f8c37191e13ba02cc23f04a21f3a009c0030ec900265248a3906aa28fa001c3f102aa000c38486790782165c1d48c63030a106c15886e1069e0a141ed8c3b0976016400980090b1e220c4368879188e0afc1da82a30c6618ac31184e105b100262cb83c1030a106c1a786e107b630ec25d805900260ac4134800880272204435889510ee14f400940098b2e30ec25d8059047e03941f8837f06e60194004826316d602cc087884280cb08fc0728597187612ec1f8837300ca13e403a80af016203c403b8087076a0a8c321834d093e220a03bc37310f220bc42388710d621abc431853d184211740d58407076a0afc339867d0cf606f4317859d1306198c19a82f505ee0e0c278807b054a11ca03ac51d06fe165c1e0841306e601d403b82a3010f21b40bd886480ef165c5b781e917b501d643c8863184225c428840658b2e30ec17386410ce2120a02cc85d10be215c429858910a9000e0aa80030a3a161c61283f102ee223c42d8545187e08fc10488330356085428580650b8217142f285e10c4e01dc0788075066209744b380430aca1264244887507b2036c02c8ba910d101d62a28209109620cc28e8c2510b6223c0ae807502f2128c06240778a16161c2a28209109620cc28e8c2510b601dc0ae833104ba259c02184af010d01de61f84bb182209a403b40658a3a161c612885b047e05dc61f854507e20dfc2858065008609744b388750aca126424484af07b2021c07880db175221a464682a3168d036e25d888f0a3a21fc266835305e6190418985370c4a0f143178c4710d1021e28585450b0e15941ec8c3f091221d435d86bf0a3a0dfc04383ff175200444348c8d03c60a8c5b44087911e161c28e887f099a05043208869078a14da032c88f106606ac2a28209109630fc25d8c1104d21474612885b047e208c0ae806501e201d406284a3010d031661f84c70a16151435d851d10ea063c201801103be159203ac83302ba223c43f80c510ea0d4c03a40c58a1620cc61f84bb182209a42a28c330932) (q (ReplayFast.packedGroup 6 0xf60188041007a019c03f402d80de00b402d821d116901fe01b87c3011e01de10988c0806f14ec2c5825107921e0c1f8806f093e0a2c1c28ca50ce6304c10e88cd119212d40318533006d01be2c588cb113e0874139810680cf14ec2c5825107921e0c1f883a90cda174403c82690426015c032892b13de1f0c4ca812f098631cc0d38c0480cb14ec2c58065093e0a2c65289cf087219ca032c9e3124e2734083856c80af162c12883f109fe32c462b403d84a200c41e480410f0600f446b890b11de22f42c7849f035609c448e84ff0426231201ec25107921e0c1f883a90cda174403c8269042600f43e18a7112aa271c5008a7f025e02cc27f82f31236015c01085870fbe318c1a78b2314b5015e30786110bf211f4469403d8cda01e41d4825107921e0c1f8858f1282127c01e80b309fe155433e867f1306185c06483890542015c031836d18c614cc1754057848224e2020c0310b3600940208905151e2a4c51787bf13820224023894f097e10ac0978bb8808309440208057185609a4237806500ce1f0c0478069842627e2033cc3d00b501964cc808f0426264a02bc8d1011e084c45f404184a20fc451887431522084c4e1846f018a27f2018c3f100620f5440288091016201c1e0878304a21ffc24f8ca5006719cc609805b0fe900c602083c10f0600c4404884f1132225443c83a904e6145c2c6842b01e6220c41b830f163e0d4c346886d0c2e0db45a7881701ea0902018c3c10f060fc412880310b1600cc1d4804900a61f0c40a883500ab0fac10e40538092162c128804f00b61a1434686750c2e0f4424f805184822042027c58b105e0a2c418404984ea09cc4154033900e1fe401987fe80630dfc44b880b10f6163c1d4849f110a10ac41c8353098206ac62d84ef0b1201e4330886f16fe02341b680d916e600c40604041804a212c4498891111e08741398251005700ac346403d932e04844f94033843a00b624f80be805306ac0174025895a2a3c2c58a908047034c31480ff07ba039c2b2856100ba060c04e4003850603ac11c400180060004011837f001e165c28e821300be160425d877d18ea12d463188c111d623d447180b31099008e00180010046165c109805106fe003c03340238b2e1474109805f0b020dfc00780230b1e009433c85970051009628e859700be16042108423099a12d433c877e804714742cb821300be1604028837f001e0094011867900531dfc01484b5085a013a014c597079214743bf85130fc60b9c63184828047003c2cb80510a3a017c2c08025097609a41e4854f04a2008c14b86130216198c014842d086213345ba84b50eed00a625d85970a260b9c23884f1069e0cb2012c5970502108421184cd130e008c25a87710eea06cc3b6812f172d008e0d581ad1139003e2cb83c90a3a103c0698207065a1e5c631836107ae0f741d980ff05be084c019802c801709ac00540018002000c03b877b0422109c1f88c2d0f6a1f2c3d487c10bee02cc126800f09fe1fa46088c3f130e06cc3c3812f0ca62d6a009c1ad0f0d002e13889a28003000400183c90a3a15ac1f8873d0e7226fc0058a4901ca08fc136807713f202cc009854f1822164c61f84bb12060a14012846f129a1f0c2c8812f001e06dc348868f09f213ec28081f7024e16ac29b85ff0c02150c23885d70bd6107c0ac8157033e14642328023007a0b0402940258b2630444fc8a49137e0a144a6813b0f8604bc0db8b63014a2e72009c0b30016292411f83f1151e13fc108800f0f85002e61689028013093407740018006015403b805100ae0124009802900ce147402b801300a2035c22c826900be30ec1e4840f07e2155c314846f08da04b401280b3001613e428285070a6201040048a090e0a24b41ff8a1f00d203840f9813703620194266846b076600041f180fe80cb038407284f9016612ec1f884890926062c2af806512d6285424882f306a60af419786310c72170c2fa847d0032305407c81db03ba0e2410c830b0336051459740698e0a2fec0718a11013211dc1aa8b7080cb28441c5884d064a2852004c5310a0e141427c845907921474207800f00121c541ff4009926204bc25d8065099a11ac1d983df15ca0544004406589761224249800989f224c4097891b00d2157c03f8931147e00244b58491147a0af41b14009871628e4004832508ee0dbc5d6404193422664007c1b717e2030c2f98399072e263a005c0b30aae0f24236805101ae116402f8c3b097609a428e840f07e20dfc29b84710c8201040a18483014e038c0088665001e002c1ff87c900ca287c2b08c3314120f5c1ee8a150c4203941d982dd01fe0bcc1a982bd00f20cdc31886390c5e170c00c8c150cbe03e40ce84ed04320c2c5e840658a3a017c00882cf08e2155c61d84bb00a209a4207837f07fe1f242b185611866097c1eb83dd0c420b7407f807900ca04bc0cf85e70bd211f42ea851f02ae07dc61a81d1070d01960b7893d004e250c1a98bd117a60c2c09c400f8a3a00442ab8c3b081e1bbc4d0899907fe1f240db89b50ac230cc1eb83dd135a0b7407f8353001e2f0a012c557079211b4237851d00ae004c02880d708b209a402f8c3b081e0fc41bf89930dfa27444ec80af1252039403285050a0e0ffc4f68531004a02b45fd80e313c2026423b83551759) (ReplayFast.packedGroup 6 0x10ac53c812f0986015a024c0890f7d00fe014888e806f26fc014c001005200fc01b8049120e22fc126803d00f5012645b8037807e00a400080370092019410880250b1a034c144810500d61ed43e086050f9501ae13a858d0356022401e8a1f14120a5c489826480cb01241088a4d13fa10441e48289146206dc6018c0d07c60704025896512a101264e1858d132626843028211133100de01f8029009201941ea82750b1a06ac03487b5006e1f02034c4bf04ea16340d587bf00f20224034824d007a24b450f80210c1e18bc609814d06ba15c201ec2750b1a06ac01e4069897e27440578c0506e901960248029007e006400089fd07aa09340d580d314622dfc3f58089085629ec4a88047098204bc02bcb9501b62e92024c029007e00044e1858d01a6264c12680490a2e09cc5bf87a9011226d42378c3d029901262688c2a807f084c014c805000200a401f8075112620cc42d858d04ea06ac19e403f805200041ea88931066210442580490b1a06ac01bc375049a30f2014c0190002224c419858d04ea06ac014885b047e0cf2014c833097e06ac13a858d023a212c1ba86870d12147c2f58813025e17f40cf80cb00f22dfa013c6050f85009611f824d13b1006600c80250fda00940008027003200a43e687ef04de015c10987b68053009400c8766804b0094013801900021da43f887cf00b200a410887c4805309bc2c682790c0a1a3430b824100d100960148027004a006401f8065042209bc02b803f0b1e0944019868d0c2e084c01b4065807e1e8c13a805704261ec201fc75b04de015c03282510eb609bc2c78033010e00fa034c2130f0901961078756807f14ec204858f04a20f041f883730eb60394137875904f2145c01f86850d121a2c3af891f0cea0ee431a84a106ce08841e8838f00d61d84092875d180212f415f83b50bba0e8c19a85bd019e01f2014c0190002009c3e8876b0a7a163c10987bb0226094c3398399072e17e40fd82110f8d009e00c80290fda00a4013801900021fc4109804107aa1dfa020c7b9049a16343e2827319461eb401ec11f052d00a60138019000200a43f782130f6e023c3e183d50ef900a60138025003200a4109803d04221dd40478772807b163c12885d107aa00cc134868d00ae185c01bc0f7052d00ce10e805b0f4100c603c878d04c21a5c34c8093043a12fc04586890f2a18d41aa8658805300a41ea801900021e02014c027003200042c7825107e21a943e382130f7602cc01487ae804f006401383d50e9d009e01380190ed1009e00c87670032009c3ac858f04a209cc10e868d0c2e09043a84027803200043b54025804a0844013402b84de2692013c025000200643f487eb04261ed404787c0804b1d9400cc001006200ac01280270422006413d890d11b608fc48488a511aa1634017c4850481006663a83f106e60ea4109802f0812006452789ff14de29f43e180e504de14fc08440198012163401980e50a7e00645118a190132099200cc53f01ca09e4302868513d600644f840338b1a29044998a0d097a06b41398517190e0a5a017cc7500cd009e0158025006200041088027005e09ec02b803700ed00be29d825118ea0fc41d4802f01ca09bc02b821300ca1f0c4f7808d13d100be01787c30426023c4ed402f875231d41e48041011e09cc1098064804f084401380e504a231d41f8802f11de242c13d8c370b1e19fc30b8241114d00be63a83a901a600bc2c3879707ba1292017c373005e1f0c109826b0fa62802017c9410c9a05ec33f8a25128e185c1358240804f09441f8871914a2084c2c789df042224d40598a0f035a00bc4d34025805600c400080250066009c5258211042628bc30289fa804f00cc0008025005600c4128803d01ca09bc02b821100d2009c10989d0804f09bc29d821d0d0a1a3448f8617043e09041098026807b084c4ec808f04222822019c00115260004012802b0062293454880e50a7a084c4fe8951035a01141088a30805700c401583c1007a0634019889510be202407280a280670f041f8853b0b1602c4072826f00660274403408d80321a1410e40338b160f043c1808d0ffe00cc326408d84de162c1e083f1011a016c043c1ab187901462c5808704de162c423821d0d1a185c02840b190ba01fc3fd40a38a7e0ea4441878304ca026443c409d875222043c1883510ee31cc04cc0190d0902361d48783009d021e145803f109101fe2c583a910ae1e0c14588548083162c46383a9140e1e0c1458a04807b00ac1e0803100020fc41b9818d10c2226444b880b01ca163c1d488850f0605ec4a0402b80620004012818d1122223c449885b04de015c420802b041e212a015c26f00560872018c0010062084401883c900821e0c01e806700de235448488bb051a09cc2c681ab097e0dd434386890d1a147c2f58617114a04bc12081f7033608ec0da815b045d01be1e48783075219b42e8842b00f2011c134821300de1f0c5378953138a29f44ff812f034e130c1268ba5172a099c0c1809b16822ed41848bb080df1634079806f049a27544f5816513e101be2c6806f00fe145c511899b125e0ccc30a802080ff16342538573136e0fac4a2406f8b1a26bc50c893f07d60dd2033ca37152a243453989c9075219b40d58271150203cc03c8957066604bc31c8c15033d))) (q (q (ReplayFast.packedGroup 6 0x24445c6401598d6161c1fc86e10cf20ea43418c95002600441fb80528027226441c888510f621bc2608c7a801b0f541fc86e10cf2031c00487590eaa00f43b540098cf2031c635858707f21b841d48683192a002400680118116213a006c3f7009e016c342867507a2127c01e88468013214441c888510f621bc0d5827109821e2c62340058cf22224401888b068601ec12883f707521a0c43e8101093e0a2c44687090b2e1b8442c83db01ca05ec61d80151635000e00180170422084c00288bf049a240c4688009120e00f445b40098426001445f88d1120600444828175114606b4004801b11b100260028903114606b4109801102ea241420788bf11a2093436a8377079222dc0258271025e008430786110c2617942fc86750cc607dc0da8009001a008c00980b501da02aa009c8a3116e04bc36b877b002601e404181a911e5004e45188b7025e07dc109805f0a3a103c45f86d70ef60ddc1e4801900260ecc61d852f0a660094112822716a205fc01780e100ba01cc1c6402f8dae027c0a384c111e60ce4165866a804b2e945d084c108ee23cc1a588e08047099c4b14013897615ec5cb8ba7002606c40bf80e1013e2df4596834f02a613c200cc8a3116e04bc0fb8213117e1b5c1e480cb0762035406f81fd003a0e74009857b0a5e0bf41c9891911e60a8447484c10c8d004e5cb8ba716c606c40bf80f1039e2cea006c51d183e14bc04a4009917e02e403688e9000e13e40e881d30726176c5ac4005842200142b580d304260f240048061001a004c05d87050031004e00282130012003406980610ad6004c39f873b00330a240404013804a00f44d0858d005e1814494400d8426034c314806108220ddc1e480eb185601243df86c908de012c02b8079006e093400680690026145c268400d8ad610ac00689bf00ee1cec53c801d098602d405582231749004e02b80490b1a01a414b810d136900263e087e70f6a093401e87a8800b08441e4800515221d1c3a287eb12a2040c0d6828901a618a403087450e8e2a44208837701d601243df86c91386012c00c8a7b085600742608b95012e0342002c21301a610441bb83c90a3a30b400283b30012098c09f801300c211bc01d80230f8628bc4cc8a0902e20fdc29e80e504da0a5c09e860f0c2225b43018675044230dc2ac815b00722852011c46f01a601841098c2d000a098c004802301ca018c29e8043137e04a44fc4063938227ec5d9894e804730b40118a488077084c1e481c30796029c052842500c6246401d404384d603941fb858f0a7a0a5c022860f0c22264c30186750292088461b855912d2056c4f3803989320a74095818a80471e4c61680750e2a24c44d08103025e2e9c2bd8533174a2e842608477147e28e4044834a80271f043f387b50f961fa404c80130037039429e8044802f2a0c47d8343010e084c51389f5049a005c543803d1371005e39a8733042627d41268949035a289c0698629079230b402f8a431372039413581b7025e049c0fb853d0bf617fc2fc8a850bea247c2f5860f0b2630fc10d824109760574198819f00f203fc073805d01c602b401184f903b5000e44788050eca221c35f86bb00060f5442d8833047e09b40d580171126163419e401781ba18a41ea852106ee1044142895f0486155c0828191010a022403584cd011a00e2001c805111e212c00188930b1a09cc00b8841102600bc42d801b1066224402d8251020d00be139858d005d005e126803d1065000e42588050eca223c409800500060852002cc310085000e4198271025e143c0d6851d112205dc12883f70482183c30886130bf219d433181f7036a148c0498875093e30dc2ac885b0a720a0c61380050006095c00b816a81271aec35f829d055221a423b809310fe02246278348813b06ac3d7404d91ee239402688ec81230244544858d151900562cb851d078230a4153401198a20a6c1c8850908020eec1bb840f0a3a304461f85450b26257400a85370aca1224320809d002210ec65780df05ca1b8a04ec223014902663f4858f0fcd02565cf8b8f16ee05fc13340938982326a047c167011d02462c5858f1515023e137899e80d70eec28780bc8087010c035408d815211fa045c88310f2013443640718f8601c4515828b143901361398b1e807314841dd8377009900ae13a802a8037006c12c850f01d60ddc2088547007210046288319099d021e108888680fb130c1818c7280f722242c7888a80e3044451540398a8e03ac12c8c8900710136026820a8073104420080eb06ee151c1f4839118a200e428483bb04b2310405b80e9091632a428d8163003a01c40f1809480d7164c2a2851d08220ddc1dd84010a120e4462880910aca14dc32781e905ca034c03540778f8626fc097894c80eb29242c78a4a80d7017c104821480870e4428484030b2615140218c190ac901961268251140500be11f802e808f011c507826d1339015e13a82731331011e138826b134d00fe13a82730f4100de4e889ed132600dc28b84c3015e17b42f485eb0b46147c344811b03f900de4f68993098602bc0cf40298f8e09c43d740199462254409789c28003006433c803700020064014803f1206084410989f9049a2a443e180471492039429f8128808f1f0c23780d3042627e41268a9116fe1f9c044894d008e) (ReplayFast.packedGroup 5 0x19d41868c49000d002e635858707f21b84109800b001a1edc3f7800f0422009c3e6400f84261edc12683f90dc21fbc3d582750cf21fb4635858707aa1f0c10e868d0c2e00843c4400d801631ac2c383f90dc2084c25b8679001a003c10880590512098c336803f067e2f5c25f87a10f4618143cf400f80160034109867907aa01043df8c2b07aa03ac005800d07f2034c1de8c6b0b0e09441fb80330a761a1433a83d11812095424c849f09f20edc05a8031001e1e9401e87bc801f18dc25b83f906ee102c18b822b07d208a40d98188801b31ac2c383f90dc2084c25b83770cf20f0403287f107ee003c108800c801f02743d7834f08160f5461587bf005201e414b860f0c2218bc33a800f0fb2127c62d85590fba14e419d400f89420d9c3ee86570fa900363dd87c70fa2039429e809d0089002e1fc80d3077a1b846358c75192a0abc3148315042202d43368085003a10a4297801e8013000400180050cf20d0c63a8101001223f447f858f093e002c48083d10ce6304c10e8211119d002e47e8c75020219e447f849f0b2e084c63187df096a017c46f834f11e230ec15f82f3097613a423b88a0801300041a18003000a19e4108800f0752084c08b842b02960024131828917ae023c02340098002000c33c8343000a08440078213022e0244615826900121f0c5448a8b129601544dd40098422003c33680790cf2084c08b8091075231d408083f5001201c4037828b007a26ca004c09118ea04040338a77137a0d4c62d40058cf200141fc8c6b096e1b842c3834f00121d3c4038809101632841b287ff01fa2002004cc6b0b0e0fe43708679001a0634004800b0ece1d6c64e87550ed609bc19e400b8a4203745fa83f90dc212dc1788c6b0b0e0ddc33c83c108160ea43418c95041e0b34131800b112e217444a8835110221dc435853d04de01f2005c3a9031a0d3c0058011106e217c015888310f221b429f807c80230ea41fb853b009e01fc0d58275097e2c9c0728bc50d0a026c48f8b5501420882005c8991072221443d886107ee130461b80e50a7a053a004c679001a0634635858707f21b8400487670eb61da464e87590ed609ac61e8032801331ac2c383f90dc219e41d48683192a002444b87c30016217444a8835110221dc435853d00f9002664a8683075231ac2c383f90dc219e400480110a1e2dec00940118d060ea40c680110d060ea41e083f700a201fa006cc6b0b0e0fe4370867907aa003441a88970f8600d43b3889507521a0c64a853b110221dc03e886a801b0f541bb86790782102c006850f076e18dc02582a1002a1d443b48c9d0eb21d540d98251025e)) (q (ReplayFast.packedGroup 2 0x31d433c8213030212dc1a78c6b0b0e0fe43708007001a0fdc33c83f90dc231ac2c384b7069e084c0c08c75188a00b4003c8ef121a23e445e83f5093e0bcc26081ab000e0d02007c77d001e08443ba400f87f21b843c086790efe084c0c08c6b0b0e09cc10e868d0c2e09043b6400d809a2352003c49f0c3e) (ReplayFast.packedGroup 1 0x2000c00280090016003c1fc86e10cf231d46228c950422001c3e188f511c6242448588eb04fa22e2003cc95188a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16520 : (runProg 6 (evenMask 217) (s16520,get4 s16520 0) p16520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h70 h78 h84 h87 h92 h96 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u14 Z780 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z789 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z791 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z793 14) 16) 32)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4930 u12 12) u15 15),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1388 92),(R Z5649 u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 Z2361 109),Z3579⟩,⟨⟨Z328,(R (R Z5038 u12 12) u120 120),Z328,Z328⟩,⟨Z1611,Z5852,Z1611,Z1611⟩,(R u124 Z2668 124),Z3880⟩,⟨⟨(R Z773 u80 80),(R Z5302 u15 15),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1943,Z6458,Z1943,Z1943⟩,Z2966,Z4484⟩,⟨⟨Z1134,Z5486,Z1134,Z1134⟩,⟨Z2175,Z7468,Z2175,Z2175⟩,Z3258,(R (R Z4783 u8 8) u15 15)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4959 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1490,(R Z5689 u120 120),Z1490,Z1490⟩,(R u113 Z2506 113),Z3653⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z5202 u15 15) u84 84),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1731,Z6002,Z1731,Z1731⟩,Z2749,(R Z4008 u8 8)⟩,⟨⟨Z908,(R Z5325 u84 84),Z908,Z908⟩,⟨(R Z1992 u70 70),Z6781,(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u124 (R u107 Z3035 107) 124),(R Z4630 u48 48)⟩,⟨⟨Z1201,(R (R Z5537 u48 48) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2224 43),Z7534,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3328,(R (R Z4814 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4986 u12 12) u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1523 32),Z5736,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u49 Z2526 49),Z3710⟩,⟨⟨(R Z507 u78 78),(R (R Z5243 u15 15) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u43 Z1792 43),(R Z6090 u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2797,(R (R Z4108 u12 12) u120 120)⟩,⟨⟨(R Z988 u87 87),(R Z5396 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2038,(R Z6956 u70 70),Z2038,Z2038⟩,(R u45 Z3124 45),(R Z4704 u48 48)⟩,⟨⟨Z1301,(R (R Z5579 u48 48) u87 87),Z1301,Z1301⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7627,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3451,(R (R Z4844 u8 8) u48 48)⟩⟩,⟨⟨⟨Z178,(R Z5011 u12 12),Z178,Z178⟩,⟨(R Z1567 u96 96),Z5822,(R Z1567 u96 96),(R Z1567 u96 96)⟩,(R u49 Z2576 49),Z3827⟩,⟨⟨(R u92 Z605 92),(R (R Z5280 u15 15) u48 48),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1875,Z6350,Z1875,Z1875⟩,Z2851,(R Z4254 u84 84)⟩,⟨⟨Z1057,(R (R Z5426 u48 48) u87 87),Z1057,Z1057⟩,⟨Z2080,Z7211,Z2080,Z2080⟩,Z3205,(R (R Z4744 u8 8) u12 12)⟩,⟨⟨(R u92 Z1335 92),(R Z5620 u48 48),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2323 109),Z7795,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3531,(R (R Z4890 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4935 u12 12) u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1395 92),(R Z5658 u48 48),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3595⟩,⟨⟨Z335,(R (R Z5043 u12 12) u120 120),Z335,Z335⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5858 u120 120),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5308 u15 15) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,Z6598,Z1959,Z1959⟩,(R u124 Z2984 124),(R Z4498 u120 120)⟩,⟨⟨(R Z1145 u70 70),(R Z5501 u48 48),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2180,Z7500,Z2180,Z2180⟩,Z3266,(R (R (R Z4795 u8 8) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4965 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1496,(R Z5694 u120 120),Z1496,Z1496⟩,(R u113 Z2510 113),Z3674⟩,⟨⟨(R u65 Z449 65),(R (R Z5208 u15 15) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1768,Z6018,Z1768,Z1768⟩,Z2768,(R (R Z4056 u12 12) u15 15)⟩,⟨⟨(R Z932 u84 84),(R (R Z5347 u48 48) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1996,Z6801,Z1996,Z1996⟩,(R u124 Z3079 124),Z4648⟩,⟨⟨Z1208,(R (R Z5554 u48 48) u87 87),Z1208,Z1208⟩,⟨(R u107 Z2230 107),Z7544,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3352,(R (R (R Z4821 u8 8) u48 48) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4995 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1528,(R (R Z5743 u48 48) u120 120),Z1528,Z1528⟩,(R u49 Z2532 49),Z3733⟩,⟨⟨(R Z511 u78 78),(R Z5249 u15 15),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u107 Z1819 107),Z6178,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2834 u120 120),(R Z4208 u15 15)⟩,⟨⟨Z995,(R (R Z5403 u48 48) u84 84),Z995,Z995⟩,⟨Z2046,(R Z7005 u70 70),Z2046,Z2046⟩,(R u109 Z3143 109),(R Z4716 u120 120)⟩,⟨⟨Z1307,(R Z5586 u87 87),Z1307,Z1307⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7672,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3489,(R Z4853 u8 8)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5024 u12 12) u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1572,Z5827,Z1572,Z1572⟩,(R u113 Z2605 113),Z3845⟩,⟨⟨(R u109 Z659 109),(R (R Z5287 u15 15) u48 48),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1885,Z6386,Z1885,Z1885⟩,Z2861,(R (R Z4300 u84 84) u120 120)⟩,⟨⟨(R Z1090 u87 87),(R Z5438 u48 48),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2088,Z7258,Z2088,Z2088⟩,Z3210,(R (R Z4749 u8 8) u12 12)⟩,⟨⟨(R u92 Z1345 92),(R Z5628 u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2328 109),Z7829,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3539,(R (R Z4896 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4944 u12 12) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5675 u48 48),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u109 (R u107 Z2421 107) 109),Z3615⟩,⟨⟨(R Z350 u87 87),(R (R Z5049 u12 12) u48 48),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u32 Z1634 32),(R (R Z5865 u48 48) u120 120),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u113 Z2718 113),Z3889⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5314 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1966,Z6650,Z1966,Z1966⟩,Z2989,Z4524⟩,⟨⟨Z1158,Z5508,Z1158,Z1158⟩,⟨Z2204,Z7507,Z2204,Z2204⟩,(R (R Z3285 u48 48) u60 60),(R Z4804 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4972 u12 12) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1514,(R Z5701 u48 48),Z1514,Z1514⟩,(R u113 Z2515 113),Z3682⟩,⟨⟨(R u14 Z477 14),(R (R Z5218 u15 15) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1775,(R Z6042 u70 70),Z1775,Z1775⟩,Z2780,(R Z4091 u12 12)⟩,⟨⟨Z944,(R (R Z5368 u48 48) u84 84),Z944,Z944⟩,⟨Z2018,Z6824,Z2018,Z2018⟩,(R u124 (R u92 Z3093 92) 124),Z4672⟩,⟨⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R Z5565 u87 87),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u107 Z2239 107),Z7554,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3372,(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5001 u12 12),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u32 (R u14 Z1535 14) 32),(R Z5749 u120 120),(R u32 (R u14 Z1535 14) 32),(R u32 (R u14 Z1535 14) 32)⟩,(R u113 Z2552 113),Z3763⟩,⟨⟨(R u107 Z542 107),(R (R Z5253 u15 15) u48 48),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1849,Z6214,Z1849,Z1849⟩,(R (R Z2838 u87 87) u120 120),(R Z4232 u15 15)⟩,⟨⟨Z1002,(R (R Z5411 u48 48) u84 84),Z1002,Z1002⟩,⟨Z2050,Z7083,Z2050,Z2050⟩,Z3176,(R (R (R Z4735 u8 8) u12 12) u84 84)⟩,⟨⟨Z1316,(R Z5593 u48 48),Z1316,Z1316⟩,⟨(R u45 Z2311 45),Z7712,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3498,(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5029 u12 12),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1577 32),(R Z5834 u120 120),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2628,Z3868⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5292 u15 15),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1889,Z6418,Z1889,Z1889⟩,Z2865,(R (R Z4403 u48 48) u87 87)⟩,⟨⟨Z1101,(R Z5459 u48 48),Z1101,Z1101⟩,⟨(R Z2100 u120 120),Z7278,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3235,(R (R (R Z4770 u8 8) u15 15) u87 87)⟩,⟨⟨Z1351,Z5636,Z1351,Z1351⟩,(R u45 (R u14 Z2336 14) 45),Z3546,(R Z4903 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4952 u12 12) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1484,Z5685,Z1484,Z1484⟩,(R Z2484 u80 80),Z3620⟩,⟨⟨Z386,(R Z5056 u12 12),Z386,Z386⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5962,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2734,(R Z3992 u8 8)⟩,⟨⟨Z894,(R Z5319 u84 84),Z894,Z894⟩,⟨Z1975,Z6674,Z1975,Z1975⟩,(R u43 Z3019 43),Z4549⟩,⟨⟨Z1167,(R (R Z5527 u48 48) u87 87),Z1167,Z1167⟩,⟨(R u43 Z2214 43),Z7513,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3302 124),(R (R Z4809 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4978 u12 12) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1518,(R Z5720 u48 48),Z1518,Z1518⟩,(R u113 Z2520 113),Z3688⟩,⟨⟨Z500,(R (R (R Z5231 u15 15) u87 87) u120 120),Z500,Z500⟩,⟨Z1781,(R Z6074 u70 70),Z1781,Z1781⟩,(R Z2786 u120 120),(R (R Z4101 u12 12) u48 48)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5389 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2023,Z6875,Z2023,Z2023⟩,Z3105,(R (R Z4693 u48 48) u120 120)⟩,⟨⟨Z1258,(R (R Z5572 u48 48) u87 87),Z1258,Z1258⟩,⟨(R u107 Z2270 107),Z7565,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3380,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z5006 u12 12),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1552,(R (R Z5807 u48 48) u120 120),Z1552,Z1552⟩,(R u113 Z2556 113),Z3800⟩,⟨⟨(R u107 Z551 107),(R (R Z5263 u15 15) u48 48),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1858,Z6298,Z1858,Z1858⟩,Z2844,(R (R Z4240 u15 15) u120 120)⟩,⟨⟨(R Z1014 u28 28),(R Z5418 u87 87),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z2072 u8 8),Z7188,(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z3182,(R (R Z4739 u8 8) u12 12)⟩,⟨⟨(R Z1328 u28 28),(R Z5603 u48 48),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2315 109),Z7775,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3517,(R Z4882 u8 8)⟩⟩,⟨⟨⟨Z300,(R Z5034 u12 12),Z300,Z300⟩,⟨Z1585,(R (R Z5843 u48 48) u120 120),Z1585,Z1585⟩,(R Z2650 u60 60),Z3876⟩,⟨⟨(R u14 Z696 14),(R Z5297 u15 15),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u109 Z1918 109),Z6434,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2946,(R Z4420 u87 87)⟩,⟨⟨Z1119,(R Z5477 u120 120),Z1119,Z1119⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7406,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3241,(R (R Z4778 u8 8) u15 15)⟩,⟨⟨(R Z1382 u28 28),(R (R Z5643 u48 48) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2356 109),Z3572,(R (R Z4925 u12 12) u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4931 u12 12) u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1389 92),Z5652,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u109 Z2363 109),Z3589⟩,⟨⟨Z330,(R Z5040 u12 12),Z330,Z330⟩,⟨Z1614,(R (R Z5853 u48 48) u120 120),Z1614,Z1614⟩,(R (R Z2677 u84 84) u120 120),Z3881⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5303 u15 15) u48 48) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1947,Z6578,Z1947,Z1947⟩,(R Z2968 u60 60),Z4488⟩,⟨⟨Z1136,(R Z5489 u48 48),Z1136,Z1136⟩,⟨Z2176,Z7475,Z2176,Z2176⟩,Z3260,(R (R Z4784 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4961 u12 12) u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1493,Z5691,Z1493,Z1493⟩,(R u113 Z2507 113),Z3654⟩,⟨⟨Z429,(R (R (R Z5203 u15 15) u48 48) u84 84),Z429,Z429⟩,⟨Z1742,Z6006,Z1742,Z1742⟩,Z2750,(R (R Z4036 u8 8) u120 120)⟩,⟨⟨Z926,(R Z5326 u84 84),Z926,Z926⟩,⟨(R Z1993 u70 70),Z6788,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u107 Z3037 107),(R Z4632 u48 48)⟩,⟨⟨Z1202,(R (R Z5538 u87 87) u120 120),Z1202,Z1202⟩,⟨(R u43 Z2225 43),Z7535,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3337,(R (R Z4815 u8 8) u87 87)⟩⟩,⟨⟨⟨Z113,(R Z4989 u12 12),Z113,Z113⟩,⟨(R u14 Z1525 14),(R Z5738 u48 48),(R u14 Z1525 14),(R u14 Z1525 14)⟩,(R u49 Z2528 49),Z3712⟩,⟨⟨(R Z508 u78 78),(R Z5245 u15 15),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u43 Z1802 43),(R Z6094 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2807,(R Z4116 u12 12)⟩,⟨⟨Z990,(R (R Z5398 u48 48) u84 84),Z990,Z990⟩,⟨Z2041,(R Z6958 u70 70),Z2041,Z2041⟩,(R u45 Z3125 45),(R Z4705 u48 48)⟩,⟨⟨Z1302,(R (R Z5580 u48 48) u87 87),Z1302,Z1302⟩,⟨(R u107 Z2275 107),Z7637,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3452,(R (R Z4845 u8 8) u120 120)⟩⟩,⟨⟨⟨Z185,(R Z5021 u12 12),Z185,Z185⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5823 u48 48),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,(R u49 Z2588 49),Z3829⟩,⟨⟨(R Z613 u80 80),(R (R Z5281 u15 15) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1876,Z6354,Z1876,Z1876⟩,Z2852,(R Z4256 u84 84)⟩,⟨⟨Z1065,(R (R Z5427 u87 87) u120 120),Z1065,Z1065⟩,⟨Z2082,Z7214,Z2082,Z2082⟩,Z3206,(R (R Z4745 u8 8) u12 12)⟩,⟨⟨(R u92 Z1336 92),Z5625,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2324 109),Z7812,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3533,(R Z4892 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4936 u12 12) u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1412,(R Z5659 u120 120),Z1412,Z1412⟩,(R u109 (R u107 Z2409 107) 109),Z3596⟩,⟨⟨Z341,(R Z5045 u12 12),Z341,Z341⟩,⟨(R Z1621 u96 96),(R Z5859 u120 120),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u113 Z2712 113),Z3885⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5309 u15 15) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,Z6630,Z1962,Z1962⟩,(R u124 Z2985 124),(R Z4500 u120 120)⟩,⟨⟨(R Z1146 u70 70),(R Z5502 u48 48),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2201,Z7501,Z2201,Z2201⟩,(R u32 Z3268 32),(R (R Z4799 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4967 u12 12) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1506,Z5696,Z1506,Z1506⟩,(R u113 Z2511 113),Z3675⟩,⟨⟨Z455,(R Z5213 u15 15),Z455,Z455⟩,⟨Z1769,Z6022,Z1769,Z1769⟩,Z2770,(R Z4076 u12 12)⟩,⟨⟨(R Z933 u84 84),(R (R Z5348 u84 84) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2000,Z6803,Z2000,Z2000⟩,(R u124 (R u92 Z3085 92) 124),Z4652⟩,⟨⟨(R u32 Z1210 32),(R Z5560 u87 87),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u107 Z2232 107),Z7546,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3353,(R (R (R Z4822 u8 8) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4997 u12 12) u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u14 Z1529 14),(R Z5745 u48 48),(R u14 Z1529 14),(R u14 Z1529 14)⟩,(R u113 Z2549 113),Z3735⟩,⟨⟨Z512,(R Z5250 u15 15),Z512,Z512⟩,⟨(R u107 Z1828 107),Z6182,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2835 u87 87) u120 120),(R Z4212 u15 15)⟩,⟨⟨Z996,(R (R Z5404 u84 84) u120 120),Z996,Z996⟩,⟨Z2047,(R Z7008 u70 70),Z2047,Z2047⟩,(R u109 Z3145 109),(R Z4720 u120 120)⟩,⟨⟨Z1313,Z5587,Z1313,Z1313⟩,⟨(R u45 Z2299 45),Z7697,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3491,(R (R Z4854 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5025 u12 12) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1573 32),(R (R Z5828 u48 48) u120 120),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2613 113),Z3854⟩,⟨⟨(R u109 Z660 109),(R (R Z5288 u15 15) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1886,Z6402,Z1886,Z1886⟩,Z2862,(R Z4312 u84 84)⟩,⟨⟨(R Z1091 u87 87),Z5441,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2090,Z7264,Z2090,Z2090⟩,Z3211,(R (R Z4750 u8 8) u12 12)⟩,⟨⟨(R u92 Z1346 92),Z5630,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2329,Z7837,Z2329,Z2329⟩,Z3540,(R (R Z4897 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4947 u12 12) u48 48) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5676 u120 120),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,Z2475,Z3617⟩,⟨⟨(R Z351 u87 87),(R (R Z5050 u12 12) u48 48),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5868 u48 48),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,(R u113 Z2719 113),(R (R Z3976 u8 8) u12 12)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5315 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1967,Z6654,Z1967,Z1967⟩,Z2997,(R Z4533 u48 48)⟩,⟨⟨Z1160,(R (R Z5516 u48 48) u87 87),Z1160,Z1160⟩,⟨Z2205,Z7508,Z2205,Z2205⟩,(R u124 Z3291 124),(R Z4805 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4974 u12 12) u48 48) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1515,(R Z5703 u120 120),Z1515,Z1515⟩,(R u113 Z2516 113),Z3683⟩,⟨⟨(R u14 Z478 14),(R Z5220 u15 15),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1778,(R Z6046 u70 70),Z1778,Z1778⟩,(R Z2781 u120 120),(R Z4092 u12 12)⟩,⟨⟨Z945,(R Z5371 u84 84),Z945,Z945⟩,⟨Z2020,Z6828,Z2020,Z2020⟩,(R u124 (R u92 Z3096 92) 124),(R Z4674 u48 48)⟩,⟨⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R Z5566 u87 87),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u107 Z2241 107),Z7558,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3373,(R Z4832 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5003 u12 12),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u14 Z1538 14),Z5790,(R u14 Z1538 14),(R u14 Z1538 14)⟩,(R u113 Z2553 113),Z3765⟩,⟨⟨(R u107 Z545 107),(R (R Z5254 u15 15) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,(R Z2839 u87 87),(R (R Z4233 u15 15) u48 48)⟩,⟨⟨Z1005,(R (R Z5413 u84 84) u120 120),Z1005,Z1005⟩,⟨Z2052,Z7119,Z2052,Z2052⟩,Z3179,(R (R Z4736 u8 8) u12 12)⟩,⟨⟨Z1317,(R Z5594 u120 120),Z1317,Z1317⟩,⟨(R u45 Z2312 45),Z7719,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3500,(R Z4870 u8 8)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5030 u12 12),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 Z1579 32),Z5837,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2634,Z3873⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R Z5293 u15 15) u48 48),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u45 Z1892 45),Z6422,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2902 49),(R (R Z4404 u48 48) u87 87)⟩,⟨⟨Z1102,Z5462,Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7280,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3236,(R (R Z4771 u8 8) u15 15)⟩,⟨⟨Z1353,Z5637,Z1353,Z1353⟩,(R u45 Z2337 45),Z3563,(R (R Z4922 u12 12) u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4954 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1487,Z5686,Z1487,Z1487⟩,(R Z2486 u80 80),Z3635⟩,⟨⟨Z389,(R (R Z5193 u15 15) u84 84),Z389,Z389⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5970,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2736,(R (R Z3996 u8 8) u87 87)⟩,⟨⟨Z904,(R Z5321 u84 84),Z904,Z904⟩,⟨Z1981,Z6697,Z1981,Z1981⟩,(R u124 (R u107 Z3028 107) 124),Z4552⟩,⟨⟨Z1170,(R Z5530 u87 87),Z1170,Z1170⟩,⟨(R u43 Z2216 43),Z7514,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3314 u96 96) u120 120),(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4980 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1519,Z5726,Z1519,Z1519⟩,(R u113 Z2521 113),Z3691⟩,⟨⟨Z501,(R (R Z5233 u15 15) u87 87),Z501,Z501⟩,⟨Z1782,(R Z6078 u70 70),Z1782,Z1782⟩,Z2787,(R (R Z4102 u12 12) u48 48)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5391 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2026,(R Z6932 u70 70),Z2026,Z2026⟩,(R u45 Z3108 45),(R (R Z4694 u48 48) u120 120)⟩,⟨⟨Z1266,(R (R Z5573 u87 87) u120 120),Z1266,Z1266⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7577,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3382,(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z5007 u12 12) u48 48),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1554,(R Z5813 u120 120),Z1554,Z1554⟩,(R u113 Z2557 113),Z3813⟩,⟨⟨(R u107 Z556 107),(R Z5266 u15 15),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1866,Z6326,Z1866,Z1866⟩,Z2846,(R Z4246 u15 15)⟩,⟨⟨Z1042,(R Z5419 u87 87),Z1042,Z1042⟩,⟨Z2076,Z7203,Z2076,Z2076⟩,Z3184,(R (R Z4740 u8 8) u12 12)⟩,⟨⟨(R Z1330 u28 28),(R Z5604 u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2316 109),Z7781,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3519,(R Z4883 u8 8)⟩⟩,⟨⟨⟨Z319,(R Z5035 u12 12),Z319,Z319⟩,⟨Z1587,(R Z5846 u48 48),Z1587,Z1587⟩,Z2651,Z3877⟩,⟨⟨Z764,(R (R Z5298 u15 15) u48 48),Z764,Z764⟩,⟨(R u109 Z1924 109),Z6438,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2956,Z4444⟩,⟨⟨Z1123,Z5479,Z1123,Z1123⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7408,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3246,(R (R (R Z4779 u8 8) u15 15) u48 48)⟩,⟨⟨(R Z1383 u28 28),(R Z5645 u48 48),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2357 109),Z3574,(R (R Z4926 u12 12) u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4932 u12 12) u15 15) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1391 92),Z5655,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R Z2381 u78 78),Z3591⟩,⟨⟨Z331,(R Z5041 u12 12),Z331,Z331⟩,⟨Z1617,(R Z5855 u48 48),Z1617,Z1617⟩,(R u49 Z2688 49),Z3882⟩,⟨⟨(R Z775 u80 80),(R (R Z5305 u15 15) u48 48),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1955,Z6585,Z1955,Z1955⟩,(R u124 Z2973 124),(R Z4494 u48 48)⟩,⟨⟨Z1139,Z5492,Z1139,Z1139⟩,⟨Z2177,Z7480,Z2177,Z2177⟩,Z3263,(R (R Z4786 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4962 u12 12) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1494,Z5692,Z1494,Z1494⟩,(R u113 Z2508 113),Z3671⟩,⟨⟨(R u65 Z440 65),(R (R Z5206 u15 15) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1745,Z6010,Z1745,Z1745⟩,Z2754,(R Z4045 u8 8)⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5335 u48 48) u84 84) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1994 u70 70),Z6790,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u107 Z3042 107),(R Z4636 u120 120)⟩,⟨⟨Z1205,(R Z5540 u87 87),Z1205,Z1205⟩,⟨(R u107 Z2226 107),Z7536,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3340,(R (R Z4818 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4991 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1526,Z5741,Z1526,Z1526⟩,(R u49 Z2529 49),Z3713⟩,⟨⟨Z509,(R Z5246 u15 15),Z509,Z509⟩,⟨(R u107 Z1815 107),Z6118,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2827,(R Z4204 u15 15)⟩,⟨⟨Z992,(R Z5401 u84 84),Z992,Z992⟩,⟨Z2043,(R Z6974 u70 70),Z2043,Z2043⟩,(R u109 Z3134 109),(R Z4706 u48 48)⟩,⟨⟨Z1304,(R (R Z5582 u87 87) u120 120),Z1304,Z1304⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7657,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3455,(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5022 u12 12),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5824 u120 120),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,Z2600,Z3830⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z5283 u15 15),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1877,Z6366,Z1877,Z1877⟩,Z2854,(R Z4284 u84 84)⟩,⟨⟨Z1067,(R Z5429 u87 87),Z1067,Z1067⟩,⟨Z2084,Z7215,Z2084,Z2084⟩,Z3207,(R (R (R Z4746 u8 8) u12 12) u48 48)⟩,⟨⟨(R u92 Z1337 92),Z5626,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2326 109),Z7821,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536,(R Z4893 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4937 u12 12) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1442 92),Z5661,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u109 (R u107 Z2419 107) 109),Z3613⟩,⟨⟨Z344,(R Z5046 u12 12),Z344,Z344⟩,⟨(R (R Z1623 u87 87) u96 96),Z5862,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u113 Z2713 113),Z3886⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5312 u15 15),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1964,Z6634,Z1964,Z1964⟩,(R u124 Z2986 124),Z4508⟩,⟨⟨Z1155,(R Z5504 u120 120),Z1155,Z1155⟩,⟨Z2202,Z7503,Z2202,Z2202⟩,(R u32 Z3273 32),(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4968 u12 12) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1507,(R (R Z5698 u48 48) u120 120),Z1507,Z1507⟩,(R u113 Z2512 113),Z3677⟩,⟨⟨Z459,(R Z5214 u15 15),Z459,Z459⟩,⟨Z1770,Z6026,Z1770,Z1770⟩,Z2777,(R Z4080 u12 12)⟩,⟨⟨Z934,(R (R Z5358 u48 48) u84 84),Z934,Z934⟩,⟨Z2006,Z6805,Z2006,Z2006⟩,(R u124 (R u92 Z3087 92) 124),(R Z4656 u48 48)⟩,⟨⟨(R u32 Z1219 32),(R (R Z5561 u48 48) u87 87),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u107 Z2233 107),Z7552,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3357,(R (R Z4824 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4998 u12 12) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 (R u14 Z1531 14) 32),(R Z5746 u48 48),(R u32 (R u14 Z1531 14) 32),(R u32 (R u14 Z1531 14) 32)⟩,(R u113 Z2550 113),Z3739⟩,⟨⟨(R u43 Z528 43),(R Z5251 u15 15),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1833,Z6198,Z1833,Z1833⟩,(R (R Z2836 u87 87) u120 120),(R Z4224 u15 15)⟩,⟨⟨Z999,(R (R (R Z5408 u48 48) u84 84) u120 120),Z999,Z999⟩,⟨Z2048,(R Z7020 u70 70),Z2048,Z2048⟩,(R u109 Z3147 109),Z4732⟩,⟨⟨Z1314,Z5590,Z1314,Z1314⟩,⟨(R u45 Z2300 45),Z7702,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3495,(R (R Z4855 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5027 u12 12),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1574 32),(R Z5831 u48 48),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2614 113),Z3861⟩,⟨⟨(R u109 Z663 109),(R Z5290 u15 15),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1887,Z6406,Z1887,Z1887⟩,Z2863,(R (R Z4401 u48 48) u87 87)⟩,⟨⟨(R Z1094 u87 87),(R Z5449 u48 48),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2093,Z7270,Z2093,Z2093⟩,Z3232,(R (R (R Z4768 u8 8) u15 15) u84 84)⟩,⟨⟨(R u92 Z1347 92),(R Z5633 u48 48),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2334 45),Z7850,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3542,(R (R Z4899 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4948 u12 12) u84 84) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5682 u48 48),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,Z2482,Z3618⟩,⟨⟨(R Z352 u87 87),(R (R Z5052 u12 12) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5871 u120 120),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,(R u113 Z2720 113),(R (R Z3984 u8 8) u15 15)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5316 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1969,Z6658,Z1969,Z1969⟩,Z2999,(R Z4534 u48 48)⟩,⟨⟨Z1161,(R (R Z5517 u87 87) u120 120),Z1161,Z1161⟩,⟨(R u43 Z2212 43),Z7509,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3293,(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4975 u12 12) u87 87) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1516,(R Z5704 u120 120),Z1516,Z1516⟩,(R u113 Z2517 113),Z3684⟩,⟨⟨Z489,(R (R Z5223 u15 15) u87 87),Z489,Z489⟩,⟨Z1779,(R Z6050 u70 70),Z1779,Z1779⟩,(R Z2783 u120 120),(R Z4096 u12 12)⟩,⟨⟨Z954,(R Z5372 u84 84),Z954,Z954⟩,⟨Z2021,Z6863,Z2021,Z2021⟩,(R u124 (R u92 Z3097 92) 124),(R Z4676 u48 48)⟩,⟨⟨Z1254,(R (R Z5567 u48 48) u87 87),Z1254,Z1254⟩,⟨(R u43 Z2244 43),Z7561,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3375,(R (R Z4833 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5004 u12 12),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u14 Z1539 14),(R Z5791 u48 48),(R u14 Z1539 14),(R u14 Z1539 14)⟩,(R u113 Z2554 113),Z3773⟩,⟨⟨(R u107 Z547 107),(R Z5256 u15 15),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1853,Z6222,Z1853,Z1853⟩,Z2841,(R (R Z4234 u15 15) u48 48)⟩,⟨⟨Z1008,(R (R Z5414 u84 84) u120 120),Z1008,Z1008⟩,⟨Z2055,Z7142,Z2055,Z2055⟩,Z3180,(R (R (R Z4737 u8 8) u12 12) u87 87)⟩,⟨⟨Z1324,Z5596,Z1324,Z1324⟩,⟨(R u109 Z2313 109),Z7772,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3510,(R Z4875 u8 8)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5031 u12 12) u48 48),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u32 Z1581 32),(R Z5839 u120 120),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2635,Z3874⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R Z5294 u15 15) u120 120),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u45 Z1904 45),Z6426,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2928 113),(R (R Z4408 u87 87) u120 120)⟩,⟨⟨Z1107,Z5473,Z1107,Z1107⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7399,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3237,(R (R Z4772 u8 8) u15 15)⟩,⟨⟨Z1360,(R Z5638 u48 48),Z1360,Z1360⟩,(R u45 (R u14 Z2338 14) 45),Z3564,(R (R (R Z4923 u12 12) u15 15) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4957 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1488,Z5687,Z1488,Z1488⟩,(R u49 Z2490 49),Z3639⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R (R Z5194 u15 15) u84 84) u87 87),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5978,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2745,(R Z4000 u8 8)⟩,⟨⟨Z906,(R (R Z5322 u48 48) u84 84),Z906,Z906⟩,⟨Z1986,(R Z6725 u70 70),Z1986,Z1986⟩,(R u124 (R u107 Z3031 107) 124),Z4626⟩,⟨⟨Z1172,(R Z5531 u87 87),Z1172,Z1172⟩,⟨(R u43 Z2222 43),Z7521,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3321,(R Z4812 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4983 u12 12),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1520 32),(R Z5727 u48 48),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2522,Z3707⟩,⟨⟨Z505,(R (R Z5234 u15 15) u87 87),Z505,Z505⟩,⟨Z1784,(R Z6082 u70 70),Z1784,Z1784⟩,Z2795,(R (R Z4103 u12 12) u48 48)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5392 u48 48) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2028,(R Z6940 u70 70),Z2028,Z2028⟩,(R u45 Z3115 45),(R (R Z4695 u48 48) u120 120)⟩,⟨⟨Z1267,(R Z5576 u87 87),Z1267,Z1267⟩,⟨(R u107 Z2272 107),Z7579,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3388,(R Z4841 u8 8)⟩⟩,⟨⟨⟨Z172,(R (R Z5008 u12 12) u120 120),Z172,Z172⟩,⟨Z1563,Z5817,Z1563,Z1563⟩,(R u113 Z2558 113),Z3817⟩,⟨⟨(R u107 Z557 107),(R Z5267 u15 15),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1869,Z6330,Z1869,Z1869⟩,Z2847,(R Z4248 u15 15)⟩,⟨⟨Z1044,(R Z5420 u87 87),Z1044,Z1044⟩,⟨Z2077,Z7206,Z2077,Z2077⟩,Z3202,(R (R Z4742 u8 8) u12 12)⟩,⟨⟨(R Z1333 u28 28),Z5606,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2317 109),Z7783,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3524,(R Z4888 u8 8)⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),(R Z5036 u12 12),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1590,(R Z5848 u120 120),Z1590,Z1590⟩,(R Z2653 u60 60),Z3878⟩,⟨⟨Z767,(R (R Z5299 u15 15) u120 120),Z767,Z767⟩,⟨(R u109 Z1931 109),Z6442,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2963,(R Z4450 u48 48)⟩,⟨⟨Z1125,Z5480,Z1125,Z1125⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7410,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3252,(R (R (R Z4780 u8 8) u15 15) u120 120)⟩,⟨⟨(R Z1385 u28 28),(R Z5646 u48 48),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2358 109),Z3575,(R (R Z4928 u12 12) u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4933 u12 12) u15 15) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1394 92),Z5656,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3593⟩,⟨⟨Z333,(R (R Z5042 u12 12) u48 48),Z333,Z333⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5856 u48 48),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u49 Z2694 49),Z3883⟩,⟨⟨Z776,(R (R Z5306 u15 15) u48 48),Z776,Z776⟩,⟨Z1956,Z6587,Z1956,Z1956⟩,(R u124 Z2983 124),(R Z4496 u48 48)⟩,⟨⟨(R Z1144 u70 70),(R (R Z5499 u48 48) u120 120),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2178,Z7489,Z2178,Z2178⟩,Z3264,(R (R (R Z4794 u8 8) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4964 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1495,(R Z5693 u48 48),Z1495,Z1495⟩,(R u113 Z2509 113),Z3672⟩,⟨⟨(R u65 Z446 65),(R (R Z5207 u15 15) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1754,Z6014,Z1754,Z1754⟩,Z2759,(R Z4048 u8 8)⟩,⟨⟨(R Z931 u84 84),(R Z5344 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1995 u70 70),Z6794,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u107 Z3044 107),Z4644⟩,⟨⟨(R u32 Z1206 32),(R Z5541 u87 87),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u107 Z2228 107),Z7538,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3351,(R (R Z4820 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4994 u12 12),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u14 Z1527 14),Z5742,(R u14 Z1527 14),(R u14 Z1527 14)⟩,(R u49 Z2531 49),Z3722⟩,⟨⟨(R Z510 u78 78),(R Z5247 u15 15),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u107 Z1818 107),Z6174,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2830,(R Z4206 u15 15)⟩,⟨⟨Z993,(R Z5402 u84 84),Z993,Z993⟩,⟨Z2044,(R Z7002 u70 70),Z2044,Z2044⟩,(R u109 Z3141 109),(R Z4708 u48 48)⟩,⟨⟨Z1305,(R (R Z5583 u87 87) u120 120),Z1305,Z1305⟩,⟨(R u107 Z2277 107),Z7659,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3488,(R Z4848 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5023 u12 12),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5826,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,(R u113 Z2602 113),Z3831⟩,⟨⟨(R u109 Z657 109),(R Z5286 u15 15),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1880,Z6378,Z1880,Z1880⟩,Z2859,(R (R Z4296 u48 48) u84 84)⟩,⟨⟨(R Z1089 u87 87),(R Z5430 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2086,Z7257,Z2086,Z2086⟩,Z3209,(R (R (R Z4747 u8 8) u12 12) u120 120)⟩,⟨⟨(R u92 Z1344 92),(R Z5627 u48 48),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2327 109),Z7828,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3538,(R (R (R Z4894 u8 8) u48 48) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4943 u12 12) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5662,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u109 (R u107 Z2420 107) 109),Z3614⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5047 u12 12) u48 48) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (R Z5864 u48 48) u120 120),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,(R u113 Z2714 113),Z3887⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5313 u84 84) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1965,Z6638,Z1965,Z1965⟩,(R u124 Z2988 124),Z4512⟩,⟨⟨Z1157,(R Z5505 u120 120),Z1157,Z1157⟩,⟨Z2203,Z7504,Z2203,Z2203⟩,(R u32 Z3279 32),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4971 u12 12) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1513,(R Z5700 u48 48),Z1513,Z1513⟩,(R u113 Z2513 113),Z3680⟩,⟨⟨(R u14 Z466 14),(R (R Z5217 u15 15) u48 48),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1774,(R Z6034 u70 70),Z1774,Z1774⟩,Z2778,(R Z4089 u12 12)⟩,⟨⟨Z941,(R Z5361 u84 84),Z941,Z941⟩,⟨Z2017,Z6814,Z2017,Z2017⟩,(R u124 (R u92 Z3091 92) 124),Z4668⟩,⟨⟨(R Z1224 u8 8),(R Z5564 u87 87),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u107 Z2234 107),Z7553,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3359,(R (R Z4825 u8 8) u87 87)⟩⟩,⟨⟨⟨Z151,(R Z5000 u12 12),Z151,Z151⟩,⟨(R u32 Z1532 32),(R Z5748 u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2551 113),Z3756⟩,⟨⟨(R u43 Z532 43),(R Z5252 u15 15),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1837,Z6210,Z1837,Z1837⟩,(R (R Z2837 u87 87) u120 120),(R Z4228 u15 15)⟩,⟨⟨Z1001,(R (R Z5410 u48 48) u84 84),Z1001,Z1001⟩,⟨Z2049,(R Z7024 u70 70),Z2049,Z2049⟩,Z3158,(R (R (R Z4734 u8 8) u12 12) u15 15)⟩,⟨⟨Z1315,Z5591,Z1315,Z1315⟩,⟨(R u45 Z2309 45),Z7704,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3496,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5028 u12 12),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1576 32),(R Z5833 u120 120),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2617 113),Z3866⟩,⟨⟨(R u14 Z676 14),(R Z5291 u15 15),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1888,Z6414,Z1888,Z1888⟩,Z2864,(R (R Z4402 u48 48) u87 87)⟩,⟨⟨Z1095,Z5452,Z1095,Z1095⟩,⟨(R Z2096 u120 120),Z7277,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3234,(R (R Z4769 u8 8) u15 15)⟩,⟨⟨(R u92 Z1348 92),(R Z5634 u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2335 45),Z3543,(R (R Z4900 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4950 u12 12) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1466,(R Z5683 u120 120),Z1466,Z1466⟩,(R Z2483 u80 80),Z3619⟩,⟨⟨Z385,(R (R Z5053 u12 12) u120 120),Z385,Z385⟩,⟨(R u32 (R Z1647 u28 28) 32),(R Z5954 u70 70),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,Z2731,(R Z3990 u8 8)⟩,⟨⟨Z883,(R Z5318 u84 84),Z883,Z883⟩,⟨Z1970,Z6662,Z1970,Z1970⟩,(R u43 Z3018 43),(R Z4536 u48 48)⟩,⟨⟨Z1164,(R Z5520 u87 87),Z1164,Z1164⟩,⟨(R u43 Z2213 43),Z7511,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3296 124),(R (R Z4808 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4977 u12 12) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1517,Z5707,Z1517,Z1517⟩,(R u113 Z2518 113),Z3686⟩,⟨⟨Z495,(R (R (R Z5230 u15 15) u48 48) u87 87),Z495,Z495⟩,⟨Z1780,(R Z6066 u70 70),Z1780,Z1780⟩,(R Z2784 u120 120),(R Z4100 u12 12)⟩,⟨⟨Z959,(R Z5384 u84 84),Z959,Z959⟩,⟨Z2022,Z6870,Z2022,Z2022⟩,(R u124 Z3099 124),(R Z4680 u120 120)⟩,⟨⟨Z1255,(R Z5570 u87 87),Z1255,Z1255⟩,⟨(R u107 Z2269 107),Z7563,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3378,(R (R Z4834 u8 8) u120 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5005 u12 12),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1550,(R Z5797 u48 48),Z1550,Z1550⟩,(R u113 Z2555 113),Z3792⟩,⟨⟨(R u107 Z548 107),(R Z5257 u15 15),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1856,Z6294,Z1856,Z1856⟩,Z2843,(R (R Z4236 u15 15) u48 48)⟩,⟨⟨(R Z1011 u28 28),(R Z5417 u84 84),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z2061,Z7144,Z2061,Z2061⟩,Z3181,(R (R Z4738 u8 8) u12 12)⟩,⟨⟨Z1327,Z5600,Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z7773,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3512,(R Z4877 u8 8)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5032 u12 12) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1583,Z5842,Z1583,Z1583⟩,Z2647,Z3875⟩,⟨⟨(R u14 Z688 14),(R Z5296 u15 15),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u45 Z1905 45),Z6430,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2942,(R Z4416 u87 87)⟩,⟨⟨Z1111,Z5474,Z1111,Z1111⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7403,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3239,(R (R Z4776 u8 8) u15 15)⟩,⟨⟨(R Z1381 u28 28),Z5641,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 (R u14 Z2339 14) 45),Z3569,(R (R Z4924 u12 12) u15 15)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4958 u12 12),Z35,Z35⟩,⟨Z1489,(R Z5688 u48 48),Z1489,Z1489⟩,(R u49 Z2505 49),Z3641⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z5200 u15 15) u84 84),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5994,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2748,(R Z4004 u8 8)⟩,⟨⟨Z907,(R (R Z5323 u84 84) u120 120),Z907,Z907⟩,⟨(R Z1991 u70 70),Z6779,(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u124 (R u107 Z3033 107) 124),Z4628⟩,⟨⟨Z1173,(R Z5536 u87 87),Z1173,Z1173⟩,⟨(R u43 Z2223 43),Z7531,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3325,(R (R Z4813 u8 8) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4984 u12 12),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 (R u14 Z1522 14) 32),(R Z5733 u48 48),(R u32 (R u14 Z1522 14) 32),(R u32 (R u14 Z1522 14) 32)⟩,(R u49 Z2525 49),Z3708⟩,⟨⟨(R Z506 u78 78),(R (R Z5242 u15 15) u48 48),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u43 Z1789 43),(R Z6086 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2796,(R (R Z4104 u12 12) u48 48)⟩,⟨⟨(R Z986 u84 84),(R Z5395 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2032,(R Z6953 u70 70),Z2032,Z2032⟩,(R u45 Z3121 45),(R (R Z4696 u48 48) u120 120)⟩,⟨⟨Z1281,(R (R (R Z5577 u48 48) u87 87) u120 120),Z1281,Z1281⟩,⟨(R u107 Z2273 107),Z7604,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3401,(R Z4843 u8 8)⟩⟩,⟨⟨⟨Z176,(R Z5010 u12 12),Z176,Z176⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5818 u48 48),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,Z2575,Z3826⟩,⟨⟨(R u92 Z594 92),(R Z5279 u15 15),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1870,Z6338,Z1870,Z1870⟩,Z2850,(R Z4252 u15 15)⟩,⟨⟨Z1056,(R Z5423 u87 87),Z1056,Z1056⟩,⟨Z2079,Z7210,Z2079,Z2079⟩,Z3203,(R (R Z4743 u8 8) u12 12)⟩,⟨⟨(R u92 Z1334 92),Z5607,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 Z2322 109),Z7793,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3527,(R (R Z4889 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u15 15),(R (R Z5037 u12 12) u48 48),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1610,(R Z5849 u120 120),Z1610,Z1610⟩,(R Z2654 u60 60),Z3879⟩,⟨⟨(R Z772 u80 80),(R Z5301 u15 15),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1939,Z6446,Z1939,Z1939⟩,Z2965,Z4464⟩,⟨⟨Z1132,(R Z5483 u48 48),Z1132,Z1132⟩,⟨Z2155,Z7429,Z2155,Z2155⟩,Z3255,(R (R Z4782 u8 8) u15 15)⟩,⟨⟨(R u92 Z1387 92),(R Z5648 u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u109 Z2360 109),Z3577,(R (R Z4929 u12 12) u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16520 ok16520)
